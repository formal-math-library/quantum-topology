/-
A circle of the level that meets the unrolled circle at most once.
-/
import Canon.Lemmas.Covering.LocalCocycleTransport
import Canon.Lemmas.Manifold3.SeifertIsotopy.Pair.AcrossBand
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Pair.Commutative
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Pair.GridLift
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Pair.GridWord

/-!
# At most one crossing

On a level unrolled along a circle `c₂`, the value of the cocycle of level lines and slits gives a
transport to the free group on `b` and `x`, through which every homomorphism that kills `c₂`
factors, the hole round the first centre going to a conjugate of `x`. A circle `c` without a
crossing reads a power of `x`, which is `x` or its inverse if killing `c` and `c₂` leaves
commutative groups; a circle with one crossing reads a word in which `b` has exponent sum one or
minus one. So a homomorphism that kills both kills the edge of the band of the curve or takes all
its values among the powers of its value there.

## Main definitions

* `IsLocalCocycle.endValue`: the transport of a local cocycle.

## Main results

* `Manifold3.SeifertIsotopy.UnrolledPosition.zpowers_pushoff_of_subsingleton`
-/

open Set Function Filter Topology
open scoped unitInterval Real commutatorElement

noncomputable section

/-- The transport of a local cocycle: the value at which the lift that starts at one ends. -/
def IsLocalCocycle.endValue {X : Type*} [TopologicalSpace X] {G : Type*} [Group G]
    {φ : X → X → G} (hφ : IsLocalCocycle φ) : PathTransport X G where
  toFun {x _} γ :=
    (hφ.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk γ) ⟨⟨x, 1⟩, rfl⟩).1.value
  map_trans {x y z} γ γ' := by
    rw [Path.Homotopic.Quotient.mk_trans, hφ.isCoveringMap.monodromy_trans_apply]
    generalize hp : hφ.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk γ) ⟨⟨x, 1⟩, rfl⟩ = p
    obtain ⟨⟨q, g⟩, hq⟩ := p
    obtain rfl : q = y := hq
    exact hφ.monodromy_mul_left _ g
  map_homotopic h := by rw [Path.Homotopic.Quotient.eq.2 h]

/-- A function that follows a cocycle along a path computes the transport. -/
theorem IsLocalCocycle.endValue_eq {X : Type*} [TopologicalSpace X] {G : Type*} [Group G]
    {φ : X → X → G} (hφ : IsLocalCocycle φ) {x y : X} (γ : Path x y) (h : I → G)
    (hh : ∀ t, ∀ᶠ s in 𝓝 t, h s = h t * φ (γ t) (γ s)) :
    hφ.endValue.toFun γ = (h 0)⁻¹ * h 1 := by
  have h1 := hφ.monodromy_mk γ h hh
  have h2 := hφ.monodromy_mul_left (Path.Homotopic.Quotient.mk γ) (h 0)
  rw [h1] at h2
  exact eq_inv_mul_iff_mul_eq.2 h2.symm

namespace Manifold3.SeifertIsotopy

/-- In commuting values a homomorphism of the free group reads the exponent sums. -/
theorem eq_zpow_mul_zpow_of_commute {G : Type*} [Group G] (Φ : FreeGroup Bool →* G)
    (h : Commute (Φ (.of false)) (Φ (.of true))) (w : FreeGroup Bool) :
    Φ w = Φ (.of false) ^ (FreeGroup.falseSum w).toAdd *
      Φ (.of true) ^ (FreeGroup.trueSum w).toAdd := by
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of i => cases i <;> simp
  | inv_of i ih => cases i <;> simp
  | mul u v hu hv =>
    simp only [map_mul, toAdd_mul, zpow_add, hu, hv]
    simp only [mul_assoc]
    congr 1
    rw [← mul_assoc, ((h.symm.zpow_zpow _ _).eq), mul_assoc]

open IsTorusUnrolling in
/-- The circle round the first centre avoids the centres. -/
theorem circlePoint_mem_gridStrips (t : ℝ) : circlePoint (0, 0) (1 / 8) t ∈ gridStrips := by
  by_contra hn
  obtain ⟨i, l, he'⟩ := notMem_gridStrips_iff.1 hn
  simp only [circlePoint, Prod.ext_iff, Int.cast_zero, zero_add] at he'
  have hc' := abs_le.1 (Real.abs_cos_le_one (2 * π * t))
  have hs' := abs_le.1 (Real.abs_sin_le_one (2 * π * t))
  have h1 : ((-1 : ℤ) : ℝ) < i ∧ (i : ℝ) < (1 : ℤ) := by
    push_cast; constructor <;> linarith [he'.1]
  have h2 : ((-1 : ℤ) : ℝ) < l ∧ (l : ℝ) < (1 : ℤ) := by
    push_cast; constructor <;> linarith [he'.2]
  simp only [Int.cast_lt] at h1 h2
  obtain rfl : i = 0 := by omega
  obtain rfl : l = 0 := by omega
  have := Real.sin_sq_add_cos_sq (2 * π * t)
  simp only [Int.cast_zero, zero_add] at he'
  rw [show Real.cos (2 * π * t) = 0 by linarith [he'.1],
    show Real.sin (2 * π * t) = 0 by linarith [he'.2]] at this
  norm_num at this

/-- The value on a loop in an embedded circle is a conjugate of a power of the value round it. -/
theorem toFun_mem_normalClosure_of_circle {X : Type} [TopologicalSpace X] [T2Space X]
    {G : Type*} [Group G] (U : PathTransport X G) {e : C(Circle, X)} (he : Injective e)
    (r₀ : Path (e 1) (e 1)) (hr₀ : ∀ t : I, r₀ t = e (Circle.exp (2 * π * t))) {a : X}
    (p : Path a a) (hp : ∀ t, p t ∈ range e) :
    U.toFun p ∈ Subgroup.normalClosure ({U.toFun r₀} : Set G) := by
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  let f : C(ℝ, X) := ⟨fun t => e (Circle.exp (2 * π * t)), by fun_prop⟩
  have hf : ∀ t u, f t = f u ↔ ∃ n : ℤ, t = u + n := fun t u => by
    simp only [f, ContinuousMap.coe_mk, he.eq_iff, Circle.exp_eq_exp]
    exact exists_congr fun n =>
      ⟨fun hn => mul_left_cancel₀ hπ (by rw [hn]; ring), fun hn => by rw [hn]; ring⟩
  set Uf := U.comap f
  set ν : ℝ → G := fun t => Uf.toFun (PathConnectedSpace.somePath 0 t) with hνdef
  have hν : ∀ {a a' : ℝ} (p : Path a a'), Uf.toFun p = (ν a)⁻¹ * ν a' := fun {a a'} p => by
    rw [eq_inv_mul_iff_mul_eq, ← Uf.map_trans]
    exact Uf.map_homotopic (SimplyConnectedSpace.paths_homotopic _ _)
  have hν0 : ν 0 = 1 :=
    (Uf.map_homotopic (SimplyConnectedSpace.paths_homotopic _ (Path.refl _))).trans (Uf.map_refl 0)
  set w := U.toFun r₀
  have hshift : ∀ t, ν (t + 1) = w * ν t := fun t => by
    let p₁ : Path (1 : ℝ) (t + 1) :=
      ((PathConnectedSpace.somePath (0 : ℝ) t).map
        (f := fun s : ℝ => s + 1) (by fun_prop)).cast (zero_add 1).symm rfl
    let p₀ : Path (0 : ℝ) 1 := ⟨⟨fun s => (s : ℝ), by fun_prop⟩, rfl, rfl⟩
    have h1 : Uf.toFun p₁ = ν t := U.toFun_congr _ _ fun s => (hf _ _).2 ⟨1, by simp [p₁]⟩
    have h0 : Uf.toFun p₀ = w := U.toFun_congr _ _ fun s => (hr₀ s).symm
    rw [hν, hν0, inv_one, one_mul] at h0
    rw [hν] at h1
    rw [← h0, ← h1, mul_inv_cancel_left]
  have hpow : ∀ (n : ℤ) t, ν (t + n) = w ^ n * ν t := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      intro t
      rw [show t + ((n + 1 : ℤ) : ℝ) = t + ((n : ℤ) : ℝ) + 1 by push_cast; ring, hshift, ih,
        ← mul_assoc, ← zpow_one_add, add_comm]
    | pred n ih =>
      intro t
      have := hshift (t + ((-n - 1 : ℤ) : ℝ))
      rw [show t + ((-n - 1 : ℤ) : ℝ) + 1 = t + ((-n : ℤ) : ℝ) by push_cast; ring, ih] at this
      rw [eq_inv_mul_iff_mul_eq.2 this.symm, ← mul_assoc, ← zpow_neg_one, ← zpow_add]
      ring_nf
  let E := (e.continuous.isClosedEmbedding he).isEmbedding.toHomeomorph
  let q' : C(I, Circle) := ⟨fun t => E.symm ⟨p t, hp t⟩, by fun_prop⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, Circle.exp a₀ = q' 0 := ⟨_, Circle.exp_arg _⟩
  set θ := Circle.isCoveringMap_exp.liftPath q' a₀ ha₀.symm
  have hθ : ∀ t, Circle.exp (θ t) = q' t :=
    congrFun (Circle.isCoveringMap_exp.liftPath_lifts q' a₀ ha₀.symm)
  let r : Path (θ 0 / (2 * π)) (θ 1 / (2 * π)) :=
    { toFun := fun t => θ t / (2 * π)
      continuous_toFun := θ.continuous.div_const _
      source' := rfl
      target' := rfl }
  have hrp : ∀ t, f (r t) = p t := fun t => by
    show e (Circle.exp (2 * π * (θ t / (2 * π)))) = _
    rw [mul_div_cancel₀ _ hπ, hθ]
    exact congrArg Subtype.val (E.apply_symm_apply ⟨p t, hp t⟩)
  obtain ⟨n, hn⟩ := (hf (r 1) (r 0)).1 (by rw [hrp, hrp, p.source, p.target])
  have hr : U.toFun (r.map f.continuous) = (ν (r 0))⁻¹ * ν (r 1) := by
    rw [r.source, r.target]
    exact hν r
  rw [← U.toFun_congr (r.map f.continuous) p hrp, hr, hn, hpow]
  have := Subgroup.normalClosure_normal.conj_mem _
    (zpow_mem (Subgroup.subset_normalClosure (mem_singleton w)) n) (ν (r 0))⁻¹
  rwa [inv_inv, mul_assoc] at this

/-- A height that gains `n` over a period and meets the integers once a period, changing sides
there, gains one or minus one. -/
theorem eq_one_or_neg_one_of_crossing {h : ℝ → ℝ} (hc : Continuous h) {n k : ℤ} {t₀ δ : ℝ}
    (hper : ∀ t, h (t + 1) = h t + n) (hk : h t₀ = k)
    (honly : ∀ (t : ℝ) (j : ℤ), h t = j → ∃ i : ℤ, t = t₀ + i) (hδ : 0 < δ)
    (hsign : ∀ t₁ ∈ Ioo (t₀ - δ) t₀, ∀ t₂ ∈ Ioo t₀ (t₀ + δ), (h t₁ - k) * (h t₂ - k) < 0) :
    n = 1 ∨ n = -1 := by
  set d := min (δ / 2) (1 / 4)
  have hd : 0 < d := lt_min (half_pos hδ) (by norm_num)
  have hd' : d ≤ 1 / 4 := min_le_right _ _
  have hdδ : d < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hfree : ∀ t ∈ Ioo t₀ (t₀ + 1), ∀ j : ℤ, h t ≠ j := fun t ht j hj => by
    obtain ⟨i, rfl⟩ := honly t j hj
    have a1 : ((0 : ℤ) : ℝ) < i := by push_cast; linarith [ht.1]
    have a2 : (i : ℝ) < (1 : ℤ) := by push_cast; linarith [ht.2]
    rw [Int.cast_lt] at a1 a2
    omega
  set m := ⌊h (t₀ + 1 / 2)⌋
  have hbetween : ∀ t ∈ Ioo t₀ (t₀ + 1), (m : ℝ) < h t ∧ h t < m + 1 := by
    intro t ht
    have hm : t₀ + 1 / 2 ∈ Ioo t₀ (t₀ + 1) := ⟨by linarith, by linarith⟩
    have hlo : (m : ℝ) < h (t₀ + 1 / 2) :=
      lt_of_le_of_ne (Int.floor_le _) fun e' => hfree _ hm _ e'.symm
    have hhi : h (t₀ + 1 / 2) < m + 1 := Int.lt_floor_add_one _
    constructor
    · by_contra hle
      obtain ⟨u, hu, hu'⟩ := isPreconnected_Ioo.intermediate_value ht hm hc.continuousOn
        ⟨not_lt.1 hle, hlo.le⟩
      exact hfree u hu _ hu'
    · by_contra hle
      obtain ⟨u, hu, hu'⟩ := isPreconnected_Ioo.intermediate_value hm ht hc.continuousOn
        ⟨hhi.le, not_lt.1 hle⟩
      exact hfree u hu (m + 1) (hu'.trans (by push_cast; ring))
  have hcl : ∀ t ∈ Icc t₀ (t₀ + 1), h t ∈ Icc (m : ℝ) (m + 1) := by
    intro t ht
    rw [← closure_Ioo (by linarith : t₀ ≠ t₀ + 1)] at ht
    exact isClosed_Icc.closure_subset
      (map_mem_closure hc ht fun u hu => ⟨(hbetween u hu).1.le, (hbetween u hu).2.le⟩)
  have hb0 := hcl t₀ ⟨le_rfl, by linarith⟩
  have hb1 := hcl (t₀ + 1) ⟨by linarith, le_rfl⟩
  rw [hper] at hb1
  simp only [hk, mem_Icc] at hb0 hb1
  have i0 : m ≤ k ∧ k ≤ m + 1 := by exact_mod_cast hb0
  have i1 : m ≤ k + n ∧ k + n ≤ m + 1 := by exact_mod_cast hb1
  have hne : n ≠ 0 := fun hn0 => by
    have s := hsign (t₀ - d) ⟨by linarith, by linarith⟩ (t₀ + d) ⟨by linarith, by linarith⟩
    have b2 := hbetween (t₀ + d) ⟨by linarith, by linarith⟩
    have b1 := hbetween (t₀ - d + 1) ⟨by linarith, by linarith⟩
    rw [hper, hn0, Int.cast_zero, add_zero] at b1
    rcases (show k = m ∨ k = m + 1 by omega) with rfl | rfl
    · nlinarith [mul_pos (sub_pos.2 b1.1) (sub_pos.2 b2.1)]
    · push_cast at s
      nlinarith [mul_pos (sub_pos.2 b1.2) (sub_pos.2 b2.2)]
  omega

variable {M : Type} [TopologicalSpace M] {L F c₂ : Set M} {Ψ : ℝ × ℝ → M}

/-- The cut plane is unrolled onto the level as a torus less two points. -/
theorem UnrolledPosition.exists_isTorusUnrolling (hP : UnrolledPosition L F c₂ cutData Ψ)
    (hFL : F ⊆ L) :
    ∃ Ψx : ℝ × ℝ → F, IsTorusUnrolling Ψx ∧ (∀ z ∈ gridStrips, (Ψx z : M) = Ψ z) ∧
      ∀ w : CutPlane, Ψx (w.1.re, w.1.im) = hP.cover w := by
  classical
  let x₀ : F := hP.cover ⟨0, fun h => by simpa using h.1⟩
  let Ψx : ℝ × ℝ → F := fun z => if h : Ψ z ∈ F then ⟨Ψ z, h⟩ else x₀
  have hsub : gridStrips ⊆ cutData.holesᶜ := fun z hz => mem_gridStrips_iff_notMem_holes.1 hz
  have hΨx : ∀ z ∈ gridStrips, (Ψx z : M) = Ψ z := fun z hz => by
    simp only [Ψx, dif_pos (hP.image_eq.subset (mem_image_of_mem Ψ (hsub hz)))]
  refine ⟨Ψx, ⟨?_, fun y => ?_, fun z w hz hw => ?_, fun V hV hVo => ?_⟩, hΨx, fun w => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict, continuous_induced_rng]
    exact (continuousOn_iff_continuous_domRestrict.1 (hP.continuousOn.mono hsub)).congr
      fun z => (hΨx z z.2).symm
  · obtain ⟨z, hz, hzy⟩ := hP.image_eq.symm.subset y.2
    refine ⟨z, mem_gridStrips_iff_notMem_holes.2 hz, Subtype.ext ?_⟩
    rw [hΨx z (mem_gridStrips_iff_notMem_holes.2 hz), hzy]
  · rw [Subtype.ext_iff, hΨx z hz, hΨx w hw, hP.apply_eq_iff z w (hsub hz) (hsub hw)]
    refine mem_lattice_cutData_iff.trans ?_
    simp [gridPoint]
  · obtain ⟨O, hO, he⟩ := hP.isOpen_image V (hV.trans hsub) hVo
    convert hO.preimage continuous_subtype_val using 1
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [mem_preimage, hΨx z (hV hz)]
      exact (he ▸ mem_image_of_mem Ψ hz).1
    · intro hy
      obtain ⟨z, hz, hzy⟩ := he.symm ▸ (show (y : M) ∈ O ∩ L from ⟨hy, hFL y.2⟩)
      exact ⟨z, hz, Subtype.ext (by rw [hΨx z (hV hz), hzy])⟩
  · exact Subtype.ext (hΨx _ (mem_gridStrips_iff_notMem_holes.2
      fun h => w.2 (mem_holes_cutData_iff.1 h)))

section EndValue

variable {c : Set M} (hP : UnrolledPosition L F c₂ cutData Ψ) {φ : F → F → FreeGroup Bool}
  (hφ : IsLocalCocycle φ) (heq : ∀ z w : CutPlane, dist z w < 1 / 4 →
    φ (hP.cover z) (hP.cover w) = freeJump z.1 w.1)
include hP heq

/-- Along a lifted path the transport is read off a function that follows the jumps. -/
theorem UnrolledPosition.endValue_eq_of_lift {a a' : F} (p : Path a a') {l : I → CutPlane}
    (hlc : Continuous l) (hl : ∀ t, hP.cover (l t) = p t) (H : I → FreeGroup Bool)
    (hH : ∀ t, ∀ᶠ s in 𝓝 t, H s = H t * freeJump (l t).1 (l s).1) :
    hφ.endValue.toFun p = (H 0)⁻¹ * H 1 := by
  refine hφ.endValue_eq p H fun t => ?_
  filter_upwards [hH t, (hlc.tendsto t).eventually
    (Metric.ball_mem_nhds (l t) (show (0 : ℝ) < 1 / 4 by norm_num))] with s hs hd
  rw [← hl, ← hl, heq _ _ (by rwa [dist_comm]), hs]

/-- A function that follows the jumps along a lifted path, from one to the transport. -/
theorem UnrolledPosition.exists_endValue_follows {a a' : F} (p : Path a a') {l : I → CutPlane}
    (hlc : Continuous l) (hl : ∀ t, hP.cover (l t) = p t) :
    ∃ H : I → FreeGroup Bool, (∀ t, ∀ᶠ s in 𝓝 t, H s = H t * freeJump (l t).1 (l s).1) ∧
      hφ.endValue.toFun p = H 1 ∧ H 0 = 1 := by
  obtain ⟨ν, hν, hν0⟩ := isLocalCocycle_freeJump.exists_follows (X := FreeGroup Bool) hlc 1
  have hH : ∀ t, ∀ᶠ s in 𝓝 t, (ν s)⁻¹ = (ν t)⁻¹ * freeJump (l t).1 (l s).1 := fun t => by
    filter_upwards [hν t] with s hs
    rw [hs, smul_eq_mul, mul_inv_rev, inv_mul_cancel_right]
  refine ⟨fun t => (ν t)⁻¹, hH, ?_, by simp [hν0]⟩
  rw [hP.endValue_eq_of_lift hφ heq p hlc hl _ hH]
  simp [hν0]

/-- The transport is trivial on the level lines. -/
theorem UnrolledPosition.endValue_eq_one_of_level (hFL : F ⊆ L) {a : F} (p : Path a a)
    (hp : ∀ t, (p t : M) ∈ c₂) : hφ.endValue.toFun p = 1 := by
  have hcov := hP.isCoveringMap_cover hFL
  have hlev : ∀ z : CutPlane, (hP.cover z : M) ∈ c₂ ↔ ∃ n : ℤ, z.1.im = n := fun z =>
    hP.preimage_level _ fun h => z.2 (mem_holes_cutData_iff.1 h)
  obtain ⟨z₀, hz₀⟩ := hP.surjective_cover (p 0)
  set l := hcov.liftPath p.toContinuousMap z₀ (p.source.trans (hz₀.trans p.source).symm)
  have hl : ∀ t, hP.cover (l t) = p t := congrFun
    (hcov.liftPath_lifts p.toContinuousMap z₀ (p.source.trans (hz₀.trans p.source).symm))
  rw [hP.endValue_eq_of_lift hφ heq p l.continuous hl (fun _ => 1) fun t => ?_]
  · simp
  obtain ⟨k, hk⟩ := (hlev _).1 ((hl t).symm ▸ hp t)
  filter_upwards [((continuous_subtype_val.comp l.continuous).tendsto t).eventually
    (eventually_slitJump_eq_zero hk)] with s hs
  obtain ⟨n, hn⟩ := (hlev _).1 ((hl s).symm ▸ hp s)
  have hnk : n = k := by
    rw [← hs.2]
    simp only [Function.comp_apply]
    rw [hn]
    exact (Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩).symm
  have h0 : slitJump (l t).1 (l s).1 = 0 := hs.1
  simp [freeJump, h0, hk, hn, hnk]

omit heq in
/-- The straight path between two points of a convex set of the strips, with its lift. -/
theorem UnrolledPosition.exists_segment {Ψx : ℝ × ℝ → F} (hU : IsTorusUnrolling Ψx)
    (hcover : ∀ w : CutPlane, Ψx (w.1.re, w.1.im) = hP.cover w) {K : Set (ℝ × ℝ)}
    (hK : Convex ℝ K) (hKU : K ⊆ gridStrips) {a a' : ℝ × ℝ} (ha : a ∈ K) (ha' : a' ∈ K) :
    ∃ (p : Path (Ψx a) (Ψx a')) (l : I → CutPlane), Continuous l ∧
      (∀ t, hP.cover (l t) = p t) ∧
      (∀ t : I, (l t).1.re = (1 - (t : ℝ)) * a.1 + t * a'.1 ∧
        (l t).1.im = (1 - (t : ℝ)) * a.2 + t * a'.2) ∧
      ∀ {G : Type} [Group G] (T : PathTransport F G), hU.segValue T a a' = T.toFun p := by
  let g : I → ℝ × ℝ := fun t =>
    ((1 - (t : ℝ)) * a.1 + t * a'.1, (1 - (t : ℝ)) * a.2 + t * a'.2)
  have hg : ∀ t, g t ∈ K := fun t =>
    hK ha ha' (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)
  let l : I → CutPlane := fun t => ⟨⟨(g t).1, (g t).2⟩, fun h =>
    mem_gridStrips_iff_notMem_holes.1 (hKU (hg t)) (mem_holes_cutData_iff.2 h)⟩
  have hlc : Continuous l := (Complex.equivRealProdCLM.symm.continuous.comp
    (show Continuous g by fun_prop)).subtype_mk _
  let p : Path (Ψx a) (Ψx a') :=
    { toFun := fun t => Ψx (g t)
      continuous_toFun := hU.continuousOn.comp_continuous (by fun_prop) fun t => hKU (hg t)
      source' := by simp [g]
      target' := by simp [g] }
  refine ⟨p, l, hlc, fun t => (hcover (l t)).symm, fun t => ⟨rfl, rfl⟩, fun T => ?_⟩
  have h := IsTorusUnrolling.toFun_eq_segValue (h := hU) (hol := T) hK hKU p g (by fun_prop) hg
    fun t => rfl
  simpa [g] using h.symm

open IsTorusUnrolling in
/-- The transport is trivial along the bottom row. -/
theorem UnrolledPosition.endValue_row {Ψx : ℝ × ℝ → F} (hU : IsTorusUnrolling Ψx)
    (hcover : ∀ w : CutPlane, Ψx (w.1.re, w.1.im) = hP.cover w) (a a' : ℤ) :
    hU.segValue hφ.endValue (gridPoint (a, 0)) (gridPoint (a', 0)) = 1 := by
  obtain ⟨p, l, hlc, hl, hlg, hp⟩ := hP.exists_segment hU hcover (convex_row 0) (row_subset 0)
    (a := gridPoint (a, 0)) (a' := gridPoint (a', 0)) (by simp [gridPoint]) (by simp [gridPoint])
  rw [hp, hP.endValue_eq_of_lift hφ heq p hlc hl (fun _ => 1) fun t => ?_]
  · simp
  refine Eventually.of_forall fun s => ?_
  simp [freeJump, slitJump, (hlg t).2, (hlg s).2, gridPoint]

open IsTorusUnrolling in
/-- Up a column the transport crosses the level, and the slit at the second column. -/
theorem UnrolledPosition.endValue_column {Ψx : ℝ × ℝ → F} (hU : IsTorusUnrolling Ψx)
    (hcover : ∀ w : CutPlane, Ψx (w.1.re, w.1.im) = hP.cover w) {m : ℤ} (hm : m = 0 ∨ m = 1) :
    hU.segValue hφ.endValue (gridPoint (m, 0)) (gridPoint (m, 1)) =
      FreeGroup.of true ^ m * FreeGroup.of false := by
  obtain ⟨p, l, hlc, hl, hlg, hp⟩ := hP.exists_segment hU hcover (convex_column m)
    (column_subset m) (a := gridPoint (m, 0)) (a' := gridPoint (m, 1))
    (by simp [gridPoint]) (by simp [gridPoint])
  have hre : ∀ t : I, (l t).1.re = m ∧ (l t).1.im = t := fun t => by
    rw [(hlg t).1, (hlg t).2]
    simp only [gridPoint]
    constructor <;> push_cast <;> ring
  rw [hp, hP.endValue_eq_of_lift hφ heq p hlc hl (fun t : I =>
    FreeGroup.of true ^ (m * ⌊(t : ℝ) + 1 / 2⌋) * FreeGroup.of false ^ ⌊(t : ℝ)⌋) fun t => ?_]
  · have e0 : ⌊(2⁻¹ : ℝ)⌋ = 0 := by rw [Int.floor_eq_iff]; norm_num
    have e1 : ⌊(1 : ℝ) + 2⁻¹⌋ = 1 := by rw [Int.floor_eq_iff]; norm_num
    simp [e0, e1]
  by_cases ht : (t : ℝ) = 1 / 2
  · have hcm : Continuous fun s : I => (s : ℝ) := continuous_subtype_val
    filter_upwards [(hcm.tendsto t).eventually (eventually_floor_eq (x := (t : ℝ))
      (by rw [ht]; norm_num))] with s hs
    have ht0 : ⌊(t : ℝ)⌋ = 0 := by rw [ht, Int.floor_eq_iff]; norm_num
    rcases hm with rfl | rfl <;>
      simp [freeJump, slitJump, (hre t).1, (hre t).2, (hre s).2, hs, ht0, ← zpow_add]
  · have hcm : Continuous fun s : I => (s : ℝ) + 1 / 2 := by fun_prop
    filter_upwards [(hcm.tendsto t).eventually (eventually_floor_eq (x := (t : ℝ) + 1 / 2)
      fun e' => ht (by
        have h1 : ((0 : ℤ) : ℝ) < ⌊(t : ℝ) + 1 / 2⌋ + 1 := by
          push_cast; linarith [Int.lt_floor_add_one ((t : ℝ) + 1 / 2), t.2.1]
        have h2 : ((⌊(t : ℝ) + 1 / 2⌋ : ℤ) : ℝ) < (2 : ℤ) := by
          push_cast; linarith [t.2.2]
        rcases (show ⌊(t : ℝ) + 1 / 2⌋ = 0 ∨ ⌊(t : ℝ) + 1 / 2⌋ = 1 by
          rw [Int.cast_lt] at h2
          have : (-1 : ℤ) < ⌊(t : ℝ) + 1 / 2⌋ := by exact_mod_cast (by push_cast at h1 ⊢; linarith :
            ((-1 : ℤ) : ℝ) < (⌊(t : ℝ) + 1 / 2⌋ : ℤ))
          omega) with e | e <;> rw [e] at e' <;> push_cast at e' <;> linarith [t.2.1]))]
      with s hs
    simp only [freeJump, slitJump, (hre t).2, (hre s).2, hs, sub_self, ite_self, zpow_zero,
      mul_one, mul_assoc, ← zpow_add]
    congr 2
    ring

open IsTorusUnrolling in
/-- If the word of a circle is a power of `x` and killing the circle and the level lines leaves
commutative groups, the exponent is one or minus one. -/
theorem UnrolledPosition.natAbs_eq_one_of_commutative (hFL : F ⊆ L) {Ψx : ℝ × ℝ → F}
    (hU : IsTorusUnrolling Ψx) (hcover : ∀ w : CutPlane, Ψx (w.1.re, w.1.im) = hP.cover w) {k : ℤ}
    (hqc : ∀ (a : F) (p : Path a a), (∀ t, (p t : M) ∈ c) → hφ.endValue.toFun p ∈
      Subgroup.normalClosure ({FreeGroup.of true ^ k} : Set (FreeGroup Bool)))
    (hcomm : IsCommutativeOff F c c₂) : k.natAbs = 1 := by
  set U := hφ.endValue
  set N := Subgroup.normalClosure ({FreeGroup.of true ^ k} : Set (FreeGroup Bool))
  set ρ₀ := (QuotientGroup.mk' N).comp (hφ.holonomy (Ψx (gridPoint (0, 0))))
  have hval : ∀ p : Path (Ψx (gridPoint (0, 0))) (Ψx (gridPoint (0, 0))),
      ρ₀ (Path.Homotopic.Quotient.mk p) = (QuotientGroup.mk' N (U.toFun p))⁻¹ := fun p => by
    rw [← map_inv]
    rfl
  have hkills : ∀ s : Set M, (∀ (a : F) (p : Path a a), (∀ t, (p t : M) ∈ s) →
      U.toFun p ∈ N) → KillsCurve ρ₀ s := fun s hs a r p hp => by
    refine (hval ((r.trans p).trans r.symm)).trans ?_
    rw [inv_eq_one, U.map_trans, U.map_trans, U.toFun_symm, ← MonoidHom.mem_ker,
      QuotientGroup.ker_mk']
    exact Subgroup.normalClosure_normal.conj_mem _ (hs a p hp) _
  have hrange : ∀ m : ℤ, m = 0 ∨ m = 1 →
      ∃ g, ρ₀ g = (QuotientGroup.mk' N (FreeGroup.of true ^ m * FreeGroup.of false))⁻¹ := by
    intro m hm
    obtain ⟨p₁, -, -, -, -, hP₁⟩ := hP.exists_segment hU hcover (convex_row 0) (row_subset 0)
      (a := gridPoint (0, 0)) (a' := gridPoint (m, 0)) (by simp [gridPoint]) (by simp [gridPoint])
    obtain ⟨p₂, -, -, -, -, hP₂⟩ := hP.exists_segment hU hcover (convex_column m) (column_subset m)
      (a := gridPoint (m, 0)) (a' := gridPoint (m, 1)) (by simp [gridPoint]) (by simp [gridPoint])
    have hclose : Ψx (gridPoint (m, 0)) = Ψx (gridPoint (m, 1)) :=
      (hU.apply_eq_iff _ _ (gridPoint_mem_gridStrips _) (gridPoint_mem_gridStrips _)).2
        ⟨0, 1, by simp [gridPoint]⟩
    refine ⟨Path.Homotopic.Quotient.mk ((p₁.trans (p₂.cast rfl hclose)).trans p₁.symm),
      (hval _).trans ?_⟩
    have e1 : U.toFun p₁ = 1 := (hP₁ U).symm.trans (hP.endValue_row hφ heq hU hcover 0 m)
    have e2 : U.toFun p₂ = _ := (hP₂ U).symm.trans (hP.endValue_column hφ heq hU hcover hm)
    rw [U.map_trans, U.map_trans, U.toFun_symm, e1, inv_one, one_mul, mul_one,
      U.toFun_congr (p₂.cast rfl hclose) p₂ fun t => rfl, e2]
  obtain ⟨g₀, hg₀⟩ := hrange 0 (Or.inl rfl)
  obtain ⟨g₁, hg₁⟩ := hrange 1 (Or.inr rfl)
  have hc' : Commute (ρ₀ g₀) (ρ₀ g₁) := hcomm _ _ ρ₀ (hkills _ hqc)
    (hkills _ fun a p hp => by
      rw [hP.endValue_eq_one_of_level hφ heq hFL p hp]; exact one_mem _) g₀ g₁
  rw [hg₀, hg₁] at hc'
  simp only [zpow_zero, one_mul, zpow_one, map_mul] at hc'
  have hbx : Commute (QuotientGroup.mk' N (.of false)) (QuotientGroup.mk' N (.of true)) := by
    simpa using hc'.inv_inv.mul_right (Commute.refl _).inv_right
  have hmem : ⁅FreeGroup.of false, FreeGroup.of true⁆ ∈ N := by
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_commutatorElement,
      commutatorElement_eq_one_iff_mul_comm]
    exact hbx
  have hk0 : k ≠ 0 := fun h0 => by
    have : ⁅FreeGroup.of false, FreeGroup.of true⁆ = (1 : FreeGroup Bool) := by
      have h1 : N = ⊥ := by simp [N, h0]
      rwa [h1, Subgroup.mem_bot] at hmem
    exact absurd this (by decide)
  simpa using gcd_eq_one_of_commutator_mem (r := FreeGroup.of true ^ k)
    (Or.inr (by simpa using hk0)) hmem

omit heq in
/-- A lifted circle with at most one crossing reads a power of `x`, or `b` with exponent sum
one or minus one. -/
theorem UnrolledPosition.word_cases_of_subsingleton (hFL : F ⊆ L)
    (htr : MarkedSurface.Transverse ∅ (Subtype.val ⁻¹' c₂ : Set F) (Subtype.val ⁻¹' c))
    (hone : (c ∩ c₂).Subsingleton) (lift : C(ℝ, CutPlane))
    (hmem : ∀ t, (hP.cover (lift t) : M) ∈ c)
    (hinj : ∀ t u, hP.cover (lift t) = hP.cover (lift u) ↔ ∃ n : ℤ, t = u + n)
    {H : I → FreeGroup Bool}
    (hH : ∀ t : I, ∀ᶠ s in 𝓝 t, H s = H t * freeJump (lift t).1 (lift s).1) (hH0 : H 0 = 1) :
    (∃ k : ℤ, H 1 = FreeGroup.of true ^ k) ∨
      (FreeGroup.falseSum (H 1)).toAdd = 1 ∨ (FreeGroup.falseSum (H 1)).toAdd = -1 := by
  have hcov := hP.isCoveringMap_cover hFL
  set ℓ : ℝ → ℂ := fun t => (lift t).1
  have hℓc : Continuous ℓ := continuous_subtype_val.comp lift.continuous
  obtain ⟨v, hv⟩ := hP.cover_eq_iff.1 ((hinj 0 1).2 ⟨-1, by norm_num⟩)
  have hper : ∀ t, ℓ (t + 1) = ℓ t + gridShift v := by
    let A : C(ℝ, CutPlane) := ⟨fun t => lift (t + 1), by fun_prop⟩
    let B : C(ℝ, CutPlane) := ⟨fun t => ⟨ℓ t + gridShift v, fun h =>
      (lift t).2 (isCentre_add_gridShift.1 h)⟩, (hℓc.add continuous_const).subtype_mk _⟩
    have key := hcov.eq_of_comp_eq A.continuous B.continuous (funext fun t => by
      show hP.cover (lift (t + 1)) = hP.cover _
      rw [(hinj (t + 1) t).2 ⟨1, by norm_num⟩, hP.cover_eq_iff]
      exact ⟨v, rfl⟩) 0 (Subtype.ext (by
      show (lift (0 + 1)).1 = _
      rw [zero_add]
      exact hv))
    exact fun t => congrArg Subtype.val (congrFun key t)
  by_cases hnone : ∀ t, ¬ ∃ n : ℤ, (ℓ t).im = n
  · left
    have hfl : IsLocallyConstant fun t => ⌊(ℓ t).im⌋ :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun t =>
        ((Complex.continuous_im.comp hℓc).tendsto t).eventually
          (eventually_floor_eq fun e => hnone t ⟨_, e.symm⟩)
    have hlc : IsLocallyConstant fun t : I => H t ∈ Subgroup.zpowers (FreeGroup.of true) :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun t => by
        filter_upwards [hH t] with s hs
        rw [hs, freeJump, hfl.apply_eq_of_preconnectedSpace (s : ℝ) t, sub_self, zpow_zero,
          one_mul]
        exact propext (Subgroup.mul_mem_cancel_right _ (Subgroup.zpow_mem_zpowers _ _))
    have h1 := hlc.apply_eq_of_preconnectedSpace 1 0
    rw [hH0] at h1
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (h1.mpr (one_mem _))
    exact ⟨k, hk.symm⟩
  · right
    simp only [not_forall, not_not] at hnone
    obtain ⟨t₀, k, hk⟩ := hnone
    have hlev : ∀ t, (∃ n : ℤ, (ℓ t).im = n) ↔ (hP.cover (lift t) : M) ∈ c₂ := fun t =>
      (hP.preimage_level _ fun h => (lift t).2 (mem_holes_cutData_iff.1 h)).symm
    obtain ⟨δ, hδ, hsign⟩ := hP.im_changes_sign hFL htr hmem (fun t u => (hinj t u).1) hk
    have hv2 := eq_one_or_neg_one_of_crossing (n := v.2) (Complex.continuous_im.comp hℓc)
      (fun t => by simp [hper]) hk
      (fun t j hj => (hinj _ _).1 (Subtype.ext (hone ⟨hmem _, (hlev t).1 ⟨j, hj⟩⟩
        ⟨hmem _, (hlev t₀).1 ⟨k, hk⟩⟩))) hδ hsign
    have hlc : IsLocallyConstant fun t : I => (FreeGroup.falseSum (H t)).toAdd - ⌊(ℓ t).im⌋ :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun t => by
        filter_upwards [hH t] with s hs
        simp [hs, ℓ, freeJump]
        ring
    have h01 := hlc.apply_eq_of_preconnectedSpace 1 0
    simp only [hH0, map_one, toAdd_one, Set.Icc.coe_one, Set.Icc.coe_zero] at h01
    rw [show ℓ 1 = ℓ 0 + gridShift v from hv, floor_im_add_gridShift] at h01
    omega

end EndValue

variable {γ c : Set M} {b : Circle × ℝ → M}

open IsTorusUnrolling in
/-- **At most one crossing.** A homomorphism that kills both circles kills the edge of the band
or takes all its values among the powers of its value there. -/
theorem UnrolledPosition.zpowers_pushoff_of_subsingleton [T2Space M]
    (hP : UnrolledPosition L (L \ γ) c₂ cutData Ψ) (hb : IsCuffBand L γ cutData Ψ b)
    (hc : ∃ e : C(Circle, M), Injective e ∧ range e = c) (hcF : c ⊆ L \ γ)
    (htr : MarkedSurface.Transverse ∅ (Subtype.val ⁻¹' c₂ : Set ↥(L \ γ)) (Subtype.val ⁻¹' c))
    (hcomm : IsCommutativeOff (L \ γ) c c₂) (hone : (c ∩ c₂).Subsingleton) :
    ∃ (y : ↥(L \ γ)) (q : Path y y),
      (∀ t : I, (q t : M) = b (Circle.exp (2 * π * t), 1 / 2)) ∧
      ∀ (G : Type) [Group G] (ρ : FundamentalGroup ↥(L \ γ) y →* G),
        KillsCurve ρ c → KillsCurve ρ c₂ →
          ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) = 1 ∨
          ∀ g, ρ g ∈
            Subgroup.zpowers (ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))) := by
  classical
  have hFL : L \ γ ⊆ L := sdiff_subset
  obtain ⟨Ψx, hU, hΨx, hcover⟩ := hP.exists_isTorusUnrolling hFL
  obtain ⟨φ, hφ, heq⟩ := hP.exists_jump hFL (MonoidHom.id (FreeGroup Bool))
  simp only [MonoidHom.id_apply] at heq
  set U := hφ.endValue
  -- the circle, its lift and its word
  obtain ⟨e₀, he₀, rfl⟩ := hc
  let e : C(Circle, ↥(L \ γ)) := ⟨fun z => ⟨e₀ z, hcF (mem_range_self _)⟩, by fun_prop⟩
  have he : Injective e := fun z z' h => he₀ (congrArg Subtype.val h)
  let f : C(ℝ, ↥(L \ γ)) := ⟨fun t => e (Circle.exp (2 * π * t)), by fun_prop⟩
  have hf : ∀ t u, f t = f u ↔ ∃ n : ℤ, t = u + n := fun t u => by
    simp only [f, ContinuousMap.coe_mk, he.eq_iff, Circle.exp_eq_exp]
    exact exists_congr fun n => ⟨fun hn => mul_left_cancel₀
      (show (2 * π : ℝ) ≠ 0 by positivity) (by rw [hn]; ring), fun hn => by rw [hn]; ring⟩
  let r₀ : Path (e 1) (e 1) :=
    { toFun := fun t => f t
      continuous_toFun := by fun_prop
      source' := by simp [f]
      target' := by simp [f] }
  set w := U.toFun r₀ with hwdef
  have hqc : ∀ (a : ↥(L \ γ)) (p : Path a a), (∀ t, (p t : M) ∈ range e₀) →
      U.toFun p ∈ Subgroup.normalClosure ({w} : Set (FreeGroup Bool)) := fun a p hp =>
    toFun_mem_normalClosure_of_circle U he r₀ (fun _ => rfl) p fun t => by
      obtain ⟨z, hz⟩ := hp t
      exact ⟨z, Subtype.ext hz⟩
  obtain ⟨z₁, hz₁⟩ := hP.surjective_cover (f 0)
  obtain ⟨lift, ⟨-, hl⟩, -⟩ :=
    (hP.isCoveringMap_cover hFL).existsUnique_continuousMap_lifts f 0 z₁ hz₁
  have hlt : ∀ t, hP.cover (lift t) = f t := fun t => congrFun hl t
  obtain ⟨H, hH, hH1, hH0⟩ := hP.exists_endValue_follows hφ heq r₀ (l := fun t : I => lift t)
    (by fun_prop) fun t => hlt t
  have hcases := hP.word_cases_of_subsingleton hFL htr hone lift
    (fun t => by rw [hlt]; exact mem_range_self _) (fun t u => by rw [hlt, hlt, hf]) hH hH0
  rw [← hH1, ← hwdef] at hcases
  -- the base point and the edge of the band
  let y : ↥(L \ γ) := Ψx (circlePoint (0, 0) (1 / 8) 0)
  let q : Path y y :=
    { toFun := fun t => Ψx (circlePoint (0, 0) (1 / 8) t)
      continuous_toFun := hU.continuousOn.comp_continuous
        (by unfold circlePoint; fun_prop) fun t => circlePoint_mem_gridStrips t
      source' := by simp [y]
      target' := by simp [y, circlePoint] }
  refine ⟨y, q, fun t => ?_, fun G _ ρ hρ hρ' => ?_⟩
  · show (Ψx _ : M) = _
    rw [hΨx _ (circlePoint_mem_gridStrips _), hb.apply_pos _ _ (by norm_num)]
    congr 1
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    refine Prod.ext ?_ ?_ <;> simp [squareCentre, cutData, circlePoint] <;> norm_num
  -- the transport of `ρ`
  let τ : ∀ a, Path y a := fun a => if h : a = y then (Path.refl y).cast rfl h
    else ((hU.joined_origin y).symm.trans (hU.joined_origin a)).somePath
  let T : PathTransport ↥(L \ γ) G :=
    { toFun := fun p => ρ ((PathTransport.ofTethers τ).toFun p)
      map_trans := fun p p' => by rw [(PathTransport.ofTethers τ).map_trans, map_mul]
      map_homotopic := fun h => by rw [(PathTransport.ofTethers τ).map_homotopic h] }
  have hT : ∀ {a : ↥(L \ γ)} (p : Path a a), T.toFun p =
      (ρ (FundamentalGroup.fromPath ⟦((τ a).trans p).trans (τ a).symm⟧))⁻¹ := fun p =>
    map_inv ρ _
  let P : PathTransport ↥(L \ γ) (G × FreeGroup Bool) :=
    { toFun := fun p => (T.toFun p, U.toFun p)
      map_trans := fun p p' => by rw [T.map_trans, U.map_trans, Prod.mk_mul_mk]
      map_homotopic := fun h => by rw [T.map_homotopic h, U.map_homotopic h] }
  have hseg : ∀ (K : Set (ℝ × ℝ)), Convex ℝ K → K ⊆ gridStrips → ∀ a a' : ℝ × ℝ, a ∈ K → a' ∈ K →
      hU.segValue P a a' = (hU.segValue T a a', hU.segValue U a a') ∧
        ∃ p : Path (Ψx a) (Ψx a'), hU.segValue T a a' = T.toFun p := by
    intro K hK hKU a a' ha ha'
    obtain ⟨p, -, -, -, -, hp⟩ := hP.exists_segment hU hcover hK hKU ha ha'
    exact ⟨by rw [hp P, hp T, hp U], p, hp T⟩
  have hrow : ∀ a a' : ℤ, hU.segValue P (gridPoint (a, 0)) (gridPoint (a', 0)) =
      (hU.segValue T (gridPoint (a, 0)) (gridPoint (a', 0)), 1) := fun a a' => by
    rw [(hseg _ (convex_row 0) (row_subset 0) _ _ (by simp [gridPoint]) (by simp [gridPoint])).1,
      hP.endValue_row hφ heq hU hcover]
  have hcol : ∀ m : ℤ, (m = 0 ∨ m = 1) →
      hU.segValue P (gridPoint (m, 0)) (gridPoint (m, 1)) =
        (hU.segValue T (gridPoint (m, 0)) (gridPoint (m, 1)),
          FreeGroup.of true ^ m * FreeGroup.of false) := fun m hm => by
    rw [(hseg _ (convex_column m) (column_subset m) _ _ (by simp [gridPoint])
      (by simp [gridPoint])).1, hP.endValue_column hφ heq hU hcover hm]
  -- the factor
  set A := hU.segValue T (gridPoint (0, 0)) (gridPoint (0, 1)) with hA
  set h₁ := hU.segValue T (gridPoint (0, 0)) (gridPoint (1, 0)) with hh₁
  set D := h₁ * hU.segValue T (gridPoint (1, 0)) (gridPoint (1, 1)) * h₁⁻¹ with hD
  let Φ : FreeGroup Bool →* G := FreeGroup.lift fun i => if i then D * A⁻¹ else A
  have hΦb : Φ (.of false) = A := by simp [Φ]
  have hΦx : Φ (.of true) = D * A⁻¹ := by simp [Φ]
  have hB : hU.segValue T (gridPoint (0, 0)) (gridPoint (2, 0)) = 1 := by
    obtain ⟨p, l, -, hl, hlg, hp⟩ := hP.exists_segment hU hcover (convex_row 0) (row_subset 0)
      (a := gridPoint (0, 0)) (a' := gridPoint (2, 0)) (by simp [gridPoint]) (by simp [gridPoint])
    have hclose : Ψx (gridPoint (0, 0)) = Ψx (gridPoint (2, 0)) :=
      (hU.apply_eq_iff _ _ (gridPoint_mem_gridStrips _) (gridPoint_mem_gridStrips _)).2
        ⟨1, 0, by simp [gridPoint]⟩
    have hin : ∀ t, (p t : M) ∈ c₂ := fun t => by
      rw [← hl]
      exact (hP.preimage_level _ fun h => (l t).2 (mem_holes_cutData_iff.1 h)).2
        ⟨0, by simp [(hlg t).2, gridPoint]⟩
    rw [hp, ← T.toFun_congr (p.cast rfl hclose) p fun t => rfl, hT, inv_eq_one]
    exact hρ' _ (τ _) (p.cast rfl hclose) hin
  have hgraph : ∀ p : Path (Ψx (gridPoint (0, 0))) (Ψx (gridPoint (0, 0))),
      T.toFun p = Φ (U.toFun p) := by
    intro p
    have hle : hU.segGroup P ≤ MonoidHom.eqLocus (MonoidHom.fst G (FreeGroup Bool))
        (Φ.comp (MonoidHom.snd G (FreeGroup Bool))) := by
      refine (Subgroup.closure_le _).2 ?_
      rintro u (rfl | rfl | rfl)
      · rw [hcol 0 (Or.inl rfl)]
        exact show A = Φ (FreeGroup.of true ^ (0 : ℤ) * FreeGroup.of false) by simp [hΦb]
      · rw [hrow 0 2, hB]
        exact show (1 : G) = Φ 1 from (map_one Φ).symm
      · rw [hrow 0 1, hcol 1 (Or.inr rfl)]
        exact show D = Φ (1 * (FreeGroup.of true ^ (1 : ℤ) * FreeGroup.of false) * 1⁻¹) by
          simp [hΦb, hΦx]
    exact hle (toFun_mem_closure (h := hU) (hol := P) p)
  have hsquare : hU.square T (0, 0) = Φ (.of true) := by
    rw [(segValue_square (h := hU) (hol := T)).1, hΦx, hD]
  have hcirc : T.toFun q = (hU.segValue T (gridPoint (0, 0)) (gridPoint ((0, 0) + (1, 0))) *
      hU.segValue T (gridPoint ((0, 0) + (1, 0))) (circlePoint (0, 0) (1 / 8) 0))⁻¹ *
      Φ (.of true) * (hU.segValue T (gridPoint (0, 0)) (gridPoint ((0, 0) + (1, 0))) *
      hU.segValue T (gridPoint ((0, 0) + (1, 0))) (circlePoint (0, 0) (1 / 8) 0)) := by
    rw [← hsquare]
    exact toFun_circle (h := hU) (hol := T) (0, 0) (by norm_num) (by norm_num) q fun t => rfl
  have hz : T.toFun q =
      (ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)))⁻¹ := by
    rw [hT]
    congr 2
    have hτ : τ y = Path.refl y := by simp [τ]
    rw [hτ]
    show Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk _
    simp [Path.Homotopic.Quotient.mk_trans]
  -- the word dies
  have hΦw : Φ w = 1 := by
    let r : Path (Ψx (gridPoint (0, 0))) (e 1) := (hU.joined_origin (e 1)).somePath
    have hTp : T.toFun r₀ = 1 := by
      rw [hT, inv_eq_one]
      exact hρ _ (τ _) r₀ fun t => mem_range_self _
    have := hgraph ((r.trans r₀).trans r.symm)
    rw [T.map_trans, T.map_trans, U.map_trans, U.map_trans, T.toFun_symm, U.toFun_symm, hTp,
      ← hwdef, mul_one, mul_inv_cancel, map_mul, map_mul, map_inv, eq_comm, mul_inv_eq_one] at this
    exact mul_eq_left.1 this
  -- the two cases
  rcases hcases with ⟨k, hk⟩ | hk
  · left
    rw [hk] at hqc
    have hk1 := hP.natAbs_eq_one_of_commutative hφ heq hFL hU hcover hqc hcomm
    have hΦ1 : Φ (.of true) = 1 := by
      rw [hk, map_zpow] at hΦw
      rcases Int.natAbs_eq k with e' | e' <;> rw [e', hk1] at hΦw <;> simpa using hΦw
    rw [hcirc, hΦ1, mul_one, inv_mul_cancel] at hz
    exact inv_eq_one.1 hz.symm
  · right
    have hmemT : ∀ {a a' : ↥(L \ γ)} (p : Path a a'), ∃ g, ρ g = T.toFun p := fun p => ⟨_, rfl⟩
    have hrangeT : ∀ a a' : ℝ × ℝ, ∀ K : Set (ℝ × ℝ), Convex ℝ K → K ⊆ gridStrips → a ∈ K →
        a' ∈ K → hU.segValue T a a' ∈ ρ.range := fun a a' K hK hKU ha ha' => by
      obtain ⟨-, p, hTp⟩ := hseg K hK hKU a a' ha ha'
      exact hTp ▸ hmemT p
    have hAr : A ∈ ρ.range :=
      hrangeT _ _ _ (convex_column 0) (column_subset 0) (by simp [gridPoint]) (by simp [gridPoint])
    have hh₁r : h₁ ∈ ρ.range :=
      hrangeT _ _ _ (convex_row 0) (row_subset 0) (by simp [gridPoint]) (by simp [gridPoint])
    have hXr : Φ (.of true) ∈ ρ.range := by
      rw [hΦx, hD]
      exact mul_mem (mul_mem (mul_mem hh₁r (hrangeT _ _ _ (convex_column 1) (column_subset 1)
        (by simp [gridPoint]) (by simp [gridPoint]))) (inv_mem hh₁r)) (inv_mem hAr)
    have hab : ∀ u ∈ ρ.range, ∀ u' ∈ ρ.range, Commute u u' := by
      rintro _ ⟨g, rfl⟩ _ ⟨g', rfl⟩
      exact hcomm y G ρ hρ hρ' g g'
    have hcommΦ : Commute (Φ (.of false)) (Φ (.of true)) :=
      hab _ (hΦb.symm ▸ hAr) _ hXr
    have hbX : Φ (.of false) ∈ Subgroup.zpowers (Φ (.of true)) := by
      have h1 := eq_zpow_mul_zpow_of_commute Φ hcommΦ w
      rw [hΦw] at h1
      rcases hk with e' | e' <;> rw [e'] at h1
      · rw [zpow_one, eq_comm, mul_eq_one_iff_eq_inv] at h1
        rw [h1]
        exact inv_mem (Subgroup.zpow_mem_zpowers _ _)
      · rw [zpow_neg_one, eq_comm, mul_eq_one_iff_eq_inv, inv_inj] at h1
        rw [h1]
        exact Subgroup.zpow_mem_zpowers _ _
    have hall : ∀ g, ρ g ∈ Subgroup.zpowers (Φ (.of true)) := fun g => by
      obtain ⟨p, rfl⟩ := PathTransport.exists_ofTethers_eq τ (Ψx (gridPoint (0, 0))) g
      show T.toFun p ∈ _
      rw [hgraph p, eq_zpow_mul_zpow_of_commute Φ hcommΦ (U.toFun p)]
      exact mul_mem (zpow_mem hbX _) (zpow_mem (Subgroup.mem_zpowers _) _)
    have hv' : hU.segValue T (gridPoint (0, 0)) (gridPoint ((0, 0) + (1, 0))) *
        hU.segValue T (gridPoint ((0, 0) + (1, 0))) (circlePoint (0, 0) (1 / 8) 0) ∈ ρ.range := by
      refine mul_mem (by simpa using hh₁r) (hrangeT _ _ _ (convex_halfSquare (0, 0) (1, 0))
        (halfSquare_subset _ _) ?_ ?_)
      · convert mem_halfSquare (k := (0, 0)) (ν := (1, 0)) (u := 1 / 2) (v := -1 / 2)
          (by norm_num [abs_lt]) (by norm_num [abs_lt]) (by norm_num) using 1
        simp [gridPoint]
        norm_num
      · simpa [circlePoint] using
          mem_halfSquare (k := (0, 0)) (ν := (1, 0)) (u := 1 / 8) (v := 0)
            (by norm_num [abs_of_pos]) (by norm_num) (by norm_num)
    rw [hcirc, mul_assoc, (hab _ hXr _ hv').eq, ← mul_assoc, inv_mul_cancel, one_mul] at hz
    rw [hz, Subgroup.zpowers_inv] at hall
    exact hall

end Manifold3.SeifertIsotopy

end
