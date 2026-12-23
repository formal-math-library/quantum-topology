/-
The regions along a chain of annuli on a torus of a piece.
-/
import Canon.FundamentalGroup.Peripheral
import Canon.Lemmas.FundamentalGroup.Peripheral
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.ChainTorus
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.PieceTori
import Mathlib.Analysis.Convex.Contractible

/-!
# The regions along a chain

The cores of a chain of annuli on a torus are one class up to direction, and with the loop across
they generate the group of the torus.  Read along the curve, the group of a region is the conjugate
of the powers of the core by the path to it, and one period multiplies these paths by the loop.

## Main definitions

* `LowDimensionalTopology.Chambers.AnnulusChain.shift`: the chain started at another place.

## Main results

* `LowDimensionalTopology.Chambers.torus_generators_independent`: generators of the torus are independent.
* `LowDimensionalTopology.Chambers.AnnulusChain.exists_core_at`: the cores are one class.
* `LowDimensionalTopology.Chambers.AnnulusChain.exists_regionData`: the groups of the regions.
-/

noncomputable section

open Set Function Topology
open scoped unitInterval
open FundamentalGroup (peripheralSubgroupB fundamentalGroupMulEquivOfPath)
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology.Chambers

/-- The group of the torus is that of pairs of integers. -/
theorem nonempty_torus_mulEquiv (b : Circle × Circle) :
    Nonempty (FundamentalGroup (Circle × Circle) b ≃* Multiplicative ℤ × Multiplicative ℤ) :=
  ⟨(FundamentalGroup.prodMulEquiv b.1 b.2).trans
    ((Circle.fundamentalGroupEquiv b.1).prodCongr (Circle.fundamentalGroupEquiv b.2))⟩

/-- The group of the torus is commutative. -/
theorem commute_torus {b : Circle × Circle} (x y : FundamentalGroup (Circle × Circle) b) :
    Commute x y := by
  obtain ⟨E⟩ := nonempty_torus_mulEquiv b
  exact E.injective ((map_mul E x y).trans ((mul_comm _ _).trans (map_mul E y x).symm))

/-- **Two generators of the group of the torus are independent.** -/
theorem torus_generators_independent {b : Circle × Circle}
    {g L : FundamentalGroup (Circle × Circle) b} (hgen : Subgroup.closure {g, L} = ⊤) {k n : ℤ}
    (h : g ^ k * L ^ n = 1) : k = 0 ∧ n = 0 := by
  obtain ⟨E⟩ := nonempty_torus_mulEquiv b
  have hform : ∀ u, ∃ k n : ℤ, g ^ k * L ^ n = u := fun u => by
    have hu : u ∈ Subgroup.closure {g, L} := hgen ▸ Subgroup.mem_top u
    induction hu using Subgroup.closure_induction with
    | mem u hu =>
      rcases hu with rfl | rfl
      exacts [⟨1, 0, by simp⟩, ⟨0, 1, by simp⟩]
    | one => exact ⟨0, 0, by simp⟩
    | mul u v _ _ hu hv =>
      obtain ⟨k, n, rfl⟩ := hu
      obtain ⟨k', n', rfl⟩ := hv
      exact ⟨k + k', n + n', by
        rw [zpow_add, zpow_add, ((commute_torus L g).zpow_zpow n k').symm.mul_mul_mul_comm]⟩
    | inv u _ hu =>
      obtain ⟨k, n, rfl⟩ := hu
      exact ⟨-k, -n, by rw [zpow_neg, zpow_neg, mul_inv_rev]; exact
        ((commute_torus g L).zpow_zpow k n).inv_inv.eq⟩
  set p₁ := (E g).1.toAdd
  set q₁ := (E g).2.toAdd
  set p₂ := (E L).1.toAdd
  set q₂ := (E L).2.toAdd
  have hE : ∀ k n : ℤ, (E (g ^ k * L ^ n)).1.toAdd = k * p₁ + n * p₂ ∧
      (E (g ^ k * L ^ n)).2.toAdd = k * q₁ + n * q₂ := fun k n => by
    rw [map_mul E, map_zpow E, map_zpow E]
    simp [p₁, q₁, p₂, q₂]
  obtain ⟨a, c, hac⟩ := hform (E.symm (.ofAdd 1, .ofAdd 0))
  obtain ⟨a', c', hac'⟩ := hform (E.symm (.ofAdd 0, .ofAdd 1))
  have h1 := hE a c
  have h2 := hE a' c'
  have h3 := hE k n
  rw [hac, E.apply_symm_apply] at h1
  rw [hac', E.apply_symm_apply] at h2
  rw [h, map_one] at h3
  simp only [toAdd_ofAdd, toAdd_one, Prod.fst_one, Prod.snd_one] at h1 h2 h3
  have hdet : (a * c' - a' * c) * (p₁ * q₂ - q₁ * p₂) = 1 := by
    linear_combination (-(a' * q₁ + c' * q₂)) * h1.1 + (-1) * h2.2 + (a' * p₁ + c' * p₂) * h1.2
  have hd : p₁ * q₂ - q₁ * p₂ ≠ 0 := fun e => by simp [e] at hdet
  exact ⟨(mul_eq_zero.1 (show k * (p₁ * q₂ - q₁ * p₂) = 0 by
      linear_combination (-q₂) * h3.1 + p₂ * h3.2)).resolve_right hd,
    (mul_eq_zero.1 (show n * (p₁ * q₂ - q₁ * p₂) = 0 by
      linear_combination q₁ * h3.1 + (-p₁) * h3.2)).resolve_right hd⟩

namespace AnnulusChain

variable {T : Type} [TopologicalSpace T] {κ : Type*} {kind : κ → Bool}
  {j : κ → C(Circle × I, T)} (C : AnnulusChain kind j)

/-- **The chain started at another place**, the kinds exchanged at an odd one. -/
def shift (m : ℤ) : AnnulusChain (fun k => if Even m then kind k else !kind k) j where
  len := C.len
  len_pos := C.len_pos
  index i := C.index (i + m)
  side i := C.side (i + m)
  index_eq_iff i i' := by rw [C.index_eq_iff, add_sub_add_right_eq_sub]
  surjective k := by
    obtain ⟨i, hi⟩ := C.surjective k
    exact ⟨i - m, by simp [hi]⟩
  kind_iff i := by
    have h := C.kind_iff (i + m)
    rw [Int.even_add] at h
    split_ifs with hm
    · simpa [hm] using h
    · cases hk : kind (C.index (i + m)) <;> simp_all
  rim_eq i := by rw [C.rim_eq, add_right_comm]
  curve := ⟨fun s => C.curve (s + m), C.curve.continuous.comp (by fun_prop)⟩
  curve_add_period s := by
    show C.curve (s + (2 * C.len : ℕ) + m) = C.curve (s + m)
    rw [add_right_comm]
    exact C.curve_add_period _
  curve_mem i s h0 h1 := C.curve_mem (i + m) (s + m) (by push_cast; linarith)
    (by push_cast; linarith)
  curve_intCast i := by
    show C.curve ((i : ℝ) + m) ∈ _
    rw [← Int.cast_add]
    exact C.curve_intCast (i + m)
  angle := ⟨fun p => C.angle p * (Circle.exp (Real.pi / C.len * m))⁻¹, by fun_prop⟩
  angle_curve s := by
    show C.angle (C.curve (s + m)) * _ = _
    rw [C.angle_curve, mul_add, Circle.exp_add, mul_inv_cancel_right]
  angle_core k t z z' := congrArg (· * _) (C.angle_core k t z z')

/-- A class along which the angle stands still has degree one. -/
theorem degree_eq_one_iff_map_angle (x : FundamentalGroup T (C.curve 0)) :
    C.degree x = 1 ↔ FundamentalGroup.map C.angle (C.curve 0) x = 1 :=
  (Circle.fundamentalGroupEquiv (C.angle (C.curve 0))).map_eq_one_iff

/-- A class along which the angle stands still is carried to one of degree one. -/
theorem degree_transport {b : T} (π : Path (C.curve 0) b) {x : FundamentalGroup T b}
    (hx : FundamentalGroup.map C.angle b x = 1) :
    C.degree ((fundamentalGroupMulEquivOfPath π).symm x) = 1 := by
  set y := (fundamentalGroupMulEquivOfPath π).symm x
  rw [← (fundamentalGroupMulEquivOfPath π).apply_symm_apply x,
    FundamentalGroup.map_fundamentalGroupMulEquivOfPath, MulEquiv.map_eq_one_iff] at hx
  exact (C.degree_eq_one_iff_map_angle y).2 hx

variable [T2Space T] (hj : ∀ k, Injective (j k))
include hj

/-- **In one annulus the angle turns not at all.** -/
theorem map_angle_eq_one {b : T} (l : Path b b) {k : κ} (hl : ∀ u, l u ∈ range (j k)) :
    FundamentalGroup.map C.angle b (FundamentalGroup.fromPath (qmk l)) = 1 := by
  let e := ((j k).continuous.isClosedEmbedding (hj k)).isEmbedding.toHomeomorph
  let c : C(I, Circle × I) := ⟨fun u => e.symm ⟨l u, hl u⟩, by fun_prop⟩
  have hc : ∀ u, j k (c u) = l u := fun u =>
    congrArg Subtype.val (e.apply_symm_apply ⟨l u, hl u⟩)
  have hends : c 1 = c 0 := hj k (by rw [hc, hc, l.target, l.source])
  let ω : Path (c 0).2 (c 0).2 :=
    ⟨⟨fun u => (c u).2, by fun_prop⟩, rfl, congrArg Prod.snd hends⟩
  let θ : C(I, Circle) := ⟨fun t => C.angle (j k (1, t)), by fun_prop⟩
  have hval : ∀ u, C.angle (l u) = θ (c u).2 := fun u => by
    rw [← hc u]
    exact C.angle_core k _ _ _
  have h0 : θ (c 0).2 = C.angle b := (hval 0).symm.trans (congrArg C.angle l.source)
  have := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have hω : ω.Homotopic (Path.refl _) := SimplyConnectedSpace.paths_homotopic _ _
  show qmk (l.map C.angle.continuous) = qmk (Path.refl _)
  refine Quotient.sound ?_
  rw [show l.map C.angle.continuous = (ω.map θ.continuous).cast h0.symm h0.symm from
      Path.ext (funext hval),
    show Path.refl (C.angle b) = ((Path.refl (c 0).2).map θ.continuous).cast h0.symm h0.symm from
      Path.ext (funext fun _ => h0.symm)]
  exact (hω.map θ).pathCast _ _

/-- A loop of one annulus is carried to one of degree one. -/
theorem degree_of_annulus {b : T} (π : Path (C.curve 0) b) (l : Path b b) {k : κ}
    (hl : ∀ u, l u ∈ range (j k)) :
    C.degree ((fundamentalGroupMulEquivOfPath π).symm (FundamentalGroup.fromPath (qmk l))) = 1 :=
  C.degree_transport π (C.map_angle_eq_one hj l hl)

/-- The segment over one place: straight across and then in the rim. -/
theorem exists_segment (m : ℤ) {θ : ℝ}
    (hθ : C.curve m = j (C.index m) (Circle.exp θ, sideHeight (C.side m))) :
    ∃ (r : Path (j (C.index m) (Circle.exp θ, sideHeight !C.side m))
        (C.curve ((m + 1 : ℤ) : ℝ)))
      (v : Path (C.curve m) (j (C.index m) (Circle.exp θ, sideHeight !C.side m))),
      (∀ u, r u ∈ range fun z => j (C.index m) (z, sideHeight !C.side m)) ∧
      (∀ u, v u = j (C.index m) (Circle.exp θ, bif C.side m then σ u else u)) ∧
      qmk (C.curvePath ((m + 1 : ℤ) : ℝ)) =
        ((qmk (C.curvePath m)).trans (qmk v)).trans (qmk r) := by
  set K := C.index m with hK
  let e := ((j K).continuous.isClosedEmbedding (hj K)).isEmbedding.toHomeomorph
  have hmem : ∀ u : I, C.curve (m + (u : ℝ)) ∈ range (j K) := fun u =>
    C.curve_mem m _ (by linarith [u.2.1]) (by linarith [u.2.2])
  let c : C(I, Circle × I) := ⟨fun u => e.symm ⟨C.curve (m + (u : ℝ)), hmem u⟩, by fun_prop⟩
  have hc : ∀ u, j K (c u) = C.curve (m + (u : ℝ)) := fun u =>
    congrArg Subtype.val (e.apply_symm_apply ⟨_, hmem u⟩)
  have hc0 : c 0 = (Circle.exp θ, sideHeight (C.side m)) := hj K (by simp [hc, ← hθ])
  obtain ⟨w, hw⟩ : C.curve ((m + 1 : ℤ) : ℝ) ∈
      range fun z => j K (z, sideHeight !C.side m) := by
    rw [hK, C.rim_eq]
    exact C.curve_intCast _
  have hc1 : c 1 = (w, sideHeight !C.side m) := hj K (by
    rw [hc]
    exact (congrArg C.curve (by push_cast; rfl)).trans hw.symm)
  let α : C(I, Circle) := ⟨fun u => (c u).1, by fun_prop⟩
  have hα0 : α 0 = Circle.exp θ := congrArg Prod.fst hc0
  set Λ := Circle.isCoveringMap_exp.liftPath α θ hα0
  have hΛ : ∀ u, Circle.exp (Λ u) = (c u).1 :=
    congrFun (Circle.isCoveringMap_exp.liftPath_lifts α θ hα0)
  have hΛ0 : Λ 0 = θ := Circle.isCoveringMap_exp.liftPath_zero α θ hα0
  let P : C(ℝ × I, T) := ⟨fun p => j K (Circle.exp p.1, p.2), by fun_prop⟩
  let a₀ : ℝ × I := (θ, sideHeight (C.side m))
  let a₁ : ℝ × I := (θ, sideHeight !C.side m)
  let a₂ : ℝ × I := (Λ 1, sideHeight !C.side m)
  let cL : Path a₀ a₂ := ⟨⟨fun u => (Λ u, (c u).2), by fun_prop⟩,
    show (Λ 0, (c 0).2) = a₀ by rw [hΛ0, hc0],
    show (Λ 1, (c 1).2) = a₂ by rw [hc1]⟩
  let vL : Path a₀ a₁ := ⟨⟨fun u => (θ, bif C.side m then σ u else u), by
      cases C.side m <;> simp only [cond_false, cond_true] <;> fun_prop⟩,
    by cases h : C.side m <;> simp [a₀, h, sideHeight],
    by cases h : C.side m <;> simp [a₁, h, sideHeight]⟩
  let rL : Path a₁ a₂ := ⟨⟨fun u => ((1 - (u : ℝ)) * θ + u * Λ 1, sideHeight !C.side m),
    by fun_prop⟩, by simp [a₁], by simp [a₂]⟩
  have hP0 : P a₀ = C.curve m := hθ.symm
  have hP2 : P a₂ = C.curve ((m + 1 : ℤ) : ℝ) := by
    show j K (Circle.exp (Λ 1), _) = _
    rw [hΛ, ← hw]
    exact congrArg (fun z => j K (z.1, sideHeight !C.side m)) hc1
  have := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have hh : (cL.map P.continuous).Homotopic ((vL.trans rL).map P.continuous) :=
    (SimplyConnectedSpace.paths_homotopic cL (vL.trans rL)).map P
  refine ⟨(rL.map P.continuous).cast rfl hP2.symm, (vL.map P.continuous).cast hP0.symm rfl,
    fun u => ⟨_, rfl⟩, fun u => rfl, ?_⟩
  -- the curve up to the next place
  let seg : ∀ a b : ℝ, Path a b := fun a b =>
    { toFun := fun t => a + (b - a) * t
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have h' := (SimplyConnectedSpace.paths_homotopic (seg 0 ((m + 1 : ℤ) : ℝ))
    ((seg 0 (m : ℝ)).trans (seg (m : ℝ) ((m + 1 : ℤ) : ℝ)))).map C.curve
  have e1 : C.curvePath ((m + 1 : ℤ) : ℝ) = (seg 0 ((m + 1 : ℤ) : ℝ)).map C.curve.continuous :=
    Path.ext (funext fun t => by simp [curvePath, seg])
  have e2 : C.curvePath m = (seg 0 (m : ℝ)).map C.curve.continuous :=
    Path.ext (funext fun t => by simp [curvePath, seg])
  have e3 : (seg (m : ℝ) ((m + 1 : ℤ) : ℝ)).map C.curve.continuous =
      (cL.map P.continuous).cast hP0.symm hP2.symm :=
    Path.ext (funext fun u => by
      show C.curve ((m : ℝ) + (((m + 1 : ℤ) : ℝ) - m) * u) = j K (Circle.exp (Λ u), (c u).2)
      rw [hΛ, Prod.mk.eta, hc]
      congr 1
      push_cast
      ring)
  rw [Path.map_trans, ← e2, ← e1, e3] at h'
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
  refine Quotient.sound (h'.trans ?_)
  refine Path.Homotopic.trans ?_ ⟨(Path.Homotopy.transAssoc _ _ _).symm⟩
  refine (Path.Homotopic.refl _).hcomp ?_
  rw [Path.map_trans] at hh
  convert hh.pathCast hP0.symm hP2.symm using 1
  exact Path.ext (funext fun u => by simp only [Path.cast_coe, Path.trans_apply])

variable (hcover : ∀ y, ∃ k p, j k p = y)
include hcover

/-- **The cores are one class.**  At each place the rim once round is carried to the core at the
start, in one direction or the other, when that has infinite order. -/
theorem exists_core_at {g₀ : Path (C.curve 0) (C.curve 0)} {a₀ : ℝ}
    (hg₀ : ∀ u, g₀ u = j (C.index 0) (Circle.exp (a₀ + u * (2 * Real.pi)),
      sideHeight (C.side 0)))
    (hker : ∀ x, C.degree x = 1 → x ∈ Subgroup.zpowers (FundamentalGroup.fromPath (qmk g₀)))
    (hinf : ∀ k : ℤ, FundamentalGroup.fromPath (qmk g₀) ^ k = 1 → k = 0) (m : ℤ) :
    ∃ (θ : ℝ) (g : Path (C.curve m) (C.curve m)),
      C.curve m = j (C.index m) (Circle.exp θ, sideHeight (C.side m)) ∧
      (∀ u, g u = j (C.index m) (Circle.exp (θ + u * (2 * Real.pi)), sideHeight (C.side m))) ∧
      ((fundamentalGroupMulEquivOfPath (C.curvePath m)).symm
          (FundamentalGroup.fromPath (qmk g)) = FundamentalGroup.fromPath (qmk g₀) ∨
        (fundamentalGroupMulEquivOfPath (C.curvePath m)).symm
          (FundamentalGroup.fromPath (qmk g)) = (FundamentalGroup.fromPath (qmk g₀))⁻¹) := by
  set c := FundamentalGroup.fromPath (qmk g₀)
  obtain ⟨θ, g', hg', -, hker'⟩ := (C.shift m).exists_core_generator hj hcover
  have hb : (C.shift m).curve 0 = C.curve m := congrArg C.curve (zero_add (m : ℝ))
  let g : Path (C.curve m) (C.curve m) := g'.cast hb.symm hb.symm
  have hg : ∀ u, g u = j (C.index m) (Circle.exp (θ + u * (2 * Real.pi)),
      sideHeight (C.side m)) := fun u => by
    show g' u = _
    rw [hg']
    simp [shift]
  have hθ : C.curve m = j (C.index m) (Circle.exp θ, sideHeight (C.side m)) := by
    rw [← g.source, hg]
    simp
  refine ⟨θ, g, hθ, hg, ?_⟩
  let π : Path (C.curve 0) ((C.shift m).curve 0) := (C.curvePath m).cast rfl hb
  have hT : (fundamentalGroupMulEquivOfPath π).symm (FundamentalGroup.fromPath (qmk g')) =
      (fundamentalGroupMulEquivOfPath (C.curvePath m)).symm
        (FundamentalGroup.fromPath (qmk g)) := by
    have key : ∀ {b b' : T} (e : b' = b) (p : Path (C.curve 0) b) (l : Path b' b'),
        (fundamentalGroupMulEquivOfPath (p.cast rfl e)).symm (FundamentalGroup.fromPath (qmk l)) =
          (fundamentalGroupMulEquivOfPath p).symm
            (FundamentalGroup.fromPath (qmk (l.cast e.symm e.symm))) := by
      intro b b' e p l
      subst e
      simp only [Path.cast_rfl_rfl]
    exact key hb _ _
  rw [← hT]
  set T' := fundamentalGroupMulEquivOfPath π
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hker _ (C.degree_of_annulus hj π g'
    (k := C.index m) fun u => ⟨_, ((congrFun (congrArg DFunLike.coe
      (rfl : g.toContinuousMap = g'.toContinuousMap)) u).symm.trans (hg u)).symm⟩))
  have hc : (C.shift m).degree (T' c) = 1 := by
    rw [degree_eq_one_iff_map_angle]
    have h1 : FundamentalGroup.map C.angle ((C.shift m).curve 0) (T' c) = 1 := by
      rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath,
        C.map_angle_eq_one hj g₀ (k := C.index 0) fun u => ⟨_, (hg₀ u).symm⟩, map_one]
    let μ : C(Circle, Circle) := ⟨(· * (Circle.exp (Real.pi / C.len * m))⁻¹), by fun_prop⟩
    show FundamentalGroup.map (μ.comp C.angle) ((C.shift m).curve 0) (T' c) = 1
    rw [FundamentalGroup.map_comp_apply, h1, map_one]
  obtain ⟨u, hu⟩ := Subgroup.mem_zpowers_iff.1 (hker' _ hc)
  have h1 : c ^ (k * u) = c := by
    rw [zpow_mul, hk, ← map_zpow, hu, T'.symm_apply_apply]
  have h2 : k * u = 1 := sub_eq_zero.1 (hinf _ (by rw [zpow_sub, zpow_one, h1, mul_inv_cancel]))
  rw [← hk]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h2 with rfl | rfl
  · exact .inl (zpow_one _)
  · exact .inr (zpow_neg_one _)

end AnnulusChain

section Region

variable {Q : Type} [TopologicalSpace Q] {S : Set Q}

/-- A conjugate along a path to a region of a class there. -/
theorem conj_along {x b a : Q} (P : Quotient x b) (D : Quotient b a) (Δ : Quotient a x)
    (q : Quotient a a) :
    (FundamentalGroup.fromPath ((P.trans D).trans Δ))⁻¹ *
        FundamentalGroup.fromPath (Δ.symm.trans (q.trans Δ)) *
        ((FundamentalGroup.fromPath ((P.trans D).trans Δ))⁻¹)⁻¹ =
      FundamentalGroup.fromPath (P.trans ((D.trans (q.trans D.symm)).trans P.symm)) := by
  rw [inv_inv]
  show ((P.trans D).trans Δ).trans
    ((Δ.symm.trans (q.trans Δ)).trans ((P.trans D).trans Δ).symm) = _
  simp only [Canon.quotient_trans_symm, Path.Homotopic.Quotient.trans_assoc]
  simp only [← Path.Homotopic.Quotient.trans_assoc Δ Δ.symm, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

/-- A class of the torus read along the curve, in the space. -/
theorem map_transport {T : Type} [TopologicalSpace T] (φ : C(T, Q)) {t₀ t : T} {x : Q}
    (p : Path (φ t₀) x) (c : Path t₀ t) (l : Path t t) :
    fundamentalGroupMulEquivOfPath p (FundamentalGroup.map φ t₀
        ((fundamentalGroupMulEquivOfPath c).symm (FundamentalGroup.fromPath (qmk l)))) =
      FundamentalGroup.fromPath ((qmk (p.symm.trans (c.map φ.continuous))).trans
        ((qmk (l.map φ.continuous)).trans (qmk (p.symm.trans (c.map φ.continuous))).symm)) := by
  show (qmk p).symm.trans ((((qmk c).trans ((qmk l).trans (qmk c).symm)).map φ).trans (qmk p)) = _
  simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
    ← Path.Homotopic.Quotient.mk_map, Path.map_trans, ← Path.map_symm, Path.trans_symm,
    Path.symm_symm]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]

/-- One turn of the loop before a path multiplies by its inverse. -/
theorem inv_fromPath_period {T : Type} [TopologicalSpace T] (φ : C(T, Q)) {t₀ t t' : T} {x a : Q}
    (p : Path (φ t₀) x) (L : Path t₀ t₀) (e : t = t') (c : Path t₀ t) (c' : Path t₀ t')
    (h : qmk (c'.cast rfl e) = (qmk L).trans (qmk c)) (D : Quotient (φ t) a) (Δ : Quotient a x) :
    (FundamentalGroup.fromPath ((((qmk (p.symm.trans (c'.map φ.continuous))).cast rfl
        (congrArg φ e)).trans D).trans Δ))⁻¹ =
      (fundamentalGroupMulEquivOfPath p (FundamentalGroup.map φ t₀
          (FundamentalGroup.fromPath (qmk L))))⁻¹ *
        (FundamentalGroup.fromPath (((qmk (p.symm.trans (c.map φ.continuous))).trans D).trans
          Δ))⁻¹ := by
  subst e
  rw [Path.cast_rfl_rfl] at h
  have h' := congrArg (fun q : Quotient t₀ t => q.map φ) h
  simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map,
    Path.map_trans] at h'
  rw [Path.Homotopic.Quotient.cast_rfl_rfl, ← mul_inv_rev]
  congr 1
  show _ = ((qmk p).symm.trans ((qmk (L.map φ.continuous)).trans (qmk p))).trans
    (((qmk (p.symm.trans (c.map φ.continuous))).trans D).trans Δ)
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc] at h' ⊢
  simp only [← Path.Homotopic.Quotient.trans_assoc (qmk p) (qmk p).symm,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
  rw [h']
  simp only [Path.Homotopic.Quotient.trans_assoc]

variable [T2Space Q] {κ : Type*} [Finite κ] {kind : κ → Bool}
  {j : κ → C(Circle × I, Circle × Circle)}
  (φ : C(Circle × Circle, Q)) (hφ : IsEmbedding φ)
  (hstay : ∀ {u v : Q} (l : Path u v), (∀ t, l t ∈ S) → u ∈ range φ → ∀ t, l t ∈ range φ)
  (hmem : ∀ p, φ p ∈ S ↔ ∃ k, kind k = true ∧ p ∈ range (j k))
  (hdisj : ∀ k k', kind k = true → kind k' = true → k ≠ k' →
    Disjoint (range (j k)) (range (j k')))
include hφ hstay hmem hdisj

/-- A path in the set that starts in an annulus of the first kind stays in it. -/
theorem exists_mem_annulus {u v : Q} (l : Path u v) (hl : ∀ t, l t ∈ S) {y : Circle × Circle}
    (hy : φ y = u) {k : κ} (hk : kind k = true) (hyk : y ∈ range (j k)) (t : I) :
    ∃ w ∈ range (j k), φ w = l t := by
  have hr := hstay l hl ⟨y, hy⟩
  have hsub : range l ⊆ ⋃ k : {k // kind k = true}, φ '' range (j k) := by
    rintro _ ⟨t', rfl⟩
    obtain ⟨w, hw⟩ := hr t'
    obtain ⟨k, hk, hwk⟩ := (hmem w).1 (hw ▸ hl t')
    exact mem_iUnion.2 ⟨⟨k, hk⟩, w, hwk, hw⟩
  exact subset_of_isPreconnected (R := fun k : {k // kind k = true} => φ '' range (j k))
    (fun k => ((isCompact_range (j k).continuous).image φ.continuous).isClosed)
    (fun k k' hkk => (disjoint_image_iff hφ.injective).2
      (hdisj k k' k.2 k'.2 fun e => hkk (Subtype.ext e)))
    (isPreconnected_range l.continuous) hsub (i := ⟨_, hk⟩) ⟨0, l.source.trans hy.symm⟩
    ⟨y, hyk, rfl⟩ ⟨t, rfl⟩

/-- **The group of the region at a place.** -/
theorem mem_peripheralSubgroupB_iff (C : AnnulusChain kind j) (hj : ∀ k, Injective (j k))
    (hcover : ∀ p, ∃ k q, j k q = p) {g₀ : Path (C.curve 0) (C.curve 0)} {a₀ : ℝ}
    (hg₀ : ∀ u, g₀ u = j (C.index 0) (Circle.exp (a₀ + u * (2 * Real.pi)),
      sideHeight (C.side 0)))
    (hker : ∀ u, C.degree u = 1 → u ∈ Subgroup.zpowers (FundamentalGroup.fromPath (qmk g₀)))
    (hinf : ∀ k : ℤ, FundamentalGroup.fromPath (qmk g₀) ^ k = 1 → k = 0) {x : Q}
    (p : Path (φ (C.curve 0)) x) {m : ℤ} (hm : kind (C.index m) = true) {a : S}
    (d : Path (φ (C.curve m)) (a : Q)) (hd : ∀ t, d t ∈ S) (δ : Path (a : Q) x)
    (z : FundamentalGroup Q x) :
    z ∈ peripheralSubgroupB S a δ ↔
      (FundamentalGroup.fromPath (((qmk (p.symm.trans ((C.curvePath m).map φ.continuous))).trans
          (qmk d)).trans (qmk δ)))⁻¹ * z *
        ((FundamentalGroup.fromPath (((qmk (p.symm.trans ((C.curvePath m).map φ.continuous))).trans
          (qmk d)).trans (qmk δ)))⁻¹)⁻¹ ∈
      Subgroup.zpowers (fundamentalGroupMulEquivOfPath p
        (FundamentalGroup.map φ (C.curve 0) (FundamentalGroup.fromPath (qmk g₀)))) := by
  have hin : C.curve m ∈ range (j (C.index m)) := by
    obtain ⟨w, hw⟩ := C.curve_intCast m
    exact ⟨_, hw⟩
  rw [FundamentalGroup.mem_peripheralSubgroup_iff_exists_loop]
  set P := p.symm.trans ((C.curvePath m).map φ.continuous)
  set h := (FundamentalGroup.fromPath (((qmk P).trans (qmk d)).trans (qmk δ)))⁻¹ with hh
  set c := FundamentalGroup.fromPath (qmk g₀)
  constructor
  · rintro ⟨l, rfl⟩
    let q : Path (φ (C.curve m)) (φ (C.curve m)) :=
      d.trans ((l.map continuous_subtype_val).trans d.symm)
    have hq : ∀ t, q t ∈ S := fun t => by
      simp only [q, Path.trans_apply, Path.map_coe, comp_apply, Path.symm_apply]
      split_ifs
      exacts [hd _, Subtype.prop _, hd _]
    choose w hw hwe using exists_mem_annulus φ hφ hstay hmem hdisj q hq rfl hm hin
    let l' : Path (C.curve m) (C.curve m) :=
      { toFun := w
        continuous_toFun := hφ.continuous_iff.2 (q.continuous.congr fun t => (hwe t).symm)
        source' := hφ.injective ((hwe 0).trans q.source)
        target' := hφ.injective ((hwe 1).trans q.target) }
    obtain ⟨u, hu⟩ := Subgroup.mem_zpowers_iff.1
      (hker _ (C.degree_of_annulus hj (C.curvePath m) l' hw))
    refine Subgroup.mem_zpowers_iff.2 ⟨u, ?_⟩
    rw [← map_zpow, ← map_zpow, hu, map_transport,
      show l'.map φ.continuous = q from Path.ext (funext hwe), hh]
    simp only [q, P, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
    rw [conj_along]
  · intro hz
    obtain ⟨u, hu⟩ := Subgroup.mem_zpowers_iff.1 hz
    obtain ⟨θ, g, -, hg, hcore⟩ := C.exists_core_at hj hcover hg₀ hker hinf m
    -- the core at the place, as a loop of the region at the chosen point
    let dS : Path (⟨φ (C.curve m), d.source ▸ hd 0⟩ : S) a :=
      ⟨⟨fun t => ⟨d t, hd t⟩, d.continuous.subtype_mk _⟩, Subtype.ext d.source,
        Subtype.ext d.target⟩
    let gS : Path (⟨φ (C.curve m), d.source ▸ hd 0⟩ : S) ⟨φ (C.curve m), d.source ▸ hd 0⟩ :=
      ⟨⟨fun t => ⟨φ (g t), (hmem _).2 ⟨_, hm, _, (hg t).symm⟩⟩, by fun_prop⟩,
        Subtype.ext (congrArg φ g.source), Subtype.ext (congrArg φ g.target)⟩
    let l : Path a a := dS.symm.trans (gS.trans dS)
    let K : Subgroup (FundamentalGroup Q x) := peripheralSubgroupB S a δ
    have hl : FundamentalGroup.fromPath (qmk (δ.symm.trans
        ((l.map continuous_subtype_val).trans δ))) ∈ K :=
      (FundamentalGroup.mem_peripheralSubgroup_iff_exists_loop _ _ _ _).2 ⟨l, rfl⟩
    suffices h⁻¹ * fundamentalGroupMulEquivOfPath p (FundamentalGroup.map φ (C.curve 0) c) * h ∈
        K by
      refine (FundamentalGroup.mem_peripheralSubgroup_iff_exists_loop _ _ _ _).1 ?_
      rw [show z = (h⁻¹ * fundamentalGroupMulEquivOfPath p
          (FundamentalGroup.map φ (C.curve 0) c) * h) ^ u by
        rw [← inv_inv h, inv_inv h⁻¹, conj_zpow, hu]
        group]
      exact zpow_mem this u
    have key : h⁻¹ * fundamentalGroupMulEquivOfPath p (FundamentalGroup.map φ (C.curve 0)
        ((fundamentalGroupMulEquivOfPath (C.curvePath m)).symm
          (FundamentalGroup.fromPath (qmk g)))) * h = FundamentalGroup.fromPath (qmk (δ.symm.trans
        ((l.map continuous_subtype_val).trans δ))) := by
      rw [show l.map continuous_subtype_val = d.symm.trans ((g.map φ.continuous).trans d) by
          simp only [l, Path.map_trans, ← Path.map_symm]; rfl,
        map_transport, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_symm, hh, inv_inv]
      show (FundamentalGroup.fromPath _)⁻¹.toPath.trans
        ((_ : Quotient x x).trans (FundamentalGroup.fromPath _).toPath) = _
      show (((qmk P).trans (qmk d)).trans (qmk δ)).symm.trans
        (((qmk P).trans ((qmk (g.map φ.continuous)).trans (qmk P).symm)).trans
          (((qmk P).trans (qmk d)).trans (qmk δ))) = _
      simp only [Canon.quotient_trans_symm, Path.Homotopic.Quotient.trans_assoc,
        Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
      simp only [← Path.Homotopic.Quotient.trans_assoc (qmk P).symm (qmk P),
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
    rcases hcore with e | e <;> rw [e] at key
    · rwa [key]
    · rw [← inv_mem_iff]
      convert hl using 1
      rw [← key, map_inv, map_inv]
      simp only [c]
      group

end Region

namespace AnnulusChain

/-- Past a period the curve is the loop and then the curve, at whole numbers. -/
theorem qmk_curvePath_add {T : Type} [TopologicalSpace T] {κ : Type*} {kind : κ → Bool}
    {j : κ → C(Circle × I, T)} (C : AnnulusChain kind j) (i : ℤ)
    (h : C.curve ((2 * i : ℤ) : ℝ) = C.curve ((2 * (i + C.len) : ℤ) : ℝ)) :
    qmk ((C.curvePath ((2 * (i + C.len) : ℤ) : ℝ)).cast rfl h) =
      (qmk C.loop).trans (qmk (C.curvePath ((2 * i : ℤ) : ℝ))) := by
  have key : ∀ (u : ℝ) (_ : u = ((2 * i : ℤ) : ℝ) + (2 * C.len : ℕ))
      (h : C.curve ((2 * i : ℤ) : ℝ) = C.curve u),
      qmk ((C.curvePath u).cast rfl h) =
        (qmk C.loop).trans (qmk (C.curvePath ((2 * i : ℤ) : ℝ))) := by
    rintro u rfl h
    exact C.curvePath_add _
  exact key _ (by push_cast; ring) h

/-- **The groups of the regions along a chain.**  The core and the loop generate the group of the
torus, a region group is the conjugate of the powers of the core by the path along the curve, one
period multiplies the paths by the loop, and at each place the rim once round is the core, in one
of its directions, with the curve straight across and then in the rim. -/
theorem exists_regionData {Q : Type} [TopologicalSpace Q] [T2Space Q] {x : Q} {S : Set Q}
    {ι : Type*} (a : ι → S) (δ : ∀ r, Path (a r : Q) x) (ha : ∀ s, ∃! r, Joined (a r) s)
    {κ : Type*} [Finite κ] {kind : κ → Bool} {j : κ → C(Circle × I, Circle × Circle)}
    (C : AnnulusChain kind j) (hj : ∀ k, Injective (j k)) (hcover : ∀ p, ∃ k q, j k q = p)
    (φ : C(Circle × Circle, Q)) (hφ : IsEmbedding φ)
    (hstay : ∀ {u v : Q} (l : Path u v), (∀ t, l t ∈ S) → u ∈ range φ → ∀ t, l t ∈ range φ)
    (hmem : ∀ p, φ p ∈ S ↔ ∃ k, kind k = true ∧ p ∈ range (j k))
    (hdisj : ∀ k k', kind k = true → kind k' = true → k ≠ k' →
      Disjoint (range (j k)) (range (j k')))
    (p : Path (φ (C.curve 0)) x) :
    ∃ (core τ : FundamentalGroup Q x) (ρ : ℤ → ι) (h : ℤ → FundamentalGroup Q x),
      Subgroup.closure {core, τ} =
        (FundamentalGroup.map φ (C.curve 0)).range.map
          (fundamentalGroupMulEquivOfPath p).toMonoidHom ∧
      Commute core τ ∧ (Injective (FundamentalGroup.map φ (C.curve 0)) →
        ∀ k n : ℤ, core ^ k * τ ^ n = 1 → k = 0 ∧ n = 0) ∧
      (∀ i, h (i + C.len) = τ * h i) ∧
      (∀ i i', ρ i = ρ i' ↔ (C.len : ℤ) ∣ i - i') ∧
      (∀ r, (a r : Q) ∈ range φ ↔ ∃ i, ρ i = r) ∧
      (∀ i z, z ∈ peripheralSubgroupB S (a (ρ i)) (δ (ρ i)) ↔
        h i * z * (h i)⁻¹ ∈ Subgroup.zpowers core) ∧
      (∀ i : ℤ, ∃ d : Path (φ (C.curve ((2 * i : ℤ) : ℝ))) (a (ρ i) : Q),
        (∀ t, d t ∈ S ∩ range φ) ∧ h i = (FundamentalGroup.fromPath
          (qmk (((p.symm.trans ((C.curvePath ((2 * i : ℤ) : ℝ)).map φ.continuous)).trans d).trans
            (δ (ρ i)))))⁻¹) ∧
      ∀ m : ℤ, ∃ (θ : ℝ) (g : Path (C.curve m) (C.curve m))
        (r : Path (j (C.index m) (Circle.exp θ, sideHeight !C.side m)) (C.curve ((m + 1 : ℤ) : ℝ)))
        (v : Path (C.curve m) (j (C.index m) (Circle.exp θ, sideHeight !C.side m))),
        (∀ u, g u = j (C.index m) (Circle.exp (θ + u * (2 * Real.pi)), sideHeight (C.side m))) ∧
        (∀ u, r u ∈ range fun z => j (C.index m) (z, sideHeight !C.side m)) ∧
        (∀ u, v u = j (C.index m) (Circle.exp θ, bif C.side m then σ u else u)) ∧
        qmk (C.curvePath ((m + 1 : ℤ) : ℝ)) = ((qmk (C.curvePath m)).trans (qmk v)).trans (qmk r) ∧
        (fundamentalGroupMulEquivOfPath p (FundamentalGroup.map φ (C.curve 0)
            ((fundamentalGroupMulEquivOfPath (C.curvePath m)).symm
              (FundamentalGroup.fromPath (qmk g)))) = core ∨
          fundamentalGroupMulEquivOfPath p (FundamentalGroup.map φ (C.curve 0)
            ((fundamentalGroupMulEquivOfPath (C.curvePath m)).symm
              (FundamentalGroup.fromPath (qmk g)))) = core⁻¹) := by
  classical
  obtain ⟨a₀, g₀, hg₀, hdeg, hker⟩ := C.exists_core_generator hj hcover
  set c := FundamentalGroup.fromPath (qmk g₀) with hc
  set L := FundamentalGroup.fromPath (qmk C.loop) with hL
  have hgen : Subgroup.closure {c, L} = ⊤ := eq_top_iff.2 fun u _ => by
    obtain ⟨m, hm⟩ := hker (u * L ^ (-(C.degree u).toAdd)) (by
      rw [map_mul, map_zpow, hL, C.degree_loop, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_neg,
        ofAdd_toAdd, mul_inv_cancel])
    rw [show u = c ^ m * L ^ (C.degree u).toAdd by
      rw [show c ^ m = u * L ^ (-(C.degree u).toAdd) from hm, zpow_neg, inv_mul_cancel_right]]
    exact mul_mem (zpow_mem (Subgroup.subset_closure (mem_insert c {L})) m)
      (zpow_mem (Subgroup.subset_closure (mem_insert_of_mem c (mem_singleton L))) _)
  have hind : ∀ {k n : ℤ}, c ^ k * L ^ n = 1 → k = 0 ∧ n = 0 := torus_generators_independent hgen
  have hinf : ∀ k : ℤ, c ^ k = 1 → k = 0 := fun k hk =>
    (hind (k := k) (n := 0) (by rw [zpow_zero, mul_one, hk])).1
  let E : FundamentalGroup (Circle × Circle) (C.curve 0) →* FundamentalGroup Q x :=
    (fundamentalGroupMulEquivOfPath p).toMonoidHom.comp (FundamentalGroup.map φ (C.curve 0))
  -- the paths along the curve
  let π : ∀ s : ℝ, Path x (φ (C.curve s)) := fun s =>
    p.symm.trans ((C.curvePath s).map φ.continuous)
  -- the points of the regions
  have hev : ∀ i : ℤ, kind (C.index (2 * i)) = true := fun i => (C.kind_iff _).2 (even_two_mul i)
  have hin : ∀ m : ℤ, C.curve m ∈ range (j (C.index m)) := fun m =>
    (C.curve_intCast m).imp' (fun z => (z, _)) fun _ hz => hz
  let s : ℤ → S := fun i => ⟨φ (C.curve ((2 * i : ℤ) : ℝ)), (hmem _).2 ⟨_, hev i, hin _⟩⟩
  let R : S → ι := fun z => (ha z).exists.choose
  have hR : ∀ z, Joined (a (R z)) z := fun z => (ha z).exists.choose_spec
  let d : ∀ z : S, Path (z : Q) (a (R z) : Q) := fun z =>
    (hR z).symm.somePath.map continuous_subtype_val
  have hdS : ∀ z t, d z t ∈ S := fun z t => ((hR z).symm.somePath t).2
  let F : ∀ z : S, Quotient x (z : Q) → FundamentalGroup Q x := fun z q =>
    (FundamentalGroup.fromPath ((q.trans (qmk (d z))).trans (qmk (δ (R z)))))⁻¹
  have hFcast : ∀ {z z' : S} (e : z = z') (q : Quotient x (z : Q)),
      F z q = F z' (q.cast rfl (congrArg Subtype.val e).symm) := by
    intro z z' e q
    subst e
    rw [Path.Homotopic.Quotient.cast_rfl_rfl]
  refine ⟨E c, (E L)⁻¹, fun i => R (s i), fun i => F (s i) (qmk (π _)), ?_, ?_, ?_, fun i => ?_,
    fun i i' => ?_, fun r => ?_, fun i z => ?_, fun i => ?_, fun m => ?_⟩
  · rw [show ({E c, (E L)⁻¹} : Set (FundamentalGroup Q x)) = E '' {c, L⁻¹} by
        rw [image_pair, map_inv],
      ← MonoidHom.map_closure, MonoidHom.range_eq_map, Subgroup.map_map]
    congr 1
    refine eq_top_iff.2 (hgen ▸ (Subgroup.closure_le _).2 ?_)
    rintro u (rfl | rfl)
    · exact Subgroup.subset_closure (mem_insert _ _)
    · exact inv_mem_iff.1 (Subgroup.subset_closure (mem_insert_of_mem c (mem_singleton _)))
  · exact ((commute_torus c L).map E).inv_right
  · intro hinj k n e
    have hEinj : Injective E := (fundamentalGroupMulEquivOfPath p).injective.comp hinj
    have := hind (k := k) (n := -n) (hEinj (by
      rw [map_mul, map_zpow, map_zpow, map_one, zpow_neg, ← inv_zpow]
      exact e))
    exact ⟨this.1, neg_eq_zero.1 this.2⟩
  · -- one period
    have hcurve : C.curve ((2 * (i + C.len) : ℤ) : ℝ) = C.curve ((2 * i : ℤ) : ℝ) := by
      rw [show ((2 * (i + C.len) : ℤ) : ℝ) = ((2 * i : ℤ) : ℝ) + (2 * C.len : ℕ) by
        push_cast; ring, C.curve_add_period]
    have hs : s (i + C.len) = s i := Subtype.ext (congrArg φ hcurve)
    show F (s (i + C.len)) _ = (E L)⁻¹ * F (s i) _
    rw [hFcast hs]
    exact inv_fromPath_period φ p C.loop hcurve.symm _ _ (C.qmk_curvePath_add i hcurve.symm) _ _
  · -- the regions are those of the places
    constructor
    · intro e
      obtain ⟨w, hw, hwe⟩ := exists_mem_annulus φ hφ hstay hmem hdisj
        (((hR (s i)).symm.trans ((congrArg a e).symm ▸ hR (s i'))).somePath.map
          continuous_subtype_val) (fun t => Subtype.prop _) rfl (hev i) (hin _) 1
      rw [Path.target] at hwe
      obtain rfl : w = C.curve ((2 * i' : ℤ) : ℝ) := hφ.injective hwe
      have hk : C.index (2 * i) = C.index (2 * i') := by_contra fun hne =>
        disjoint_left.1 (hdisj _ _ (hev i) (hev i') hne) hw (hin _)
      rw [C.index_eq_iff, ← mul_sub] at hk
      exact Int.dvd_of_mul_dvd_mul_left two_ne_zero (by simpa using hk)
    · intro hd
      obtain ⟨q, hq⟩ := hd
      refine congrArg R (Subtype.ext (congrArg φ ?_))
      rw [show ((2 * i : ℤ) : ℝ) = ((2 * i' : ℤ) : ℝ) + q • ((2 * C.len : ℕ) : ℝ) by
        rw [show i = i' + C.len * q by linarith]
        push_cast
        simp only [zsmul_eq_mul]
        ring]
      exact (show Periodic C.curve ((2 * C.len : ℕ) : ℝ) from C.curve_add_period).zsmul q _
  · -- the chosen points on the torus
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨k, hk, w, rfl⟩ := (hmem y).1 (hy ▸ (a r).2)
      obtain ⟨i', rfl⟩ := C.surjective k
      obtain ⟨i, rfl⟩ := even_iff_two_dvd.1 ((C.kind_iff i').1 hk)
      obtain ⟨w', hw'⟩ := hin (2 * i)
      have hS : ∀ q, φ (j (C.index (2 * i)) q) ∈ S := fun q =>
        (hmem _).2 ⟨_, hk, mem_range_self _⟩
      have := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
      have : PathConnectedSpace Circle :=
        Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
      have hJ : Joined (⟨_, hS w⟩ : S) ⟨_, hS w'⟩ :=
        ⟨(PathConnectedSpace.somePath w w').map (f := fun q => (⟨_, hS q⟩ : S)) (by fun_prop)⟩
      refine ⟨i, (ha (s i)).unique (hR _) ?_⟩
      convert hJ using 1
      exacts [Subtype.ext hy.symm, Subtype.ext (congrArg φ hw'.symm)]
    · rintro ⟨i, rfl⟩
      rw [← (d (s i)).target]
      exact hstay (d (s i)) (hdS _) ⟨_, rfl⟩ 1
  · exact mem_peripheralSubgroupB_iff φ hφ hstay hmem hdisj C hj hcover hg₀ hker hinf p (hev i)
      (d (s i)) (hdS _) (δ _) z
  · exact ⟨d (s i), fun t => ⟨hdS _ _, hstay (d (s i)) (hdS _) ⟨_, rfl⟩ t⟩, by
      simp only [F, Path.Homotopic.Quotient.mk_trans, π]⟩
  · obtain ⟨θ, g, hθ, hg, hcore⟩ := C.exists_core_at hj hcover hg₀ hker hinf m
    obtain ⟨r, v, hr, hv, hseg⟩ := C.exists_segment hj m hθ
    refine ⟨θ, g, r, v, hg, hr, hv, hseg, ?_⟩
    show E _ = _ ∨ E _ = _
    rcases hcore with e | e <;> rw [e]
    exacts [.inl rfl, .inr (map_inv E c)]

end AnnulusChain

end LowDimensionalTopology.Chambers

end
