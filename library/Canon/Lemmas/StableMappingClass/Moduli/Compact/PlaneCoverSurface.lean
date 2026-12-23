/-
Finite coverings of the plane minus finitely many points, completed to compact Riemann surfaces.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Cap
import Canon.Lemmas.StableMappingClass.Moduli.Compact.PuncturedCover
import Canon.Lemmas.StableMappingClass.Moduli.Compact.SheetLimit
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Coverings of the punctured plane

A covering with `d` sheets of the plane minus finitely many points `p i` is, over a punctured
disc round each of them and over a neighbourhood of infinity, a union of power maps.  Filling
these ends by discs gives a compact Riemann surface with a coordinate at each end in which the
projection is `p i + ρ i uᵏ`, or `R / uᵏ` at infinity, and the `k` at each point add up to `d`.

## Main definitions

* `StableMappingClass.Moduli.endValue`, `StableMappingClass.Moduli.endSet`: the parameter of an
  end of the punctured plane and the end itself.

## Main results

* `StableMappingClass.Moduli.exists_end_parametrisation`: one end.
* `StableMappingClass.Moduli.exists_compactCover`: the compact surface.
-/

open Set Function Metric Topology Filter Manifold
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

/-- The parameter of an end of the plane minus the points `p`: `p i + ρ i w` at `p i`, `R / w` at
infinity. -/
def endValue {ι : Type*} (p : ι → ℂ) (ρ : ι → ℝ) (R : ℝ) : Option ι → ℂ → ℂ
  | none, w => R / w
  | some i, w => p i + ρ i * w

/-- The ends of the plane minus the points `p`: the punctured discs and the outside of a large
disc. -/
def endSet {ι : Type*} (p : ι → ℂ) (ρ : ι → ℝ) (R : ℝ) : Option ι → Set ℂ
  | none => {z | R < ‖z‖}
  | some i => ball (p i) (ρ i) \ {p i}

/-- A holomorphic function with non-zero derivative is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_of_deriv_ne_zero {h : ℂ → ℂ} {u : ℂ}
    (hh : ∀ᶠ v in 𝓝 u, ContDiffAt ℂ ω h v) (hd : deriv h u ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω h u := by
  have h1 : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hu := hh.self_of_nhds
  have hdu := ((hu.differentiableAt h1).hasDerivAt).hasFDerivAt_equiv hd
  set e := hu.toOpenPartialHomeomorph h hdu h1 with he
  have hcd : ContinuousAt (deriv h) u :=
    ((hu.continuousAt_fderiv h1).clm_apply continuousAt_const).congr
      (Eventually.of_forall fun v => fderiv_apply_one_eq_deriv)
  obtain ⟨O, hO, hOo, huO⟩ := _root_.eventually_nhds_iff.1 (hh.and (hcd.eventually_ne hd))
  set e' := e.restrOpen O hOo with he'
  refine ⟨⟨e'.toPartialEquiv, e'.open_source, e'.open_target, ?_, ?_⟩, ⟨?_, huO⟩, fun v _ => rfl⟩
  · exact fun v hv => (hO v hv.2).1.contMDiffAt.contMDiffWithinAt
  · intro z hz
    have hv := hO _ (e'.map_target hz).2
    exact (e'.contDiffAt_symm hz (((hv.1.differentiableAt h1).hasDerivAt).hasFDerivAt_equiv hv.2)
      hv.1).contMDiffAt.contMDiffWithinAt
  · exact hu.mem_toOpenPartialHomeomorph_source hdu h1

/-- A continuous lift of a local diffeomorphism along a local diffeomorphism is one. -/
theorem isLocalDiffeomorphAt_lift {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {q : M → ℂ}
    {Φ h : ℂ → M} {u : ℂ} (hΦh : Φ = h) (hq : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω q (Φ u))
    (hΦ : ContinuousAt Φ u) (hqΦ : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (q ∘ h) u) :
    IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω Φ u := by
  subst hΦh
  have hinv : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω hq.localInverse (q (Φ u)) :=
    ⟨hq.localInverse, hq.localInverse_mem_source, fun _ _ => rfl⟩
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq
    (IsLocalDiffeomorphAt.comp 𝓘(ℂ) M hqΦ hinv) ?_
  filter_upwards [hΦ.eventually hq.localInverse_eventuallyEq_left] with v hv
  exact hv

/-- Composition with a bijection of the plane that is a homeomorphism on an open set carries a
covering over that set to a covering over its image. -/
theorem IsCoveringMapOn.equiv_comp {E : Type*} [TopologicalSpace E] {q : E → ℂ} {s : Set ℂ}
    (hs : IsOpen s) (hq : IsCoveringMapOn q s) (g : ℂ ≃ ℂ) (hg : ContinuousOn g s)
    (hgs : IsOpen (g '' s)) (hg' : ContinuousOn g.symm (g '' s)) :
    IsCoveringMapOn (g ∘ q) (g '' s) := by
  have hpre : (g ∘ q) ⁻¹' (g '' s) = q ⁻¹' s := by
    rw [preimage_comp, g.preimage_image]
  have hqo : IsOpen (q ⁻¹' s) := isOpen_iff_mem_nhds.2 fun x hx =>
    (hq.continuousAt hx).preimage_mem_nhds (hs.mem_nhds hx)
  refine IsCoveringMapOn.of_isCoveringMap_restrictPreimage _ hgs (hpre ▸ hqo) ?_
  let G : s ≃ₜ g '' s :=
    { toEquiv := g.image s
      continuous_toFun := (hg.domRestrict).subtype_mk _
      continuous_invFun := (hg'.domRestrict).subtype_mk _ }
  exact (hq.isCoveringMap_restrictPreimage.homeomorph_comp G).comp_homeomorph
    (Homeomorph.setCongr hpre)

/-- A non-zero number has exactly `k` roots of order `k`. -/
theorem encard_pow_eq {k : ℕ} (hk : 0 < k) {w : ℂ} (hw : w ≠ 0) :
    {u : ℂ | u ^ k = w}.encard = k := by
  classical
  have hroot : (w ^ (k : ℂ)⁻¹) ^ k = w := Complex.cpow_nat_inv_pow w hk.ne'
  have hξ := Complex.isPrimitiveRoot_exp k hk.ne'
  have hs : {u : ℂ | u ^ k = w} = (Polynomial.nthRoots k w).toFinset := by
    ext u
    simp [Polynomial.mem_nthRoots hk]
  rw [hs, encard_coe_eq_coe_finsetCard,
    Multiset.toFinset_card_of_nodup (hξ.nthRoots_nodup hw),
    hξ.card_nthRoots, if_pos ⟨_, hroot⟩]

/-- A power stays in the punctured unit disc exactly when its base does. -/
theorem pow_mem_ring_iff {k : ℕ} (hk : 0 < k) {u : ℂ} : u ^ k ∈ ring 0 1 ↔ u ∈ ring 0 1 := by
  simp [ring, pow_lt_one_iff_of_nonneg (norm_nonneg u) hk.ne', hk.ne']

/-- Over a compact subset of an open set on which it has finitely many sheets, a covering of the
plane has compact preimages. -/
theorem isCompact_preimage_of_isCoveringMapOn {E : Type*} [TopologicalSpace E] [Nonempty E]
    {q : E → ℂ} {V K : Set ℂ} (hV : IsOpen V) (hq : IsCoveringMapOn q V) {d : ℕ}
    (hd : ∀ z ∈ V, (q ⁻¹' {z}).encard = d) (hK : IsCompact K) (hKV : K ⊆ V) :
    IsCompact (q ⁻¹' K) := by
  have hr : ∀ x ∈ K, ∃ r > 0, ball x r ⊆ V := fun x hx => Metric.isOpen_iff.1 hV x (hKV hx)
  choose! r hr hrV using hr
  choose σ hσ using fun x : K => exists_sections_of_isCoveringMapOn isOpen_ball
    (convex_ball (x : ℂ) (r x)) (hq.mono (hrV x x.2)) fun z hz => hd z (hrV x x.2 hz)
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover (fun x : K => ball (x : ℂ) (r x / 2))
    (fun _ => isOpen_ball) fun x hx =>
      mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (half_pos (hr x hx))⟩
  have he : q ⁻¹' K = ⋃ x ∈ T, ⋃ a, σ x a '' (K ∩ closedBall (x : ℂ) (r x / 2)) := by
    ext y
    simp only [mem_preimage, mem_iUnion, mem_image, exists_prop]
    constructor
    · intro hy
      obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hT hy)
      obtain ⟨a, ha⟩ := (hσ x).2.2.2.1 (q y) (ball_subset_ball (by linarith [hr x x.2]) hyx) y rfl
      exact ⟨x, hx, a, q y, ⟨hy, ball_subset_closedBall hyx⟩, ha⟩
    · rintro ⟨x, -, a, z, ⟨hz, hzx⟩, rfl⟩
      rwa [(hσ x).2.1 a z (closedBall_subset_ball (by linarith [hr x x.2]) hzx)]
  rw [he]
  exact T.isCompact_biUnion fun x _ => isCompact_iUnion fun a =>
    (hK.inter_right isClosed_closedBall).image_of_continuousOn
      (((hσ x).1 a).mono fun z hz => closedBall_subset_ball (by linarith [hr x x.2]) hz.2)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- **One end.**  If `g` maps the open set `S`, over which `q` is a covering with `d` sheets,
biholomorphically onto the punctured unit disc, the preimage of `S` is a disjoint union of
punctured discs in whose parameters `g ∘ q` is `uᵏ`, and the `k` add up to `d`. -/
theorem exists_end_parametrisation [Nonempty Y] {q : Y → ℂ}
    (hqd : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω q) {S : Set ℂ} (hS : IsOpen S)
    (hcov : IsCoveringMapOn q S) {d : ℕ} (hd : ∀ z ∈ S, (q ⁻¹' {z}).encard = d) (g : ℂ ≃ ℂ)
    (hgS : g '' S = ring 0 1) (hg : ContinuousOn g S)
    (hg' : ∀ w ∈ ring 0 1, ContDiffAt ℂ ω g.symm w ∧ deriv g.symm w ≠ 0) :
    ∃ (m : ℕ) (k : Fin m → ℕ) (Φ : Fin m → ℂ → Y),
      (∀ a, 0 < k a) ∧ (∀ a, ∀ u ∈ ring 0 1, q (Φ a u) = g.symm (u ^ k a)) ∧
      (∀ a, ∀ u ∈ ring 0 1, IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (Φ a) u) ∧
      (∀ a, InjOn (Φ a) (ring 0 1)) ∧ (∀ a, ∀ W ⊆ ring 0 1, IsOpen W → IsOpen (Φ a '' W)) ∧
      Pairwise (Disjoint on fun a => Φ a '' ring 0 1) ∧
      ⋃ a, Φ a '' ring 0 1 = q ⁻¹' S ∧ ∑ a, k a = d := by
  classical
  have hgc : ContinuousOn g.symm (ring 0 1) := fun w hw =>
    (hg' w hw).1.continuousAt.continuousWithinAt
  have hcov' : IsCoveringMapOn (g ∘ q) (ring 0 1) :=
    hgS ▸ IsCoveringMapOn.equiv_comp hS hcov g hg (hgS ▸ isOpen_ring 0 1) (hgS ▸ hgc)
  have hmem : ∀ {w : ℂ}, w ∈ ring 0 1 → g.symm w ∈ S := fun {w} hw => by
    rw [← hgS] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    rwa [g.symm_apply_apply]
  have hfib : ∀ w, (g ∘ q) ⁻¹' {w} = q ⁻¹' {g.symm w} := fun w => by
    ext y
    simp [g.eq_symm_apply]
  obtain ⟨m, k, Φ, hk, hpΦ, hcΦ, hinj, hopen, hdisj, hU⟩ :=
    exists_power_parametrisation le_rfl zero_lt_one hcov' fun w hw => by
      rw [hfib]
      exact finite_of_encard_eq_coe (hd _ (hmem hw))
  have hdom : ∀ a, {u : ℂ | u ^ k a ∈ ring 0 1} = ring 0 1 := fun a =>
    ext fun u => pow_mem_ring_iff (hk a)
  simp only [hdom] at hcΦ hinj hopen hdisj hU
  have hpre : (g ∘ q) ⁻¹' ring 0 1 = q ⁻¹' S := by
    rw [← hgS, preimage_comp, g.preimage_image]
  have hqΦ : ∀ a, ∀ u ∈ ring 0 1, q (Φ a u) = g.symm (u ^ k a) := fun a u hu =>
    (g.eq_symm_apply).2 (hpΦ a u ((pow_mem_ring_iff (hk a)).2 hu))
  refine ⟨m, k, Φ, hk, hqΦ, fun a u hu => ?_, hinj,
    fun a W hW hWo => hopen a W hWo hW, hdisj, hU.trans hpre, ?_⟩
  · have hu' := (pow_mem_ring_iff (hk a)).2 hu
    have hu0 : u ≠ 0 := ne_zero_of_mem_ring le_rfl hu
    have hh : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (fun v => g.symm (v ^ k a)) u := by
      refine isLocalDiffeomorphAt_of_deriv_ne_zero ?_ ?_
      · filter_upwards [(isOpen_ring 0 1).mem_nhds hu] with v hv
        exact (hg' _ ((pow_mem_ring_iff (hk a)).2 hv)).1.comp v (contDiffAt_id.pow _)
      · have h1 : HasDerivAt (fun v => g.symm (v ^ k a))
            (deriv g.symm (u ^ k a) * (k a * u ^ (k a - 1))) u :=
          HasDerivAt.comp u (((hg' _ hu').1.differentiableAt (by simp)).hasDerivAt)
            (hasDerivAt_pow (k a) u)
        rw [h1.deriv]
        exact mul_ne_zero (hg' _ hu').2
          (mul_ne_zero (Nat.cast_ne_zero.2 (hk a).ne') (pow_ne_zero _ hu0))
    refine isLocalDiffeomorphAt_lift rfl (hqd _)
      ((hcΦ a).continuousAt ((isOpen_ring 0 1).mem_nhds hu)) ?_
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq hh ?_
    filter_upwards [(isOpen_ring 0 1).mem_nhds hu] with v hv using (hqΦ a v hv).symm
  -- the fibre over one point
  have h0 : (1 / 2 : ℂ) ∈ ring 0 1 := by norm_num [ring]
  have hroots : ∀ a (u : ℂ), u ^ k a = 1 / 2 → u ∈ ring 0 1 := fun a u hu =>
    (pow_mem_ring_iff (hk a)).1 (hu ▸ h0)
  have hfibre : q ⁻¹' {g.symm (1 / 2)} = ⋃ a, Φ a '' {u | u ^ k a = 1 / 2} := by
    ext y
    simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_image, mem_ofPred_eq]
    constructor
    · intro hy
      have hyS : y ∈ ⋃ a, Φ a '' ring 0 1 := by
        rw [hU, hpre, mem_preimage, hy]
        exact hmem h0
      obtain ⟨a, u, hu, rfl⟩ := by simpa only [mem_iUnion, mem_image] using hyS
      rw [hqΦ a u hu] at hy
      exact ⟨a, u, g.symm.injective hy, rfl⟩
    · rintro ⟨a, u, hu, rfl⟩
      rw [hqΦ a u (hroots a u hu), hu]
  have hsub : ∀ a, {u : ℂ | u ^ k a = 1 / 2} ⊆ ring 0 1 := hroots
  have hcard := hd _ (hmem h0)
  rw [hfibre, encard_iUnion_of_finite (s := fun a => Φ a '' {u : ℂ | u ^ k a = 1 / 2})
      (fun a b hab => ((hdisj hab).mono (image_mono (hsub a)) (image_mono (hsub b)))),
    finsum_eq_sum_of_fintype] at hcard
  rw [Finset.sum_congr rfl fun a _ => by
    rw [((hinj a).mono (hsub a)).encard_image, encard_pow_eq (hk a) (by norm_num)]] at hcard
  exact_mod_cast hcard

/-- The parameter of an end is a holomorphic bijection of the punctured unit disc onto it. -/
theorem exists_equiv_endSet {ι : Type*} (p : ι → ℂ) {ρ : ι → ℝ} (hρ : ∀ i, 0 < ρ i) {R : ℝ}
    (hR : 0 < R) (o : Option ι) :
    ∃ g : ℂ ≃ ℂ, ⇑g.symm = endValue p ρ R o ∧ g '' endSet p ρ R o = ring 0 1 ∧
      ContinuousOn g (endSet p ρ R o) ∧
      ∀ w ∈ ring 0 1, ContDiffAt ℂ ω g.symm w ∧ deriv g.symm w ≠ 0 := by
  have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  cases o with
  | none =>
    let g : ℂ ≃ ℂ :=
      { toFun := fun z => R / z
        invFun := fun w => R / w
        left_inv := fun z => by simp [div_div_cancel₀, hRC]
        right_inv := fun w => by simp [div_div_cancel₀, hRC] }
    have hval : ⇑g.symm = endValue p ρ R none := rfl
    refine ⟨g, hval, ?_, ?_, fun w hw => ?_⟩
    · rw [g.image_eq_preimage_symm]
      ext w
      rcases eq_or_ne w 0 with rfl | hw
      · simp [g, ring, endSet, hR.le]
      · have : 0 < ‖w‖ := norm_pos_iff.2 hw
        simp [g, ring, endSet, hw, abs_of_pos hR, lt_div_iff₀ this, mul_lt_iff_lt_one_right
          hR]
    · exact continuousOn_const.div continuousOn_id fun z hz h => by
        have h' : z = 0 := h
        simp [endSet, h'] at hz
        linarith
    · have hw0 := ne_zero_of_mem_ring le_rfl hw
      refine ⟨contDiffAt_const.div contDiffAt_id hw0, ?_⟩
      have h : HasDerivAt (fun v : ℂ => (R : ℂ) / v) _ w :=
        (hasDerivAt_const w (R : ℂ)).div (hasDerivAt_id w) hw0
      rw [show ⇑g.symm = fun v : ℂ => (R : ℂ) / v from rfl, h.deriv]
      simp [hw0, hRC]
  | some i =>
    have hρC : (ρ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hρ i).ne'
    let g : ℂ ≃ ℂ :=
      { toFun := fun z => (z - p i) / ρ i
        invFun := fun w => p i + ρ i * w
        left_inv := fun z => by field_simp; ring
        right_inv := fun w => by field_simp; ring }
    refine ⟨g, rfl, ?_, ?_, fun w _ => ?_⟩
    · rw [g.image_eq_preimage_symm]
      ext w
      simp [g, ring, endSet, dist_eq_norm, abs_of_pos (hρ i), hρC, and_comm,
        mul_lt_iff_lt_one_right (hρ i)]
    · exact (continuousOn_id.sub continuousOn_const).div_const _
    · refine ⟨contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id), ?_⟩
      have h : HasDerivAt (fun v : ℂ => p i + (ρ i : ℂ) * v) _ w :=
        ((hasDerivAt_id w).const_mul (ρ i : ℂ)).const_add (p i)
      rw [show ⇑g.symm = fun v : ℂ => p i + (ρ i : ℂ) * v from rfl, h.deriv]
      simpa using hρC

/-- **The completed covering.**  Let `q` be a covering with `d` sheets of the plane minus the
points `p i`, whose discs of radii `ρ i` are disjoint and lie in that of radius `R` round zero.
Its source is open in a compact Riemann surface with finitely many further points, each the
centre of a coordinate disc in which `q` is the parameter of an end at `uᵏ`; over each end lie
discs whose `k` add up to `d`. -/
theorem exists_compactCover {ι : Type*} [Finite ι] [DecidableEq ι] [RiemannSurface Y] [Nonempty Y]
    {q : Y → ℂ}
    (hqd : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω q) (p : ι → ℂ) (hrange : range q ⊆ (range p)ᶜ)
    (hcov : IsCoveringMapOn q (range p)ᶜ) {d : ℕ}
    (hd : ∀ z ∈ (range p)ᶜ, (q ⁻¹' {z}).encard = d) {ρ : ι → ℝ} (hρ : ∀ i, 0 < ρ i)
    (hdisj : Pairwise (Disjoint on fun i => ball (p i) (ρ i))) {R : ℝ} (hR : 0 < R)
    (hin : ∀ i, ‖p i‖ + ρ i ≤ R) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (_ : RiemannSurface X)
      (_ : CompactSpace X) (j : Y → X) (m : ℕ) (o : Fin m → Option ι) (k : Fin m → ℕ)
      (c : Fin m → OpenPartialHomeomorph X ℂ),
      IsOpenEmbedding j ∧ (∀ y, IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω j y) ∧ (∀ a, 0 < k a) ∧
      (∀ a, c a ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X ∧ (c a).target = ball 0 1) ∧
      Pairwise (Disjoint on fun a => (c a).source) ∧
      (∀ a, (c a).symm 0 ∉ range j) ∧ range j ∪ range (fun a => (c a).symm 0) = univ ∧
      (∀ a, ∀ u ∈ ring 0 1, ∃ y, j y = (c a).symm u ∧
        q y = endValue p ρ R (o a) (u ^ k a)) ∧
      (∀ e y, q y ∈ endSet p ρ R e → ∃ a, o a = e ∧ j y ∈ (c a).source) ∧
      ∀ e, ∑ a with o a = e, k a = d := by
  classical
  have := Fintype.ofFinite ι
  have hpne : ∀ e, endSet p ρ R e ⊆ (range p)ᶜ := by
    rintro (_ | i) z hz ⟨j, rfl⟩
    · exact absurd (hin j) (not_le.2 (lt_trans hz.out (lt_add_of_pos_right _ (hρ j))))
    · rcases eq_or_ne j i with rfl | hij
      · exact hz.2 rfl
      · exact disjoint_left.1 (hdisj hij) (mem_ball_self (hρ j)) hz.1
  have hend : ∀ e, IsOpen (endSet p ρ R e) := by
    rintro (_ | i)
    exacts [isOpen_lt continuous_const continuous_norm, isOpen_ball.sdiff isClosed_singleton]
  have hsep : Pairwise (Disjoint on endSet p ρ R) := by
    have key : ∀ i, Disjoint (endSet p ρ R (some i)) (endSet p ρ R none) := fun i =>
      disjoint_left.2 fun z hz hz' => by
        have := mem_ball.1 hz.1
        rw [dist_eq_norm] at this
        have hzR : R < ‖z‖ := hz'
        linarith [hin i, norm_sub_norm_le z (p i)]
    rintro (_ | i) (_ | j) hne
    exacts [absurd rfl hne, (key j).symm, key i,
      (hdisj fun h => hne (congrArg some h)).mono sdiff_subset sdiff_subset]
  choose g hgv hgS hgc hg' using exists_equiv_endSet p hρ hR
  choose m k Φ hk hqΦ hloc hinj hopen hpw hU hsum using fun e => exists_end_parametrisation hqd
    (hend e) (hcov.mono (hpne e)) (fun z hz => hd z (hpne e hz)) (g e) (hgS e) (hgc e) (hg' e)
  have hval : ∀ e a, ∀ u ∈ ring 0 1, q (Φ e a u) = endValue p ρ R e (u ^ k e a) :=
    fun e a u hu => (hqΦ e a u hu).trans (congrFun (hgv e) _)
  let σ := (Fintype.equivFin (Σ e, Fin (m e))).symm
  let Ψ : Fin (Fintype.card (Σ e, Fin (m e))) → ℂ → Y := fun a => Φ (σ a).1 (σ a).2
  have himg : ∀ e a, Φ e a '' ring 0 1 ⊆ q ⁻¹' endSet p ρ R e := fun e a =>
    (subset_iUnion (fun a => Φ e a '' ring 0 1) a).trans (hU e).subset
  have hΨdisj : Pairwise (Disjoint on fun a => Ψ a '' ring 0 1) := by
    intro a b hab
    have hne : σ a ≠ σ b := σ.injective.ne hab
    simp only [onFun, Ψ]
    generalize σ a = x at hne
    generalize σ b = y at hne
    obtain ⟨e, i⟩ := x
    obtain ⟨e', i'⟩ := y
    by_cases he : e = e'
    · subst he
      exact hpw e fun h => hne (congrArg (Sigma.mk e) h)
    · exact ((hsep he).preimage q).mono (himg e i) (himg e' i')
  -- the parts of the ends near their centres
  let T : Option ι → ℝ → Set ℂ := fun e r =>
    e.elim {z | R ≤ r * ‖z‖} fun i => closedBall (p i) (ρ i * r)
  have hTc : ∀ e r, IsClosed (T e r) := by
    rintro (_ | i) r
    exacts [isClosed_le continuous_const (continuous_const.mul continuous_norm),
      isClosed_closedBall]
  have hgnone : ∀ z, g none z = R / z := fun z => by
    rw [← (g none).eq_symm_apply, hgv]
    simp [endValue, div_div_cancel₀, hR.ne']
  have hgsome : ∀ i z, g (some i) z = (z - p i) / ρ i := fun i z => by
    have := (hρ i).ne'
    rw [← (g (some i)).eq_symm_apply, hgv]
    simp [endValue, mul_div_cancel₀, this]
  have hT : ∀ e r z, 0 < r → r < 1 → z ∉ range p →
      (z ∈ T e r ↔ z ∈ endSet p ρ R e ∧ ‖g e z‖ ≤ r) := by
    rintro (_ | i) r z hr hr1 hz
    · change R ≤ r * ‖z‖ ↔ R < ‖z‖ ∧ ‖g none z‖ ≤ r
      rcases eq_or_ne z 0 with rfl | h0
      · simp [hR.not_ge, hR.not_gt]
      have hz0 : 0 < ‖z‖ := norm_pos_iff.2 h0
      rw [hgnone, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, div_le_iff₀ hz0]
      exact ⟨fun h => ⟨by nlinarith, h⟩, fun h => h.2⟩
    · have hzp : z ≠ p i := fun h => hz ⟨i, h.symm⟩
      simp only [T, Option.elim, endSet, mem_closedBall, Set.mem_sdiff, mem_ball, mem_singleton_iff,
        dist_eq_norm, hgsome, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hρ i),
        div_le_iff₀' (hρ i)]
      exact ⟨fun h => ⟨⟨by nlinarith [hρ i], hzp⟩, h⟩, fun h => h.2⟩
  have hparam : ∀ a, ∀ u ∈ ring 0 1, g (σ a).1 (q (Ψ a u)) = u ^ k (σ a).1 (σ a).2 :=
    fun a u hu => by rw [show q (Ψ a u) = _ from hqΦ _ (σ a).2 u hu, Equiv.apply_symm_apply]
  have hcover : ∀ e y, q y ∈ endSet p ρ R e → ∃ a, (σ a).1 = e ∧ y ∈ Ψ a '' ring 0 1 := by
    intro e y hy
    obtain ⟨i, hi⟩ := mem_iUnion.1 ((hU e).symm.subset hy)
    exact ⟨σ.symm ⟨e, i⟩, by simp, by simp only [Ψ]; rw [σ.apply_symm_apply]; exact hi⟩
  have hqp : ∀ y, q y ∉ range p := fun y => hrange (mem_range_self y)
  have hpow : ∀ a, ((1 : ℝ) / 2) ^ k (σ a).1 (σ a).2 < 1 := fun a =>
    pow_lt_one₀ (by norm_num) (by norm_num) (hk _ _).ne'
  -- the inner parts of the ends are closed, what is left is compact
  have hclosed : ∀ a, IsClosed (Ψ a '' {u | 0 < ‖u‖ ∧ ‖u‖ ≤ 1 / 2}) := by
    intro a
    set r : ℝ := (1 / 2) ^ k (σ a).1 (σ a).2
    have he : Ψ a '' {u | 0 < ‖u‖ ∧ ‖u‖ ≤ 1 / 2} =
        q ⁻¹' T (σ a).1 r \ ⋃ b ∈ ({a}ᶜ : Set _), Ψ b '' ring 0 1 := by
      ext y
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hu' : u ∈ ring 0 1 := ⟨hu.1, hu.2.trans_lt (by norm_num)⟩
        refine ⟨(hT _ r _ (by positivity) (hpow a) (hqp _)).2
          ⟨himg _ _ (mem_image_of_mem _ hu'), ?_⟩, fun h => ?_⟩
        · rw [hparam a u hu', norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg u) hu.2 _
        · obtain ⟨b, hb, hb'⟩ := mem_iUnion₂.1 h
          exact disjoint_left.1 (hΨdisj hb) hb' (mem_image_of_mem _ hu')
      · rintro ⟨hy, hy'⟩
        obtain ⟨hye, hyr⟩ := (hT _ r _ (by positivity) (hpow a) (hqp _)).1 hy
        obtain ⟨b, -, hb⟩ := hcover _ y hye
        obtain rfl : b = a := by_contra fun h => hy' (mem_biUnion (x := b) h hb)
        obtain ⟨u, hu, rfl⟩ := hb
        rw [hparam b u hu, norm_pow] at hyr
        exact ⟨u, ⟨hu.1, le_of_pow_le_pow_left₀ (hk _ _).ne' (by norm_num) hyr⟩, rfl⟩
    rw [he]
    exact ((hTc _ _).preimage (continuous_iff_continuousAt.2 fun y =>
      (hqd y).contMDiffAt.continuousAt)).sdiff (isOpen_biUnion fun b _ => hopen _ _ _ subset_rfl
        (isOpen_ring _ _))
  set K : ℕ := Finset.univ.sup fun a => k (σ a).1 (σ a).2
  set t : ℝ := (1 / 2 : ℝ) ^ (K + 1)
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero _)
  set L : Set ℂ := closedBall 0 (R / t) \ ⋃ i, ball (p i) (ρ i * t)
  have hLc : IsCompact L :=
    (isCompact_closedBall _ _).diff (isOpen_iUnion fun _ => isOpen_ball)
  have hLp : L ⊆ (range p)ᶜ := by
    rintro z hz ⟨i, rfl⟩
    exact hz.2 (mem_iUnion.2 ⟨i, mem_ball_self (mul_pos (hρ i) ht0)⟩)
  have hrest : (⋃ a, Ψ a '' ring 0 (1 / 2))ᶜ ⊆ q ⁻¹' L := by
    intro y hy
    by_contra hL
    obtain ⟨e, he⟩ : ∃ e, q y ∈ T e t := by
      by_cases h : q y ∈ closedBall 0 (R / t)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 (not_not.1 fun h' => hL ⟨h, h'⟩)
        exact ⟨some i, ball_subset_closedBall hi⟩
      · rw [mem_closedBall, dist_zero_right, not_le, div_lt_iff₀ ht0] at h
        exact ⟨none, by simpa [T, mul_comm] using h.le⟩
    obtain ⟨hye, hyt⟩ := (hT e t _ ht0 ht1 (hqp y)).1 he
    obtain ⟨a, rfl, u, hu, rfl⟩ := hcover e y hye
    rw [hparam a u hu, norm_pow] at hyt
    refine hy (mem_iUnion.2 ⟨a, u, ⟨hu.1, ?_⟩, rfl⟩)
    refine lt_of_pow_lt_pow_left₀ (k (σ a).1 (σ a).2) (by norm_num) (hyt.trans_lt ?_)
    exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_of_le
      (Finset.le_sup (f := fun a => k (σ a).1 (σ a).2) (Finset.mem_univ a)))
  have hcpt : IsCompact (⋃ a, Ψ a '' ring 0 (1 / 2))ᶜ := by
    refine (isCompact_preimage_of_isCoveringMapOn (finite_range p).isClosed.isOpen_compl hcov hd
      hLc hLp).of_isClosed_subset ?_ hrest
    refine (isOpen_iUnion fun a => ?_).isClosed_compl
    exact hopen _ _ _ (fun u hu => ⟨hu.1, hu.2.trans (by norm_num)⟩) (isOpen_ring _ _)
  obtain ⟨X, tX, cX, rX, hX, j, c, hj, hjd, hc, hcd, hcj, hjc, hcr⟩ :=
    exists_capped (fun _ => 0) (fun _ => 1 / 2) (fun _ => le_rfl) (fun _ => by norm_num)
      (fun _ => by norm_num) Ψ (fun a => hloc _ _) (fun a => hinj _ _) hΨdisj hclosed hcpt
  refine ⟨X, tX, cX, rX, hX, j, _, fun a => (σ a).1, fun a => k (σ a).1 (σ a).2, c, hj, hjd,
    fun a => hk _ _, hc, hcd, fun a => hcr a 0 (by simp), ?_, fun a u hu =>
      ⟨Ψ a u, (hcj a u hu).symm, hval _ _ u hu⟩, fun e y hy => ?_, fun e => ?_⟩
  · refine eq_univ_of_forall fun x => ?_
    rcases (hjc ▸ mem_univ x : x ∈ range j ∪ ⋃ a, (c a).source) with h | h
    · exact Or.inl h
    obtain ⟨a, ha⟩ := mem_iUnion.1 h
    have hu := (hc a).2 ▸ (c a).map_source ha
    rcases eq_or_ne (c a x) 0 with h0 | h0
    · exact Or.inr ⟨a, by simp only [← h0, (c a).left_inv ha]⟩
    · refine Or.inl ⟨Ψ a (c a x), ?_⟩
      rw [← hcj a _ ⟨norm_pos_iff.2 h0, mem_ball_zero_iff.1 hu⟩, (c a).left_inv ha]
  · obtain ⟨a, ha, u, hu, rfl⟩ := hcover e y hy
    exact ⟨a, ha, hcj a u hu ▸ (c a).map_target ((hc a).2 ▸ mem_ball_zero_iff.2 hu.2)⟩
  · rw [Finset.sum_filter, Equiv.sum_comp σ fun x => if x.1 = e then k x.1 x.2 else 0,
      Fintype.sum_sigma, Finset.sum_eq_single e (fun e' _ h => by simp [h]) fun h =>
        absurd (Finset.mem_univ e) h]
    simpa using hsum e

end StableMappingClass.Moduli
