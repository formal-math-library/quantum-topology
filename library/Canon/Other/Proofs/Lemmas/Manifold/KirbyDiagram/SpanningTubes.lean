import Canon.Other.Proofs.Lemmas.Knot.GridLinking
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.SignatureNeighbourhood
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Topology.Separation.Hausdorff

/-!
# Tubes around the pushed spanning discs

A spanning disc has a normal field, so it extends to an embedding of a slightly larger disc times
an interval. In the coordinates this gives on the ball, with the radius as the fourth one, the
pushed disc is the zero set of the transverse coordinate `t` and of the gap
`max (‖z‖ - 1) (1 / 2 - r)`.

## Main definitions

* `Canon.DiscTube.thicken`: a disc moved along its normal field;
* `Canon.DiscTube.ballTube`: the coordinates on the ball;
* `Canon.DiscTube.domain`, `Canon.DiscTube.punctured`, `Canon.DiscTube.transverse`.

## Main results

* `Canon.Link.IsSpanningDiscs.eventually_isDiscTubes`
-/

noncomputable section

open Set Metric Filter Topology Matrix
open scoped ContDiff

namespace Canon

namespace DiscTube

/-- The cross product of the two partial derivatives of a disc. -/
def normal (Δ : ℂ → EuclideanSpace ℝ (Fin 3)) (z : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ((fderiv ℝ Δ z 1).ofLp ⨯₃ (fderiv ℝ Δ z Complex.I).ofLp)

/-- A disc moved along its normal field. -/
def thicken (Δ : ℂ → EuclideanSpace ℝ (Fin 3)) (p : ℂ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Δ p.1 + p.2 • normal Δ p.1

/-- The point of four-space at radius `r` over the thickened disc. -/
def ballTube (Δ : ℂ → EuclideanSpace ℝ (Fin 3)) (p : (ℂ × ℝ) × ℝ) : EuclideanSpace ℝ (Fin 4) :=
  p.2 • (toSphereThree (thicken Δ p.1)).1

/-- The gap from the corner `‖z‖ = 1`, `r = 1 / 2` of a pushed disc, which is zero on the disc
and on the annulus. -/
def gap (z : ℂ) (r : ℝ) : ℝ := max (‖z‖ - 1) (1 / 2 - r)

/-- The two transverse coordinates of a pushed disc. -/
def transverse : C((ℂ × ℝ) × ℝ, ℂ) :=
  ⟨fun p => (p.1.2 : ℂ) + (gap p.1.1 p.2 : ℂ) * Complex.I, by unfold gap; fun_prop⟩

/-- The coordinates within `δ` of a pushed disc, at all radii. -/
def domain (δ : ℝ) : Set ((ℂ × ℝ) × ℝ) := {p | |p.1.2| < δ ∧ |gap p.1.1 p.2| < δ}

/-- The coordinates within `δ` of a pushed disc in the open ball, off the disc. -/
def punctured (δ : ℝ) : Set ((ℂ × ℝ) × ℝ) := {p | p ∈ domain δ ∧ p.2 < 1 ∧ transverse p ≠ 0}

/-- The coordinates of a thickened disc of width `δ`, with its closure. -/
def slab (δ : ℝ) : Set (ℂ × ℝ) := {p | ‖p.1‖ ≤ 1 + δ ∧ |p.2| ≤ δ}

variable {Δ : ℂ → EuclideanSpace ℝ (Fin 3)} {δ : ℝ} {p : (ℂ × ℝ) × ℝ}

@[simp]
theorem transverse_eq_zero_iff : transverse p = 0 ↔ p.1.2 = 0 ∧ gap p.1.1 p.2 = 0 := by
  simp [transverse, Complex.ext_iff]

theorem isOpen_domain : IsOpen (domain δ) :=
  (isOpen_lt (f := fun p : (ℂ × ℝ) × ℝ => |p.1.2|) (by fun_prop) continuous_const).inter
    (isOpen_lt (f := fun p : (ℂ × ℝ) × ℝ => |gap p.1.1 p.2|) (by unfold gap; fun_prop)
      continuous_const)

theorem isOpen_punctured : IsOpen (punctured δ) :=
  isOpen_domain.inter ((isOpen_lt continuous_snd continuous_const).inter
    (isOpen_ne_fun transverse.continuous continuous_const))

theorem punctured_subset : punctured δ ⊆ domain δ := fun _ hp => hp.1

theorem lt_radius_of_mem (hp : p ∈ domain δ) : 1 / 2 - δ < p.2 := by
  linarith [(le_max_right _ _).trans_lt (abs_lt.1 hp.2).2]

theorem radius_pos_of_mem (hδ : δ < 1 / 4) (hp : p ∈ domain δ) : 0 < p.2 := by
  linarith [lt_radius_of_mem hp]

theorem mem_slab_of_mem (hp : p ∈ domain δ) : p.1 ∈ slab δ :=
  ⟨by linarith [(le_max_left _ _).trans_lt (abs_lt.1 hp.2).2], hp.1.le⟩

theorem norm_ballTube (Δ : ℂ → EuclideanSpace ℝ (Fin 3)) (hp : 0 ≤ p.2) :
    ‖ballTube Δ p‖ = p.2 := by
  rw [ballTube, norm_smul, mem_sphere_zero_iff_norm.1 (toSphereThree _).2, mul_one,
    Real.norm_of_nonneg hp]

@[simp]
theorem thicken_zero (Δ : ℂ → EuclideanSpace ℝ (Fin 3)) (z : ℂ) :
    thicken Δ (z, 0) = Δ z := by
  simp [thicken]

theorem contDiff_normal (h : ContDiff ℝ ∞ Δ) : ContDiff ℝ ∞ (normal Δ) := by
  have hd : ∀ (v : ℂ) (k : Fin 3), ContDiff ℝ ∞ fun z => (fderiv ℝ Δ z v).ofLp k := fun v k =>
    contDiff_euclidean.1 ((h.fderiv_right le_rfl).clm_apply contDiff_const) k
  rw [contDiff_euclidean]
  intro k
  simp only [normal, cross_apply]
  fin_cases k <;>
    exact ((hd _ _).mul (hd _ _)).sub ((hd _ _).mul (hd _ _))

theorem contDiff_thicken (h : ContDiff ℝ ∞ Δ) : ContDiff ℝ ∞ (thicken Δ) :=
  (h.comp contDiff_fst).add (contDiff_snd.smul ((contDiff_normal h).comp contDiff_fst))

theorem injective_fderiv_thicken_zero (h : ContDiff ℝ ∞ Δ) {z : ℂ}
    (hz : Function.Injective (fderiv ℝ Δ z)) :
    Function.Injective (fderiv ℝ (thicken Δ) (z, 0)) := by
  have h1 : HasFDerivAt (fun q : ℂ × ℝ => Δ q.1)
      ((fderiv ℝ Δ z).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) (z, 0) :=
    HasFDerivAt.comp (z, (0 : ℝ)) (h.differentiable (by simp) z).hasFDerivAt hasFDerivAt_fst
  have h2 := (hasFDerivAt_snd (p := ((z, (0 : ℝ)) : ℂ × ℝ))).smul
    (HasFDerivAt.comp (g := normal Δ) (f := Prod.fst) (z, (0 : ℝ))
      ((contDiff_normal h).differentiable (by simp) z).hasFDerivAt hasFDerivAt_fst)
  rw [show fderiv ℝ (thicken Δ) (z, 0) = _ from (h1.fun_add h2).fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  simp only [ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_fst', _root_.add_apply,
    Function.comp_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd',
    zero_smul, zero_add] at hv
  set u := (fderiv ℝ Δ z 1).ofLp
  set w := (fderiv ℝ Δ z Complex.I).ofLp
  have hdv : (fderiv ℝ Δ z v.1).ofLp = v.1.re • u + v.1.im • w := by
    conv_lhs => rw [show v.1 = v.1.re • (1 : ℂ) + v.1.im • Complex.I by
      apply Complex.ext <;> simp]
    rw [map_add, map_smul, map_smul]
    rfl
  have hn : u ⨯₃ w ≠ 0 := crossProduct_ne_zero_iff_linearIndependent.2 <| by
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have := hz (a₁ := a • (1 : ℂ) + b • Complex.I) (a₂ := 0) (by
      rw [map_zero, map_add, map_smul, map_smul]
      ext k
      exact congrFun hab k)
    exact ⟨by simpa using congrArg Complex.re this, by simpa using congrArg Complex.im this⟩
  have e : v.1.re • u + v.1.im • w + v.2 • (u ⨯₃ w) = 0 := by
    rw [← hdv]
    simpa [normal, u, w] using congrArg WithLp.ofLp hv
  have hs : v.2 = 0 := by
    have := congrArg (fun x => (u ⨯₃ w) ⬝ᵥ x) e
    simp only [dotProduct_add, dotProduct_smul, dotProduct_zero, smul_eq_mul] at this
    rw [dotProduct_comm _ u, dotProduct_comm _ w, dot_self_cross, dot_cross_self, mul_zero,
      mul_zero, zero_add, zero_add] at this
    exact (mul_eq_zero.1 this).resolve_right fun h0 => hn (dotProduct_self_eq_zero.1 h0)
  have h1 : v.1 = 0 := hz (by rw [map_zero]; simpa [hs] using hv)
  exact Prod.ext h1 hs

theorem exists_hasStrictFDerivAt_thicken (h : ContDiff ℝ ∞ Δ) {q : ℂ × ℝ}
    (hq : Function.Injective (fderiv ℝ (thicken Δ) q)) :
    ∃ L : (ℂ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      HasStrictFDerivAt (thicken Δ) (L : (ℂ × ℝ) →L[ℝ] _) q := by
  let L := (LinearEquiv.ofBijective (fderiv ℝ (thicken Δ) q).toLinearMap
    ⟨hq, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)
      (f := (fderiv ℝ (thicken Δ) q).toLinearMap)).1 hq⟩).toContinuousLinearEquiv
  exact ⟨L, (contDiff_thicken h).contDiffAt.hasStrictFDerivAt (by simp)⟩

end DiscTube

open DiscTube

namespace Link

variable {L : Link} {S : Finset (Fin L.numComponents)}
  {Δ : Fin L.numComponents → ℂ → EuclideanSpace ℝ (Fin 3)}

/-- Tubes of width `δ` around the pushed discs: disjoint coordinates in the ball whose transverse
ones vanish exactly at the pushed discs, over boundary tubes which meet no other component and
their own only in the circle. -/
structure IsDiscTubes (L : Link) (S : Finset (Fin L.numComponents))
    (Δ : Fin L.numComponents → ℂ → EuclideanSpace ℝ (Fin 3)) (δ : ℝ) : Prop where
  pos : 0 < δ
  lt : δ < 1 / 4
  smooth : ∀ i ∈ S, ContDiff ℝ ∞ (thicken (Δ i))
  immersive : ∀ i ∈ S, ∀ p : ℂ × ℝ, ‖p.1‖ ≤ 1 + δ → |p.2| ≤ δ →
    Function.Injective (fderiv ℝ (thicken (Δ i)) p)
  eq_imp : ∀ i ∈ S, ∀ j ∈ S, ∀ p q : ℂ × ℝ, ‖p.1‖ ≤ 1 + δ → |p.2| ≤ δ → ‖q.1‖ ≤ 1 + δ →
    |q.2| ≤ δ → thicken (Δ i) p = thicken (Δ j) q → i = j ∧ p = q
  notMem_curve : ∀ i ∈ S, ∀ p : ℂ × ℝ, |‖p.1‖ - 1| ≤ δ → |p.2| ≤ δ → ∀ l,
    thicken (Δ i) p ∈ range (L.curve l) → l = i ∧ ‖p.1‖ = 1 ∧ p.2 = 0

/-- A closed set off the boundary of a disc is off the thin tubes over it. -/
theorem IsSpanningDiscs.eventually_thicken_notMem (h : L.IsSpanningDiscs S Δ) {i} (hi : i ∈ S)
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsClosed C) (hiC : Disjoint (range (L.curve i)) C) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ),
      ∀ q : ℂ × ℝ, |‖q.1‖ - 1| ≤ d → |q.2| ≤ d → thicken (Δ i) q ∉ C := by
  have hA : IsOpen (thicken (Δ i) ⁻¹' C)ᶜ :=
    (hC.preimage (contDiff_thicken (h.smooth i hi)).continuous).isOpen_compl
  have hSA : sphere (0 : ℂ) 1 ×ˢ ({0} : Set ℝ) ⊆ (thicken (Δ i) ⁻¹' C)ᶜ := by
    rintro ⟨z, t⟩ ⟨hz, rfl⟩
    rw [mem_compl_iff, mem_preimage, thicken_zero]
    exact disjoint_left.1 hiC ((h.boundary i hi).subset (mem_image_of_mem (Δ i) hz))
  obtain ⟨d₀, hd₀, hd₀A⟩ := ((isCompact_sphere (0 : ℂ) 1).prod
    (isCompact_singleton (x := (0 : ℝ)))).exists_cthickening_subset_open hA hSA
  filter_upwards [Ioo_mem_nhdsGT (lt_min hd₀ (show (0 : ℝ) < 1 / 2 by norm_num))] with d hd q hq hq'
  obtain ⟨hd1, hd2⟩ := lt_min_iff.1 hd.2
  have hn : ‖q.1‖ ≠ 0 := by have := (abs_le.1 hq).1; linarith
  refine hd₀A (Metric.mem_cthickening_of_dist_le q (‖q.1‖⁻¹ • q.1, 0) _ _
    ⟨mem_sphere_zero_iff_norm.2 ?_, rfl⟩ ?_)
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  · rw [Prod.dist_eq]
    refine max_le ?_ (by simpa [Real.dist_eq] using hq'.trans hd1.le)
    rw [dist_eq_norm, show q.1 - ‖q.1‖⁻¹ • q.1 = (1 - ‖q.1‖⁻¹) • q.1 by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs]
    conv_lhs => arg 2; rw [← abs_norm]
    rw [← abs_mul, sub_mul, inv_mul_cancel₀ hn, one_mul]
    exact hq.trans hd1.le

/-- Spanning discs have tubes of every small width. -/
theorem IsSpanningDiscs.eventually_isDiscTubes (h : L.IsSpanningDiscs S Δ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), L.IsDiscTubes S Δ δ := by
  classical
  let X := ({i // i ∈ S} : Type) × (ℂ × ℝ)
  let f : X → EuclideanSpace ℝ (Fin 3) := fun x => thicken (Δ x.1) x.2
  let K : Set X := univ ×ˢ (closedBall (0 : ℂ) 1 ×ˢ {(0 : ℝ)})
  have hK : IsCompact K :=
    isCompact_univ.prod ((isCompact_closedBall _ _).prod isCompact_singleton)
  have hsm : ∀ i ∈ S, ContDiff ℝ ∞ (thicken (Δ i)) := fun i hi => contDiff_thicken (h.smooth i hi)
  have hfc : Continuous f := continuous_prod_of_discrete_left.2 fun i => (hsm i.1 i.2).continuous
  have hinj : InjOn f K := by
    rintro ⟨i, z, t⟩ ⟨-, hz, rfl⟩ ⟨j, w, u⟩ ⟨-, hw, rfl⟩ e
    obtain ⟨e1, rfl⟩ := h.eq_imp i.1 i.2 j.1 j.2 z hz w hw (by simpa [f] using e)
    obtain rfl := Subtype.ext e1
    rfl
  have hloc : ∀ x ∈ K, ∃ U ∈ 𝓝 x, InjOn f U := by
    rintro ⟨i, z, t⟩ ⟨-, hz, rfl⟩
    obtain ⟨e, he⟩ := exists_hasStrictFDerivAt_thicken (h.smooth i.1 i.2)
      (injective_fderiv_thicken_zero (h.smooth i.1 i.2) (h.immersive i.1 i.2 z hz))
    refine ⟨{i} ×ˢ (he.toOpenPartialHomeomorph _).source,
      ((isOpen_discrete _).prod (he.toOpenPartialHomeomorph _).open_source).mem_nhds
        ⟨rfl, he.mem_toOpenPartialHomeomorph_source⟩, ?_⟩
    rintro ⟨a, x⟩ ⟨rfl, hx⟩ ⟨b, y⟩ ⟨rfl, hy⟩ e'
    exact Prod.ext rfl ((he.toOpenPartialHomeomorph _).injOn hx hy
      (by simpa [f, he.toOpenPartialHomeomorph_coe] using e'))
  obtain ⟨O, hO, hKO, hOinj⟩ := hinj.exists_isOpen_superset hK (fun x _ => hfc.continuousAt) hloc
  have key : ∀ i : {i // i ∈ S}, ∀ᶠ d in 𝓝[>] (0 : ℝ),
      (∀ q ∈ slab d, ((i, q) : X) ∈ O ∧ Function.Injective (fderiv ℝ (thicken (Δ i.1)) q)) ∧
      ∀ q : ℂ × ℝ, |‖q.1‖ - 1| ≤ d → |q.2| ≤ d → ∀ l, l ≠ i.1 →
        thicken (Δ i.1) q ∉ range (L.curve l) := by
    intro i
    let U : Set (ℂ × ℝ) := (fun q => ((i, q) : X)) ⁻¹' O ∩
      {q | Function.Injective (fderiv ℝ (thicken (Δ i.1)) q)}
    have hU : IsOpen U := (hO.preimage (by fun_prop)).inter
      (ContinuousLinearMap.isOpen_injective.preimage ((hsm i.1 i.2).continuous_fderiv (by simp)))
    have hKU : closedBall (0 : ℂ) 1 ×ˢ ({0} : Set ℝ) ⊆ U := by
      rintro ⟨z, t⟩ ⟨hz, rfl⟩
      exact ⟨hKO ⟨trivial, hz, rfl⟩,
        injective_fderiv_thicken_zero (h.smooth i.1 i.2) (h.immersive i.1 i.2 z hz)⟩
    have hA : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ l, l ≠ i.1 → ∀ q : ℂ × ℝ, |‖q.1‖ - 1| ≤ d → |q.2| ≤ d →
        thicken (Δ i.1) q ∉ range (L.curve l) := eventually_all.2 fun l => by
      by_cases hl : l = i.1
      · exact .of_forall fun _ hl' => absurd hl hl'
      refine (h.eventually_thicken_notMem i.2 ((L.periodic l).compact_of_continuous one_ne_zero
        (L.smooth l).continuous).isClosed (disjoint_left.2 ?_)).mono fun _ hd _ => hd
      rintro _ ⟨t, rfl⟩ ⟨t', e⟩
      exact hl (L.eq_imp l i.1 t' t e).1
    obtain ⟨d₁, hd₁, hd₁U⟩ := ((isCompact_closedBall (0 : ℂ) 1).prod
      (isCompact_singleton (x := (0 : ℝ)))).exists_cthickening_subset_open hU hKU
    filter_upwards [hA, Ioo_mem_nhdsGT hd₁] with d hdA hd
    refine ⟨fun q hq => hd₁U ?_, fun q hq hq' l hl => hdA l hl q hq hq'⟩
    · have hm : (0 : ℝ) < max 1 ‖q.1‖ := lt_max_of_lt_left one_pos
      refine Metric.mem_cthickening_of_dist_le q ((max 1 ‖q.1‖)⁻¹ • q.1, 0) _ _
        ⟨mem_closedBall_zero_iff.2 ?_, rfl⟩ ?_
      · rw [norm_smul, norm_inv, Real.norm_of_nonneg hm.le, inv_mul_le_iff₀ hm, mul_one]
        exact le_max_right _ _
      · rw [Prod.dist_eq]
        refine max_le ?_ (by simpa [Real.dist_eq] using hq.2.trans hd.2.le)
        rw [dist_eq_norm,
          show q.1 - (max 1 ‖q.1‖)⁻¹ • q.1 = (1 - (max 1 ‖q.1‖)⁻¹) • q.1 by
            rw [sub_smul, one_smul], norm_smul,
          Real.norm_of_nonneg (sub_nonneg.2 (inv_le_one_of_one_le₀ (le_max_left _ _)))]
        rcases le_total ‖q.1‖ 1 with h1 | h1
        · simp [max_eq_left h1, hd₁.le]
        · rw [max_eq_right h1, sub_mul, inv_mul_cancel₀ (by linarith), one_mul]
          linarith [hq.1, hd.2]
  filter_upwards [eventually_all.2 key, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)]
    with δ hδ hδ'
  obtain ⟨hδ0, hδ4⟩ := hδ'
  refine ⟨hδ0, hδ4, hsm, fun i hi q h1 h2 => ((hδ ⟨i, hi⟩).1 q ⟨h1, h2⟩).2,
    fun i hi j hj p q hp hp' hq hq' e => ?_, fun i hi p hp hp' l hl => ?_⟩
  · have := hOinj ((hδ ⟨i, hi⟩).1 p ⟨hp, hp'⟩).1 ((hδ ⟨j, hj⟩).1 q ⟨hq, hq'⟩).1 e
    exact ⟨congrArg (fun x : X => x.1.1) this, congrArg Prod.snd this⟩
  · obtain rfl : l = i := by_contra fun hne => (hδ ⟨i, hi⟩).2 p hp hp' l hne hl
    obtain ⟨z, hz, ez⟩ := (h.boundary l hi).ge hl
    have hpO := ((hδ ⟨l, hi⟩).1 p ⟨by linarith [(abs_le.1 hp).2], hp'⟩).1
    have hzO := ((hδ ⟨l, hi⟩).1 (z, 0)
      ⟨by simp only [mem_sphere_zero_iff_norm.1 hz]; linarith, by simpa using hδ0.le⟩).1
    have := hOinj hpO hzO (ez.symm.trans (thicken_zero _ _).symm)
    obtain rfl : p = (z, 0) := congrArg Prod.snd this
    exact ⟨rfl, mem_sphere_zero_iff_norm.1 hz, rfl⟩

variable {δ : ℝ}

theorem IsDiscTubes.ballTube_eq_imp (h : L.IsDiscTubes S Δ δ) {i j} (hi : i ∈ S) (hj : j ∈ S)
    {p q : (ℂ × ℝ) × ℝ} (hp : p ∈ domain δ) (hq : q ∈ domain δ)
    (e : ballTube (Δ i) p = ballTube (Δ j) q) : i = j ∧ p = q := by
  have h0 := radius_pos_of_mem h.lt hp
  have hr : p.2 = q.2 := by
    have := congrArg norm e
    rwa [norm_ballTube _ h0.le, norm_ballTube _ (radius_pos_of_mem h.lt hq).le] at this
  simp only [ballTube, ← hr] at e
  obtain ⟨e1, e2⟩ := h.eq_imp i hi j hj p.1 q.1 (mem_slab_of_mem hp).1 (mem_slab_of_mem hp).2
    (mem_slab_of_mem hq).1 (mem_slab_of_mem hq).2
    (toSphereThree_injective (Subtype.ext (smul_right_injective _ h0.ne' e)))
  exact ⟨e1, Prod.ext e2 hr⟩

/-- The coordinates of a tube are an open embedding. -/
theorem IsDiscTubes.isOpenEmbedding_ballTube (hd : L.IsSpanningDiscs S Δ)
    (h : L.IsDiscTubes S Δ δ) {i} (hi : i ∈ S) :
    IsOpenEmbedding ((domain δ).domRestrict (ballTube (Δ i))) := by
  have hT := (h.smooth i hi).continuous
  let g : (ℂ × ℝ) × ℝ → SphereThree × ℝ := Prod.map (toSphereThree ∘ thicken (Δ i)) id
  let P : SphereThree × Ioi (0 : ℝ) → EuclideanSpace ℝ (Fin 4) :=
    Subtype.val ∘ (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 4))).symm
  have hP : IsOpenMap P :=
    isOpen_compl_singleton.isOpenMap_subtype_val.comp (Homeomorph.isOpenMap _)
  have hPv : ∀ x, P x = (x.2 : ℝ) • (x.1 : EuclideanSpace ℝ (Fin 4)) := fun x => by
    simp [P, homeomorphUnitSphereProd, homeomorphSphereProd]
  have hmap : ∀ W ⊆ domain δ, IsOpen W → IsOpen (ballTube (Δ i) '' W) := fun W hW hWo => by
    have hg : IsOpen (g '' W) := by
      refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨e, he⟩ := exists_hasStrictFDerivAt_thicken (hd.smooth i hi)
        (h.immersive i hi p.1 (mem_slab_of_mem (hW hp)).1 (mem_slab_of_mem (hW hp)).2)
      rw [nhds_prod_eq (x := (g p).1) (y := (g p).2)]
      refine (?_ : _ ≤ map g (𝓝 p)) (image_mem_map (hWo.mem_nhds hp))
      show 𝓝 (toSphereThree (thicken (Δ i) p.1)) ×ˢ 𝓝 p.2 ≤
        map (Prod.map (toSphereThree ∘ thicken (Δ i)) id) (𝓝 (p.1, p.2))
      rw [nhds_prod_eq (x := p.1) (y := p.2), ← prod_map_map_eq', Filter.map_id, ← Filter.map_map,
        he.map_nhds_eq_of_equiv, isOpenEmbedding_toSphereThree.map_nhds_eq]
    let v : SphereThree × Ioi (0 : ℝ) → SphereThree × ℝ := fun x => (x.1, x.2.1)
    have hpre : IsOpen (P '' (v ⁻¹' (g '' W))) :=
      hP _ (hg.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
    convert hpre using 1
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(toSphereThree (thicken (Δ i) p.1), ⟨p.2, radius_pos_of_mem h.lt (hW hp)⟩),
        ⟨p, hp, rfl⟩, hPv _⟩
    · rintro ⟨y, ⟨p, hp, e⟩, rfl⟩
      refine ⟨p, hp, ?_⟩
      rw [hPv, ← show (g p).2 = y.2.1 from congrArg Prod.snd e,
        ← show (g p).1 = y.1 from congrArg Prod.fst e]
      rfl
  refine .of_continuous_injective_isOpenMap
    ((continuous_snd.smul ((continuous_subtype_val.comp continuous_toSphereThree).comp
      (hT.comp continuous_fst))).comp continuous_subtype_val) ?_ fun W hW => ?_
  · rintro ⟨p, hp⟩ ⟨q, hq⟩ e
    replace e : ballTube (Δ i) p = ballTube (Δ i) q := e
    exact Subtype.ext (ballTube_eq_imp h hi hi hp hq e).2
  · rw [show (domain δ).domRestrict (ballTube (Δ i)) '' W =
      ballTube (Δ i) '' (Subtype.val '' W) from (image_comp _ _ _)]
    exact hmap _ (Subtype.coe_image_subset _ _) (isOpen_domain.isOpenMap_subtype_val W hW)

/-- In its tube a pushed disc is the zero set of the transverse coordinates. -/
theorem IsDiscTubes.mem_pushedDiscs_iff (hd : L.IsSpanningDiscs S Δ) (h : L.IsDiscTubes S Δ δ)
    {i} (hi : i ∈ S) {p : (ℂ × ℝ) × ℝ} (hp : p ∈ domain δ) (hp1 : p.2 ≤ 1) :
    ballTube (Δ i) p ∈ L.pushedDiscs S Δ ↔ transverse p = 0 := by
  have h0 := radius_pos_of_mem h.lt hp
  rw [transverse_eq_zero_iff]
  constructor
  · have key : ∀ j ∈ S, ∀ z ∈ closedBall (0 : ℂ) 1, ∀ s : ℝ, 0 < s →
        ballTube (Δ i) p = s • (toSphereThree (Δ j z)).1 → p.2 = s ∧ p.1 = (z, 0) := by
      intro j hj z hz s hs e
      have hr : p.2 = s := by
        have := congrArg norm e
        rwa [norm_ballTube _ h0.le, norm_smul, mem_sphere_zero_iff_norm.1 (toSphereThree _).2,
          mul_one, Real.norm_of_nonneg hs.le] at this
      subst hr
      refine ⟨rfl, (h.eq_imp i hi j hj p.1 (z, 0) (mem_slab_of_mem hp).1 (mem_slab_of_mem hp).2
        (by linarith [mem_closedBall_zero_iff.1 hz, h.pos]) (by simpa using h.pos.le) ?_).2⟩
      rw [thicken_zero]
      exact toSphereThree_injective (Subtype.ext (smul_right_injective _ hs.ne' e))
    rintro (⟨j, hj, t, s, hs, e⟩ | ⟨j, hj, z, hz, e⟩)
    · obtain ⟨z, hz, ez⟩ := (hd.boundary j hj).ge (mem_range_self t)
      rw [← ez] at e
      obtain ⟨hr, hpz⟩ := key j hj z (sphere_subset_closedBall hz) s (by linarith [hs.1]) e
      rw [hpz]
      exact ⟨rfl, by simp [gap, mem_sphere_zero_iff_norm.1 hz, hr]; linarith [hs.1]⟩
    · obtain ⟨hr, hpz⟩ := key j hj z hz _ (by norm_num) e
      rw [hpz]
      exact ⟨rfl, by simp [gap, hr, mem_closedBall_zero_iff.1 hz]⟩
  · rintro ⟨ht, hg⟩
    have hb : ballTube (Δ i) p = p.2 • (toSphereThree (Δ i p.1.1)).1 := by
      rw [ballTube, ← Prod.mk.eta (p := p.1), ht, thicken_zero]
    have h1 : ‖p.1.1‖ - 1 ≤ 0 := (le_max_left _ _).trans hg.le
    have h2 : 1 / 2 - p.2 ≤ 0 := (le_max_right _ _).trans hg.le
    rcases h1.eq_or_lt with h1' | h1'
    · obtain ⟨t, et⟩ := (hd.boundary i hi).le
        (mem_image_of_mem (Δ i) (mem_sphere_zero_iff_norm.2 (by linarith : ‖p.1.1‖ = 1)))
      exact Or.inl ⟨i, hi, t, p.2, ⟨by linarith, hp1⟩, by rw [et, hb]⟩
    · have hr : p.2 = 1 / 2 := by
        rw [gap] at hg
        rcases max_choice (‖p.1.1‖ - 1) (1 / 2 - p.2) with e | e <;> rw [e] at hg <;> linarith
      exact Or.inr ⟨i, hi, p.1.1, mem_closedBall_zero_iff.2 (by linarith), by rw [hb, hr]⟩

/-- The pushed discs lie in their tubes. -/
theorem IsDiscTubes.pushedDiscs_subset (hd : L.IsSpanningDiscs S Δ) (h : L.IsDiscTubes S Δ δ) :
    L.pushedDiscs S Δ ⊆ ⋃ i ∈ S, ballTube (Δ i) '' domain δ := by
  intro x hx
  have key : ∀ i ∈ S, ∀ z : ℂ, ∀ r : ℝ, gap z r = 0 → x = r • (toSphereThree (Δ i z)).1 →
      x ∈ ⋃ i ∈ S, ballTube (Δ i) '' domain δ := fun i hi z r hg e =>
    mem_iUnion₂.2 ⟨i, hi, ((z, 0), r), ⟨by simpa using h.pos, by simp [hg, h.pos]⟩,
      by rw [ballTube, thicken_zero, e]⟩
  rcases hx with ⟨i, hi, t, s, hs, e⟩ | ⟨i, hi, z, hz, e⟩
  · obtain ⟨z, hz, ez⟩ := (hd.boundary i hi).ge (mem_range_self t)
    exact key i hi z s (by simp [gap, mem_sphere_zero_iff_norm.1 hz]; linarith [hs.1])
      (by rw [ez, e])
  · exact key i hi z _ (by simp [gap, mem_closedBall_zero_iff.1 hz]) e

/-- A dotted component moved a little along the normal field of its disc is a smooth loop off the
link, linking each component as the component does, and itself not at all. -/
theorem IsDiscTubes.exists_parallel (hd : L.IsSpanningDiscs S Δ) (h : L.IsDiscTubes S Δ δ)
    {i} (hi : i ∈ S) {t : ℝ} (ht : t ≠ 0) (htδ : |t| ≤ δ) :
    ∃ c : ℝ → ℂ, Continuous c ∧ Function.Periodic c 1 ∧ (∀ s, ‖c s‖ = 1) ∧
      (∀ s, thicken (Δ i) (c s, 0) = L.curve i s) ∧
      ∃ hl : ∀ l, AreDisjointLoops (fun s => thicken (Δ i) (c s, t)) (L.curve l),
        Canon.linkingNumber (hl i) = 0 ∧ ∀ l (hne : AreDisjointLoops (L.curve i) (L.curve l)),
          l ≠ i → Canon.linkingNumber (hl l) = Canon.linkingNumber hne := by
  classical
  let U : Set (ℂ × ℝ) := {p | ‖p.1‖ < 1 + δ ∧ |p.2| < δ}
  have hU : IsOpen U :=
    (isOpen_lt (f := fun p : ℂ × ℝ => ‖p.1‖) (by fun_prop) continuous_const).inter
      (isOpen_lt (f := fun p : ℂ × ℝ => |p.2|) (by fun_prop) continuous_const)
  have hinj : InjOn (thicken (Δ i)) U := fun p hp q hq e =>
    (h.eq_imp i hi i hi p q hp.1.le hp.2.le hq.1.le hq.2.le e).2
  have hsd : ∀ p ∈ U, ∃ e : (ℂ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      HasStrictFDerivAt (thicken (Δ i)) (e : (ℂ × ℝ) →L[ℝ] _) p := fun p hp =>
    exists_hasStrictFDerivAt_thicken (hd.smooth i hi) (h.immersive i hi p hp.1.le hp.2.le)
  have hopen : IsOpenMap (U.domRestrict (thicken (Δ i))) := fun W hW => by
    rw [show U.domRestrict (thicken (Δ i)) '' W = thicken (Δ i) '' (Subtype.val '' W) from
      image_comp _ _ _]
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨e, he⟩ := hsd p (Subtype.coe_image_subset _ _ hp)
    rw [← he.map_nhds_eq_of_equiv]
    exact image_mem_map ((hU.isOpenMap_subtype_val W hW).mem_nhds hp)
  let T : OpenPartialHomeomorph (ℂ × ℝ) (EuclideanSpace ℝ (Fin 3)) :=
    .ofContinuousOpenRestrict (hinj.toPartialEquiv _ U) (h.smooth i hi).continuous.continuousOn
      hopen hU
  have hz : ∀ s, ∃ z : ℂ, ‖z‖ = 1 ∧ thicken (Δ i) (z, 0) = L.curve i s := fun s => by
    obtain ⟨z, hz, ez⟩ := (hd.boundary i hi).ge (mem_range_self s)
    exact ⟨z, mem_sphere_zero_iff_norm.1 hz, (thicken_zero _ _).trans ez⟩
  let c : ℝ → ℂ := fun s => (T.symm (L.curve i s)).1
  have hsymm : ∀ s, (T.symm (L.curve i s) = (c s, 0)) ∧ ‖c s‖ = 1 ∧
      thicken (Δ i) (c s, 0) = L.curve i s := fun s => by
    obtain ⟨z, hz1, hz2⟩ := hz s
    have hzU : ((z, 0) : ℂ × ℝ) ∈ T.source := ⟨by simp [hz1, h.pos], by simpa using h.pos⟩
    have e : T.symm (L.curve i s) = (z, 0) := by
      rw [← hz2]
      exact T.left_inv hzU
    simp only [c, e, hz1, hz2, and_self]
  have hc : ContDiff ℝ ∞ c := contDiff_iff_contDiffAt.2 fun s => by
    obtain ⟨e, he⟩ := hsd (c s, 0) ⟨by simp [(hsymm s).2.1, h.pos], by simpa using h.pos⟩
    have hT : L.curve i s ∈ T.target := ⟨(c s, 0), ⟨by simp [(hsymm s).2.1, h.pos],
      by simpa using h.pos⟩, (hsymm s).2.2⟩
    refine contDiff_fst.contDiffAt.comp s ((T.contDiffAt_symm (f₀' := e) hT ?_ ?_).comp s
      (L.smooth i).contDiffAt)
    · rw [(hsymm s).1]; exact he.hasFDerivAt
    · rw [(hsymm s).1]; exact (h.smooth i hi).contDiffAt
  have hcp : Function.Periodic c 1 := fun s => by simp only [c, L.periodic i s]
  let γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun u s => thicken (Δ i) (c s, u)
  have hγ : ∀ u, |u| ≤ δ → ∀ l, (l = i → u ≠ 0) → AreDisjointLoops (γ u) (L.curve l) :=
    fun u hu l hl => ⟨((h.smooth i hi).comp (hc.prodMk (contDiff_const (c := u)))).of_le (by simp),
      (L.smooth l).of_le (by simp), fun s => by simp only [γ, hcp s], L.periodic l,
      fun s s' e => by
        obtain ⟨e1, -, e3⟩ := h.notMem_curve i hi (c s, u)
          (by simp [(hsymm s).2.1, h.pos.le]) hu l ⟨s', e.symm⟩
        exact hl e1 e3⟩
  refine ⟨c, hc.continuous, hcp, fun s => (hsymm s).2.1, fun s => (hsymm s).2.2,
    fun l => hγ t htδ l fun _ => ht, ?_, fun l hne hl => ?_⟩
  · have hdisc : ∀ (u : unitInterval) (s s' : ℝ),
        L.curve i s' ≠ thicken (Δ i) ((u : ℝ) • c s, t) := fun u s s' e => by
      obtain ⟨z, hz1, hz2⟩ := hz s'
      have := (h.eq_imp i hi i hi (z, 0) ((u : ℝ) • c s, t) (by simp [hz1, h.pos.le])
        (by simpa using h.pos.le) (by
          rw [norm_smul, (hsymm s).2.1, mul_one, Real.norm_of_nonneg u.2.1]
          linarith [u.2.2, h.pos]) htδ (hz2.trans e)).2
      exact ht (congrArg Prod.snd this).symm
    let clamp : ℝ → ℝ := fun u => max 0 (min 1 u)
    have hcl : ∀ u, clamp u ∈ unitInterval := fun u =>
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have h' : AreDisjointLoops (L.curve i) (fun _ => thicken (Δ i) (0, t)) :=
      ⟨(L.smooth i).of_le (by simp), contDiff_const, L.periodic i, fun _ => rfl,
        fun s' s e => hdisc 0 s s' (by simpa using e)⟩
    rw [← linkingNumber_comm, ← GridPolygon.linkingNumber_eq_of_deformation h' _
      (H := fun u s => thicken (Δ i) (clamp u • c s, t))
      ((h.smooth i hi).continuous.comp (by fun_prop)) (fun u => by simp [← hcp 0])
      (fun s => by simp [clamp]) (fun s => by simp [clamp])
      fun u s s' => hdisc ⟨_, hcl u⟩ s s']
    simp [Canon.linkingNumber, gaussLinkingIntegral, Matrix.det_fin_three]
  · let clamp : ℝ → ℝ := fun u => max 0 (min 1 u)
    have hcl : ∀ u, |clamp u * t| ≤ δ := fun u => by
      rw [abs_mul, abs_of_nonneg (le_max_left _ _)]
      exact (mul_le_of_le_one_left (abs_nonneg t) (max_le zero_le_one (min_le_left _ _))).trans htδ
    rw [← linkingNumber_comm, ← linkingNumber_comm hne]
    exact (GridPolygon.linkingNumber_eq_of_deformation _ _ (H := fun u s => γ (clamp u * t) s)
      ((h.smooth i hi).continuous.comp (by fun_prop)) (fun u => by simp [γ, ← hcp 0])
      (fun s => by simp [γ, clamp, (hsymm s).2.2]) (fun s => by simp [γ, clamp])
      fun u s s' => ((hγ _ (hcl u) l fun e => absurd e hl).apply_ne s s').symm).symm

end Link

end Canon

end
