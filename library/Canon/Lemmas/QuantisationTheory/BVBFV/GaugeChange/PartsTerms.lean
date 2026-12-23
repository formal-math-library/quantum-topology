/-
A form on pairs with the conditions on the parts as a combination of products with the conditions.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.HeightTraces
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.ProductApproximation
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.ProductSpan
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.ProductTerms

/-!
# Products with the conditions on the parts of the boundary

A smooth form on pairs which pulls back to zero over the parts of the boundary is a finite sum of
terms `D (Z x, Z' y) · a × b`, where `D` is a weighted sum of traces of a smooth function of
compact support and, at the points of a part, either the form of the point pulls back to zero or
the weighted traces vanish.

## Main results

* `QuantisationTheory.BVBFV.exists_partsTerms`
-/

open Set Filter Module
open scoped Manifold ContDiff Topology
open Manifold Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ}

/-- The products of the parts of two constant forms, weighted, give the product at projected
vectors. -/
theorem sum_partWeight_mul_wedgeAt (μ μ' : ℝ) (k l : Bool) {p q : ℕ}
    (α : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ)
    (β : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ)
    (w : Fin (p + q) → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    ∑ i, ∑ j, partWeight μ i k * partWeight μ' j l *
        wedgeAt ((partForm i α).compContinuousLinearMap (ContinuousLinearMap.fst ℝ
            (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin (n + 1)))))
          ((partForm j β).compContinuousLinearMap (ContinuousLinearMap.snd ℝ
            (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin (n + 1))))) w =
      (bif k then -μ else 1) * (bif l then -μ' else 1) *
        wedgeAt (α.compContinuousLinearMap (ContinuousLinearMap.fst ℝ
            (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin (n + 1)))))
          (β.compContinuousLinearMap (ContinuousLinearMap.snd ℝ
            (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin (n + 1)))))
          ((heightProjection n k).prodMap (heightProjection n l) ∘ w) := by
  set fs := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (n + 1)))
    (EuclideanSpace ℝ (Fin (n + 1)))
  set sn := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (n + 1)))
    (EuclideanSpace ℝ (Fin (n + 1)))
  set L := (heightProjection n k).prodMap (heightProjection n l)
  have hadd : ∀ {r : ℕ} (c d : ℝ) (γ δ : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin r]→L[ℝ] ℝ)
      (T : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin (n + 1))),
      (c • γ + d • δ).compContinuousLinearMap T =
        c • γ.compContinuousLinearMap T + d • δ.compContinuousLinearMap T :=
    fun _ _ _ _ _ => rfl
  refine Eq.trans (b := wedgeAt ((∑ i, partWeight μ i k • partForm i α).compContinuousLinearMap fs)
    ((∑ j, partWeight μ' j l • partForm j β).compContinuousLinearMap sn) w) ?_ ?_
  · simp only [Fintype.sum_bool, hadd, WedgeAlgebra.wedgeAt_add_left,
      WedgeAlgebra.wedgeAt_add_right, WedgeAlgebra.wedgeAt_smul_left, WedgeAlgebra.wedgeAt_smul_right,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    ring
  · rw [sum_partWeight_smul_partForm, sum_partWeight_smul_partForm]
    rw [show ((bif k then -μ else 1) •
        α.compContinuousLinearMap (heightProjection n k)).compContinuousLinearMap fs =
        (bif k then -μ else 1) • (α.compContinuousLinearMap fs).compContinuousLinearMap L from rfl,
      show ((bif l then -μ' else 1) •
        β.compContinuousLinearMap (heightProjection n l)).compContinuousLinearMap sn =
        (bif l then -μ' else 1) • (β.compContinuousLinearMap sn).compContinuousLinearMap L from rfl,
      WedgeAlgebra.wedgeAt_smul_left, WedgeAlgebra.wedgeAt_smul_right,
      WedgeAlgebra.wedgeAt_compContinuousLinearMap]
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, mul_assoc]

variable {P : _root_.BVBFV.PolarisedManifold n}

/-- A point of a chart at height zero is in one of the parts of the boundary. -/
theorem mem_image_part_of_apply_zero {c : P.M} {u : EuclideanSpace ℝ (Fin (n + 1))}
    (hu : u ∈ (extChartAt (𝓡∂ (n + 1)) c).target) (h0 : u 0 = 0) :
    (extChartAt (𝓡∂ (n + 1)) c).symm u ∈ P.incl '' P.aPart ∨
      (extChartAt (𝓡∂ (n + 1)) c).symm u ∈ P.incl '' P.bPart := by
  have hb : (extChartAt (𝓡∂ (n + 1)) c).symm u ∈ range P.incl := by
    rw [P.isBoundary.2.2.1]
    refine (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero
      ((extChartAt (𝓡∂ (n + 1)) c).map_target hu)).2 ?_
    rw [(extChartAt (𝓡∂ (n + 1)) c).right_inv hu, h0]
  obtain ⟨y, hy⟩ := hb
  by_cases hya : y ∈ P.aPart
  exacts [Or.inl ⟨y, hya, hy⟩, Or.inr ⟨y, hya, hy⟩]

/-- A partition of unity by charts each of which meets at most one part of the boundary, with the
number `1` at those which may meet the first part and `0` at the others. -/
theorem exists_partsPartition (P : _root_.BVBFV.PolarisedManifold n) :
    ∃ (T : Finset P.M) (ρ : P.M → P.M → ℝ) (μ : P.M → ℝ)
      (O : P.M → Set (EuclideanSpace ℝ (Fin (n + 1)))),
      (∀ c, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (ρ c)) ∧
      (∀ c, tsupport (ρ c) ⊆ (extChartAt (𝓡∂ (n + 1)) c).source) ∧
      (∀ x, ∑ c ∈ T, ρ c x = 1) ∧ (∀ c, IsOpen (O c)) ∧
      (∀ c, extChartAt (𝓡∂ (n + 1)) c '' tsupport (ρ c) ⊆ O c) ∧
      (∀ c, ∀ u ∈ O c, 0 ≤ u 0 → u ∈ (extChartAt (𝓡∂ (n + 1)) c).target) ∧
      ∀ c, ∀ u ∈ O c, u 0 = 0 →
        (μ c = 1 ∧ (extChartAt (𝓡∂ (n + 1)) c).symm u ∈ P.incl '' P.aPart) ∨
          (μ c = 0 ∧ (extChartAt (𝓡∂ (n + 1)) c).symm u ∈ P.incl '' P.bPart) := by
  classical
  let I := 𝓡∂ (n + 1)
  let A := P.incl '' P.aPart
  let B := P.incl '' P.bPart
  have hdis : ∀ x ∈ A, x ∉ B := by
    rintro x ⟨y, hy, rfl⟩ ⟨z, hz, hzy⟩
    exact hz (_root_.BVBFV.injective_incl P hzy.symm ▸ hy)
  have hA : IsClosed A :=
    (P.isClopen_aPart.isClosed.isCompact.image P.smooth_incl.continuous).isClosed
  have hB : IsClosed B :=
    ((P.isClopen_aPart.compl.isClosed.isCompact).image P.smooth_incl.continuous).isClosed
  let U : P.M → Set P.M := fun x => (extChartAt I x).source ∩ if x ∈ A then Bᶜ else Aᶜ
  have hU : ∀ x, IsOpen (U x) := fun x => (isOpen_extChartAt_source x).inter (by
    split_ifs
    exacts [hB.isOpen_compl, hA.isOpen_compl])
  obtain ⟨π, hπ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ U hU fun x _ =>
    mem_iUnion.2 ⟨x, mem_extChartAt_source x, by
      split_ifs with h
      exacts [hdis x h, h]⟩
  choose O hO hOI using fun c : P.M => I.isClosedEmbedding.isInducing.isOpen_iff.1
    ((chartAt (EuclideanHalfSpace (n + 1)) c).isOpen_image_of_subset_source (hU c) fun x hx => by
      rw [← extChartAt_source I]
      exact hx.1)
  have hback : ∀ c u, u ∈ O c → 0 ≤ u 0 →
      u ∈ (extChartAt I c).target ∧ (extChartAt I c).symm u ∈ U c := by
    intro c u hu h0
    obtain ⟨h, rfl⟩ : u ∈ range I := by
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact h0
    obtain ⟨x, hx, rfl⟩ : h ∈ chartAt _ c '' U c := hOI c ▸ hu
    have hx' : x ∈ (extChartAt I c).source := hx.1
    exact ⟨(extChartAt I c).map_source hx', by
      rwa [show I (chartAt _ c x) = extChartAt I c x from rfl, (extChartAt I c).left_inv hx']⟩
  set T := (π.locallyFinite.finite_nonempty_of_compact).toFinset
  refine ⟨T, fun c => π c, fun c => if c ∈ A then 1 else 0, O, fun c => (π c).contMDiff,
    fun c => (hπ c).trans inter_subset_left, fun x => ?_, hO, fun c => ?_,
    fun c u hu h0 => (hback c u hu h0).1, fun c u hu h0 => ?_⟩
  · have hs : Function.support (fun c => π c x) ⊆ (T : Set P.M) := fun c hc =>
      Finset.mem_coe.2 ((Set.Finite.mem_toFinset _).2 ⟨x, hc⟩)
    rw [← finsum_eq_sum_of_support_subset (fun c => π c x) hs]
    exact π.sum_eq_one (mem_univ x)
  · rintro - ⟨x, hx, rfl⟩
    show chartAt _ c x ∈ I ⁻¹' O c
    rw [hOI c]
    exact mem_image_of_mem _ (hπ c hx)
  · obtain ⟨ht, -, hU'⟩ := hback c u hu h0.ge
    have hAB := mem_image_part_of_apply_zero ht h0
    by_cases hc : c ∈ A
    · rw [if_pos hc] at hU'
      exact Or.inl ⟨if_pos hc, hAB.resolve_right hU'⟩
    · rw [if_neg hc] at hU'
      exact Or.inr ⟨if_neg hc, hAB.resolve_left hU'⟩

/-- A component of a form in two charts, cut off, extends from pairs of points of the half space
to a smooth function of compact support. -/
theorem exists_contDiff_reading {m : ℕ} {lam : P.PairForm m}
    (hlam : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) lam) (c e : P.M)
    {κ κ' : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hκ : ContDiff ℝ ∞ κ) (hκ' : ContDiff ℝ ∞ κ')
    (hc : HasCompactSupport κ) (hc' : HasCompactSupport κ')
    (ht : ∀ u ∈ tsupport κ, 0 ≤ u 0 → u ∈ (extChartAt (𝓡∂ (n + 1)) c).target)
    (ht' : ∀ u ∈ tsupport κ', 0 ≤ u 0 → u ∈ (extChartAt (𝓡∂ (n + 1)) e).target)
    (v : Fin m → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    ∃ R : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
      ContDiff ℝ ∞ R ∧ HasCompactSupport R ∧ ∀ u u', 0 ≤ u 0 → 0 ≤ u' 0 → R (u, u') =
        κ u * κ' u' * formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (c, e) lam (u, u') v := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let I := 𝓡∂ (n + 1)
  let f : E × E → ℝ := fun z => κ z.1 * κ' z.2 * formInChartB (I.prod I) (c, e) lam z v
  have hf : ContDiffOn ℝ ∞ f {z : E × E | 0 ≤ z.1 0 ∧ 0 ≤ z.2 0} := by
    intro z hz
    by_cases hs : z.1 ∈ tsupport κ ∧ z.2 ∈ tsupport κ'
    · refine ((hκ.comp contDiff_fst).mul (hκ'.comp contDiff_snd)).contDiffWithinAt.mul ?_
      have htgt : (extChartAt (I.prod I) (c, e)).target =
          (extChartAt I c).target ×ˢ (extChartAt I e).target := by
        rw [extChartAt_prod]; rfl
      have hmem : (extChartAt (I.prod I) (c, e)).target ∈
          𝓝[{z : E × E | 0 ≤ z.1 0 ∧ 0 ≤ z.2 0}] z := by
        rw [htgt, show {z : E × E | 0 ≤ z.1 0 ∧ 0 ≤ z.2 0} = range I ×ˢ range I by
          rw [range_modelWithCornersEuclideanHalfSpace]; rfl, nhdsWithin_prod_eq]
        exact prod_mem_prod
          (extChartAt_target_mem_nhdsWithin_of_mem (ht _ hs.1 hz.1))
          (extChartAt_target_mem_nhdsWithin_of_mem (ht' _ hs.2 hz.2))
      exact (ContinuousAlternatingMap.apply ℝ (E × E) ℝ v).contDiff.comp_contDiffWithinAt
        ((hlam (c, e) z (htgt ▸ ⟨ht _ hs.1 hz.1, ht' _ hs.2 hz.2⟩)).mono_of_mem_nhdsWithin hmem)
    · have h0 : f =ᶠ[𝓝 z] fun _ => 0 := by
        rcases not_and_or.1 hs with h | h
        · filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
            ((isClosed_tsupport κ).isOpen_compl.mem_nhds h)] with w hw
          simp [f, image_eq_zero_of_notMem_tsupport hw]
        · filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
            ((isClosed_tsupport κ').isOpen_compl.mem_nhds h)] with w hw
          simp [f, image_eq_zero_of_notMem_tsupport hw]
      exact ((contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq h0).contDiffWithinAt
  obtain ⟨g, hg, hgf⟩ := exists_contDiff_eqOn_halfSpaces hf
  obtain ⟨θ, hθ, hθc, -, hθ1⟩ := exists_cutoff (E := E × E) isOpen_univ
    (hc.isCompact.prod hc'.isCompact) (subset_univ _)
  refine ⟨fun z => θ z * g z, hθ.mul hg, hθc.mul_right, fun u u' hu hu' => ?_⟩
  show θ (u, u') * g (u, u') = f (u, u')
  rw [hgf ⟨hu, hu'⟩]
  by_cases hs : (u, u') ∈ tsupport κ ×ˢ tsupport κ'
  · rw [hθ1.self_of_nhdsSet _ hs, one_mul]
  · rw [mem_prod, not_and_or] at hs
    rcases hs with h | h <;> simp [f, image_eq_zero_of_notMem_tsupport h]

/-- **A form on pairs with the conditions on the parts** is a finite sum of weighted traces of
functions of coordinates of the two points times products of forms of the points, with the
conditions in each factor. -/
theorem exists_partsTerms {m : ℕ} {lam : P.PairForm m}
    (hlam : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) lam)
    (hparts : _root_.BVBFV.VanishesOnParts P univ lam) :
    ∃ (T : Type) (_ : Fintype T) (p q : T → ℕ) (h : ∀ t, p t + q t = m)
      (a : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (p t)]→L[ℝ] ℝ)
      (b : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (q t)]→L[ℝ] ℝ)
      (w w' : T → Bool → ℝ) (Z Z' : T → P.M → EuclideanSpace ℝ (Fin (n + 1)))
      (R : T → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
      (∀ t, IsSmoothForm (𝓡∂ (n + 1)) (a t)) ∧ (∀ t, IsSmoothForm (𝓡∂ (n + 1)) (b t)) ∧
      (∀ t, ∀ y ∈ P.aPart, pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (a t) y = 0 ∨
        ∀ g, heightTrace (w t) g (Z t (P.incl y)) = 0) ∧
      (∀ t, ∀ y ∈ P.bPart, pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (b t) y = 0 ∨
        ∀ g, heightTrace (w' t) g (Z' t (P.incl y)) = 0) ∧
      (∀ t, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ (Z t)) ∧
      (∀ t, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ (Z' t)) ∧
      (∀ t, ContDiff ℝ ∞ (R t) ∧ HasCompactSupport (R t)) ∧
      lam = fun z => ∑ t, heightDefect (w t) (w' t) (R t) (Z t z.1, Z' t z.2) •
        castForm (h t) (externalWedge (a t) (b t)) z := by
  classical
  set E := EuclideanSpace ℝ (Fin (n + 1))
  set I := 𝓡∂ (n + 1)
  obtain ⟨Tc, ρ, μ, O, hρ, hρs, hρ1, hO, hρO, hOt, hOμ⟩ := exists_partsPartition P
  choose Z hZ hZeq using fun c =>
    exists_globalCoordinate c (isClosed_tsupport (ρ c)).isCompact (hρs c)
  choose κ hκ hκc hκs hκ1 using fun c : P.M => exists_cutoff (E := E) (hO c)
    ((isClosed_tsupport (ρ c)).isCompact.image_of_continuousOn
      ((continuousOn_extChartAt c).mono (hρs c))) (hρO c)
  obtain ⟨p, q, h, α, β, hexp⟩ := exists_eq_sum_wedgeAt
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis m
  set B : Basis (Fin (n + 1) ⊕ Fin (n + 1)) ℝ (E × E) :=
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.prod
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  choose R hR hRc hReq using fun (c e : P.M) (s : Fin m → Fin (n + 1) ⊕ Fin (n + 1)) =>
    exists_contDiff_reading hlam c e (hκ c) (hκ e) (hκc c) (hκc e)
      (fun u hu => hOt c u (hκs c hu)) (fun u hu => hOt e u (hκs e hu)) (B ∘ s)
  have hbd : ∀ c (y : P.N), P.incl y ∈ tsupport (ρ c) →
      Z c (P.incl y) 0 = 0 ∧ ((μ c = 1 ∧ y ∈ P.aPart) ∨ (μ c = 0 ∧ y ∈ P.bPart)) := by
    intro c y hx
    have h0 : extChartAt I c (P.incl y) 0 = 0 :=
      (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero (hρs c hx)).1
        (_root_.BVBFV.isBoundaryPoint_incl P y)
    refine ⟨by rw [hZeq c _ hx, h0], ?_⟩
    have := hOμ c _ (hρO c (mem_image_of_mem _ hx)) h0
    rw [(extChartAt I c).left_inv (hρs c hx),
      (_root_.BVBFV.injective_incl P).mem_set_image,
      (_root_.BVBFV.injective_incl P).mem_set_image] at this
    exact this
  have hpull : ∀ c (y : P.N) {r : ℕ} (γ : E [⋀^Fin r]→L[ℝ] ℝ),
      P.incl y ∈ tsupport (ρ c) → (∀ v : Fin r → E, (∀ i, v i 0 = 0) → γ v = 0) →
      pullback (𝓡 n) I P.incl (fun x => ρ c x • chartForm I c (fun _ => γ) x) y = 0 := by
    intro c y r γ hx hγ
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [pullback_apply]
    show ρ c (P.incl y) * γ (fun i => tangentCoordChange I (P.incl y) c (P.incl y)
      (mfderiv (𝓡 n) I P.incl y (v i))) = 0
    rw [hγ _ fun i => ?_, mul_zero]
    refine Manifold.BoundaryChartChange.tangentCoordChange_apply_zero_eq_zero (mem_chart_source _ _)
      (by rw [← extChartAt_source (I := I)]; exact hρs c hx)
      (_root_.BVBFV.isBoundaryPoint_incl P y) ?_
    exact Manifold.mfderiv_apply_zero_eq_zero (P.smooth_incl.mdifferentiableAt (by simp))
      BoundarylessManifold.isInteriorPoint (_root_.BVBFV.isBoundaryPoint_incl P y) (v i)
  have hzero : ∀ c (y : P.N) {r : ℕ} (γ : E [⋀^Fin r]→L[ℝ] ℝ), P.incl y ∉ tsupport (ρ c) →
      pullback (𝓡 n) I P.incl (fun x => ρ c x • chartForm I c (fun _ => γ) x) y = 0 := by
    intro c y r γ hx
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [pullback_apply]
    simp [image_eq_zero_of_notMem_tsupport hx]
  refine ⟨{c // c ∈ Tc} × {c // c ∈ Tc} × (Fin m → Fin (n + 1) ⊕ Fin (n + 1)) × Bool × Bool,
    inferInstance, fun t => p t.2.2.1, fun t => q t.2.2.1, fun t => h t.2.2.1,
    fun t x => ρ t.1 x • chartForm I t.1.1 (fun _ => partForm t.2.2.2.1 (α t.2.2.1)) x,
    fun t y => ρ t.2.1 y • chartForm I t.2.1.1 (fun _ => partForm t.2.2.2.2 (β t.2.2.1)) y,
    fun t => partWeight (μ t.1) t.2.2.2.1, fun t => partWeight (1 - μ t.2.1) t.2.2.2.2,
    fun t => Z t.1, fun t => Z t.2.1, fun t => R t.1 t.2.1 t.2.2.1,
    fun t => isSmoothForm_smul_chartForm _ (hρ _) (hρs _) _,
    fun t => isSmoothForm_smul_chartForm _ (hρ _) (hρs _) _,
    ?_, ?_, fun t => hZ _, fun t => hZ _, fun t => ⟨hR _ _ _, hRc _ _ _⟩, ?_⟩
  · rintro ⟨c, e, s, i, j⟩ y hy
    by_cases hx : P.incl y ∈ tsupport (ρ c.1)
    swap
    · exact Or.inl (hzero _ y _ hx)
    obtain ⟨h0, ⟨hμ, -⟩ | ⟨-, hyb⟩⟩ := hbd _ y hx
    swap
    · exact absurd hy hyb
    cases i
    · exact Or.inl (hpull _ y _ hx fun v hv => partForm_false_apply_eq_zero _ hv)
    · refine Or.inr fun g => ?_
      show heightTrace (partWeight (μ c.1) true) g (Z c.1 (P.incl y)) = 0
      rw [hμ]
      exact heightTrace_partWeight_one g h0
  · rintro ⟨c, e, s, i, j⟩ y hy
    by_cases hx : P.incl y ∈ tsupport (ρ e.1)
    swap
    · exact Or.inl (hzero _ y _ hx)
    obtain ⟨h0, ⟨-, hya⟩ | ⟨hμ, -⟩⟩ := hbd _ y hx
    · exact absurd hya hy
    cases j
    · exact Or.inl (hpull _ y _ hx fun v hv => partForm_false_apply_eq_zero _ hv)
    · refine Or.inr fun g => ?_
      show heightTrace (partWeight (1 - μ e.1) true) g (Z e.1 (P.incl y)) = 0
      rw [hμ, sub_zero]
      exact heightTrace_partWeight_one g h0
  funext ⟨x, y⟩
  have hpiece : ∀ c e, (ρ c x * ρ e y) • lam (x, y) = ∑ s, ∑ i, ∑ j,
      heightDefect (partWeight (μ c) i) (partWeight (1 - μ e) j) (R c e s) (Z c x, Z e y) •
        castForm (h s) (externalWedge (fun u => ρ c u • chartForm I c (fun _ => partForm i (α s)) u)
          (fun u => ρ e u • chartForm I e (fun _ => partForm j (β s)) u)) (x, y) := by
    intro c e
    refine ContinuousAlternatingMap.ext fun v => ?_
    simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply,
      castForm_apply, smul_eq_mul]
    have hext : ∀ {r r' : ℕ} (γ : E [⋀^Fin r]→L[ℝ] ℝ) (δ : E [⋀^Fin r']→L[ℝ] ℝ),
        externalWedge (fun u => ρ c u • chartForm I c (fun _ => γ) u)
        (fun u => ρ e u • chartForm I e (fun _ => δ) u) (x, y) = (ρ c x * ρ e y) •
          externalWedge (chartForm I c fun _ => γ) (chartForm I e fun _ => δ) (x, y) :=
      fun γ δ => by
        rw [externalWedge_congr (z := (x, y))
            (θ := fun u => ρ c u • chartForm I c (fun _ => γ) u)
            (θ' := ρ c x • chartForm I c fun _ => γ) rfl,
          externalWedge_congr_right (z := (x, y))
            (φ := fun u => ρ e u • chartForm I e (fun _ => δ) u)
            (φ' := ρ e y • chartForm I e fun _ => δ) rfl,
          externalWedge_smul_left, externalWedge_smul_right, Pi.smul_apply, Pi.smul_apply,
          smul_smul]
    simp only [hext, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    by_cases hx : x ∈ tsupport (ρ c)
    swap
    · simp [image_eq_zero_of_notMem_tsupport hx]
    by_cases hy : y ∈ tsupport (ρ e)
    swap
    · simp [image_eq_zero_of_notMem_tsupport hy]
    rw [hZeq c x hx, hZeq e y hy]
    set u := extChartAt I c x
    set u' := extChartAt I e y
    have hu : u ∈ (extChartAt I c).target := (extChartAt I c).map_source (hρs c hx)
    have hu' : u' ∈ (extChartAt I e).target := (extChartAt I e).map_source (hρs e hy)
    have hu0 : 0 ≤ u 0 := Manifold.zero_le_extChartAt_apply_zero c x
    have hu0' : 0 ≤ u' 0 := Manifold.zero_le_extChartAt_apply_zero e y
    set W : E × E →L[ℝ] E × E := tangentCoordChange (I.prod I) (x, y) (c, e) (x, y)
    have hsrc : (x, y) ∈ (extChartAt (I.prod I) (c, e)).source := by
      rw [extChartAt_prod]
      exact ⟨hρs c hx, hρs e hy⟩
    have hlamv : lam (x, y) v = formInChartB (I.prod I) (c, e) lam (u, u') (W ∘ v) := by
      conv_lhs => rw [← chartForm_formInChartB (c, e) lam hsrc]
      show formInChartB (I.prod I) (c, e) lam (extChartAt (I.prod I) (c, e) (x, y)) (W ∘ v) = _
      rw [extChartAt_prod]
      rfl
    let F : Bool → Bool → (Fin m → E × E) := fun k l =>
      (heightProjection n k).prodMap (heightProjection n l) ∘ W ∘ v
    -- the traces of the components, summed
    have hkl : ∀ k l, ∑ s, R c e s (heightProjection n k u, heightProjection n l u') *
        wedgeAt ((α s).compContinuousLinearMap (ContinuousLinearMap.fst ℝ E E))
          ((β s).compContinuousLinearMap (ContinuousLinearMap.snd ℝ E E))
          (F k l ∘ Fin.cast (h s)) =
        κ c (heightProjection n k u) * κ e (heightProjection n l u') *
          formInChartB (I.prod I) (c, e) lam (heightProjection n k u, heightProjection n l u')
            (F k l) := by
      intro k l
      rw [hexp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hReq c e s _ _ (heightProjection_apply_nonneg k hu0)
        (heightProjection_apply_nonneg l hu0'), mul_assoc]
    have hT : ∀ s, (∑ i, ∑ j, heightDefect (partWeight (μ c) i) (partWeight (1 - μ e) j)
        (R c e s) (u, u') * (ρ c x * ρ e y * externalWedge
          (chartForm I c fun _ => partForm i (α s)) (chartForm I e fun _ => partForm j (β s))
          (x, y) (v ∘ Fin.cast (h s)))) =
        ρ c x * ρ e y * ∑ k, ∑ l, (bif k then -μ c else 1) * (bif l then -(1 - μ e) else 1) *
          (R c e s (heightProjection n k u, heightProjection n l u') *
            wedgeAt ((α s).compContinuousLinearMap (ContinuousLinearMap.fst ℝ E E))
              ((β s).compContinuousLinearMap (ContinuousLinearMap.snd ℝ E E))
              (F k l ∘ Fin.cast (h s))) := by
      intro s
      have hw : ∀ i j, externalWedge (chartForm I c fun _ => partForm i (α s))
          (chartForm I e fun _ => partForm j (β s)) (x, y) (v ∘ Fin.cast (h s)) =
          wedgeAt ((partForm i (α s)).compContinuousLinearMap (ContinuousLinearMap.fst ℝ E E))
            ((partForm j (β s)).compContinuousLinearMap (ContinuousLinearMap.snd ℝ E E))
            (W ∘ v ∘ Fin.cast (h s)) := fun i j => by
        rw [externalWedge_chartForm c e x y (hρs c hx) (hρs e hy)]
        rfl
      have key := fun k l => sum_partWeight_mul_wedgeAt (μ c) (1 - μ e) k l (α s) (β s)
        (W ∘ v ∘ Fin.cast (h s))
      simp only [hw, heightDefect, Fintype.sum_bool] at key ⊢
      have hF : ∀ k l, F k l ∘ Fin.cast (h s) =
          (heightProjection n k).prodMap (heightProjection n l) ∘ (W ∘ v ∘ Fin.cast (h s)) :=
        fun _ _ => rfl
      simp only [hF]
      linear_combination (ρ c x * ρ e y * R c e s (heightProjection n true u,
          heightProjection n true u')) * key true true +
        (ρ c x * ρ e y * R c e s (heightProjection n true u,
          heightProjection n false u')) * key true false +
        (ρ c x * ρ e y * R c e s (heightProjection n false u,
          heightProjection n true u')) * key false true +
        (ρ c x * ρ e y * R c e s (heightProjection n false u,
          heightProjection n false u')) * key false false
    refine Eq.trans ?_ (Finset.sum_congr rfl fun s _ => (hT s).symm)
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine congrArg (ρ c x * ρ e y * ·) ?_
    rw [Finset.sum_congr rfl fun k _ => Finset.sum_comm]
    simp only [← Finset.mul_sum, hkl, Fintype.sum_bool]
    have hA : ∀ l, μ c * (κ c (heightProjection n true u) * κ e (heightProjection n l u') *
        formInChartB (I.prod I) (c, e) lam (heightProjection n true u, heightProjection n l u')
          (F true l)) = 0 := by
      intro l
      by_cases hk : heightProjection n true u ∈ tsupport (κ c) ∧
          heightProjection n l u' ∈ tsupport (κ e)
      · rcases hOμ c _ (hκs c hk.1) (heightProjection_true_apply_zero u) with ⟨-, ha⟩ | ⟨hμ, -⟩
        · rw [(eq_zero_of_vanishesOnParts hlam hparts
            (hOt c _ (hκs c hk.1) (heightProjection_apply_nonneg _ hu0))
            (hOt e _ (hκs e hk.2) (heightProjection_apply_nonneg _ hu0')) (F true l)).1 ha
            fun i => heightProjection_true_apply_zero _, mul_zero, mul_zero]
        · rw [hμ, zero_mul]
      · rcases not_and_or.1 hk with hk | hk <;> simp [image_eq_zero_of_notMem_tsupport hk]
    have hB : ∀ k, (1 - μ e) * (κ c (heightProjection n k u) * κ e (heightProjection n true u') *
        formInChartB (I.prod I) (c, e) lam (heightProjection n k u, heightProjection n true u')
          (F k true)) = 0 := by
      intro k
      by_cases hk : heightProjection n k u ∈ tsupport (κ c) ∧
          heightProjection n true u' ∈ tsupport (κ e)
      · rcases hOμ e _ (hκs e hk.2) (heightProjection_true_apply_zero u') with ⟨hμ, -⟩ | ⟨-, hb⟩
        · rw [hμ, sub_self, zero_mul]
        · rw [(eq_zero_of_vanishesOnParts hlam hparts
            (hOt c _ (hκs c hk.1) (heightProjection_apply_nonneg _ hu0))
            (hOt e _ (hκs e hk.2) (heightProjection_apply_nonneg _ hu0')) (F k true)).2 hb
            fun i => heightProjection_true_apply_zero _, mul_zero, mul_zero]
      · rcases not_and_or.1 hk with hk | hk <;> simp [image_eq_zero_of_notMem_tsupport hk]
    have hff : κ c (heightProjection n false u) * κ e (heightProjection n false u') *
        formInChartB (I.prod I) (c, e) lam (heightProjection n false u, heightProjection n false u')
          (F false false) = lam (x, y) v := by
      rw [hlamv, show heightProjection n false u = u from rfl,
        show heightProjection n false u' = u' from rfl,
        (hκ1 c).self_of_nhdsSet u (mem_image_of_mem _ hx),
        (hκ1 e).self_of_nhdsSet u' (mem_image_of_mem _ hy), one_mul, one_mul]
      rfl
    simp only [cond_true, cond_false]
    linear_combination -hff + hA false - (1 - μ e) * hA true + hB false
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl fun (c : {c // c ∈ Tc}) _ =>
    Finset.sum_congr rfl fun (e : {c // c ∈ Tc}) _ => (hpiece c e).symm]
  simp only [← Finset.smul_sum, mul_smul]
  rw [Finset.sum_coe_sort Tc fun c => ρ c x • ∑ e : {c // c ∈ Tc}, ρ e y • lam (x, y),
    Finset.sum_coe_sort Tc fun e => ρ e y • lam (x, y), ← Finset.sum_smul, ← Finset.sum_smul,
    hρ1 x, hρ1 y, one_smul, one_smul]

end QuantisationTheory.BVBFV
