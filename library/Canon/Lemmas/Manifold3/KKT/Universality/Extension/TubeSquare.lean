/-
Pairs of points of one solid torus, covered by two angles and four lines.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Extension.FibrePrimitive
import Canon.Lemmas.Manifold3.KKT.Universality.Extension.TubePairs

/-!
# Pairs of points of one solid torus

The pairs of points of a component of a tube are covered by `(ℝ × ℝ) × ℝ⁴`, a point
`((θ, θ'), r, s, t, u)` going to `(T i (θ, c (r + is)), T i (θ', c (t + iu)))`.  So a closed
antisymmetric three-form on the pairs of points with support at the pairs of points of a small
solid torus has an antisymmetric primitive supported at the pairs of a larger one, as `3 < 4`.

## Main definitions and results

* `Knot.Tube.squareMap T i c`: the covering, with `isLocalDiffeomorphAt_squareMap`.
* `Knot.Tube.isClosed_image_tube`: closed solid tori are closed.
* `Knot.Tube.exists_squarePrimitive`: the primitive.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Knot.Tube

open Manifold

/-- Two angles and four lines. -/
private abbrev SquareModel : Type := ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) × ℝ

/-- Their model with corners. -/
private abbrev J₆ :=
  (((𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)).prod 𝓘(ℝ)).prod 𝓘(ℝ)).prod 𝓘(ℝ)

/-- The model of pairs of points. -/
private abbrev I₂ := (𝓡 3).prod (𝓡 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} (T : Tube L) (i : Fin n)

/-- The model is that of the normed space. -/
theorem model_eq : J₆ = 𝓘(ℝ, SquareModel) := by
  show (((𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)).prod 𝓘(ℝ)).prod 𝓘(ℝ)).prod 𝓘(ℝ) = _
  rw [← modelWithCornersSelf_prod, ← modelWithCornersSelf_prod, ← modelWithCornersSelf_prod,
    ← modelWithCornersSelf_prod]

/-- The coordinates of the first point. -/
def squareFst (c : ℝ) : SquareModel →L[ℝ] ℝ × ℂ :=
  let p : SquareModel →L[ℝ] (ℝ × ℝ) × ℝ :=
    (ContinuousLinearMap.fst ℝ ((ℝ × ℝ) × ℝ) ℝ).comp
      ((ContinuousLinearMap.fst ℝ (((ℝ × ℝ) × ℝ) × ℝ) ℝ).comp
        (ContinuousLinearMap.fst ℝ ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) ℝ))
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).comp p)).prod
    (c • (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
      (((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp p).prod
        ((ContinuousLinearMap.snd ℝ ((ℝ × ℝ) × ℝ) ℝ).comp
          ((ContinuousLinearMap.fst ℝ (((ℝ × ℝ) × ℝ) × ℝ) ℝ).comp
            (ContinuousLinearMap.fst ℝ ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) ℝ)))))

/-- The coordinates of the second point. -/
def squareSnd (c : ℝ) : SquareModel →L[ℝ] ℝ × ℂ :=
  let p : SquareModel →L[ℝ] (((ℝ × ℝ) × ℝ) × ℝ) :=
    (ContinuousLinearMap.fst ℝ (((ℝ × ℝ) × ℝ) × ℝ) ℝ).comp
      (ContinuousLinearMap.fst ℝ ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) ℝ)
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).comp
      ((ContinuousLinearMap.fst ℝ ((ℝ × ℝ) × ℝ) ℝ).comp p))).prod
    (c • (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
      (((ContinuousLinearMap.snd ℝ (((ℝ × ℝ) × ℝ) × ℝ) ℝ).comp
          (ContinuousLinearMap.fst ℝ ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) ℝ)).prod
        (ContinuousLinearMap.snd ℝ ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) ℝ)))

theorem squareFst_apply (c θ θ' r s t u : ℝ) :
    squareFst c (((((θ, θ'), r), s), t), u) = (θ, c • (⟨r, s⟩ : ℂ)) := rfl

theorem squareSnd_apply (c θ θ' r s t u : ℝ) :
    squareSnd c (((((θ, θ'), r), s), t), u) = (θ', c • (⟨t, u⟩ : ℂ)) := rfl

/-- The coordinates of the two points are those of the square. -/
theorem bijective_squareCoord {c : ℝ} (hc : c ≠ 0) :
    Bijective fun q : SquareModel => (squareFst c q, squareSnd c q) := by
  refine ⟨?_, fun z => ?_⟩
  · rintro ⟨⟨⟨⟨⟨θ, θ'⟩, r⟩, s⟩, t⟩, u⟩ ⟨⟨⟨⟨⟨φ, φ'⟩, r'⟩, s'⟩, t'⟩, u'⟩ h
    simp only [squareFst_apply, squareSnd_apply, Prod.ext_iff, Complex.ext_iff] at h
    simp [hc] at h
    simp [h.1.1, h.1.2.1, h.1.2.2, h.2.1, h.2.2.1, h.2.2.2]
  · refine ⟨(((((z.1.1, z.2.1), c⁻¹ * z.1.2.re), c⁻¹ * z.1.2.im), c⁻¹ * z.2.2.re),
      c⁻¹ * z.2.2.im), ?_⟩
    simp only [squareFst_apply, squareSnd_apply]
    simp [Prod.ext_iff, Complex.ext_iff, ← mul_assoc, mul_inv_cancel₀ hc]

/-- The pair of points with the given coordinates. -/
def squareMap (c : ℝ) (q : SquareModel) : M × M := (T i (squareFst c q), T i (squareSnd c q))

/-- A linear map of the square is its own differential. -/
theorem hasMFDerivAt_square (A : SquareModel →L[ℝ] ℝ × ℂ) (q : SquareModel) :
    HasMFDerivAt J₆ (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) A q A := by
  rw [model_eq, ← modelWithCornersSelf_prod]
  erw [chartedSpaceSelf_prod, chartedSpaceSelf_prod, chartedSpaceSelf_prod, chartedSpaceSelf_prod,
    chartedSpaceSelf_prod]
  exact A.hasFDerivAt.hasMFDerivAt

/-- A linear map of the square is smooth. -/
theorem contMDiff_square (A : SquareModel →L[ℝ] ℝ × ℂ) :
    ContMDiff J₆ (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞ A := by
  rw [model_eq, ← modelWithCornersSelf_prod]
  erw [chartedSpaceSelf_prod, chartedSpaceSelf_prod, chartedSpaceSelf_prod, chartedSpaceSelf_prod,
    chartedSpaceSelf_prod]
  exact A.contDiff.contMDiff

/-- The covering is smooth. -/
theorem contMDiff_squareMap (c : ℝ) : ContMDiff J₆ I₂ ∞ (T.squareMap i c) :=
  ((T.contMDiff i).comp (contMDiff_square _)).prodMk ((T.contMDiff i).comp (contMDiff_square _))

/-- The differential of the covering. -/
theorem mfderiv_squareMap_apply (c : ℝ) (q v : SquareModel) :
    (show SquareModel →L[ℝ] EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) from
      mfderiv J₆ I₂ (T.squareMap i c) q) v =
      ((show ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
          mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (squareFst c q)) (squareFst c v),
        (show ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
          mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (squareSnd c q)) (squareSnd c v)) := by
  have h := (((T.contMDiff i).mdifferentiableAt (by simp)).hasMFDerivAt.comp q
      (hasMFDerivAt_square (squareFst c) q)).prodMk
    (((T.contMDiff i).mdifferentiableAt (by simp)).hasMFDerivAt.comp q
      (hasMFDerivAt_square (squareSnd c) q))
  exact congrArg (fun A : SquareModel →L[ℝ] EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
    A v) h.mfderiv

/-- The translation of the two angles. -/
def squareShift (a : ℝ × ℝ) (q : SquareModel) : SquareModel :=
  ((((a + q.1.1.1.1, q.1.1.1.2), q.1.1.2), q.1.2), q.2)

/-- The translation moves the angles alone. -/
theorem squareMap_squareShift (c : ℝ) (k l : ℤ) (q : SquareModel) :
    T.squareMap i c (squareShift (k * (2 * Real.pi), l * (2 * Real.pi)) q) =
      T.squareMap i c q := by
  obtain ⟨⟨⟨⟨⟨θ, θ'⟩, r⟩, s⟩, t⟩, u⟩ := q
  refine Prod.ext ?_ ?_
  · show T i (k * (2 * Real.pi) + θ, c • (⟨r, s⟩ : ℂ)) = _
    rw [add_comm]
    exact T.apply_add_int_mul i θ k _
  · show T i (l * (2 * Real.pi) + θ', c • (⟨t, u⟩ : ℂ)) = _
    rw [add_comm]
    exact T.apply_add_int_mul i θ' l _

/-- The translation is smooth, with the identity as differential. -/
theorem hasMFDerivAt_squareShift (a : ℝ × ℝ) (q : SquareModel) :
    HasMFDerivAt J₆ J₆ (squareShift a) q (ContinuousLinearMap.id ℝ SquareModel) := by
  rw [model_eq]
  erw [chartedSpaceSelf_prod, chartedSpaceSelf_prod, chartedSpaceSelf_prod, chartedSpaceSelf_prod]
  refine ((hasFDerivAt_id (𝕜 := ℝ) q).const_add
    ((((a, (0 : ℝ)), (0 : ℝ)), (0 : ℝ)), (0 : ℝ))).congr_of_eventuallyEq
      (Eventually.of_forall fun z => ?_) |>.hasMFDerivAt
  show squareShift a z = ((((a, (0 : ℝ)), (0 : ℝ)), (0 : ℝ)), (0 : ℝ)) + z
  simp [squareShift, Prod.ext_iff]

theorem contMDiff_squareShift (a : ℝ × ℝ) : ContMDiff J₆ J₆ ∞ (squareShift a) := by
  rw [model_eq]
  erw [chartedSpaceSelf_prod, chartedSpaceSelf_prod, chartedSpaceSelf_prod, chartedSpaceSelf_prod]
  refine ((contDiff_const (c := ((((a, (0 : ℝ)), (0 : ℝ)), (0 : ℝ)), (0 : ℝ)))).add
    contDiff_id).contMDiff.congr fun z => ?_
  show squareShift a z = ((((a, (0 : ℝ)), (0 : ℝ)), (0 : ℝ)), (0 : ℝ)) + z
  simp [squareShift, Prod.ext_iff]

/-- Two points with one image differ by periods of the angles. -/
theorem exists_eq_squareShift {c : ℝ} (hc : c ≠ 0) {q q' : SquareModel}
    (h : T.squareMap i c q = T.squareMap i c q') :
    ∃ k l : ℤ, q' = squareShift (k * (2 * Real.pi), l * (2 * Real.pi)) q := by
  obtain ⟨⟨⟨⟨⟨θ, θ'⟩, r⟩, s⟩, t⟩, u⟩ := q
  obtain ⟨⟨⟨⟨⟨φ, φ'⟩, r'⟩, s'⟩, t'⟩, u'⟩ := q'
  have h1 : T i (θ, c • (⟨r, s⟩ : ℂ)) = T i (φ, c • (⟨r', s'⟩ : ℂ)) := congrArg Prod.fst h
  have h2 : T i (θ', c • (⟨t, u⟩ : ℂ)) = T i (φ', c • (⟨t', u'⟩ : ℂ)) := congrArg Prod.snd h
  obtain ⟨-, hw, k, hk⟩ := T.injective h1
  obtain ⟨-, hz, l, hl⟩ := T.injective h2
  simp [Complex.ext_iff, hc] at hw hz
  refine ⟨-k, -l, ?_⟩
  simp [squareShift, Prod.ext_iff, hw.1, hw.2, hz.1, hz.2]
  constructor <;> linarith

variable [IsManifold (𝓡 3) ∞ M]

/-- The covering is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_squareMap {c : ℝ} (hc : c ≠ 0) (q : SquareModel) :
    IsLocalDiffeomorphAt J₆ I₂ ∞ (T.squareMap i c) q := by
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall fun q' => T.contMDiff_squareMap i c q') ?_
  set A : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (squareFst c q)
  set B : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (squareSnd c q)
  have hb : ∀ p, Bijective (show ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) p) := fun p =>
    ⟨T.mfderiv_injective i p, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (show ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) p).toLinearMap)
      (by simp [Complex.finrank_real_complex])).1 (T.mfderiv_injective i p)⟩
  set D : SquareModel →L[ℝ] EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
    mfderiv J₆ I₂ (T.squareMap i c) q
  show Bijective D
  rw [show ⇑D = Prod.map A B ∘ fun v => (squareFst c v, squareSnd c v) from
    funext (T.mfderiv_squareMap_apply i c q)]
  exact ((hb _).prodMap (hb _)).comp (bijective_squareCoord hc)

/-- Forms with both periods descend along the covering. -/
theorem isDescending_squareMap {c : ℝ} (hc : c ≠ 0) {k : ℕ}
    {α : (q : SquareModel) → TangentSpace J₆ q [⋀^Fin k]→L[ℝ] ℝ}
    (hα : ∀ m l : ℤ, ∀ q, pullback J₆ J₆
      (squareShift (m * (2 * Real.pi), l * (2 * Real.pi))) α q = α q) :
    IsDescending J₆ I₂ (T.squareMap i c) univ α := by
  intro q _ q' _ hqq v w hvw
  obtain ⟨m, l, rfl⟩ := T.exists_eq_squareShift i hc hqq
  set σ := squareShift ((m : ℝ) * (2 * Real.pi), (l : ℝ) * (2 * Real.pi))
  have hcomp := mfderiv_comp q ((T.contMDiff_squareMap i c).mdifferentiableAt (by simp))
    ((contMDiff_squareShift ((m : ℝ) * (2 * Real.pi), (l : ℝ) * (2 * Real.pi))).mdifferentiableAt
      (x := q) (by simp))
  rw [show T.squareMap i c ∘ σ = T.squareMap i c from
    funext (T.squareMap_squareShift i c m l), (hasMFDerivAt_squareShift _ q).mfderiv] at hcomp
  have hv : v = w := funext fun j => by
    refine (bijective_mfderiv_of_isLocalDiffeomorphAt
      (T.isLocalDiffeomorphAt_squareMap i hc q)).1 ?_
    refine (hvw j).trans ?_
    exact (congrArg (fun A : SquareModel →L[ℝ]
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => A (w j)) hcomp).symm
  subst hv
  have h := congrArg (fun A : SquareModel [⋀^Fin k]→L[ℝ] ℝ => A v) (hα m l q)
  refine h.symm.trans ((pullback_apply _ _ _ _).trans ?_)
  refine congrArg (show SquareModel [⋀^Fin k]→L[ℝ] ℝ from α (σ q)) (funext fun j => ?_)
  rw [(hasMFDerivAt_squareShift _ q).mfderiv]
  rfl

omit [IsManifold (𝓡 3) ∞ M] in
/-- A closed solid torus is compact. -/
theorem isCompact_image_tube (ρ : ℝ) :
    IsCompact (T i '' (univ ×ˢ closedBall (0 : ℂ) ρ)) := by
  have e : T i '' (univ ×ˢ closedBall (0 : ℂ) ρ) =
      T i '' (Icc 0 (2 * Real.pi) ×ˢ closedBall (0 : ℂ) ρ) := by
    refine Subset.antisymm ?_ (image_mono (prod_mono (subset_univ _) subset_rfl))
    rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    have h := T.apply_add_int_mul i t (-⌊t / (2 * Real.pi)⌋) w
    have h0 := Int.floor_le (t / (2 * Real.pi))
    have h1 := (Int.lt_floor_add_one (t / (2 * Real.pi))).le
    rw [le_div_iff₀ Real.two_pi_pos] at h0
    rw [div_le_iff₀ Real.two_pi_pos] at h1
    refine ⟨(t + ((-⌊t / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi), w), ⟨⟨?_, ?_⟩, hw⟩, h⟩ <;>
      push_cast <;> linarith
  rw [e]
  exact (isCompact_Icc.prod (isCompact_closedBall _ _)).image (T.continuous i)

omit [IsManifold (𝓡 3) ∞ M] in
/-- A closed solid torus is closed. -/
theorem isClosed_image_tube [T2Space M] (ρ : ℝ) :
    IsClosed (T i '' (univ ×ˢ closedBall (0 : ℂ) ρ)) :=
  (T.isCompact_image_tube i ρ).isClosed

/-- **The primitive**: a closed antisymmetric three-form supported at the pairs of points of a
solid torus of radius `ρ` has an antisymmetric primitive supported at those of any radius above
`2 ρ`. -/
theorem exists_squarePrimitive [T2Space M] {ρ ρ' : ℝ} (hρ : 0 ≤ ρ) (hρ' : 2 * ρ < ρ')
    {Θ : (p : M × M) → TangentSpace I₂ p [⋀^Fin 3]→L[ℝ] ℝ} (hΘ : IsSmoothForm I₂ Θ)
    (hd : extDeriv I₂ Θ = 0) (hs : pullback I₂ I₂ Prod.swap Θ = -Θ)
    (hsupp : ∀ p ∉ (T i '' (univ ×ˢ closedBall (0 : ℂ) ρ)) ×ˢ
      (T i '' (univ ×ˢ closedBall (0 : ℂ) ρ)), Θ p = 0) :
    ∃ π : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ, IsSmoothForm I₂ π ∧
      extDeriv I₂ π = Θ ∧ pullback I₂ I₂ Prod.swap π = -π ∧
      ∀ p ∉ (T i '' (univ ×ˢ closedBall (0 : ℂ) ρ')) ×ˢ
        (T i '' (univ ×ˢ closedBall (0 : ℂ) ρ')), π p = 0 := by
  set c := (ρ' - 2 * ρ) / 4 with hcdef
  have hc : 0 < c := by rw [hcdef]; linarith
  set R := ρ / c + 1 / 2 with hRdef
  have hR : 0 ≤ R := by rw [hRdef]; positivity
  set Φ := T.squareMap i c
  set U : Set SquareModel :=
    ((((univ : Set (ℝ × ℝ)) ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ)) ×ˢ
      (univ : Set ℝ) with hUdef
  have hU : U = univ := by simp [hUdef]
  set Θ' := pullback J₆ I₂ Φ Θ
  have hΦs := T.contMDiff_squareMap i c
  have hΘ' : IsSmoothFormOn J₆ U Θ' :=
    ((hΘ.isSmoothFormOn univ).pullback isOpen_univ (fun q _ => hΦs q) (mapsTo_univ _ _)).mono
      (subset_univ _)
  have hdΘ' : ∀ q ∈ U, extDeriv J₆ Θ' q = 0 := fun q _ => by
    rw [(hΘ.isSmoothFormOn univ).extDeriv_pullback isOpen_univ (fun q _ => hΦs q)
      (mapsTo_univ _ _) (mem_univ q), hd]
    ext v
    rw [pullback_apply]
    rfl
  have hout : ∀ {r : ℝ}, r ∉ Ioo (-R) R → ρ < |c * r| := fun {r} hr => by
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hr
    have : R ≤ |r| := by
      rcases hr with h | h
      · exact le_trans (by linarith) (neg_le_abs r)
      · exact h.trans (le_abs_self r)
    rw [abs_mul, abs_of_pos hc]
    have h2 : c * R = ρ + c / 2 := by rw [hRdef]; field_simp
    nlinarith
  have hmem : ∀ {σ : ℝ} {z : ℂ} {θ : ℝ}, T i (θ, z) ∈ T i '' (univ ×ˢ closedBall (0 : ℂ) σ) →
      ‖z‖ ≤ σ := by
    rintro σ z θ ⟨⟨t, w⟩, ⟨-, hw⟩, e⟩
    rw [← (T.injective e).2.1]
    exact mem_closedBall_zero_iff.1 hw
  have hcube : IsSupportedOnCubes (I := 𝓘(ℝ, ℝ × ℝ)) univ (-R) R Θ' := by
    rintro ⟨θ, θ'⟩ - r s t u h
    ext v
    refine (pullback_apply _ _ _ _).trans ?_
    rw [hsupp _ fun hp => ?_]
    · rfl
    have h1 := hmem (θ := θ) (z := c • (⟨r, s⟩ : ℂ)) hp.1
    have h2 := hmem (θ := θ') (z := c • (⟨t, u⟩ : ℂ)) hp.2
    have e1 := (Complex.abs_re_le_norm _).trans h1
    have e2 := (Complex.abs_im_le_norm _).trans h1
    have e3 := (Complex.abs_re_le_norm _).trans h2
    have e4 := (Complex.abs_im_le_norm _).trans h2
    simp at e1 e2 e3 e4
    rcases h with h | h | h | h <;> · have := hout h; rw [abs_mul] at this; linarith
  set P := fourPrimitive (I := 𝓘(ℝ, ℝ × ℝ)) Θ' (-R) R
  have hP : IsSmoothFormOn J₆ univ P :=
    hU ▸ IsSmoothFormOn.fourPrimitive isOpen_univ hΘ'
  have hspec := fun (θ : ℝ × ℝ) r s t u => fourPrimitive_spec (I := 𝓘(ℝ, ℝ × ℝ)) isOpen_univ
    (show -R ≤ R by linarith) hΘ' hdΘ' hcube (mem_univ θ) r s t u
  have hper : ∀ m l : ℤ, ∀ q,
      pullback J₆ J₆ (squareShift (m * (2 * Real.pi), l * (2 * Real.pi))) P q = P q := by
    intro m l q
    set a : ℝ × ℝ := (m * (2 * Real.pi), l * (2 * Real.pi))
    have hΘs : pullback J₆ J₆ (squareShift a) Θ' = Θ' := funext fun z => by
      ext v
      refine (pullback_apply _ _ _ _).trans ((pullback_apply _ _ _ _).trans
        (Eq.trans ?_ (pullback_apply _ _ _ _).symm))
      have he : Φ ∘ squareShift a = Φ := funext (T.squareMap_squareShift i c m l)
      have hm : mfderiv J₆ I₂ Φ z = (mfderiv J₆ I₂ Φ (squareShift a z)).comp
          (mfderiv J₆ J₆ (squareShift a) z) := by
        conv_lhs => rw [← he]
        exact mfderiv_comp z (hΦs.mdifferentiableAt (by simp))
          ((contMDiff_squareShift a).mdifferentiableAt (by simp))
      rw [hm]
      exact congrArg (fun y => (show (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
        [⋀^Fin 3]→L[ℝ] ℝ from Θ y) _) (T.squareMap_squareShift i c m l z)
    refine (pullback_fourPrimitive (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ))
      (f := fun y : ℝ × ℝ => a + y) isOpen_univ hΘ' isOpen_univ
      (fun y _ => (contDiff_const.add contDiff_id).contMDiff y) (mapsTo_univ _ _)
      (mem_univ q.1.1.1.1)).trans ?_
    exact congrArg (fun A => fourPrimitive (I := 𝓘(ℝ, ℝ × ℝ)) A (-R) R q) hΘs
  have hΦl : ∀ q ∈ (univ : Set SquareModel), IsLocalDiffeomorphAt J₆ I₂ ∞ Φ q :=
    fun q _ => T.isLocalDiffeomorphAt_squareMap i hc.ne' q
  have hdesc := T.isDescending_squareMap i hc.ne' hper
  set π₀ := descendForm J₆ I₂ Φ univ P
  set C := (T i '' (univ ×ˢ closedBall (0 : ℂ) ρ')) ×ˢ (T i '' (univ ×ˢ closedBall (0 : ℂ) ρ'))
  have hC : IsClosed C := (T.isClosed_image_tube i ρ').prod (T.isClosed_image_tube i ρ')
  have hπ0 : ∀ p ∉ C, π₀ p = 0 := fun p hp => by
    by_cases hpi : p ∈ Φ '' univ
    · obtain ⟨⟨⟨⟨⟨⟨θ, θ'⟩, r⟩, s⟩, t⟩, u⟩, -, rfl⟩ := hpi
      have hz : P (((((θ, θ'), r), s), t), u) = 0 := by
        refine (hspec (θ, θ') r s t u).2 ?_
        by_contra hin
        push Not at hin
        obtain ⟨h1, h2, h3, h4⟩ := hin
        have hb : ∀ {x y : ℝ}, x ∈ Icc (-R - 1 / 2) (R + 1 / 2) →
            y ∈ Icc (-R - 1 / 2) (R + 1 / 2) → ‖c • (⟨x, y⟩ : ℂ)‖ ≤ ρ' := by
          intro x y hx hy
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
          have hn : ‖(⟨x, y⟩ : ℂ)‖ ≤ |x| + |y| := Complex.norm_le_abs_re_add_abs_im _
          have hxa : |x| ≤ R + 1 / 2 := abs_le.2 ⟨by linarith [hx.1], hx.2⟩
          have hya : |y| ≤ R + 1 / 2 := abs_le.2 ⟨by linarith [hy.1], hy.2⟩
          have h2 : c * R = ρ + c / 2 := by rw [hRdef]; field_simp
          nlinarith [mul_le_mul_of_nonneg_left (hn.trans (add_le_add hxa hya)) hc.le]
        exact hp ⟨⟨(θ, c • (⟨r, s⟩ : ℂ)), ⟨mem_univ _, mem_closedBall_zero_iff.2 (hb h1 h2)⟩, rfl⟩,
          ⟨(θ', c • (⟨t, u⟩ : ℂ)), ⟨mem_univ _, mem_closedBall_zero_iff.2 (hb h3 h4)⟩, rfl⟩⟩
      refine eqOn_image_of_pullback_eqOn (η' := 0) (D := {(((((θ, θ'), r), s), t), u)})
        (fun x _ => hΦl x (mem_univ x)) (fun x hx => ?_) ⟨_, rfl, rfl⟩
      rw [mem_singleton_iff] at hx
      rw [pullback_descendForm hΦl hdesc (mem_univ x), hx, hz]
      ext v
      rw [pullback_apply]
      rfl
    · exact dif_neg hpi
  have hopen : IsOpen (Φ '' univ) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨q, -, rfl⟩
    obtain ⟨F, hq, hF⟩ := hΦl q (mem_univ q)
    filter_upwards [F.open_target.mem_nhds (by rw [hF hq]; exact F.map_source' hq)] with y hy
    exact ⟨F.symm y, mem_univ _, (hF (F.map_target' hy)).trans (F.right_inv' hy)⟩
  have hπs : IsSmoothForm I₂ π₀ := IsSmoothFormOn.isSmoothForm fun p _ => by
    by_cases hp : p ∈ C
    · have : p ∈ Φ '' univ := by
        obtain ⟨⟨a, -, ha⟩, ⟨b, -, hb⟩⟩ := hp
        obtain ⟨q, hq⟩ := (bijective_squareCoord hc.ne').2 (a, b)
        refine ⟨q, mem_univ _, Prod.ext ?_ ?_⟩
        · show T i (squareFst c q) = p.1
          exact (congrArg (T i) (Prod.ext_iff.1 hq).1).trans ha
        · show T i (squareSnd c q) = p.2
          exact (congrArg (T i) (Prod.ext_iff.1 hq).2).trans hb
      exact hP.descendForm isOpen_univ hΦl hdesc p this
    · exact (isSmoothFormOn_zero (U := Cᶜ)).congr hC.isOpen_compl hπ0 p hp
  have hdπ : extDeriv I₂ π₀ = Θ := funext fun p => by
    by_cases hp : p ∈ Φ '' univ
    · refine eqOn_image_of_pullback_eqOn hΦl (fun q hq => ?_) hp
      rw [pullback_extDeriv_descendForm isOpen_univ hΦl hP hdesc hq]
      obtain ⟨⟨⟨⟨⟨θ, r⟩, s⟩, t⟩, u⟩⟩ := q, hq
      exact (hspec θ r s t u).1
    · have hpC : p ∉ C := fun h => hp (by
        obtain ⟨⟨a, -, ha⟩, ⟨b, -, hb⟩⟩ := h
        obtain ⟨q, hq⟩ := (bijective_squareCoord hc.ne').2 (a, b)
        refine ⟨q, mem_univ _, Prod.ext ?_ ?_⟩
        · show T i (squareFst c q) = p.1
          exact (congrArg (T i) (Prod.ext_iff.1 hq).1).trans ha
        · show T i (squareSnd c q) = p.2
          exact (congrArg (T i) (Prod.ext_iff.1 hq).2).trans hb)
      have hz : Θ p = 0 := hsupp p fun h => hpC (prod_mono
        (image_mono (prod_mono subset_rfl (closedBall_subset_closedBall (by linarith))))
        (image_mono (prod_mono subset_rfl (closedBall_subset_closedBall (by linarith)))) h)
      rw [extDeriv_congr_of_eqOn (η' := 0) hC.isOpen_compl hπ0 hpC, hz,
        ← zero_smul ℝ (0 : (y : M × M) → TangentSpace I₂ y [⋀^Fin 2]→L[ℝ] ℝ),
        Manifold.extDeriv_smul, zero_smul]
      rfl
  have hsw : ∀ p : M × M, p ∉ C → p.swap ∉ C := fun p hp h => hp ⟨h.2, h.1⟩
  have hswap : ContMDiff I₂ I₂ ∞ (Prod.swap : M × M → M × M) :=
    contMDiff_snd.prodMk contMDiff_fst
  set π₁ := pullback I₂ I₂ Prod.swap π₀
  have hπ₁ : IsSmoothFormOn I₂ univ π₁ :=
    (hπs.isSmoothFormOn univ).pullback isOpen_univ (fun p _ => hswap p) (mapsTo_univ _ _)
  have hinv : ∀ k (α : (p : M × M) → TangentSpace I₂ p [⋀^Fin k]→L[ℝ] ℝ),
      pullback I₂ I₂ Prod.swap (pullback I₂ I₂ Prod.swap α) = α := fun k α => funext fun p => by
    ext v
    rw [pullback_apply, pullback_apply]
    have h := mfderiv_comp p (hswap.mdifferentiableAt (by simp) : MDifferentiableAt I₂ I₂
      (Prod.swap : M × M → M × M) p.swap) (hswap.mdifferentiableAt (by simp))
    rw [show (Prod.swap : M × M → M × M) ∘ Prod.swap = id from funext Prod.swap_swap,
      mfderiv_id] at h
    exact congrArg (fun w => α p w) (funext fun j => (congrArg (fun A => A (v j)) h).symm)
  refine ⟨(1 / 2 : ℝ) • (π₀ - π₁), (((hπs.isSmoothFormOn univ).sub hπ₁).smul _).isSmoothForm,
    funext fun p => ?_, ?_, fun p hp => ?_⟩
  · rw [Manifold.extDeriv_smul, Pi.smul_apply,
      (hπs.isSmoothFormOn univ).extDeriv_sub hπ₁ (mem_univ p),
      (hπs.isSmoothFormOn univ).extDeriv_pullback isOpen_univ (fun p _ => hswap p)
        (mapsTo_univ _ _) (mem_univ p), hdπ, hs, Pi.neg_apply, sub_neg_eq_add, ← two_smul ℝ,
      smul_smul]
    norm_num
  · funext p
    ext v
    have e := congrArg (fun A => A p v) (hinv 2 π₀)
    simp only [pullback_apply] at e
    simp only [π₁, pullback_apply, Pi.neg_apply, Pi.smul_apply, Pi.sub_apply,
      ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.sub_apply, smul_eq_mul]
    rw [e]
    ring
  · ext v
    simp only [π₁, Pi.smul_apply, Pi.sub_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.sub_apply, pullback_apply]
    rw [hπ0 p hp, hπ0 _ (hsw p hp)]
    simp

end Knot.Tube

end
