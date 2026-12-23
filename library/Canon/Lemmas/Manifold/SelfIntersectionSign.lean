/-
Double point signs of surfaces in 4-manifolds, with the example of an immersed plane with one
double point.
-/
import Canon.Lemmas.Manifold.Intersection
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Signs of double points of surfaces in 4-manifolds

The two orders of a double point of a surface have the same sign, so the sum of the signs over
all ordered pairs of distinct points is even.  The plane `(x, y) ↦ (x² - 1, y, x³ - x, x y)` of
four-space has one double point, and this sum is `-2` for it.
-/

open scoped Manifold
open Module Function

noncomputable section

namespace Manifold

section General

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN 1 N]

/-- For a surface the two orders of a double point have the same sign. -/
theorem intersectionSign_symm_of_finrank_eq_two (hA : finrank ℝ EA = 2) (oA : Orientation IA A)
    (oN : Orientation IN N) (g : A → N) (a b : A) :
    intersectionSign oA oA oN g g b a = intersectionSign oA oA oN g g a b := by
  rw [intersectionSign_swap oA oA oN g g a b, hA]
  norm_num

open scoped Classical in
/-- For a surface the sum over the ordered pairs of distinct points is even. -/
theorem two_dvd_finsum_intersectionSign_pair (hA : finrank ℝ EA = 2) (oA : Orientation IA A)
    (oN : Orientation IN N) (g : A → N) :
    2 ∣ ∑ᶠ p : A × A, if p.1 = p.2 then 0 else intersectionSign oA oA oN g g p.1 p.2 := by
  set F : A × A → ℤ :=
    fun p => if p.1 = p.2 then 0 else intersectionSign oA oA oN g g p.1 p.2 with hF
  by_cases hfin : F.HasFiniteSupport
  · rw [finsum_eq_sum F hfin]
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_
    rw [Int.cast_sum]
    have hswap : ∀ p, F p.swap = F p := fun p => by
      simp only [hF, Prod.fst_swap, Prod.snd_swap, eq_comm (a := p.2)]
      split_ifs
      · rfl
      · exact intersectionSign_symm_of_finrank_eq_two hA oA oN g p.1 p.2
    refine Finset.sum_involution (fun p _ => p.swap) (fun p _ => ?_) (fun p hp h => ?_)
      (fun p hp => ?_) (fun p _ => Prod.swap_swap p)
    · rw [hswap, CharTwo.add_self_eq_zero]
    · intro hpe
      have : p.1 = p.2 := (congrArg Prod.fst hpe).symm
      simp [hF, this] at h
    · exact (Set.Finite.mem_toFinset _).2 (show F p.swap ≠ 0 from
        (hswap p).symm ▸ (Set.Finite.mem_toFinset _).1 hp)
  · rw [finsum_of_not_hasFiniteSupport hfin]
    exact dvd_zero 2

end General

namespace WhitneyPlane

/-- The orientation of the plane in which `(1, 0)`, `(0, 1)` is positive. -/
def planeOrientation : _root_.Orientation ℝ (ℝ × ℝ) (Fin (finrank ℝ (ℝ × ℝ))) :=
  ((Basis.finTwoProd ℝ).reindex (finCongr (by simp))).orientation

/-- The oriented plane. -/
def oPlane : Orientation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) := Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) planeOrientation

/-- Four-space as the product of two oriented planes. -/
def oFour : Orientation 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) ((ℝ × ℝ) × (ℝ × ℝ)) :=
  Orientation.ofModel _ (_root_.Orientation.prod planeOrientation planeOrientation)

/-- The immersed plane with one double point, at the origin of four-space. -/
def whitneyPlane (p : ℝ × ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  ((p.1 * p.1 - 1, p.2), (p.1 * p.1 * p.1 - p.1, p.1 * p.2))

/-- The differential of `whitneyPlane`. -/
def whitneyDeriv (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) :=
  let X := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Y := ContinuousLinearMap.snd ℝ ℝ ℝ
  (((2 * p.1) • X).prod Y).prod (((3 * (p.1 * p.1) - 1) • X).prod (p.2 • X + p.1 • Y))

theorem hasFDerivAt_whitneyPlane (p : ℝ × ℝ) :
    HasFDerivAt whitneyPlane (whitneyDeriv p) p := by
  have hx : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hy : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have h := (((hx.mul hx).sub_const 1).prodMk hy).prodMk
    ((((hx.mul hx).mul hx).sub hx).prodMk (hx.mul hy))
  refine h.congr_fderiv ?_
  ext <;> simp [whitneyDeriv] <;> ring

theorem whitneyPlane_eq_iff {a b : ℝ × ℝ} (hne : a ≠ b) :
    whitneyPlane a = whitneyPlane b ↔
      (a = (1, 0) ∧ b = (-1, 0)) ∨ (a = (-1, 0) ∧ b = (1, 0)) := by
  obtain ⟨x, y⟩ := a
  obtain ⟨x', y'⟩ := b
  constructor
  · intro h
    simp only [whitneyPlane, Prod.mk.injEq] at h
    obtain ⟨⟨h1, hy⟩, h3, h4⟩ := h
    subst hy
    have hx : x' = -x := by
      rcases mul_self_eq_mul_self_iff.1 (show x * x = x' * x' by linarith) with h | h
      · exact absurd (by rw [h]) hne
      · linarith
    subst hx
    have hx0 : x ≠ 0 := fun h0 => hne (by simp [h0])
    have hy0 : y = 0 := by
      have : x * y = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hx0
    have hsq : (x - 1) * (x + 1) = 0 := by
      have : x * ((x - 1) * (x + 1)) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hx0
    subst hy0
    rcases mul_eq_zero.1 hsq with h | h
    · exact Or.inl ⟨by simp; linarith, by simp; linarith⟩
    · exact Or.inr ⟨by simp; linarith, by simp; linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> rw [h1, h2] <;> simp [whitneyPlane]

theorem intersectionSign_whitneyPlane :
    intersectionSign oPlane oPlane oFour whitneyPlane whitneyPlane (1, 0) (-1, 0) = -1 := by
  unfold oPlane oFour
  rw [intersectionSign_model_prod _ _ _ _ _ _ (by simp [whitneyPlane]),
    sumDeriv_model (hasFDerivAt_whitneyPlane _) (hasFDerivAt_whitneyPlane _)]
  suffices h : LinearMap.det (LinearMap.coprod
      (whitneyDeriv (1, 0) : ℝ × ℝ →ₗ[ℝ] (ℝ × ℝ) × (ℝ × ℝ))
      (whitneyDeriv (-1, 0) : ℝ × ℝ →ₗ[ℝ] (ℝ × ℝ) × (ℝ × ℝ))) = -16 by
    rw [h, sign_neg (by norm_num)]
    rfl
  rw [← LinearMap.det_toMatrix
    (((Basis.finTwoProd ℝ).prod (Basis.finTwoProd ℝ)).reindex finSumFinEquiv),
    Matrix.det_succ_row_zero]
  have e0 : (finSumFinEquiv (m := 2) (n := 2)).symm 0 = Sum.inl 0 := rfl
  have e1 : (finSumFinEquiv (m := 2) (n := 2)).symm 1 = Sum.inl 1 := rfl
  have e2 : (finSumFinEquiv (m := 2) (n := 2)).symm 2 = Sum.inr 0 := rfl
  have e3 : (finSumFinEquiv (m := 2) (n := 2)).symm 3 = Sum.inr 1 := rfl
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply,
    LinearMap.toMatrix_apply, Basis.repr_reindex_apply, Basis.coe_reindex, Function.comp_apply,
    Matrix.det_fin_zero, Fin.succ_zero_eq_one, Fin.sum_univ_zero]
  simp [Fin.succAbove, whitneyDeriv, e0, e1, e2, e3]
  norm_num

open scoped Classical in
/-- The signs over the ordered pairs of distinct points of the plane add up to `-2`. -/
theorem finsum_intersectionSign_whitneyPlane :
    (∑ᶠ p : (ℝ × ℝ) × (ℝ × ℝ), if p.1 = p.2 then 0
      else intersectionSign oPlane oPlane oFour whitneyPlane whitneyPlane p.1 p.2) = -2 := by
  have hA : finrank ℝ (ℝ × ℝ) = 2 := by simp
  have hne : ((1 : ℝ), (0 : ℝ)) ≠ (-1, 0) := by norm_num
  rw [finsum_eq_sum_of_support_subset _
    (s := {(((1 : ℝ), (0 : ℝ)), ((-1 : ℝ), (0 : ℝ))), ((-1, 0), (1, 0))}) (fun p hp => ?_)]
  · rw [Finset.sum_pair (by simp [hne]), if_neg hne, if_neg hne.symm,
      intersectionSign_symm_of_finrank_eq_two hA oPlane oFour whitneyPlane (1, 0) (-1, 0),
      intersectionSign_whitneyPlane]
    rfl
  · rw [Function.mem_support] at hp
    split_ifs at hp with h
    · exact absurd rfl hp
    · have he := (intersectionSign_ne_zero_iff.1 hp).1
      rcases (whitneyPlane_eq_iff h).1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [Prod.ext_iff, h1, h2]
      · simp [Prod.ext_iff, h1, h2]

open scoped Classical in
/-- For the opposite orientation of four-space they add up to `2`. -/
theorem finsum_intersectionSign_whitneyPlane_neg :
    (∑ᶠ p : (ℝ × ℝ) × (ℝ × ℝ), if p.1 = p.2 then 0
      else intersectionSign oPlane oPlane (-oFour) whitneyPlane whitneyPlane p.1 p.2) = 2 := by
  rw [← neg_eq_iff_eq_neg.2 finsum_intersectionSign_whitneyPlane, ← finsum_neg_distrib]
  refine finsum_congr fun p => ?_
  split_ifs
  · rw [neg_zero]
  · exact intersectionSign_neg_target

end WhitneyPlane

end Manifold
