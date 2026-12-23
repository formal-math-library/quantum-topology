/-
Signs of common points in a product with the line.
-/
import Canon.Lemmas.FurtherTheory.IntersectionNumber
import Canon.Lemmas.LinearAlgebra.Orientation.ProdBasis
import Canon.Lemmas.Manifold.Orientation.Line

/-!
# Signs of common points through bases

The sign of a common point of two maps is that of the determinant of the images of positive bases.
In a product `N × ℝ`, the determinant is expanded along the row of the coordinate in `ℝ`.

## Main results

* `Manifold.intersectionSign_eq_sign_append`: the sign as a determinant.
* `Manifold.prodLineBasis_det`: the expansion of the determinant.
-/

open Module Set Function
open scoped Manifold

noncomputable section

namespace Manifold

/-- Every orientation of a space of positive dimension is that of a basis. -/
theorem exists_fin_basis_orientation_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {p : ℕ} [NeZero p] (hE : finrank ℝ E = p)
    (o : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    ∃ b : Basis (Fin p) ℝ E, (b.reindex (finCongr hE.symm)).orientation = o := by
  subst hE
  exact ⟨o.someBasis (Fintype.card_fin _), by
    rw [finCongr_refl, Basis.reindex_refl, o.someBasis_orientation]⟩

section Line

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {p : ℕ}

/-- A basis of `E × ℝ`: a basis of `E`, followed by the unit vector of the line. -/
def prodLineBasis (v : Basis (Fin p) ℝ E) : Basis (Fin (p + 1)) ℝ (E × ℝ) :=
  (v.prod (Basis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv

/-- The determinant in `E × ℝ`, expanded along the coordinate of the line. -/
theorem prodLineBasis_det (v : Basis (Fin p) ℝ E) (w : Fin (p + 1) → E × ℝ) :
    (prodLineBasis v).det w =
      ∑ j : Fin (p + 1),
        (-1 : ℝ) ^ (p + (j : ℕ)) * (w j).2 * v.det fun i => (w (j.succAbove i)).1 := by
  rw [Basis.det_apply, Matrix.det_succ_row _ (Fin.last p)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : (prodLineBasis v).toMatrix w (Fin.last p) j = (w j).2 := by
    rw [show Fin.last p = Fin.natAdd p (0 : Fin 1) from rfl, prodLineBasis, Basis.toMatrix_apply,
      Basis.repr_reindex_apply, finSumFinEquiv_symm_apply_natAdd]
    simp
  rw [h1, Fin.val_last, Basis.det_apply]
  congr 2
  ext i k
  rw [Matrix.submatrix_apply, Fin.succAbove_last,
    show Fin.castSucc i = Fin.castAdd 1 i from rfl, prodLineBasis, Basis.toMatrix_apply,
    Basis.repr_reindex_apply, finSumFinEquiv_symm_apply_castAdd, Basis.toMatrix_apply]
  simp

/-- The determinant of four vectors, the last of which alone leaves `E`. -/
theorem prodLineBasis_det_last (v : Basis (Fin 3) ℝ E) (a b c d : E) :
    (prodLineBasis v).det ![(a, 0), (b, 0), (c, 0), (d, 1)] = v.det ![a, b, c] := by
  rw [prodLineBasis_det, Fin.sum_univ_four, show (fun i : Fin 3 =>
    (![(a, (0 : ℝ)), (b, 0), (c, 0), (d, 1)] ((3 : Fin 4).succAbove i)).1) = ![a, b, c] from
      funext fun i => by fin_cases i <;> rfl]
  simp
  ring

/-- The determinant of four vectors, the first of which alone leaves `E`. -/
theorem prodLineBasis_det_first (v : Basis (Fin 3) ℝ E) (a b c d : E) (s : ℝ) :
    (prodLineBasis v).det ![(a, s), (b, 0), (c, 0), (d, 0)] = -(s * v.det ![b, c, d]) := by
  rw [prodLineBasis_det, Fin.sum_univ_four, show (fun i : Fin 3 =>
    (![(a, s), (b, 0), (c, 0), (d, 0)] ((0 : Fin 4).succAbove i)).1) = ![b, c, d] from
      funext fun i => by fin_cases i <;> rfl]
  simp
  ring

end Line

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN 1 N]
  {oA : Orientation IA A} {oB : Orientation IB B} {oN : Orientation IN N} {p q : ℕ}

/-- The sign of a common point is that of the determinant of the images of positive bases. -/
theorem intersectionSign_eq_sign_append (hA : finrank ℝ EA = p) (hB : finrank ℝ EB = q)
    (hN : finrank ℝ EN = p + q) {f : A → N} {g : B → N} {a : A} {b : B} (hab : f a = g b)
    {u : Basis (Fin p) ℝ EA} (hu : (u.reindex (finCongr hA.symm)).orientation = oA.toFun a)
    {w : Basis (Fin q) ℝ EB} (hw : (w.reindex (finCongr hB.symm)).orientation = oB.toFun b)
    {v : Basis (Fin (p + q)) ℝ EN}
    (hv : (v.reindex (finCongr hN.symm)).orientation = oN.toFun (f a)) :
    intersectionSign oA oB oN f g a b =
      SignType.sign (v.det (Fin.append (fun i => (show EN from mfderiv IA IN f a (u i)))
        fun j => (show EN from mfderiv IB IN g b (w j)))) := by
  subst hA hB
  rw [finCongr_refl, Basis.reindex_refl] at hu hw
  rw [FurtherTheory.intersectionSign_eq_sign_det oA oB oN hN.symm hab hu hw hv, ← Basis.det_apply,
    Basis.det_reindex]
  rfl

/-- The orientation of a product with the line in terms of bases. -/
theorem prodLineBasis_orientation (hN : finrank ℝ EN = p) {v : Basis (Fin p) ℝ EN} {y : N × ℝ}
    (hv : (v.reindex (finCongr hN.symm)).orientation = oN.toFun y.1)
    (h : finrank ℝ (EN × ℝ) = p + 1) :
    ((prodLineBasis v).reindex (finCongr h.symm)).orientation = (oN.prod lineOrientation).toFun y :=
  (_root_.Orientation.prod_reindex_orientation hN (finrank_self ℝ) v _ h.symm).symm.trans
    (congrArg (fun o => _root_.Orientation.prod o _) hv)

end Manifold
