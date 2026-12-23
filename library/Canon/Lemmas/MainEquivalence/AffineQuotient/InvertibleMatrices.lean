import Canon.DerivedGeometry.ClassifyingMap
import Canon.Lemmas.AlgebraicGroup.GeneralLinearHopf
import Canon.Lemmas.Comodule.ExternalTensor
import Canon.Lemmas.MainEquivalence.HighestParts.InverseMatrix
import Canon.MainEquivalence.MatrixAction

/-!
# Invertible matrices as points of the general linear group

The functions on invertible `n × n` matrices have the points of the general linear group.  Let `v`
be a representation of an affine group `G` by matrices.  Pairs `(g, h)` act on invertible matrices
by `x ↦ v(g) x v(h)⁻¹`, which is multiplication in `GL_n` from two sides.

## Main definitions

* `MainEquivalence.InvertibleFunctions k n`: the functions on invertible matrices.
* `MainEquivalence.matrixPoint x`: the point of the general linear group of an invertible matrix.

## Main results

* `HopfAlgebra.exists_bialgHom_entry_eq_of_det`: a faithful representation, as a closed subgroup.
* `MainEquivalence.bijective_matrixPoint`: the points are the same.
* `MainEquivalence.matrixPoint_translate`: the action from two sides.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry FDComod HopfAlgebra HopfAlgebra.GeneralLinearQuotient
  Module.GeneralLinearBasis SatakeTheory.DerivedFoundations TensorProduct

namespace HopfAlgebra

variable {k : Type u} [Field k] {n : ℕ} {H : Type u} [CommRing H] [HopfAlgebra k H]
  {c : Fin n → Fin n → H}

/-- **A faithful representation embeds a group in the general linear group**: its matrix, with the
inverse of the determinant, generates the functions on the group. -/
theorem exists_bialgHom_entry_eq_of_det (hc : FDComod.IsComatrix (k := k) c)
    (hgen : Algebra.adjoin k (insert (antipode k (Matrix.of c).det)
      (Set.range fun p : Fin n × Fin n => c p.1 p.2)) = ⊤) :
    ∃ π : CoordRing k n →ₐc[k] H, Function.Surjective π ∧ ∀ i j, π (entry k n i j) = c i j := by
  let f : CoordRing k n →ₐ[k] H := (points k n H).symm (comatrixUnit hc)
  have hf : ∀ i j, f (entry k n i j) = c i j := fun i j =>
    congrArg (fun U : (Matrix (Fin n) (Fin n) H)ˣ => (U : Matrix (Fin n) (Fin n) H) i j)
      ((points k n H).apply_symm_apply (comatrixUnit hc))
  refine ⟨BialgHom.ofAlgHom f ?_ ?_, (AlgHom.range_eq_top f).1 (eq_top_iff.2 (hgen ▸
    Algebra.adjoin_le (Set.insert_subset ⟨((universalMatrix k n)⁻¹ : (Matrix (Fin n) (Fin n)
      (CoordRing k n))ˣ).val.det, ?_⟩ ?_))), hf⟩
  · exact GeneralLinearQuotient.algHom_ext fun i j => by simp [counit_entry, hf, hc.2]
  · exact GeneralLinearQuotient.algHom_ext fun i j => by simp [comul_entry, hf, hc.1]
  · have h : Units.map f.toRingHom.mapMatrix.toMonoidHom (universalMatrix k n) = comatrixUnit hc :=
      Units.ext (Matrix.ext hf)
    exact (f.map_det _).trans (.trans (congrArg (fun U : (Matrix (Fin n) (Fin n) H)ˣ =>
      (U⁻¹).val.det) h) ((antipodeAlgHom k H).map_det _).symm)
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    exact ⟨entry k n i j, hf i j⟩

end HopfAlgebra

namespace MainEquivalence

variable {k : Type u} [Field k] {n : ℕ}

variable (k n) in
/-- The functions on invertible matrices. -/
abbrev InvertibleFunctions : Type u :=
  Localization.Away (Matrix.mvPolynomialX (Fin n) (Fin n) k).det

variable (k n) in
/-- The functions on the general linear group, as functions on invertible matrices. -/
def toInvertibleFunctions : CoordRing k n →ₐ[k] InvertibleFunctions k n :=
  (points k n _).symm (Matrix.GeneralLinearGroup.mk'' ((Matrix.mvPolynomialX (Fin n) (Fin n) k).map
    (algebraMap _ (InvertibleFunctions k n))) ((congrArg IsUnit (RingHom.map_det _ _)).mp
      (IsLocalization.Away.algebraMap_isUnit (Matrix.mvPolynomialX (Fin n) (Fin n) k).det)))

theorem toInvertibleFunctions_entry (i j : Fin n) :
    toInvertibleFunctions k n (entry k n i j) = algebraMap _ _ (MvPolynomial.X (R := k) (i, j)) :=
  points_symm_apply (k := k) _ _ false i j

section Points

variable {T : Type u} [CommRing T] [Algebra k T]

/-- Maps out of the functions on the general linear group extend to functions on invertible
matrices. -/
theorem bijective_comp_toInvertibleFunctions : Function.Bijective
    fun x : InvertibleFunctions k n →ₐ[k] T => x.comp (toInvertibleFunctions k n) := by
  refine ⟨fun x y h => ?_, fun y => ?_⟩
  · refine IsLocalization.algHom_ext (A := MvPolynomial (Fin n × Fin n) k)
      (.powers (Matrix.mvPolynomialX (Fin n) (Fin n) k).det) (MvPolynomial.algHom_ext fun p => ?_)
    have := DFunLike.congr_fun h (entry k n p.1 p.2)
    simp only [AlgHom.comp_apply, toInvertibleFunctions_entry] at this
    exact this
  · let f : MvPolynomial (Fin n × Fin n) k →ₐ[k] T :=
      MvPolynomial.aeval fun p => y (entry k n p.1 p.2)
    have hf : f.mapMatrix (Matrix.mvPolynomialX (Fin n) (Fin n) k) =
        (points k n T y : Matrix (Fin n) (Fin n) T) := by
      ext i j
      simp [f]
      rfl
    have hu (d : Submonoid.powers (Matrix.mvPolynomialX (Fin n) (Fin n) k).det) : IsUnit (f d) := by
      obtain ⟨_, m, rfl⟩ := d
      rw [map_pow, f.map_det, hf]
      exact (Matrix.isUnits_det_units _).pow m
    refine ⟨IsLocalization.liftAlgHom hu, algHom_ext fun i j => ?_⟩
    rw [AlgHom.comp_apply, toInvertibleFunctions_entry, IsLocalization.liftAlgHom_apply,
      IsLocalization.lift_eq]
    simp [f]

/-- The entries of the matrix `v(g) x w(g)⁻¹`. -/
theorem translate_generalLinearCoaction {H : Type u} [CommRing H] [HopfAlgebra k H]
    {v w : Fin n → Fin n → H} (hv : FDComod.IsComatrix (k := k) v)
    (hw : FDComod.IsComatrix (k := k) w) (g : H →ₐ[k] T) (x : InvertibleFunctions k n →ₐ[k] T)
    (i j : Fin n) : SatakeTheory.DerivedFoundations.translate (generalLinearCoaction hv hw).coact g x
      (toInvertibleFunctions k n (entry k n i j)) = ∑ q : Fin n × Fin n,
        g (v i q.1) * x (toInvertibleFunctions k n (entry k n q.1 q.2)) *
          g (antipode k (w q.2 j)) := by
  have h := DFunLike.congr_fun (awayCoaction_comp (R' := InvertibleFunctions k n) _
    (isUnit_det_mul hv hw) (matrixCoaction_det hv hw)) (MvPolynomial.X (i, j))
  simp only [toInvertibleFunctions_entry]
  refine (congrArg (Algebra.TensorProduct.productMap g x) h).trans ?_
  simp [matrixCoaction, mul_right_comm]

end Points

variable {T : CommAlgCat.{u} k}

/-- The point of the general linear group of an invertible matrix. -/
def matrixPoint (x : InvertibleFunctions k n →ₐ[k] T) : Points k (CoordRing k n) T :=
  Points.ofAlgHom k _ (x.comp (toInvertibleFunctions k n))

/-- **Invertible matrices are the points of the general linear group.** -/
theorem bijective_matrixPoint : Function.Bijective (matrixPoint (k := k) (n := n) (T := T)) :=
  bijective_ofAlgHom.comp bijective_comp_toInvertibleFunctions

/-- **The action from two sides** is multiplication in the general linear group. -/
theorem matrixPoint_translate {H : Type u} [CommRing H] [HopfAlgebra k H] {v : Fin n → Fin n → H}
    (hv : FDComod.IsComatrix (k := k) v) {π : CoordRing k n →ₐc[k] H}
    (hπ : ∀ i j, π (entry k n i j) = v i j) (g : Points k (H ⊗[k] H) T)
    (x : InvertibleFunctions k n →ₐ[k] T) :
    matrixPoint (SatakeTheory.DerivedFoundations.translate (generalLinearCoaction
      (hv.map (i := includeLeftBialgHom k H H)) (hv.map (i := includeRightBialgHom k H H))).coact
        (algHom g) x) =
      pointsPrecomp π T (pointsPrecomp (includeLeftBialgHom k H H) T g) * matrixPoint x *
        (pointsPrecomp π T (pointsPrecomp (includeRightBialgHom k H H) T g))⁻¹ := by
  refine eq_mul_inv_of_mul_eq (algHom_injective (algHom_ext fun i j => ?_))
  have h₁ (p q : Points k (CoordRing k n) T) : algHom (p * q) (entry k n i j) =
      ∑ l, algHom p (entry k n i l) * algHom q (entry k n l j) := by
    rw [algHom_mul, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, comul_entry, map_sum]
    simp
  have h₂ (i j : Fin n) (r : Points k H T) :
      algHom (pointsPrecomp π T r) (entry k n i j) = algHom r (v i j) :=
    congrArg (algHom r) (hπ i j)
  have h₃ (q : Fin n) : ∑ l, algHom g (antipode k (includeRightBialgHom k H H (v q l))) *
      algHom g (includeRightBialgHom k H H (v l j)) = if q = j then 1 else 0 := by
    simp only [← map_mul, ← map_sum]
    rw [(hv.map (i := includeRightBialgHom k H H)).sum_antipode_mul]
    simp [apply_ite (algHom g)]
  rw [h₁, h₁]
  simp only [h₂, matrixPoint, algHom_ofAlgHom, AlgHom.comp_apply, translate_generalLinearCoaction,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  change ∑ q : Fin n × Fin n, ∑ l, _ * _ * _ * algHom g (includeRightBialgHom k H H (v l j)) = _
  simp only [mul_assoc, ← Finset.mul_sum, h₃, Fintype.sum_prod_type]
  simp
  rfl

end MainEquivalence

end
