import Canon.Lemmas.Links3.Proofs.QuantumGroup.CoordinateSL
import Canon.Published3.QuantumGroup.OqSLLift
import Canon.Published3.QuantumGroup.QSign
import Canon.QuantumGroup.GlRMatrix

/-!
# Points of the quantum `SL(n)` in two presentations

The data of the presentation of the quantum coordinate algebra of `SL(n)` by an `R`-matrix and an
antisymmetric tensor are the official ones, and so are its points, its homomorphisms, its counit and
its restriction to the centre.

## Main results

* `rMatrix_eq`, `qSign_eq`: the `R`-matrix and the signs.
* `isQuantumSLMatrix_iff_isQuantumSLPoint`, `lift_eq`: the points and their homomorphisms.
* `counit_eq`, `centralCharacter_eq`: the counit and the restriction to the centre.
-/

noncomputable section

open QuantumGroup

namespace Published3.Links.CoordinateSL

variable {R : Type*} [CommRing R] {n : ℕ} (q : Rˣ)

/-- The `R`-matrix of the presentation is the official one after the exchange of the two factors. -/
theorem rMatrix_eq :
    Canon.CoordinateSL.rMatrix q = (glRMatrix q n).submatrix id Prod.swap := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Canon.CoordinateSL.rMatrix, glRMatrix, Matrix.of_apply, Matrix.submatrix_apply, id,
    Prod.swap_prod_mk, Prod.mk.injEq]
  congr 1
  · exact if_congr ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩ rfl rfl
  · refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro ⟨⟨rfl, rfl⟩, h⟩
      exact ⟨h, rfl, rfl⟩
    · rintro ⟨h, rfl, rfl⟩
      exact ⟨⟨rfl, rfl⟩, h⟩

/-- The signs of the presentation are the quantum signs for the inverse parameter. -/
theorem qSign_eq (m : Fin n → Fin n) :
    (Canon.CoordinateSL.qSign q m : R) = Published3.qSign (↑q⁻¹ : R) m :=
  rfl

variable {q} {A : Type*} [Ring A] [Algebra R A]

/-- The matrices that satisfy the relations of the presentation are the points of the quantum
`SL(n)`. -/
theorem isQuantumSLMatrix_iff_isQuantumSLPoint {X : Matrix (Fin n) (Fin n) A} :
    Canon.CoordinateSL.IsQuantumSLMatrix R q X ↔ Published3.IsQuantumSLPoint q X :=
  isQuantumSLMatrix_iff.trans ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-- The homomorphism given by a point, on the generators. -/
theorem lift_equiv_gen (X : {X : Fin n → Fin n → A // IsQuantumSLPoint q X}) (i j : Fin n) :
    Published3.OqSL.lift q n A X (equiv n q (Canon.CoordinateSL.gen n q i j)) = X.1 i j := by
  rw [equiv_gen]
  exact QuantumGroup.OqSL.lift_x X.1 (rel_iff.2 ⟨X.2.isQMatrix, X.2.qdet_eq_one⟩) i j

/-- The homomorphism given by a point is the official one. -/
theorem lift_eq (X : Matrix (Fin n) (Fin n) A) (hX : Canon.CoordinateSL.IsQuantumSLMatrix R q X) :
    Canon.CoordinateSL.lift X hX =
      (Published3.OqSL.lift q n A ⟨X, isQuantumSLMatrix_iff_isQuantumSLPoint.1 hX⟩).comp
        (equiv n q : Canon.CoordinateSL n q →ₐ[R] (OqSL R q n).1) :=
  Canon.CoordinateSL.algHom_ext fun i j => by
    rw [Canon.CoordinateSL.lift_gen]
    exact (lift_equiv_gen ⟨X, isQuantumSLMatrix_iff_isQuantumSLPoint.1 hX⟩ i j).symm

variable (n q)

/-- The counits agree. -/
theorem counit_eq (x : Canon.CoordinateSL n q) :
    Canon.CoordinateSL.counit n q x =
      Coalgebra.counit (R := R) (A := (OqSL R q n).1) (equiv n q x) :=
  (CoalgHomClass.counit_comp_apply (equiv n q) x).symm

/-- The restrictions to the centre agree. -/
theorem centralCharacter_eq [NeZero n] :
    Canon.CoordinateSL.centralCharacter n q =
      (AddMonoidAlgebra.toMultiplicativeAlgEquiv R R (ZMod n)).toAlgHom.comp
        ((Published3.OqSL.restrictCentre q n).comp
          (equiv n q : Canon.CoordinateSL n q →ₐ[R] (OqSL R q n).1)) :=
  Canon.CoordinateSL.algHom_ext fun i j => by
    rw [Canon.CoordinateSL.centralCharacter_gen]
    refine Eq.trans ?_ (congrArg (AddMonoidAlgebra.toMultiplicativeAlgEquiv R R (ZMod n))
      (lift_equiv_gen _ i j)).symm
    dsimp only
    split_ifs
    · exact (AddMonoidAlgebra.toMultiplicativeAlgEquiv_single ..).symm
    · exact (map_zero _).symm

end Published3.Links.CoordinateSL
