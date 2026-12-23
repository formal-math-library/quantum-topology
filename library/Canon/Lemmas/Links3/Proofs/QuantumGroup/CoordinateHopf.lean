/-
The two presentations of the quantum coordinate algebra of `SL(2)` agree as Hopf algebras.
-/
import Canon.Lemmas.QuantumGroup.OqSL2.Coalgebra
import Canon.RingTheory.HopfAlgebra.QuantumSLTwo

/-!
# The Hopf algebra of quantum functions on `SL(2)`, twice presented

`QuantumGroup.OqSL2 R q` and the official `QuantumSLTwo R q` are presented by the same generators,
the entries of a quantum matrix, and the same relations.  The isomorphism of algebras that matches
the entries takes the counit, the coproduct and the antipode of the one to those of the other.

## Main definitions

* `Published3.Links.CoordinateHopf.equiv q`: the isomorphism.

## Main results

* `Published3.Links.CoordinateHopf.existsUnique_equiv`: it is the only algebra map that matches the
  matrix entries.
* `Published3.Links.CoordinateHopf.counitAlgHom_equiv`, `comulAlgHom_equiv`,
  `antipodeAlgHom_equiv`: it respects the structure maps.
-/

noncomputable section

open QuantumGroup

universe u

namespace Published3.Links.CoordinateHopf

variable {R : Type u} [CommRing R] (q : Rˣ)

/-- The algebra map to the official presentation that matches the matrix entries. -/
def toOfficial : OqSL2 R q →ₐ[R] QuantumSLTwo R q :=
  open QuantumSLTwo in
  OqSL2.lift q (gen 0 0) (gen 0 1) (gen 1 0) (gen 1 1)
    (by simpa [Units.smul_def] using RingQuot.mkAlgHom_rel R (Rel.ca (k := R) (q := q)))
    (by simpa [Units.smul_def] using RingQuot.mkAlgHom_rel R (Rel.db (k := R) (q := q)))
    (by simpa [Units.smul_def] using RingQuot.mkAlgHom_rel R (Rel.ba (k := R) (q := q)))
    (by simpa [Units.smul_def] using RingQuot.mkAlgHom_rel R (Rel.dc (k := R) (q := q)))
    (by simpa using (RingQuot.mkAlgHom_rel R (Rel.cb (k := R) (q := q))).symm)
    (by simpa [Units.smul_def, sub_eq_iff_eq_add] using
      RingQuot.mkAlgHom_rel R (Rel.ad (k := R) (q := q)))
    (by
      have h := RingQuot.mkAlgHom_rel R (Rel.da (k := R) (q := q))
      have h' := RingQuot.mkAlgHom_rel R (Rel.cb (k := R) (q := q))
      simp only [map_mul, map_add, map_one, map_smul] at h h'
      rw [h', h, Units.smul_def, add_sub_cancel_right])

/-- The algebra map from the official presentation that matches the matrix entries. -/
def ofOfficial : QuantumSLTwo R q →ₐ[R] OqSL2 R q :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun ij =>
      !![(OqSL2.a : OqSL2 R q), OqSL2.b; OqSL2.c, OqSL2.d] ij.1 ij.2, by
    rintro _ _ ⟨⟩ <;>
      simp [OqSL2.b_mul_a, OqSL2.c_mul_a, OqSL2.d_mul_b, OqSL2.d_mul_c, OqSL2.b_mul_c,
        OqSL2.a_mul_d, OqSL2.d_mul_a, Units.smul_def]⟩

/-- The map from the official presentation takes each matrix entry to the entry in the same
place. -/
theorem ofOfficial_gen (i j : Fin 2) :
    ofOfficial q (QuantumSLTwo.gen i j) =
      !![(OqSL2.a : OqSL2 R q), OqSL2.b; OqSL2.c, OqSL2.d] i j := by
  simp [ofOfficial]

/-- **The quantum coordinate algebra of `SL(2)`**: the isomorphism of algebras from
`QuantumGroup.OqSL2 R q` to the official `QuantumSLTwo R q` that matches the matrix entries. -/
def equiv : OqSL2 R q ≃ₐ[R] QuantumSLTwo R q :=
  AlgEquiv.ofAlgHom (toOfficial q) (ofOfficial q)
    (by
      ext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [ofOfficial_gen, toOfficial])
    (OqSL2.algHom_ext (by simp [toOfficial, ofOfficial_gen]) (by simp [toOfficial, ofOfficial_gen])
      (by simp [toOfficial, ofOfficial_gen]) (by simp [toOfficial, ofOfficial_gen]))

/-- The isomorphism takes each matrix entry to the entry in the same place. -/
theorem equiv_gen :
    equiv q OqSL2.a = QuantumSLTwo.gen 0 0 ∧ equiv q OqSL2.b = QuantumSLTwo.gen 0 1 ∧
      equiv q OqSL2.c = QuantumSLTwo.gen 1 0 ∧ equiv q OqSL2.d = QuantumSLTwo.gen 1 1 :=
  ⟨OqSL2.lift_a .., OqSL2.lift_b .., OqSL2.lift_c .., OqSL2.lift_d ..⟩

/-- The isomorphism is the only algebra map that takes each matrix entry to the entry in the same
place. -/
theorem existsUnique_equiv :
    ∃! φ : OqSL2 R q →ₐ[R] QuantumSLTwo R q,
      φ OqSL2.a = QuantumSLTwo.gen 0 0 ∧ φ OqSL2.b = QuantumSLTwo.gen 0 1 ∧
      φ OqSL2.c = QuantumSLTwo.gen 1 0 ∧ φ OqSL2.d = QuantumSLTwo.gen 1 1 := by
  obtain ⟨ha, hb, hc, hd⟩ := equiv_gen q
  exact ⟨equiv q, ⟨ha, hb, hc, hd⟩, fun φ ⟨ha', hb', hc', hd'⟩ =>
    OqSL2.algHom_ext (ha'.trans ha.symm) (hb'.trans hb.symm) (hc'.trans hc.symm)
      (hd'.trans hd.symm)⟩

/-- **The counits agree**: under the isomorphism that matches the matrix entries, the counit
`QuantumGroup.OqSL2.counit` is the official `QuantumSLTwo.counitAlgHom`. -/
theorem counitAlgHom_equiv (x : OqSL2 R q) :
    QuantumSLTwo.counitAlgHom (equiv q x) = OqSL2.counit x := by
  obtain ⟨ha, hb, hc, hd⟩ := equiv_gen q
  refine DFunLike.congr_fun (f := QuantumSLTwo.counitAlgHom.comp (equiv q).toAlgHom)
    (OqSL2.algHom_ext ?_ ?_ ?_ ?_) x <;>
    simp [ha, hb, hc, hd, QuantumSLTwo.counitAlgHom]

/-- **The coproducts agree**: under the isomorphism that matches the matrix entries, the coproduct
`QuantumGroup.OqSL2.comul` is the official `QuantumSLTwo.comulAlgHom`. -/
theorem comulAlgHom_equiv (x : OqSL2 R q) :
    QuantumSLTwo.comulAlgHom (equiv q x) =
      Algebra.TensorProduct.map (equiv q).toAlgHom (equiv q).toAlgHom (OqSL2.comul x) := by
  obtain ⟨ha, hb, hc, hd⟩ := equiv_gen q
  refine DFunLike.congr_fun (f := QuantumSLTwo.comulAlgHom.comp (equiv q).toAlgHom)
    (g := (Algebra.TensorProduct.map (equiv q).toAlgHom (equiv q).toAlgHom).comp OqSL2.comul)
    (OqSL2.algHom_ext ?_ ?_ ?_ ?_) x <;>
    simp [ha, hb, hc, hd, QuantumSLTwo.comulAlgHom]

/-- **The antipodes agree**: under the isomorphism that matches the matrix entries, the antipode
`QuantumGroup.OqSL2.antipode` is the official `QuantumSLTwo.antipodeAlgHom`, both read as maps to
the opposite algebra. -/
theorem antipodeAlgHom_equiv (x : OqSL2 R q) :
    QuantumSLTwo.antipodeAlgHom (equiv q x) = (equiv q).op (OqSL2.antipode x) := by
  obtain ⟨ha, hb, hc, hd⟩ := equiv_gen q
  refine DFunLike.congr_fun (f := QuantumSLTwo.antipodeAlgHom.comp (equiv q).toAlgHom)
    (g := (equiv q).op.toAlgHom.comp OqSL2.antipode) (OqSL2.algHom_ext ?_ ?_ ?_ ?_) x <;>
    simp [ha, hb, hc, hd, QuantumSLTwo.antipodeAlgHom, Units.smul_def] <;>
    exact neg_smul (M := (QuantumSLTwo R q)ᵐᵒᵖ) _ _

end Published3.Links.CoordinateHopf
