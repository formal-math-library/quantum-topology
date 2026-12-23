/-
The laws of the l-centre of the quantum group of a reductive group.
-/
import Canon.Lemmas.ShortProofs.CharacterVariety.FactorisablePair
import Canon.Lemmas.StatementNotions.GenusOne.CentreAntipode
import Canon.Lemmas.StatementNotions.GenusOne.CentreHopf

/-!
# The laws of the `l`-centre

The quantum group of `G` at a root of unity of order `l` has a central subalgebra, which the `l`-th
powers of its root vectors and of its torus elements generate.

## Main result

* `StatementNotions.GenusOne.HalfRMatrix.IsClassicalMap.exists_centre_laws`: it is a Hopf subalgebra,
  and the quotient by its augmentation ideal acts faithfully on an object of `Rep_q(G)`.
-/

open ChainFactorization HopfAlgebra QuantumGroup ShortProofs TensorProduct

noncomputable section

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} [hq : Fact (G.IsFrobeniusOrder q)] {D : RibbonDatum G ℂ q}

/-- **The laws of the `l`-centre**, as the image of a commutative ring `Z`: it is a Hopf subalgebra,
and the quantum group modulo its augmentation ideal acts faithfully on some object. -/
theorem HalfRMatrix.IsClassicalMap.exists_centre_laws {P : HalfRMatrix G q}
    {j : ClassicalFunctions G →ₐ[ℂ] Uq.latticeSpecialization ℂ G.weightDatum q}
    (hj : P.IsClassicalMap hq.1 j) (hj' : Function.Injective j) (hP : P.IsRMatrix)
    (hR : IsRMatrixLeg D (fun V => weightAction D V.obj) P.lowerMatrix P.upperMatrix)
    (hD : IsFactorisableBraiding D)
    {Z : Type*} [CommRing Z] [Algebra ℂ Z]
    [Algebra Z (Uq.latticeSpecialization ℂ G.weightDatum q)]
    [IsScalarTower ℂ Z (Uq.latticeSpecialization ℂ G.weightDatum q)]
    (hZ : (IsScalarTower.toAlgHom ℂ Z (Uq.latticeSpecialization ℂ G.weightDatum q)).range =
      powerPart G q) :
    (∀ z, Coalgebra.comul (R := ℂ)
      (algebraMap Z (Uq.latticeSpecialization ℂ G.weightDatum q) z) ∈ LinearMap.range
        (TensorProduct.map
          (IsScalarTower.toAlgHom ℂ Z (Uq.latticeSpecialization ℂ G.weightDatum q)).toLinearMap
          (IsScalarTower.toAlgHom ℂ Z
            (Uq.latticeSpecialization ℂ G.weightDatum q)).toLinearMap)) ∧
      (∀ z, antipode ℂ (algebraMap Z (Uq.latticeSpecialization ℂ G.weightDatum q) z) ∈
        Set.range (algebraMap Z (Uq.latticeSpecialization ℂ G.weightDatum q))) ∧
      ∃ V : FreeLusztigRep G ℂ q, ∀ u, weightAction D V.obj u = 0 →
        u ∈ Ideal.span (algebraMap Z (Uq.latticeSpecialization ℂ G.weightDatum q) ''
          {z | Coalgebra.counit (R := ℂ)
            (algebraMap Z (Uq.latticeSpecialization ℂ G.weightDatum q) z) = 0}) := by
  set f := IsScalarTower.toAlgHom ℂ Z (Uq.latticeSpecialization ℂ G.weightDatum q)
  have hZ' (z) : algebraMap Z (Uq.latticeSpecialization ℂ G.weightDatum q) z ∈ powerPart G q :=
    hZ.le ⟨z, rfl⟩
  refine ⟨fun z => ?_, fun z => hZ.ge (antipode_mem_powerPart (hZ' z)), ?_⟩
  · obtain ⟨Y, hY⟩ := hj.comul_mem hj' hP hR (hZ' z)
    rw [← hY]
    clear hY
    induction Y using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | tmul a b =>
      obtain ⟨x, hx⟩ := hZ.ge a.2
      obtain ⟨y, hy⟩ := hZ.ge b.2
      exact ⟨x ⊗ₜ y, congrArg₂ (· ⊗ₜ ·) hx hy⟩
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
  · obtain ⟨V, hV⟩ := exists_forall_weightAction_eq_zero hD fun V z hz =>
      hj.weightAction_eq hj' hP hR hz (hD.bicharacter_nsmul_left hq.1) V
    refine ⟨V, fun u hu => Ideal.span_mono ?_ (hV u hu)⟩
    rintro z ⟨hz, h0⟩
    obtain ⟨z, rfl⟩ := hZ.ge hz
    exact ⟨z, h0, rfl⟩

end StatementNotions.GenusOne
