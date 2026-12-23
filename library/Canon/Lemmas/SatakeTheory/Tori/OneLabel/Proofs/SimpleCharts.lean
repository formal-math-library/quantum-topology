import Canon.Lemmas.LanglandsTheory.Proofs.PerverseShift

/-!
# The lowest values of a simple perverse crystal

A perverse crystal has at a smooth quasi-finite chart of dimension `d` no cohomology below degree
`d`, and if it had none in degree `d` at every chart, its suspension would be coconnective, and so
it would be zero.

## Main results

* `SatakeTheory.Tori.exists_not_valueVanishes`.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry LanglandsStatement LanglandsTheory

noncomputable section

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k] (X : ClassicalPrestack k)

/-- **A simple perverse crystal has cohomology in degree `d` at some chart of dimension `d`.** -/
theorem exists_not_valueVanishes [IsAlgClosed k] {F : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌}
    (hF : IsSimplePerverse X F) :
    ∃ (d : ℕ) (y : _), IsSmoothQuasiFiniteChart X d y ∧ ¬ ValueVanishes X F y (-d) := by
  by_contra! h
  have hC := Prestack.isStableCategory_qcoh X.deRham
  have := hC.quasicategory
  obtain ⟨G, hG⟩ := exists_isSuspension hC F
  have hGc : G ∈ perverseCoconnective X := fun d y hy n hn => by
    refine (valueVanishes_iff_of_isSuspension X hG y n).2 ?_
    obtain he | hlt := eq_or_ne (n - 1) (-d)
    · exact he ▸ h d y hy
    · have hn' : -(d : ℤ) < n := hn
      exact hF.1.2 d y hy _ (show -(d : ℤ) < n - 1 by omega)
  have hs : Subsingleton (hoObj F ⟶ hoObj F) := hF.1.1 G hGc F hG
  obtain ⟨z, hz⟩ := hC.exists_zero
  have hz' := isZero_hoObj hz
  let i : hoObj z ≅ hoObj F := ⟨hz'.to_ _, hz'.from_ _, hz'.eq_of_src _ _, Subsingleton.elim _ _⟩
  exact (hF.2 F hF.1 (𝟙 _) fun w _ a b hab => by simpa using hab).1 inferInstance
    (isZeroVertex_of_iso i hz)

end SatakeTheory.Tori

end
