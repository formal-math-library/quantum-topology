/-
The twist of the R-matrix as a homomorphism of modules of the restricted quantum group.
-/
import Canon.Lemmas.Tilting.Ribbon.Braided

/-!
# The twist of the R-matrix is a homomorphism of modules

Let `C` be a Cartan datum, `w` a reduced word of the longest element of its Weyl group, `k` a
field of characteristic zero and `s` a unit of `k`.  On a finite-dimensional module of type 1 of
the restricted quantum group at `q = s ^ D` the operator `RestrictedUq.twist C s ρ w` commutes
with the action (`QuantumGroup.RestrictedUq.isRepHom_twist_fdRep`), so it is an endomorphism of the
module (`QuantumGroup.RestrictedUq.twistHom`), and it does not depend on the word
(`QuantumGroup.RestrictedUq.twist_eq_of_isLongestWord`).
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

namespace QuantumGroup.RestrictedUq

open CategoryTheory MonoidalCategory

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type*} [Field k]
  [Algebra ℚ k] (s : kˣ)

/-- The twist of the R-matrix of a finite-dimensional module of type 1 commutes with the action
of the restricted quantum group: it is the twist of the pivotal structure of `K_{2ρ}` on the
braided category of all such modules. -/
theorem isRepHom_twist_fdRep {M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))}
    (hM : IsTypeOne M.ρ) {w : List I} (hw : C.IsLongestWord w) :
    Hopf.IsRepHom M.ρ M.ρ (twist C s M.ρ w) := by
  have : Fact C.IsFiniteType := ⟨(C.exists_isLongestWord_iff).1 ⟨w, hw⟩⟩
  let P : ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))) :=
    fun N => IsTypeOne N.ρ
  have : P.IsMonoidal :=
    { prop_unit := Tilting.isTypeOne_trivialRep C k (s ^ C.index)
      prop_tensor := fun _ _ h₁ h₂ => isTypeOne_tensorRep h₁ h₂ }
  have : Fact (∀ N, P N → P Nᘁ) := ⟨fun _ h => IsTypeOne.dualRep h⟩
  let _ := braidedCategoryOfIsLongestWord C s P (fun _ h => h) hw
  rw [← pivotalTwist_hom_app_hom_val C s P w (fun _ => rfl) ⟨M, hM⟩]
  exact ((TensorCat.pivotalTwist P.FullSubcategory
    pivotalIso pivotalIso_naturality).hom.app ⟨M, hM⟩).hom.2

/-- The twist of the R-matrix of a finite-dimensional module of type 1 is the same along all
reduced words of the longest element. -/
theorem twist_eq_of_isLongestWord
    {M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))}
    (hM : IsTypeOne M.ρ) {w w' : List I} (hw : C.IsLongestWord w) (hw' : C.IsLongestWord w') :
    twist C s M.ρ w = twist C s M.ρ w' := by
  have : Fact C.IsFiniteType := ⟨(C.exists_isLongestWord_iff).1 ⟨w, hw⟩⟩
  let P : ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))) :=
    fun N => IsTypeOne N.ρ
  have : P.IsMonoidal :=
    { prop_unit := Tilting.isTypeOne_trivialRep C k (s ^ C.index)
      prop_tensor := fun _ _ h₁ h₂ => isTypeOne_tensorRep h₁ h₂ }
  have : Fact (∀ N, P N → P Nᘁ) := ⟨fun _ h => IsTypeOne.dualRep h⟩
  let _ := braidedCategoryOfIsLongestWord C s P (fun _ h => h) hw
  rw [← pivotalTwist_hom_app_hom_val C s P w (fun _ => rfl) ⟨M, hM⟩,
    ← pivotalTwist_hom_app_hom_val C s P w'
      (fun X => braiding_eq_of_isLongestWord C s X.property X.property hw hw') ⟨M, hM⟩]

/-- The twist of the R-matrix of a finite-dimensional module of type 1 along a reduced word of
the longest element, the action of the inverse of the ribbon element, as an endomorphism of the
module. -/
noncomputable def twistHom
    {M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))}
    (hM : IsTypeOne M.ρ) {w : List I} (hw : C.IsLongestWord w) : M ⟶ M :=
  ⟨twist C s M.ρ w, Hopf.FDRep.mem_intertwiners (isRepHom_twist_fdRep C s hM hw)⟩

end QuantumGroup.RestrictedUq
