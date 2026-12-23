/-
Values of the derived tensor functors of p-DG bimodules.
-/
import Canon.Lemmas.Checks.PDG.InductionAdjoint
import Canon.Published5.PDGDerivedTensor

/-!
# Values of the derived tensor functors

On modules that are left orthogonal to the quasi-isomorphisms the derived tensor functor of a p-DG
bimodule is the tensor functor, and if the tensor functor preserves quasi-isomorphisms it is so on
all modules.
-/

noncomputable section

open CategoryTheory

namespace Published5.PDG

open _root_.PDG

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : Alg k p δ}

/-- On a module that is left orthogonal to the quasi-isomorphisms the derived tensor functor is the
tensor functor. -/
theorem isIso_derivedTensorCounit_app (X : Bimodule A B) {P : HomotopyCategory B}
    (hP : (quasiIso B).LeftOrthogonal P) : IsIso ((derivedTensorCounit X).app P) := by
  obtain ⟨R, ε, hε, hR⟩ := Checks.PDGResolution.exists_homotopy_resolution B
  exact Checks.PDGResolution.isIso_app_of_leftOrthogonal (derivedQ B) ε hε hR
    (derivedTensorCounit X) hP

/-- A natural map of functors on the homotopy category that invert quasi-isomorphisms is an
isomorphism if it is one on the modules that are left orthogonal to the quasi-isomorphisms. -/
theorem isIso_of_leftOrthogonal {F G : HomotopyCategory B ⥤ DerivedCategory A}
    (hF : (quasiIso B).IsInvertedBy F) (hG : (quasiIso B).IsInvertedBy G) (α : F ⟶ G)
    (h : ∀ P, (quasiIso B).LeftOrthogonal P → IsIso (α.app P)) : IsIso α := by
  obtain ⟨R, ε, hε, hR⟩ := Checks.PDGResolution.exists_homotopy_resolution B
  refine (NatTrans.isIso_iff_isIso_app _).2 fun M => ?_
  obtain ⟨e, he⟩ : ∃ e : R.obj M ⟶ M, quasiIso B e := ⟨ε.app M, hε M⟩
  have h₁ := hF e he
  have h₂ := hG e he
  have h₃ := h _ (hR M)
  have h₄ : IsIso (F.map e ≫ α.app M) := by
    rw [α.naturality]
    infer_instance
  exact IsIso.of_isIso_comp_left (F.map e) _

omit [Fact p.Prime] [CharP k p] in
/-- A functor on the derived category inverts quasi-isomorphisms. -/
theorem isInvertedBy_derivedQ_comp (F : DerivedCategory B ⥤ DerivedCategory A) :
    (quasiIso B).IsInvertedBy (derivedQ B ⋙ F) := fun _ _ f hf => by
  have := Localization.inverts (derivedQ B) (quasiIso B) f hf
  exact inferInstanceAs (IsIso (F.map ((derivedQ B).map f)))

/-- If `P ⊗_B -` preserves quasi-isomorphisms, the derived tensor functor of `P` is `P ⊗_B -`. -/
theorem isIso_derivedTensorCounit {P : Bimodule A B}
    (hP : quasiIso B ≤ (quasiIso A).inverseImage (homotopyTensor P)) :
    IsIso (derivedTensorCounit P) :=
  isIso_of_leftOrthogonal (B := B) (isInvertedBy_derivedQ_comp _)
    (fun _ _ f hf => Localization.inverts (derivedQ A) (quasiIso A) _ (hP f hf))
    (derivedTensorCounit P) fun _ h => isIso_derivedTensorCounit_app P h

end Published5.PDG
