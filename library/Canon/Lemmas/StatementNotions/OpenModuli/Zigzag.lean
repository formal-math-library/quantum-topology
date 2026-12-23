/-
Field theories on the cellular model and on chains of surfaces.
-/
import Canon.Lemmas.ChainFactorization.CellularUnion.FiniteIso
import Canon.Lemmas.StatementNotions.OpenModuli.FillingCategories
import Canon.Lemmas.StatementNotions.OpenModuli.HomotopyEquivalence
import Canon.Lemmas.StatementNotions.OpenModuli.OrientedFunctor

/-!
# The zigzag between chains of surfaces and the cellular model

Three functors join the category of chains of surfaces with a model `M`: filling systems are
forgotten, complex structures are forgotten, and the model maps to chains of filling systems.  If
they are quasi-isomorphisms on complexes of morphisms, the field theories on both ends are homotopy
equivalent.

## Main results

* `StatementNotions.OpenModuli.isHomotopyEquivalent_theories`.
-/

open CategoryTheory ChainFactorization ChainFactorization.DerivedExtension

universe u

noncomputable section

namespace StatementNotions.OpenModuli

section Symmetries

open OrientedCategory DGSymmetricMonoidalCategory

variable {L : Type u} {S : OrientedCategory L} {K : Type u} [CommRing K] {d : ℤ}

/-- A symmetry of a category of chains consists of strips. -/
theorem exists_stripChain {X Y : ChainCategory S K d} {φ : X ⟶ Y} (h : Symm φ) :
    ∃ e : BoundaryIso X.boundary.1 Y.boundary.1, φ = S.stripChain K d e := by
  induction h with
  | id X => exact ⟨.refl _, rfl⟩
  | comp _ _ ih ih' =>
    obtain ⟨e, rfl⟩ := ih
    obtain ⟨f, rfl⟩ := ih'
    exact ⟨e.trans f, S.comp_stripChain_stripChain e f⟩
  | assoc X Y Z => exact ⟨.assoc X.boundary.1 Y.boundary.1 Z.boundary.1, rfl⟩
  | assoc_inv X Y Z => exact ⟨(BoundaryIso.assoc X.boundary.1 Y.boundary.1 Z.boundary.1).symm, rfl⟩
  | braid X Y => exact ⟨.swap X.boundary.1 Y.boundary.1, rfl⟩
  | whiskerRight Z _ ih =>
    obtain ⟨e, rfl⟩ := ih
    exact ⟨e.union (.refl _), S.union_stripChain _ _⟩
  | whiskerLeft Z _ ih =>
    obtain ⟨e, rfl⟩ := ih
    exact ⟨(BoundaryIso.refl _).union e, S.union_stripChain _ _⟩

instance : HasFiniteSymm K (ChainCategory S K d) where
  finite X := by
    refine Finite.of_injective (fun p : Σ Y, {φ : X ⟶ Y // Symm φ} =>
      (⟨p.1.boundary.1, (exists_stripChain p.2.2).choose⟩ : Σ β, BoundaryIso X.boundary.1 β)) ?_
    rintro ⟨⟨β⟩, φ, hφ⟩ ⟨⟨β'⟩, φ', hφ'⟩ h
    obtain ⟨h₁, h₂⟩ := Sigma.mk.inj h
    obtain rfl : β = β' := Subtype.ext h₁
    refine congrArg (Sigma.mk _) (Subtype.ext ?_)
    exact (exists_stripChain hφ).choose_spec.trans
      ((congrArg _ (eq_of_heq h₂)).trans (exists_stripChain hφ').choose_spec.symm)

end Symmetries

/-- Field theories on categories that a quasi-isomorphism joins are homotopy equivalent. -/
theorem isHomotopyEquivalent_of_isQuasiFullyFaithful {R : Type u} [Field R] [CharZero R]
    {A : Type u} [Category.{u} A] [Preadditive A] [Linear R A] [ChainDGCategory R A]
    [DGSymmetricMonoidalCategory R A] [HasFiniteSymm R A] {B : Type u} [Category.{u} B]
    [Preadditive B] [Linear R B] [ChainDGCategory R B] [DGSymmetricMonoidalCategory R B]
    {f : DGSymmetricMonoidalFunctor R A B} (s : Splitting f) (hobj : Function.Surjective f.obj)
    (hf : IsQuasiFullyFaithful f) :
    IsHomotopyEquivalent (theoryQuasiIso.{u, u, u, u} R A) (theoryQuasiIso.{u, u, u, u} R B) :=
  ⟨_, _, areHomotopyInverse_restrictTheory s (barFlatResolution R A) hobj hf⟩

/-- The zigzag of field theories on chains of surfaces, on chains of surfaces with filling systems,
on chains of filling systems and on a model. -/
theorem isHomotopyEquivalent_theories {L : Type u} (T : OrientationTheory L) {K : Type u} [Field K]
    [CharZero K] {d : ℤ}
    (hE : IsQuasiFullyFaithful ((flaggedSurfacesToSurfaces T).chainFunctor K d))
    (hW : IsQuasiFullyFaithful ((flaggedSurfacesToFlags T).chainFunctor K d))
    {M : Type u} [Category.{u} M] [Preadditive M] [Linear K M] [ChainDGCategory K M]
    [DGSymmetricMonoidalCategory K M] [HasFiniteSymm K M]
    {f : DGSymmetricMonoidalFunctor K M (OrientedCategory.ChainCategory (fillingFlags T) K d)}
    (s : Splitting f) (hobj : Function.Surjective f.obj) (hf : IsQuasiFullyFaithful f) :
    IsHomotopyEquivalent
      (theoryQuasiIso.{u, u, u, u} K ((orientedSystem T).category.ChainCategory K d))
      (theoryQuasiIso.{u, u, u, u} K M) :=
  have hE := isHomotopyEquivalent_of_isQuasiFullyFaithful (flaggedSurfacesToSurfaces T).splitting
    (flaggedSurfacesToSurfaces T).surjective_obj hE
  have hW := isHomotopyEquivalent_of_isQuasiFullyFaithful (flaggedSurfacesToFlags T).splitting
    (flaggedSurfacesToFlags T).surjective_obj hW
  have hM := isHomotopyEquivalent_of_isQuasiFullyFaithful s hobj hf
  IsHomotopyEquivalent.trans (IsHomotopyEquivalent.symm hE)
    (IsHomotopyEquivalent.trans hW (IsHomotopyEquivalent.symm hM))

end StatementNotions.OpenModuli
