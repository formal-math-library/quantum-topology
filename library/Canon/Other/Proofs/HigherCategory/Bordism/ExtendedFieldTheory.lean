import Canon.Other.Proofs.HigherCategory.Bordism.Framed
import Canon.Other.Proofs.HigherCategory.Bordism.Structured
import Canon.Other.Proofs.HigherCategory.SegalSpace.Completion
import Canon.Other.Proofs.HigherCategory.SegalSpace.FibrantSymmetricMonoidal
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.GammaMappingSpace

/-!
# Fully extended field theories

For a type of structure on bordisms, the Gamma-space of bordism families with that structure need
not be complete; the `(∞, n)`-category of bordisms with that structure is its completion. A fully
extended field theory is a symmetric monoidal functor out of this completion.

## Main definitions

* `Canon.BordismType n`: the types of structure on bordisms of dimension `n`.
* `Canon.BordismType.bord T`, `Canon.BordismType.toBord T`: the `(∞, n)`-category of bordisms with
  a structure of type `T`, and the map to it from families of bordisms with that structure.
* `Canon.ExtendedFieldTheory T C hC`: field theories for the type `T` with values in `C`.
-/

open CategoryTheory

namespace Canon

variable {n : ℕ}

/-- Every Gamma-space has a map, universal level by level, to one whose levels are complete
`n`-fold Segal spaces, and this map is a completion if its own levels are `n`-fold Segal spaces. -/
theorem GammaSpace.exists_completeLevels (A : GammaSpace.{0} n) :
    ∃ p : Σ B : GammaSpace.{0} n, A ⟶ B, (∀ m, (p.1.level m).IsCompleteNFoldSegalSpace) ∧
      IsLevelwiseLocal p.2 ∧ ((∀ m, (A.level m).IsNFoldSegalSpace) → IsCompletion p.2) := by
  obtain ⟨F, θ, h⟩ := exists_completeReplacement.{0} n
  exact ⟨⟨F.obj A, θ.app A⟩, (h A).2.1, (h A).2.2, fun hA ↦
    ⟨fun m ↦ ⟨hA m, (h A).2.1 m, (h A).2.2 m⟩⟩⟩

/-- A type of structure on bordisms of dimension `n`: an `(X, E)`-structure for a space `X` with a
rank `n` vector bundle `E`, among them the `G`-structures of a homomorphism `G → O(n)`, such as
orientations, and the special cases of no structure and of framings.



-/
inductive BordismType (n : ℕ) : Type 1
  /-- No structure. -/
  | unoriented
  /-- Framings. -/
  | framed
  /-- Structures with a given frame space. -/
  | structured (P : Type) [TopologicalSpace P] [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
  /-- Structures given by a homomorphism to the orthogonal group and a space acted on. -/
  | group {G : Type} [Group G] (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) (X : Type)
      [TopologicalSpace X] [MulAction G X]

namespace BordismType

/-- The Gamma-space of families of bordisms with a structure of the given type. -/
noncomputable def space : BordismType n → GammaSpace.{0} n
  | .unoriented => PBord n
  | .framed => PBordFr n
  | @structured _ P _ _ => PBordStructured n P
  | @group _ _ _ χ X _ _ => PBordGroupStructured χ X

variable (T : BordismType n)

/-- Families of bordisms completed at each level. -/
noncomputable def completed : Σ B : GammaSpace.{0} n, T.space ⟶ B :=
  (Classical.indefiniteDescription
    (fun p : Σ B : GammaSpace.{0} n, T.space ⟶ B ↦
      (∀ m, (p.1.level m).IsCompleteNFoldSegalSpace) ∧ GammaSpace.IsLevelwiseLocal p.2 ∧
        ((∀ m, (T.space.level m).IsNFoldSegalSpace) → GammaSpace.IsCompletion p.2))
    (GammaSpace.exists_completeLevels _)).1

/-- The `(∞, n)`-category of bordisms with a structure of type `T`: the completion, level by level,
of the Gamma-space of families of bordisms with such a structure.



-/
noncomputable def bord : GammaSpace.{0} n := T.completed.1

/-- The completion map from families of bordisms to the `(∞, n)`-category of bordisms.



-/
noncomputable def toBord : T.space ⟶ T.bord := T.completed.2

end BordismType

/-- A fully extended `n`-dimensional field theory for a type of structure `T` on bordisms, with
values in the symmetric monoidal `(∞, n)`-category `C`: a symmetric monoidal functor to `C` whose
source is the `(∞, n)`-category of bordisms with that structure.



-/
structure ExtendedFieldTheory (T : BordismType n)
    (C : SymmetricMonoidalInfinityNCategory.{0} n) (hC : IsInjectivelyFibrant C.space) where
  /-- The functor. -/
  functor : T.bord ⟶ C.space

end Canon
