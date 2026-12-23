/-
Monoidal transformations from homomorphisms of the knowledgeable Frobenius objects.
-/
import Canon.Lemmas.OpenClosedTFT.Transformation.Generation

/-!
# Transformations between braided functors on `2Cob^ext`

Two homomorphisms of Frobenius objects between the images of the interval and of the circle
which commute with the zipper and the cozipper extend to exactly one monoidal natural
transformation: the family which respects concatenation is natural on the generators.

## Main results

* `OpenClosedWord.PlanarGenerators.existsUnique_natTrans`: the universal property of the
  knowledgeable Frobenius object on transformations.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Obj CategoryTheory.MonObj CategoryTheory.ComonObj

attribute [local instance] Functor.obj.instComonObj

universe v u

noncomputable section

namespace OpenClosedWord

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] (F G : OpenClosedWord ⥤ V)
  [F.Monoidal] [G.Monoidal] (g : ∀ x : Fin 2, F.obj (letter x) ⟶ G.obj (letter x))

/-- The family at two letters. -/
theorem family_pair (x y : Fin 2) :
    family F G g [x, y] = δ F (letter x) (letter y) ≫ (g x ⊗ₘ g y) ≫
      Functor.LaxMonoidal.μ G (letter x) (letter y) := by
  rw [← cancel_epi (Functor.LaxMonoidal.μ F (letter x) (letter y)), Functor.Monoidal.μ_δ_assoc]
  exact (μ_family_tensor F G g (letter x) (letter y)).trans (by rw [family_letter, family_letter])

variable {F G g} {x : Fin 2}

/-- The family is natural on a preserved multiplication. -/
theorem naturality_mul [MonObj (letter x)] [IsMonHom (g x)] :
    F.map μ[letter x] ≫ family F G g [x] = family F G g [x, x] ≫ G.map μ[letter x] := by
  rw [← cancel_epi (Functor.LaxMonoidal.μ F (letter x) (letter x)), family_pair, family_letter,
    Category.assoc, Functor.Monoidal.μ_δ_assoc, Category.assoc]
  simpa [Functor.obj.μ_def] using IsMonHom.mul_hom (g x)

/-- The family is natural on a preserved unit. -/
theorem naturality_one [MonObj (letter x)] [IsMonHom (g x)] :
    F.map η[letter x] ≫ family F G g [x] = family F G g [] ≫ G.map η[letter x] := by
  have h : Functor.LaxMonoidal.ε F ≫ F.map η[letter x] ≫ g x =
      Functor.LaxMonoidal.ε G ≫ G.map η[letter x] := by
    simpa [Functor.obj.η_def] using IsMonHom.one_hom (g x)
  show _ = (Functor.OplaxMonoidal.η F ≫ Functor.LaxMonoidal.ε G) ≫ _
  rw [family_letter, Category.assoc, ← h]
  exact (Functor.Monoidal.η_ε_assoc (F := F) _).symm

/-- The family is natural on a preserved comultiplication. -/
theorem naturality_comul [ComonObj (letter x)] [IsComonHom (g x)] :
    F.map Δ[letter x] ≫ family F G g [x, x] = family F G g [x] ≫ G.map Δ[letter x] := by
  have h : g x ≫ G.map Δ[letter x] ≫ δ G (letter x) (letter x) =
      F.map Δ[letter x] ≫ δ F (letter x) (letter x) ≫ (g x ⊗ₘ g x) := by
    simpa [Functor.obj.Δ_def] using IsComonHom.hom_comul (g x)
  rw [family_pair, family_letter, ← reassoc_of% h, Functor.Monoidal.δ_μ]
  exact congrArg (g x ≫ ·) (Category.comp_id _)

/-- The family is natural on a preserved counit. -/
theorem naturality_counit [ComonObj (letter x)] [IsComonHom (g x)] :
    F.map ε[letter x] ≫ family F G g [] = family F G g [x] ≫ G.map ε[letter x] := by
  have h : g x ≫ G.map ε[letter x] ≫ Functor.OplaxMonoidal.η G =
      F.map ε[letter x] ≫ Functor.OplaxMonoidal.η F := by
    simpa [Functor.obj.ε_def] using IsComonHom.hom_counit (g x)
  show _ ≫ Functor.OplaxMonoidal.η F ≫ Functor.LaxMonoidal.ε G = _
  rw [family_letter, ← reassoc_of% h, Functor.Monoidal.η_ε]
  exact congrArg (g x ≫ ·) (Category.comp_id _)

namespace PlanarGenerators

variable (𝒢 : PlanarGenerators) (V : Type u) [Category.{v} V] [MonoidalCategory V]
  [SymmetricCategory V]

/-- **The universal property on transformations**: homomorphisms of the two images which commute
with the zipper and the cozipper extend to exactly one monoidal natural transformation. -/
theorem existsUnique_natTrans (F G : OpenClosedWord ⥤ V) [F.Braided] [G.Braided]
    (gA : F.obj 𝒢.knowledgeable.A ⟶ G.obj 𝒢.knowledgeable.A)
    (gC : F.obj 𝒢.knowledgeable.C ⟶ G.obj 𝒢.knowledgeable.C)
    [IsMonHom gA] [IsComonHom gA] [IsMonHom gC] [IsComonHom gC]
    (hι : F.map 𝒢.knowledgeable.ι ≫ gA = gC ≫ G.map 𝒢.knowledgeable.ι)
    (hιStar : F.map 𝒢.knowledgeable.ιStar ≫ gC = gA ≫ G.map 𝒢.knowledgeable.ιStar) :
    ∃! θ : F ⟶ G, NatTrans.IsMonoidal θ ∧ θ.app 𝒢.knowledgeable.A = gA ∧
      θ.app 𝒢.knowledgeable.C = gC := by
  let : FrobeniusObj (letter 1) := 𝒢.knowledgeable.frobA
  let : FrobeniusObj (letter 0) := 𝒢.knowledgeable.frobC
  let g : ∀ x : Fin 2, F.obj (letter x) ⟶ G.obj (letter x) := fun x =>
    match x with
    | 0 => gC
    | 1 => gA
  have : IsMonHom (g 1) := ‹IsMonHom gA›
  have : IsComonHom (g 1) := ‹IsComonHom gA›
  have : IsMonHom (g 0) := ‹IsMonHom gC›
  have : IsComonHom (g 0) := ‹IsComonHom gC›
  have hnat : ∀ ⦃a b : OpenClosedWord⦄ (f : a ⟶ b), 𝒢.generators f →
      F.map f ≫ family F G g b.seq = family F G g a.seq ≫ G.map f := by
    intro a b f hf
    cases hf with
    | mulA => exact naturality_mul (x := 1)
    | oneA => exact naturality_one (x := 1)
    | comulA => exact naturality_comul (x := 1)
    | counitA => exact naturality_counit (x := 1)
    | mulC => exact naturality_mul (x := 0)
    | oneC => exact naturality_one (x := 0)
    | comulC => exact naturality_comul (x := 0)
    | counitC => exact naturality_counit (x := 0)
    | zipper =>
      show F.map 𝒢.ι ≫ family F G g [1] = family F G g [0] ≫ G.map 𝒢.ι
      rw [family_letter, family_letter]
      exact hι
    | cozipper =>
      show F.map 𝒢.ιStar ≫ family F G g [0] = family F G g [1] ≫ G.map 𝒢.ιStar
      rw [family_letter, family_letter]
      exact hιStar
  obtain ⟨θ, ⟨hθ, happ⟩, huniq⟩ := existsUnique_natTrans_of_generates F G g 𝒢.generators
    (fun _ hW hS _ _ f => 𝒢.mem_of_isTensorClosed hW hS f) hnat
  refine ⟨θ, ⟨hθ, happ 1, happ 0⟩, fun θ' ⟨hθ', h₁, h₀⟩ => huniq θ' ⟨hθ', fun x => ?_⟩⟩
  fin_cases x
  · exact h₀
  · exact h₁

end PlanarGenerators

end OpenClosedWord
