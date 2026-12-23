/-
Monoidal families of morphisms between the values of two braided functors on words.
-/
import Canon.Bordism.OpenClosed.Word
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.MorphismProperty.Composition

/-!
# Monoidal families on words

Two braided functors on the category of words and morphisms between their values at the circle
and at the interval determine exactly one family of morphisms between their values at all words
which respects concatenation.  The morphisms at which this family is natural are closed under
composition and tensor products and contain the braidings and the equalities of words; so if
those which contain a given class are all, the family is a monoidal natural transformation.

## Main definitions

* `OpenClosedWord.IsTensorClosed W`: the closure properties of a class of morphisms.
* `OpenClosedWord.family gC gA`: the family.

## Main results

* `OpenClosedWord.μ_family`: it respects concatenation.
* `OpenClosedWord.isTensorClosed_natural`: the morphisms at which it is natural.
* `OpenClosedWord.existsUnique_natTrans_of_generates`: the monoidal transformation.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe v u

noncomputable section

namespace OpenClosedWord

/-- A class of morphisms between words which is closed under composition and tensor products and
contains the braidings and the equalities of words. -/
structure IsTensorClosed (W : MorphismProperty OpenClosedWord) : Prop
    extends W.IsMultiplicative where
  /-- Tensor products of members are members. -/
  tensor : ∀ ⦃a a' b b' : OpenClosedWord⦄ (f : a ⟶ a') (g : b ⟶ b'), W f → W g → W (f ⊗ₘ g)
  /-- Equalities of words are members. -/
  eqToHom : ∀ ⦃a b : OpenClosedWord⦄ (h : a = b), W (eqToHom h)
  /-- Braidings are members. -/
  braiding : ∀ a b : OpenClosedWord, W (β_ a b).hom

/-- The word of one letter. -/
abbrev letter (x : Fin 2) : OpenClosedWord := ⟨[x]⟩

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] (F G : OpenClosedWord ⥤ V)
  [F.Monoidal] [G.Monoidal] (g : ∀ x : Fin 2, F.obj (letter x) ⟶ G.obj (letter x))

/-- The family with the given values on letters which respects concatenation. -/
def family : ∀ l : List (Fin 2), F.obj ⟨l⟩ ⟶ G.obj ⟨l⟩
  | [] => η F ≫ ε G
  | x :: l => δ F (letter x) ⟨l⟩ ≫ (g x ⊗ₘ family l) ≫ μ G (letter x) ⟨l⟩

/-- The family respects concatenation. -/
theorem μ_family : ∀ a b : List (Fin 2),
    μ F (⟨a⟩ : OpenClosedWord) ⟨b⟩ ≫ family F G g (a ++ b) =
      (family F G g a ⊗ₘ family F G g b) ≫ μ G (⟨a⟩ : OpenClosedWord) ⟨b⟩
  | [], b => by
    have hF : F.map (λ_ (⟨b⟩ : OpenClosedWord)).hom = 𝟙 _ := F.map_id _
    have hG : G.map (λ_ (⟨b⟩ : OpenClosedWord)).hom = 𝟙 _ := G.map_id _
    show μ F (𝟙_ OpenClosedWord) ⟨b⟩ ≫ family F G g b = _
    have h1 : μ F (𝟙_ OpenClosedWord) ⟨b⟩ = η F ▷ F.obj ⟨b⟩ ≫ (λ_ _).hom := by
      rw [Functor.LaxMonoidal.left_unitality F (⟨b⟩ : OpenClosedWord), hF, Category.comp_id, ← comp_whiskerRight_assoc,
        Functor.Monoidal.η_ε, id_whiskerRight, Category.id_comp]
    have h2 : ε G ▷ G.obj ⟨b⟩ ≫ μ G (𝟙_ OpenClosedWord) ⟨b⟩ = (λ_ _).hom := by
      rw [Functor.LaxMonoidal.left_unitality G (⟨b⟩ : OpenClosedWord), hG, Category.comp_id]
    rw [h1]
    show _ = ((η F ≫ ε G) ⊗ₘ family F G g b) ≫ μ G (𝟙_ OpenClosedWord) ⟨b⟩
    rw [tensorHom_def, comp_whiskerRight]
    simp only [Category.assoc]
    rw [← whisker_exchange_assoc, h2]
    erw [leftUnitor_naturality]
  | x :: a, b => by
    have hassoc : ∀ (H : OpenClosedWord ⥤ V) [H.Monoidal],
        μ H (letter x) ⟨a⟩ ▷ H.obj ⟨b⟩ ≫ μ H (⟨x :: a⟩ : OpenClosedWord) ⟨b⟩ =
          (α_ _ _ _).hom ≫ H.obj (letter x) ◁ μ H (⟨a⟩ : OpenClosedWord) ⟨b⟩ ≫
            μ H (letter x) ⟨a ++ b⟩ := by
      intro H _
      have h := Functor.LaxMonoidal.associativity H (letter x) (⟨a⟩ : OpenClosedWord) ⟨b⟩
      have hα : H.map (α_ (letter x) (⟨a⟩ : OpenClosedWord) ⟨b⟩).hom = 𝟙 _ := H.map_id _
      rw [hα] at h
      erw [Category.comp_id] at h
      exact h
    show μ F (⟨x :: a⟩ : OpenClosedWord) ⟨b⟩ ≫
        δ F (letter x) ⟨a ++ b⟩ ≫ (g x ⊗ₘ family F G g (a ++ b)) ≫ μ G (letter x) ⟨a ++ b⟩ =
      ((δ F (letter x) ⟨a⟩ ≫ (g x ⊗ₘ family F G g a) ≫ μ G (letter x) ⟨a⟩) ⊗ₘ
        family F G g b) ≫ μ G (⟨x :: a⟩ : OpenClosedWord) ⟨b⟩
    have hF : μ F (⟨x :: a⟩ : OpenClosedWord) ⟨b⟩ = δ F (letter x) ⟨a⟩ ▷ F.obj ⟨b⟩ ≫
        (α_ _ _ _).hom ≫ F.obj (letter x) ◁ μ F (⟨a⟩ : OpenClosedWord) ⟨b⟩ ≫
          μ F (letter x) ⟨a ++ b⟩ := by
      rw [← hassoc F, ← comp_whiskerRight_assoc]
      erw [Functor.Monoidal.δ_μ, id_whiskerRight, Category.id_comp]
    rw [hF]
    simp only [Category.assoc]
    rw [Functor.Monoidal.μ_δ_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      Category.id_comp, μ_family a b]
    rw [show ((δ F (letter x) ⟨a⟩ ≫ (g x ⊗ₘ family F G g a) ≫ μ G (letter x) ⟨a⟩) ⊗ₘ
        family F G g b) = δ F (letter x) ⟨a⟩ ▷ F.obj ⟨b⟩ ≫
          ((g x ⊗ₘ family F G g a) ⊗ₘ family F G g b) ≫ μ G (letter x) ⟨a⟩ ▷ G.obj ⟨b⟩ by
      simp only [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]]
    simp only [Category.assoc]
    rw [hassoc G, associator_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      Category.comp_id]

/-- The family at a tensor product. -/
theorem μ_family_tensor (a b : OpenClosedWord) :
    μ F a b ≫ family F G g (a ⊗ b).seq =
      (family F G g a.seq ⊗ₘ family F G g b.seq) ≫ μ G a b :=
  μ_family F G g a.seq b.seq

/-- The family at a letter has the given value. -/
theorem family_letter (x : Fin 2) : family F G g [x] = g x := by
  have hF : δ F (letter x) (𝟙_ OpenClosedWord) ≫ F.obj (letter x) ◁ η F =
      (ρ_ (F.obj (letter x))).inv := by
    have h := Functor.OplaxMonoidal.right_unitality F (letter x)
    have hm : F.map (ρ_ (letter x)).inv = 𝟙 _ := F.map_id _
    rw [h, hm]
    exact (Category.id_comp _).symm
  have hG : G.obj (letter x) ◁ ε G ≫ μ G (letter x) (𝟙_ OpenClosedWord) =
      (ρ_ (G.obj (letter x))).hom := by
    have h := Functor.LaxMonoidal.right_unitality G (letter x)
    rw [h, show G.map (ρ_ (letter x)).hom = 𝟙 _ from G.map_id _]
    erw [Category.comp_id]
  show δ F (letter x) (𝟙_ OpenClosedWord) ≫ (g x ⊗ₘ (η F ≫ ε G)) ≫
    μ G (letter x) (𝟙_ OpenClosedWord) = g x
  rw [← Category.id_comp (g x), ← tensorHom_comp_tensorHom, id_tensorHom, tensorHom_def,
    Category.assoc, Category.assoc, hG]
  erw [rightUnitor_naturality]
  rw [← Category.assoc, hF, Iso.inv_hom_id_assoc, Category.id_comp]

variable {F G}

/-- A monoidal transformation is the family of its values on letters. -/
theorem app_eq_family (θ : F ⟶ G) [NatTrans.IsMonoidal θ] :
    ∀ l : List (Fin 2), θ.app ⟨l⟩ = family F G (fun x => θ.app (letter x)) l
  | [] => by
    show θ.app (𝟙_ OpenClosedWord) = η F ≫ ε G
    rw [← NatTrans.IsMonoidal.unit (τ := θ), Functor.Monoidal.η_ε_assoc]
  | x :: l => by
    show θ.app (letter x ⊗ ⟨l⟩) = δ F (letter x) ⟨l⟩ ≫
      (θ.app (letter x) ⊗ₘ family F G (fun x => θ.app (letter x)) l) ≫ μ G (letter x) ⟨l⟩
    rw [← app_eq_family θ l, ← NatTrans.IsMonoidal.tensor, Functor.Monoidal.δ_μ_assoc]

end OpenClosedWord

namespace OpenClosedWord

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [BraidedCategory V]
  (F G : OpenClosedWord ⥤ V) [F.Braided] [G.Braided]
  (g : ∀ x : Fin 2, F.obj (letter x) ⟶ G.obj (letter x))

/-- The morphisms at which the family is natural form a class closed under composition and
tensor products with braidings and equalities of words. -/
theorem isTensorClosed_natural : IsTensorClosed fun a b f =>
    F.map f ≫ family F G g b.seq = family F G g a.seq ≫ G.map f where
  id_mem a := by simp
  comp_mem f f' hf hf' := by
    rw [F.map_comp, G.map_comp, Category.assoc, hf', reassoc_of% hf]
  tensor a a' b b' f f' hf hf' := by
    rw [Functor.Monoidal.map_tensor, Functor.Monoidal.map_tensor, Category.assoc, Category.assoc,
      μ_family_tensor, tensorHom_comp_tensorHom_assoc, hf, hf',
      ← tensorHom_comp_tensorHom_assoc, ← Category.assoc (family F G g a.seq ⊗ₘ _)]
    rw [← cancel_epi (μ F a b), Functor.Monoidal.μ_δ_assoc, ← Category.assoc (μ F a b),
      μ_family_tensor]
    simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
  eqToHom a b h := by
    subst h
    simp
  braiding a b := by
    rw [← cancel_epi (μ F a b), ← Category.assoc, Functor.LaxBraided.braided, Category.assoc,
      μ_family_tensor, ← Category.assoc, ← BraidedCategory.braiding_naturality, Category.assoc,
      ← Category.assoc (μ F a b), μ_family_tensor, Category.assoc, Functor.LaxBraided.braided]

/-- **Transformations from generators.**  If the only class of morphisms closed under
composition and tensor products which contains `S` is the class of all, then morphisms at the
two letters which are natural on `S` extend to exactly one monoidal transformation. -/
theorem existsUnique_natTrans_of_generates (S : MorphismProperty OpenClosedWord)
    (hS : ∀ W : MorphismProperty OpenClosedWord, IsTensorClosed W → S ≤ W →
      ∀ ⦃a b : OpenClosedWord⦄ (f : a ⟶ b), W f)
    (h : ∀ ⦃a b : OpenClosedWord⦄ (f : a ⟶ b), S f →
      F.map f ≫ family F G g b.seq = family F G g a.seq ≫ G.map f) :
    ∃! θ : F ⟶ G, NatTrans.IsMonoidal θ ∧ ∀ x, θ.app (letter x) = g x := by
  let θ : F ⟶ G :=
    { app := fun a => family F G g a.seq
      naturality := fun a b f => hS _ (isTensorClosed_natural F G g) (fun a b f hf => h f hf) f }
  have hθ : NatTrans.IsMonoidal θ :=
    { unit := Functor.Monoidal.ε_η_assoc (F := F) _
      tensor := fun a b => μ_family_tensor F G g a b }
  refine ⟨θ, ⟨hθ, family_letter F G g⟩, fun θ' ⟨hθ', hx⟩ => NatTrans.ext (funext fun a => ?_)⟩
  rw [app_eq_family θ' a.seq]
  show family F G (fun x => θ'.app (letter x)) a.seq = family F G g a.seq
  rw [show (fun x => θ'.app (letter x)) = g from funext hx]

end OpenClosedWord
