import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.ObjectProperty.Basic
import Mathlib.Combinatorics.Quiver.Prefunctor

/-!
# Maps from words

Words are the vertices of a quiver.  The maps from words to the objects of a category are sets that
are natural in the words and the objects.  There is also a step: a map from a word with a further
factor is a map from the word to another object.

## Main definitions

* `SatakeTheory.MainEquivalence.WordMaps`: maps from words to objects.
* `SatakeTheory.MainEquivalence.WordMaps.Map`: natural maps between such sets.
* `SatakeTheory.MainEquivalence.WordMaps.Iso`: natural bijections, for some words and objects.
-/

open CategoryTheory Function

namespace SatakeTheory.MainEquivalence

/-- **Maps from words**: sets of maps from words to objects, natural in both, with a step from maps
`v a ⟶ T` to maps `a ⟶ W' T`. -/
structure WordMaps (𝔚 : Type*) [Quiver 𝔚] (v : 𝔚 → 𝔚) {𝒞 : Type*} [Category* 𝒞] (W' : 𝒞 ⥤ 𝒞) where
  /-- The maps from a word to an object. -/
  Hom : 𝔚 → 𝒞 → Type*
  /-- Composites with maps of objects. -/
  comp {a : 𝔚} {T T' : 𝒞} : Hom a T → (T ⟶ T') → Hom a T'
  /-- Composites with maps of words. -/
  map {a b : 𝔚} (i : a ⟶ b) {T : 𝒞} : Hom b T → Hom a T
  /-- The step. -/
  step {a : 𝔚} {T : 𝒞} : Hom (v a) T → Hom a (W'.obj T)

namespace WordMaps

variable {𝔚 𝒞 𝒮 : Type*} [Quiver 𝔚] [Category* 𝒞] [Category* 𝒮] {v : 𝔚 → 𝔚} {W W' : 𝒞 ⥤ 𝒞}

/-- Maps from sheaves with a functor `e`. -/
@[simps]
def ofSheaves (e : 𝒮 ⥤ 𝒞) (G : 𝔚 ⥤q 𝒮) (adjW : W ⊣ W')
    (μ : ∀ a, W.obj (e.obj (G.obj a)) ⟶ e.obj (G.obj (v a))) : WordMaps 𝔚 v W' where
  Hom a T := e.obj (G.obj a) ⟶ T
  comp r f := r ≫ f
  map i _ r := e.map (G.map i) ≫ r
  step {a _} r := adjW.homEquiv _ _ (μ a ≫ r)

/-- Maps to the values of a functor. -/
@[simps]
def comap {𝒩 : Type*} [Category* 𝒩] {Λ' : 𝒩 ⥤ 𝒩} (A : WordMaps 𝔚 v Λ') (J : 𝒞 ⥤ 𝒩)
    (τ : J ⋙ Λ' ⟶ W' ⋙ J) : WordMaps 𝔚 v W' where
  Hom a T := A.Hom a (J.obj T)
  comp r f := A.comp r (J.map f)
  map i _ r := A.map i r
  step r := A.comp (A.step r) (τ.app _)

/-- Natural maps. -/
structure Map (A B : WordMaps 𝔚 v W') where
  /-- The map for a word and an object. -/
  app {a : 𝔚} {T : 𝒞} : A.Hom a T → B.Hom a T
  app_comp {a : 𝔚} {T T' : 𝒞} (r : A.Hom a T) (f : T ⟶ T') : app (A.comp r f) = B.comp (app r) f
  app_map {a b : 𝔚} (i : a ⟶ b) {T : 𝒞} (r : A.Hom b T) : app (A.map i r) = B.map i (app r)
  app_step {a : 𝔚} {T : 𝒞} (r : A.Hom (v a) T) : app (A.step r) = B.step (app r)

/-- Natural bijections, for the words with `E d a` and the objects of `𝒪 d`. -/
structure Iso (A B : WordMaps 𝔚 v W') (𝒪 : ℕ → ObjectProperty 𝒞) (E : ℕ → 𝔚 → Prop) where
  /-- The bijection for a word and an object. -/
  equiv {d : ℕ} {a : 𝔚} {T : 𝒞} (h : E d a) (hT : 𝒪 d T) : A.Hom a T ≃ B.Hom a T
  equiv_comp {d : ℕ} {a : 𝔚} {T T' : 𝒞} (h : E d a) (hT : 𝒪 d T) (hT' : 𝒪 d T') (r : A.Hom a T)
    (f : T ⟶ T') : equiv h hT' (A.comp r f) = B.comp (equiv h hT r) f
  equiv_map {d : ℕ} {a b : 𝔚} (h : E d a) (h' : E d b) (i : a ⟶ b) {T : 𝒞} (hT : 𝒪 d T)
    (r : A.Hom b T) : equiv h hT (A.map i r) = B.map i (equiv h' hT r)
  equiv_step {d : ℕ} {a : 𝔚} {T : 𝒞} (h : E d a) (h' : E (d + 1) (v a)) (hT : 𝒪 (d + 1) T)
    (hT' : 𝒪 d (W'.obj T)) (r : A.Hom (v a) T) :
    equiv h hT' (A.step r) = B.step (equiv h' hT r)

variable {A B C : WordMaps 𝔚 v W'} {𝒪 : ℕ → ObjectProperty 𝒞} {E : ℕ → 𝔚 → Prop}

namespace Iso

/-- The inverse bijections. -/
def symm (φ : A.Iso B 𝒪 E) : B.Iso A 𝒪 E where
  equiv h hT := (φ.equiv h hT).symm
  equiv_comp h hT hT' r f := (φ.equiv h hT').injective (by simp [φ.equiv_comp h hT hT'])
  equiv_map h h' i _ hT r := (φ.equiv h hT).injective (by simp [φ.equiv_map h h' i hT])
  equiv_step h h' hT hT' r := (φ.equiv h hT').injective (by simp [φ.equiv_step h h' hT hT'])

/-- The composite of natural bijections. -/
def trans (φ : A.Iso B 𝒪 E) (ψ : B.Iso C 𝒪 E) : A.Iso C 𝒪 E where
  equiv h hT := (φ.equiv h hT).trans (ψ.equiv h hT)
  equiv_comp h hT hT' r f := by simp [φ.equiv_comp h hT hT', ψ.equiv_comp h hT hT']
  equiv_map h h' i _ hT r := by simp [φ.equiv_map h h' i hT, ψ.equiv_map h h' i hT]
  equiv_step h h' hT hT' r := by simp [φ.equiv_step h h' hT hT', ψ.equiv_step h h' hT hT']

end Iso

/-- Natural maps that are bijective. -/
noncomputable def Map.toIso (φ : A.Map B) (hφ : ∀ {d a}, E d a → ∀ {T}, 𝒪 d T →
    Bijective (φ.app (a := a) (T := T))) : A.Iso B 𝒪 E where
  equiv h hT := .ofBijective _ (hφ h hT)
  equiv_comp _ _ _ r f := φ.app_comp r f
  equiv_map _ _ i _ _ r := φ.app_map i r
  equiv_step _ _ _ _ r := φ.app_step r

end WordMaps

end SatakeTheory.MainEquivalence
