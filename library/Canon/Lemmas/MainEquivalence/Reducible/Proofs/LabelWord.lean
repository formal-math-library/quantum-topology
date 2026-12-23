import Canon.Lemmas.MainEquivalence.Reducible.Proofs.CompactWords
import Mathlib.Combinatorics.Quiver.Prefunctor

/-!
# Words of labels and their maps

A word at a point `x` of a curve consists of a label at `x`, moving labels and a crystal on the
tuples of points.  Its maps are the maps of labels and crystals, the exchanges of neighbouring
labels, a label at `x` that moves and two labels that come together.  Each monoidal functor from
labels to sheaves on a classifying stack takes words to sheaves on the stack of local systems.

## Main definitions

* `MainEquivalence.LabelWord`: words at a point.
* `MainEquivalence.LabelWord.Hom`: maps of words.
* `MainEquivalence.LabelWord.mul`: a further factor of the label at `x`.
* `MainEquivalence.LabelWord.sheaves`: the sheaves of words.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence

open SatakeTheory.Tori (entryPoint)

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

/-- A word at `x`: a label at `x`, moving labels and a crystal on the tuples of points. -/
structure LabelWord (x : point k ⟶ schemeDeRham X) (𝒱 : Type*) where
  /-- The number of the moving labels. -/
  length : ℕ
  /-- The label at `x` and the moving labels. -/
  labels : 𝒱 × (Fin length → 𝒱)
  /-- The crystal. -/
  crystal : sheafColours (pointTuples X length)

namespace LabelWord

variable {x : point k ⟶ schemeDeRham X} {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]

/-- **Maps of words**: maps of labels, neighbouring labels that change places, a label that moves
and two labels that come together, each with a map of crystals. -/
inductive Hom : LabelWord x 𝒱 → LabelWord x 𝒱 → Type _
  | map {n : ℕ} {L L' : 𝒱 × (Fin n → 𝒱)} {P P' : sheafColours (pointTuples X n)}
      (f : (L, P) ⟶ (L', P')) : Hom ⟨n, L, P⟩ ⟨n, L', P'⟩
  | exchange {n : ℕ} (i : Fin n) {s : pointTuples X (n + 1) ⟶ pointTuples X (n + 1)}
      (hs : ∀ j, s ≫ entryPoint X ⟨j⟩ = entryPoint X ⟨exchangeIndex i j⟩) (U : 𝒱)
      (W : Fin (n + 1) → 𝒱) {P P' : sheafColours (pointTuples X (n + 1))}
      (p : P ⟶ (colourPullback s).obj P') :
      Hom ⟨n + 1, (U, W), P⟩ ⟨n + 1, (U, W ∘ exchangeIndex i), P'⟩
  | move {n : ℕ} {f : pointTuples X n ⟶ pointTuples X (n + 1)}
      (h₀ : f ≫ entryPoint X ⟨0⟩ = toPoint _ ≫ x)
      (hf : ∀ j : Fin n, f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) {U U' W₀ : 𝒱}
      (u : U ⟶ U' ⊗ W₀) (W : Fin n → 𝒱) {P : sheafColours (pointTuples X n)}
      {P' : sheafColours (pointTuples X (n + 1))} (p : P ⟶ (colourPullback f).obj P') :
      Hom ⟨n, (U, W), P⟩ ⟨n + 1, (U', Fin.cons W₀ W), P'⟩
  | join {n : ℕ} {f : pointTuples X (n + 1) ⟶ pointTuples X (n + 2)}
      (h₀ : f ≫ entryPoint X ⟨0⟩ = entryPoint X ⟨0⟩)
      (hf : ∀ j : Fin (n + 1), f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) (U W₀ : 𝒱)
      (W : Fin (n + 1) → 𝒱) {P : sheafColours (pointTuples X (n + 1))}
      {P' : sheafColours (pointTuples X (n + 2))} (p : P ⟶ (colourPullback f).obj P') :
      Hom ⟨n + 1, (U, Fin.cons (W₀ ⊗ W 0) fun j => W j.succ), P⟩ ⟨n + 2, (U, Fin.cons W₀ W), P'⟩

instance : Quiver (LabelWord x 𝒱) where
  Hom := Hom

/-- **A further factor** of the label at `x`. -/
def mul (V : 𝒱) : LabelWord x 𝒱 ⥤q LabelWord x 𝒱 where
  obj a := { a with labels := (V ⊗ a.labels.1, a.labels.2) }
  map
    | .map f => .map (Prod.mkHom (Prod.mkHom (V ◁ f.1.1) f.1.2) f.2)
    | .exchange i hs U W p => .exchange i hs (V ⊗ U) W p
    | .move h₀ hf u W p => .move h₀ hf (V ◁ u ≫ (α_ _ _ _).inv) W p
    | .join h₀ hf U W₀ W p => .join h₀ hf (V ⊗ U) W₀ W p

variable [IsProper X.hom] {B : Prestack k} (V : 𝒱 ⥤ sheafColours B)

/-- The sheaf of a word. -/
def sheaf (a : LabelWord x 𝒱) : sheafColours (localSystems X B) :=
  (labelWords x V (𝟭 𝒱) a.length).obj (a.labels, a.crystal)

variable [V.Monoidal]

variable {V} in
/-- The map of sheaves of a map of words. -/
def Hom.value : {a b : LabelWord x 𝒱} → a.Hom b → (a.sheaf V ⟶ b.sheaf V)
  | _, _, .map f => (labelWords x V (𝟭 𝒱) _).map f
  | _, _, .exchange i hs U W p => crystalMap (exchangeValues x V (𝟭 𝒱) i hs U W) p
  | _, _, .move h₀ hf u W p => (labelWords x V (𝟭 𝒱) _).map
      (Prod.mkHom (Prod.mkHom u (𝟙 W)) p) ≫ wordMap (moveValues V (𝟭 𝒱) h₀ hf _ _ W) _
  | _, _, .join h₀ hf U W₀ W p => crystalMap (joinValues x V (𝟭 𝒱) h₀ hf U W₀ W) p

/-- **The sheaves of words**, with their maps. -/
def sheaves : LabelWord x 𝒱 ⥤q sheafColours (localSystems X B) where
  obj := sheaf V
  map := Hom.value

end LabelWord

end MainEquivalence

end
