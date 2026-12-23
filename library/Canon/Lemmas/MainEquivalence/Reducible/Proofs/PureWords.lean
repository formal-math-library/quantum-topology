import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LabelWords

/-!
# Words of pure labels

Let the labels at a point and the moving labels have weights, and let the weight of a word be the
sum of the weights of its labels.  Suppose that each label is a sum of labels of one weight, and
that two functors are zero at the words of such labels of a weight other than zero.  If they agree
on the words of weight zero, they agree on all words.

## Main definitions

* `SatakeTheory.MainEquivalence.AgreeOnWordsIn`: functors that agree on the words in some labels.
* `SatakeTheory.MainEquivalence.pureLabels`: labels of one weight, with the sum zero.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement LanglandsSpectral MonoidalCategory SatakeTheory.CoarseFunctor

open SatakeTheory.Tori (entryPoint)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  (x : point k ⟶ schemeDeRham X) {B : Prestack k} {𝒱 𝒲 : Type*} [Category* 𝒱]
  [MonoidalCategory 𝒱] [Category* 𝒲] (V : 𝒱 ⥤ sheafColours B) [V.Monoidal] (E : 𝒲 ⥤ 𝒱)

/-- Two functors **agree on the words in labels of a class** `Q`, with neighbouring labels that
change places, labels that move and labels that come together. -/
def AgreeOnWordsIn [IsProper X.hom] [MonoidalCategory 𝒲] [E.Monoidal]
    (Q : ∀ n, ObjectProperty (𝒱 × (Fin n → 𝒲))) {𝒰 : Type*} [Category* 𝒰]
    (F F' : sheafColours (localSystems X B) ⥤ 𝒰) : Prop :=
  ∃ Φ : ∀ {n L}, Q n L → ∀ P, F.obj ((labelWords x V E n).obj (L, P)) ≅
      F'.obj ((labelWords x V E n).obj (L, P)),
    (∀ {n L L'} (h : Q n L) (h' : Q n L') {P P'} (f : (L, P) ⟶ (L', P')),
      F.map ((labelWords x V E n).map f) ≫ (Φ h' P').hom =
        (Φ h P).hom ≫ F'.map ((labelWords x V E n).map f)) ∧
    (∀ {n : ℕ} (i : Fin n) {s : pointTuples X (n + 1) ⟶ pointTuples X (n + 1)}
      (hs : ∀ j, s ≫ entryPoint X ⟨j⟩ = entryPoint X ⟨exchangeIndex i j⟩) {U : 𝒱}
      {W : Fin (n + 1) → 𝒲} (h : Q (n + 1) (U, W)) (h' : Q (n + 1) (U, W ∘ exchangeIndex i))
      (P : sheafColours (pointTuples X (n + 1))),
      F.map (wordMap (exchangeValues x V E i hs U W) P) ≫ (Φ h' P).hom =
        (Φ h _).hom ≫ F'.map (wordMap (exchangeValues x V E i hs U W) P)) ∧
    (∀ {n : ℕ} {f : pointTuples X n ⟶ pointTuples X (n + 1)}
      (h₀ : f ≫ entryPoint X ⟨0⟩ = toPoint _ ≫ x)
      (hf : ∀ j : Fin n, f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) {U : 𝒱} {W₀ : 𝒲}
      {W : Fin n → 𝒲} (h : Q n (U ⊗ E.obj W₀, W)) (h' : Q (n + 1) (U, Fin.cons W₀ W))
      (P : sheafColours (pointTuples X (n + 1))),
      F.map (wordMap (moveValues V E h₀ hf U W₀ W) P) ≫ (Φ h' P).hom =
        (Φ h _).hom ≫ F'.map (wordMap (moveValues V E h₀ hf U W₀ W) P)) ∧
    ∀ {n : ℕ} {f : pointTuples X (n + 1) ⟶ pointTuples X (n + 2)}
      (h₀ : f ≫ entryPoint X ⟨0⟩ = entryPoint X ⟨0⟩)
      (hf : ∀ j : Fin (n + 1), f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) {U : 𝒱} {W₀ : 𝒲}
      {W : Fin (n + 1) → 𝒲} (h : Q (n + 1) (U, Fin.cons (W₀ ⊗ W 0) fun j => W j.succ))
      (h' : Q (n + 2) (U, Fin.cons W₀ W)) (P : sheafColours (pointTuples X (n + 2))),
      F.map (wordMap (joinValues x V E h₀ hf U W₀ W) P) ≫ (Φ h' P).hom =
        (Φ h _).hom ≫ F'.map (wordMap (joinValues x V E h₀ hf U W₀ W) P)

/-- The labels **of one weight each** in a word whose weights have the sum zero. -/
def pureLabels {𝒱 𝒲 : Type*} [Category* 𝒱] [Category* 𝒲] (p : ℤ → ObjectProperty 𝒱)
    (q : ℤ → ObjectProperty 𝒲) (n : ℕ) : ObjectProperty (𝒱 × (Fin n → 𝒲)) :=
  fun L => ∃ (b : ℤ) (a : Fin n → ℤ), p b L.1 ∧ (∀ j, q (a j) (L.2 j)) ∧ b + ∑ j, a j = 0

end SatakeTheory.MainEquivalence

end
