import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordsWithFactor
import Canon.Lemmas.MainEquivalence.Reducible.TransferFactors

/-!
# Transfers of multiples of words

Maps from the sheaves of words, multiplied by fixed sheaves on two stacks, to half-twisted crystals
agree along restrictions to the second stack.  This gives transfers of words to objects of the
second stack, with one factor less there.

## Main result

* `SatakeTheory.MainEquivalence.WordMaps.IsoAlong.exists_leviTransfer_multiples`
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack Function LanglandsStatement
  LanglandsSpectral MonoidalCategory SatakeTheory.CoarseFunctor _root_.MainEquivalence

namespace SatakeTheory.MainEquivalence.WordMaps.IsoAlong

variable {k : Type u} [Field k] [CharZero k]
  {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} [AlgebraicGeometry.IsProper X.hom]
  {x : point k ⟶ schemeDeRham X} {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱] {Z : Prestack k}
  {V : 𝒱 ⥤ sheafColours Z} [V.Monoidal] {U : 𝒱} {D D' : sheafColours (localSystems X Z)}
  {𝒞 𝒩 𝒮 : Type*} [Category* 𝒞] [Category* 𝒩] [Category* 𝒮] {W W' : 𝒞 ⥤ 𝒞} {Λ Λ' : 𝒩 ⥤ 𝒩}
  {A : WordMaps (LabelWord x 𝒱) (LabelWord.mul U).obj W'}
  {B : WordMaps (LabelWord x 𝒱) (LabelWord.mul U).obj Λ'} {J : ℕ → 𝒞 ⥤ 𝒩}
  {τ : ∀ d, J (d + 1) ⋙ Λ' ⟶ W' ⋙ J d} {𝒪 : ℕ → ObjectProperty 𝒞}
  {E E' : ℕ → LabelWord x 𝒱 → Prop} {e : 𝒮 ⥤ 𝒞} {G : LabelWord x 𝒱 ⥤q 𝒮} {adjW : W ⊣ W'}
  {μ : ∀ a, W.obj (e.obj (G.obj a)) ⟶ e.obj (G.obj ((LabelWord.mul U).obj a))}
  {e' : sheafColours (localSystems X Z) ⥤ 𝒩} {adjΛ : Λ ⊣ Λ'} {ℰ : ℕ → Type*} [∀ d, Category* (ℰ d)]

/-- **Transfers of multiples of words** from maps that begin at other objects. -/
theorem exists_leviTransfer_multiples [Preadditive 𝒩] [Limits.HasBinaryProducts 𝒩]
    [Λ'.IsEquivalence] [∀ d, Preadditive (ℰ d)] (θ : IsoAlong A B J τ 𝒪 E)
    (φ : A.Map (ofSheaves e G adjW μ)) (hφ : ∀ a T, Bijective (φ.app (a := a) (T := T)))
    (s : tensorLeft ((colourPullback (evaluationAt x Z)).obj (V.obj U)) ⋙ e' ≅ e' ⋙ Λ)
    (ψ : B.Map (ofSheaves e' (LabelWord.multiples V (D ⊗ D')) adjΛ
      fun a => s.inv.app _ ≫ e'.map (LabelWord.mulMultiples V _ U a).hom))
    (hψ : ∀ a T, Bijective (ψ.app (a := a) (T := T))) (C : 𝒩 ≌ 𝒩)
    (h : tensorRight D' ⋙ e' ≅ e' ⋙ C.functor) (hW : ∀ {d T}, 𝒪 (d + 1) T → 𝒪 d (W'.obj T))
    (R : ∀ d, 𝒩 ⥤ ℰ d) [∀ d, (R d).Additive] (S : ∀ d, ℰ (d + 1) ⥤ ℰ d)
    (σ : ∀ d, Λ' ⋙ R d ≅ R (d + 1) ⋙ S d) (hE : ∀ {d a}, E' d a → E d a)
    (hR : ∀ {d a}, E' d a → ∀ Y,
      Bijective ((R d).map : (e'.obj ((LabelWord.multiples V (D ⊗ D')).obj a) ⟶ Y) → _)) :
    ∃ (Λ₁ : 𝒩 ⥤ 𝒩)
      (s' : tensorLeft ((colourPullback (evaluationAt x Z)).obj (V.obj U)) ⋙ e' ≅ e' ⋙ Λ₁)
      (T : LeviTransfer e G e' (LabelWord.multiples V D) adjW μ
        (fun a => s'.inv.app _ ≫ e'.map (LabelWord.mulMultiples V _ U a).hom) 𝒪
          (fun d => J d ⋙ R d) E'),
      Λ₁.Additive ∧ Λ₁.IsEquivalence ∧ (∀ d, (T.functor d).Additive) ∧
        ∀ {d a}, E' d a → ∀ Y,
          Bijective ((T.functor d).map : (e'.obj ((LabelWord.multiples V D).obj a) ⟶ Y) → _) :=
  θ.exists_leviTransfer (K := LabelWord.sheaves V) (t := fun a => (LabelWord.mulSheaf V U a).hom) φ
    hφ s ψ hψ C h hW R S σ hE hR

end SatakeTheory.MainEquivalence.WordMaps.IsoAlong
