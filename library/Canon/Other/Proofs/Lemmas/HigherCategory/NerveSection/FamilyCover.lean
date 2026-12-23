import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Attach
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.FamilySpace

/-!
# Families over the pieces of a cover of the base

Families over the pieces of a cover of the base which agree where the pieces meet glue in exactly
one way, so restriction of families along an isomorphism of the base is an isomorphism.

## Main results

* `Canon.NerveSection.exists_restrictBase_eq`
* `Canon.NerveSection.exists_restrictBase_pair`
* `Canon.NerveSection.isIso_familyMap`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd)

universe u

namespace Canon.NerveSection

variable {I : Type} [SmallCategory I] {Y B : SSet.{0}} {q : Y ⟶ nerve I} {F : I ⥤ SSet.{u}}
  {κ : Type} {X : κ → SSet.{0}} (φ : ∀ i, X i ⟶ Y)

/-- Families which agree on every piece of a cover of the base are equal. -/
theorem restrictBase_ext (hcover : ∀ {m} (y : Y.obj m), ∃ i x, (φ i).app m x = y)
    {t t' : NerveSection (fst Y B ≫ q) F}
    (h : ∀ i, t.restrictBase (φ i) = t'.restrictBase (φ i)) : t = t' :=
  NerveSection.ext (funext fun m ↦ funext fun ⟨y, b⟩ ↦ by
    obtain ⟨i, x, rfl⟩ := hcover y
    exact congrArg (fun s : NerveSection (fst (X i) B ≫ φ i ≫ q) F ↦
      s.app ((x, b) : (X i ⊗ B).obj m)) (h i))

/-- Families on the pieces of a cover of the base which agree where the pieces meet glue. -/
theorem exists_restrictBase_eq (hcover : ∀ {m} (y : Y.obj m), ∃ i x, (φ i).app m x = y)
    (t : ∀ i, NerveSection (fst (X i) B ≫ φ i ≫ q) F)
    (hagree : ∀ i k {m} (x : (X i).obj m) (x' : (X k).obj m), (φ i).app m x = (φ k).app m x' →
      ∀ b, HEq ((t i).app ((x, b) : (X i ⊗ B).obj m)) ((t k).app ((x', b) : (X k ⊗ B).obj m))) :
    ∃ t₀ : NerveSection (fst Y B ≫ q) F, ∀ i, t₀.restrictBase (φ i) = t i := by
  obtain ⟨s, hs⟩ := exists_of_cover (p := fst Y B ≫ q) (F := F) (fun i ↦ φ i ▷ B) (Q := ⊤)
    (fun _ _ _ ↦ trivial)
    (fun {m} z _ ↦ by
      obtain ⟨i, x, hx⟩ := hcover z.1
      exact ⟨i, (x, z.2), Prod.ext hx rfl⟩)
    (fun i ↦ t i) fun i k {m} y y' e ↦ by
      obtain ⟨x, b⟩ := y
      obtain ⟨x', b'⟩ := y'
      obtain rfl : b = b' := congrArg Prod.snd e
      exact hagree i k x x' (congrArg Prod.fst e) b
  exact ⟨s.pullback (SSet.Subcomplex.lift (𝟙 _) (by simp)), fun i ↦
    NerveSection.ext (funext fun m ↦ funext fun x ↦ hs i x)⟩

/-- A family whose restrictions to the pieces of a cover are families of sections with their
properties is one with a property which holds where those hold. -/
theorem IsFamily.of_cover (hcover : ∀ {m} (y : Y.obj m), ∃ i x, (φ i).app m x = y)
    {P : NerveSection q F → Prop} {P' : ∀ i, NerveSection (φ i ≫ q) F → Prop}
    (hP : ∀ s, (∀ i, P' i (s.pullback (φ i))) → P s) {t : NerveSection (fst Y B ≫ q) F}
    (ht : ∀ i, IsFamily (P' i) (t.restrictBase (φ i))) : IsFamily P t := by
  refine ⟨fun b ↦ hP _ fun i ↦ (ht i).1 b, fun ⟨y, b⟩ ⟨a, ha⟩ ↦ ?_⟩
  obtain ⟨i, x, rfl⟩ := hcover a
  obtain rfl : y = _ := ha
  have key : ∀ (z z' : (Y ⊗ B) _⦋1⦌), z = z' →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.app (m := op ⦋1⦌) z)) →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.app (m := op ⦋1⦌) z')) := by
    rintro z _ rfl h; exact h
  have e := NatTrans.naturality_apply (φ i) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x
  exact key ((φ i ▷ B).app _ ((X i).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x, b)) _
    (Prod.ext e rfl)
    ((ht i).2 (_, b) ⟨x, rfl⟩)

/-- Restriction of families along an isomorphism of the base is an isomorphism, the properties
corresponding. -/
theorem isIso_familyMap {X : SSet.{0}} (φ : X ⟶ Y) [IsIso φ] {P : NerveSection q F → Prop}
    {P' : NerveSection (φ ≫ q) F → Prop} (hP : ∀ s, P s → P' (s.pullback φ))
    (hP' : ∀ s, P' (s.pullback φ) → P s) : IsIso (familyMap φ hP) := by
  have hb : ∀ m, Function.Bijective (φ.app m) := fun m ↦
    (isIso_iff_bijective _).1 inferInstance
  have hc : ∀ {m} (y : Y.obj m), ∃ _ : Unit, ∃ x, φ.app m x = y := fun y ↦ ⟨(), (hb _).2 y⟩
  have : ∀ k, IsIso ((familyMap φ hP).app k) := fun k ↦ by
    refine (isIso_iff_bijective _).2 ⟨fun t t' h ↦ Subtype.ext
      (restrictBase_ext (fun _ : Unit ↦ φ) hc fun _ ↦ congrArg Subtype.val h), fun v ↦ ?_⟩
    obtain ⟨t, ht⟩ := exists_restrictBase_eq (fun _ : Unit ↦ φ) hc (fun _ ↦ v.1)
      fun _ _ _ x x' e b ↦ by rw [(hb _).1 e]
    exact ⟨⟨t, IsFamily.of_cover (fun _ : Unit ↦ φ) hc (P' := fun _ ↦ P')
      (fun s hs ↦ hP' s (hs ())) fun _ ↦ (ht ()).symm ▸ v.2⟩, Subtype.ext (ht ())⟩
  exact NatIso.isIso_of_isIso_app _

/-- Two families on the pieces of a cover by two monomorphisms which agree where these meet glue. -/
theorem exists_restrictBase_pair {X₁ X₂ : SSet.{0}} (φ₁ : X₁ ⟶ Y) (φ₂ : X₂ ⟶ Y) [Mono φ₁]
    [Mono φ₂] (hcover : ∀ {m} (y : Y.obj m), (∃ x, φ₁.app m x = y) ∨ ∃ x, φ₂.app m x = y)
    (t₁ : NerveSection (fst X₁ B ≫ φ₁ ≫ q) F) (t₂ : NerveSection (fst X₂ B ≫ φ₂ ≫ q) F)
    (hagree : ∀ {m} (x : X₁.obj m) (x' : X₂.obj m), φ₁.app m x = φ₂.app m x' →
      ∀ b, HEq (t₁.app ((x, b) : (X₁ ⊗ B).obj m)) (t₂.app ((x', b) : (X₂ ⊗ B).obj m))) :
    ∃ t : NerveSection (fst Y B ≫ q) F, t.restrictBase φ₁ = t₁ ∧ t.restrictBase φ₂ = t₂ := by
  let X : Bool → SSet.{0} := fun o ↦ Bool.rec X₂ X₁ o
  let φ : ∀ o, X o ⟶ Y := fun o ↦ Bool.rec φ₂ φ₁ o
  let r : ∀ o, NerveSection (fst (X o) B ≫ φ o ≫ q) F := fun o ↦ Bool.rec t₂ t₁ o
  obtain ⟨t, ht⟩ := exists_restrictBase_eq (X := X) φ
    (fun {m} y ↦ (hcover y).elim (fun ⟨x, h⟩ ↦ ⟨true, x, h⟩) fun ⟨x, h⟩ ↦ ⟨false, x, h⟩) r
    fun o o' {m} x x' e b ↦ match o, o', x, x', e with
      | true, true, x, x', e => by
          obtain rfl : x = x' := (mono_iff_injective (φ₁.app m)).1 inferInstance e
          rfl
      | false, false, x, x', e => by
          obtain rfl : x = x' := (mono_iff_injective (φ₂.app m)).1 inferInstance e
          rfl
      | true, false, x, x', e => hagree x x' e b
      | false, true, x, x', e => (hagree x' x e.symm b).symm
  exact ⟨t, ht true, ht false⟩

/-- A family whose restrictions to two pieces of a cover are families is one with a property which
holds where theirs do. -/
theorem IsFamily.of_pair {X₁ X₂ : SSet.{0}} (φ₁ : X₁ ⟶ Y) (φ₂ : X₂ ⟶ Y)
    (hcover : ∀ {m} (y : Y.obj m), (∃ x, φ₁.app m x = y) ∨ ∃ x, φ₂.app m x = y)
    {P : NerveSection q F → Prop} {P₁ : NerveSection (φ₁ ≫ q) F → Prop}
    {P₂ : NerveSection (φ₂ ≫ q) F → Prop}
    (hP : ∀ s, P₁ (s.pullback φ₁) → P₂ (s.pullback φ₂) → P s)
    {t : NerveSection (fst Y B ≫ q) F} (h₁ : IsFamily P₁ (t.restrictBase φ₁))
    (h₂ : IsFamily P₂ (t.restrictBase φ₂)) : IsFamily P t := by
  let X : Bool → SSet.{0} := fun o ↦ Bool.rec X₂ X₁ o
  let φ : ∀ o, X o ⟶ Y := fun o ↦ Bool.rec φ₂ φ₁ o
  let P' : ∀ o, NerveSection (φ o ≫ q) F → Prop := fun o ↦ Bool.rec P₂ P₁ o
  exact IsFamily.of_cover (X := X) φ
    (fun {m} y ↦ (hcover y).elim (fun ⟨x, h⟩ ↦ ⟨true, x, h⟩) fun ⟨x, h⟩ ↦ ⟨false, x, h⟩)
    (P' := P') (fun s hs ↦ hP s (hs true) (hs false)) fun o ↦ match o with
      | true => h₁
      | false => h₂

end Canon.NerveSection
