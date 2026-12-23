import Canon.Other.Proofs.Lemmas.Category.BraidRepresentation
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Cabling and braid group images

If every object of a braided additive monoidal category is built, as a retract of a finite sum,
from tensor powers of one object `x`, then finiteness of the braid group images on the powers of
`x` gives finiteness of all braid group images. Crossings of blocks of strands are composites of
elementary crossings, so they send a finite jointly epimorphic family of morphisms out of powers
of `x` into itself.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe v u

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The product of two powers of an object is the power of the total exponent, written with the
exponent of the right factor first, so that no transport along equalities is needed. -/
def tensorPowConcatIso (x : C) : ∀ a b : ℕ, tensorPow x a ⊗ tensorPow x b ≅ tensorPow x (b + a)
  | 0, b => λ_ (tensorPow x b)
  | a + 1, b => α_ x (tensorPow x a) (tensorPow x b) ≪≫ whiskerLeftIso x (tensorPowConcatIso x a b)

variable [BraidedCategory C]

/-- The tensorCrossing of the two leading factors in `A ⊗ (B ⊗ Y)`. -/
def tensorCrossing (A B Y : C) : A ⊗ B ⊗ Y ⟶ B ⊗ A ⊗ Y :=
  (α_ A B Y).inv ≫ (β_ A B).hom ▷ Y ≫ (α_ B A Y).hom

/-- The tensorCrossing is natural in its three arguments. -/
@[reassoc]
theorem tensorCrossing_naturality {A A' B B' Y Y' : C} (f : A ⟶ A') (g : B ⟶ B') (h : Y ⟶ Y') :
    (f ⊗ₘ (g ⊗ₘ h)) ≫ tensorCrossing A' B' Y' = tensorCrossing A B Y ≫ (g ⊗ₘ (f ⊗ₘ h)) := by
  simp only [tensorCrossing, Category.assoc]
  rw [associator_inv_naturality_assoc, tensorHom_def (f ⊗ₘ g) h, Category.assoc,
    ← associator_naturality, tensorHom_def (g ⊗ₘ f) h, Category.assoc]
  simp only [whisker_exchange_assoc, ← comp_whiskerRight_assoc,
    BraidedCategory.braiding_naturality]

/-- Composites of elementary crossings of the strands of the powers of `x`. -/
inductive IsBraidHom (x : C) : ∀ {a b : ℕ}, (tensorPow x a ⟶ tensorPow x b) → Prop
  | id (a : ℕ) : IsBraidHom x (𝟙 (tensorPow x a))
  | head (m : ℕ) : IsBraidHom x (a := m + 2) (b := m + 2) (tensorCrossing x x (tensorPow x m))
  | comp {a b c : ℕ} {f : tensorPow x a ⟶ tensorPow x b} {g : tensorPow x b ⟶ tensorPow x c} :
      IsBraidHom x f → IsBraidHom x g → IsBraidHom x (f ≫ g)
  | whisker {a b : ℕ} {f : tensorPow x a ⟶ tensorPow x b} :
      IsBraidHom x f → IsBraidHom x (a := a + 1) (b := b + 1) (x ◁ f)

/-- Adding a strand on the left carries the image of the braid group on `n` strands into the
image of the braid group on `n + 1` strands. -/
theorem whiskerLeftIso_mem_range_tensorPowBraidRep (x : C) {n : ℕ}
    (g : BraidGroup n) : whiskerLeftIso x (tensorPowBraidRep x n g) ∈
      (tensorPowBraidRep x (n + 1)).range := by
  let Φ : Aut (tensorPow x n) →* Aut (tensorPow x (n + 1)) := (tensorLeft x).mapAut _
  show Φ (tensorPowBraidRep x n g) ∈ _
  induction g using BraidGroup.induction_on with
  | one =>
    rw [map_one, map_one]
    exact one_mem _
  | σ_mul i g ih =>
    rw [map_mul, map_mul]
    refine mul_mem ⟨BraidGroup.σ ⟨i + 1, by omega⟩, ?_⟩ ih
    rw [tensorPowBraidRep_σ, tensorPowBraidRep_σ]
    rfl
  | inv_σ_mul i g ih =>
    rw [map_mul, map_mul, map_inv, map_inv]
    refine mul_mem (inv_mem ⟨BraidGroup.σ ⟨i + 1, by omega⟩, ?_⟩) ih
    rw [tensorPowBraidRep_σ, tensorPowBraidRep_σ]
    rfl

/-- A composite of crossings joins equal numbers of strands and is the action of a braid. -/
theorem IsBraidHom.exists_mem_range {x : C} {a b : ℕ} {f : tensorPow x a ⟶ tensorPow x b}
    (hf : IsBraidHom x f) : ∃ h : a = b, ∃ g ∈ (tensorPowBraidRep x a).range,
      f = g.hom ≫ eqToHom (congrArg (tensorPow x) h) := by
  induction hf with
  | id a => exact ⟨rfl, 1, one_mem _, (Category.comp_id _).symm⟩
  | head m =>
    refine ⟨rfl, tensorPowBraiding x (m + 2) 0, ⟨BraidGroup.σ ⟨0, by omega⟩, ?_⟩, ?_⟩
    · rw [tensorPowBraidRep_σ]
    · exact (Category.comp_id _).symm
  | comp _ _ ih₁ ih₂ =>
    obtain ⟨rfl, g₁, hg₁, rfl⟩ := ih₁
    obtain ⟨rfl, g₂, hg₂, rfl⟩ := ih₂
    refine ⟨rfl, g₂ * g₁, mul_mem hg₂ hg₁, ?_⟩
    simp only [eqToHom_refl, Category.comp_id]
    rfl
  | whisker _ ih =>
    obtain ⟨rfl, g, ⟨γ, rfl⟩, rfl⟩ := ih
    refine ⟨rfl, _, whiskerLeftIso_mem_range_tensorPowBraidRep x γ, ?_⟩
    simp only [eqToHom_refl, Category.comp_id]
    rfl

/-- If the braid group image on `x^⊗a` is finite, only finitely many composites of crossings
start there. -/
theorem finite_setOf_isBraidHom (x : C) (a : ℕ) (h : Finite (tensorPowBraidRep x a).range) :
    {p : Σ b, tensorPow x a ⟶ tensorPow x b | IsBraidHom x p.2}.Finite := by
  refine (Set.finite_range fun g : (tensorPowBraidRep x a).range =>
    (⟨a, g.1.hom⟩ : Σ b, tensorPow x a ⟶ tensorPow x b)).subset ?_
  rintro ⟨b, f⟩ hf
  obtain ⟨h', g, hg, e⟩ := IsBraidHom.exists_mem_range (f := f) hf
  cases h'
  exact ⟨⟨g, hg⟩, by simp [e]⟩

/-- A composite of crossings stays one when a block of strands is added on its left. -/
theorem IsBraidHom.whisker_block {x : C} {a b : ℕ} {f : tensorPow x a ⟶ tensorPow x b}
    (hf : IsBraidHom x f) : ∀ c : ℕ, ∃ f' : tensorPow x (a + c) ⟶ tensorPow x (b + c),
      IsBraidHom x f' ∧
        tensorPow x c ◁ f ≫ (tensorPowConcatIso x c b).hom = (tensorPowConcatIso x c a).hom ≫ f'
  | 0 => ⟨f, hf, leftUnitor_naturality f⟩
  | c + 1 => by
    obtain ⟨f', hf', e⟩ := hf.whisker_block c
    refine ⟨x ◁ f', hf'.whisker, ?_⟩
    show (x ⊗ tensorPow x c) ◁ f ≫ (α_ x (tensorPow x c) (tensorPow x b)).hom ≫
        x ◁ (tensorPowConcatIso x c b).hom =
      ((α_ x (tensorPow x c) (tensorPow x a)).hom ≫ x ◁ (tensorPowConcatIso x c a).hom) ≫ x ◁ f'
    rw [Category.assoc, ← whiskerLeft_comp, ← e, whiskerLeft_comp,
      associator_naturality_right_assoc]

/-- Crossing one strand over a block of strands is a composite of elementary crossings. -/
theorem exists_isBraidHom_crossing_one (x : C) : ∀ b c : ℕ,
    ∃ f : tensorPow x (c + b + 1) ⟶ tensorPow x (c + 1 + b), IsBraidHom x f ∧
      tensorCrossing x (tensorPow x b) (tensorPow x c) ≫ (tensorPowConcatIso x b (c + 1)).hom =
        x ◁ (tensorPowConcatIso x b c).hom ≫ f
  | 0, c => by
    refine ⟨𝟙 _, .id _, ?_⟩
    show tensorCrossing x (𝟙_ C) (tensorPow x c) ≫ (λ_ (x ⊗ tensorPow x c)).hom =
      x ◁ (λ_ (tensorPow x c)).hom ≫ 𝟙 _
    simp [tensorCrossing, braiding_tensorUnit_right]
  | b + 1, c => by
    obtain ⟨f, hf, e⟩ := exists_isBraidHom_crossing_one x b c
    refine ⟨tensorCrossing x x (tensorPow x (c + b)) ≫ x ◁ f,
      (IsBraidHom.head _).comp hf.whisker, ?_⟩
    show tensorCrossing x (x ⊗ tensorPow x b) (tensorPow x c) ≫
        (α_ x (tensorPow x b) (x ⊗ tensorPow x c)).hom ≫
          x ◁ (tensorPowConcatIso x b (c + 1)).hom =
      x ◁ ((α_ x (tensorPow x b) (tensorPow x c)).hom ≫ x ◁ (tensorPowConcatIso x b c).hom) ≫
        tensorCrossing x x (tensorPow x (c + b)) ≫ x ◁ f
    have nat : x ◁ x ◁ (tensorPowConcatIso x b c).hom ≫ tensorCrossing x x (tensorPow x (c + b)) =
        tensorCrossing x x (tensorPow x b ⊗ tensorPow x c) ≫
          x ◁ x ◁ (tensorPowConcatIso x b c).hom := by
      simpa using tensorCrossing_naturality (𝟙 x) (𝟙 x) (tensorPowConcatIso x b c).hom
    rw [whiskerLeft_comp, Category.assoc, reassoc_of% nat, ← whiskerLeft_comp, ← e,
      whiskerLeft_comp]
    simp [tensorCrossing, BraidedCategory.braiding_tensor_right_hom]

/-- Crossing two blocks of strands, in front of any number of further strands, is a composite of
elementary crossings. -/
theorem exists_isBraidHom_crossing (x : C) : ∀ a b c : ℕ,
    ∃ f : tensorPow x (c + b + a) ⟶ tensorPow x (c + a + b), IsBraidHom x f ∧
      tensorCrossing (tensorPow x a) (tensorPow x b) (tensorPow x c) ≫
          tensorPow x b ◁ (tensorPowConcatIso x a c).hom ≫ (tensorPowConcatIso x b (c + a)).hom =
        tensorPow x a ◁ (tensorPowConcatIso x b c).hom ≫
          (tensorPowConcatIso x a (c + b)).hom ≫ f
  | 0, b, c => by
    refine ⟨𝟙 _, .id _, ?_⟩
    show tensorCrossing (𝟙_ C) (tensorPow x b) (tensorPow x c) ≫
        tensorPow x b ◁ (λ_ (tensorPow x c)).hom ≫ (tensorPowConcatIso x b c).hom =
      𝟙_ C ◁ (tensorPowConcatIso x b c).hom ≫ (λ_ (tensorPow x (c + b))).hom ≫ 𝟙 _
    simp [tensorCrossing, braiding_tensorUnit_left]
  | a + 1, b, c => by
    obtain ⟨f, hf, e⟩ := exists_isBraidHom_crossing x a b c
    obtain ⟨g, hg, e'⟩ := exists_isBraidHom_crossing_one x b (c + a)
    refine ⟨x ◁ f ≫ g, hf.whisker.comp hg, ?_⟩
    show tensorCrossing (x ⊗ tensorPow x a) (tensorPow x b) (tensorPow x c) ≫
        tensorPow x b ◁ ((α_ x (tensorPow x a) (tensorPow x c)).hom ≫
          x ◁ (tensorPowConcatIso x a c).hom) ≫ (tensorPowConcatIso x b (c + a + 1)).hom =
      (x ⊗ tensorPow x a) ◁ (tensorPowConcatIso x b c).hom ≫
        ((α_ x (tensorPow x a) (tensorPow x (c + b))).hom ≫
          x ◁ (tensorPowConcatIso x a (c + b)).hom) ≫ x ◁ f ≫ g
    have nat : x ◁ tensorPow x b ◁ (tensorPowConcatIso x a c).hom ≫
          tensorCrossing x (tensorPow x b) (tensorPow x (c + a)) =
        tensorCrossing x (tensorPow x b) (tensorPow x a ⊗ tensorPow x c) ≫
          tensorPow x b ◁ x ◁ (tensorPowConcatIso x a c).hom := by
      simpa using tensorCrossing_naturality (𝟙 x) (𝟙 (tensorPow x b)) (tensorPowConcatIso x a c).hom
    rw [Category.assoc, associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
      ← whiskerLeft_comp_assoc, Category.assoc, ← e]
    simp only [whiskerLeft_comp, Category.assoc]
    rw [← e', reassoc_of% nat]
    simp [tensorCrossing, BraidedCategory.braiding_tensor_left_hom]

section Family

variable (x : C) {ι : Type*} (m : ι → ℕ) {Y : C} (i : ∀ j, tensorPow x (m j) ⟶ Y)

/-- All tensor products of `n` members of the family `i`, as morphisms out of powers of `x`. -/
def blockHoms : ∀ n : ℕ, Set (Σ N, tensorPow x N ⟶ tensorPow Y n)
  | 0 => {⟨0, 𝟙 _⟩}
  | n + 1 => Set.range fun p : ι × blockHoms n =>
      ⟨p.2.1.1 + m p.1, (tensorPowConcatIso x (m p.1) p.2.1.1).inv ≫ (i p.1 ⊗ₘ p.2.1.2)⟩

omit [BraidedCategory C] in
/-- There are finitely many block morphisms for a finite family. -/
theorem finite_blockHoms [Finite ι] : ∀ n, (blockHoms x m i n).Finite
  | 0 => Set.finite_singleton _
  | n + 1 => by
    have := (finite_blockHoms n).to_subtype
    exact Set.finite_range _

/-- A generator of the braid group carries each block morphism to a composite of crossings
followed by a block morphism. -/
theorem exists_blockHom_comp_tensorPowBraiding : ∀ (n k : ℕ) {N : ℕ}
    {h : tensorPow x N ⟶ tensorPow Y n}, ⟨N, h⟩ ∈ blockHoms x m i n →
      ∃ (M : ℕ) (h' : tensorPow x M ⟶ tensorPow Y n) (g : tensorPow x N ⟶ tensorPow x M),
        ⟨M, h'⟩ ∈ blockHoms x m i n ∧ IsBraidHom x g ∧
          h ≫ (tensorPowBraiding Y n k).hom = g ≫ h'
  | 0, _, N, h, hh => ⟨N, h, 𝟙 _, hh, .id N, (Category.comp_id h).trans (Category.id_comp h).symm⟩
  | 1, 0, N, h, hh => ⟨N, h, 𝟙 _, hh, .id N, (Category.comp_id h).trans (Category.id_comp h).symm⟩
  | n + 2, 0, N, h, hh => by
    obtain ⟨⟨j, ⟨_, hw⟩⟩, e⟩ := hh
    obtain ⟨⟨l, ⟨⟨M, w⟩, hw'⟩⟩, rfl⟩ := hw
    cases e
    obtain ⟨g, hg, eg⟩ := exists_isBraidHom_crossing x (m j) (m l) M
    refine ⟨M + m j + m l,
      (tensorPowConcatIso x (m l) (M + m j)).inv ≫
        (i l ⊗ₘ ((tensorPowConcatIso x (m j) M).inv ≫ (i j ⊗ₘ w))), g,
      ⟨⟨l, ⟨_, ⟨⟨j, ⟨_, hw'⟩⟩, rfl⟩⟩⟩, rfl⟩, hg, ?_⟩
    show ((tensorPowConcatIso x (m j) (M + m l)).inv ≫
        (i j ⊗ₘ ((tensorPowConcatIso x (m l) M).inv ≫ (i l ⊗ₘ w)))) ≫
          tensorCrossing Y Y (tensorPow Y n) = _
    rw [← whiskerLeft_comp_tensorHom, Category.assoc, Category.assoc,
      ← cancel_epi (tensorPowConcatIso x (m j) (M + m l)).hom, Iso.hom_inv_id_assoc,
      ← cancel_epi (tensorPow x (m j) ◁ (tensorPowConcatIso x (m l) M).hom), ← reassoc_of% eg]
    simp [tensorCrossing_naturality, ← whiskerLeft_comp_tensorHom]
  | n + 1, k + 1, N, h, hh => by
    obtain ⟨⟨j, ⟨⟨M, w⟩, hw⟩⟩, e⟩ := hh
    cases e
    obtain ⟨M', w', g, hw', hg, eg⟩ := exists_blockHom_comp_tensorPowBraiding n k hw
    obtain ⟨g', hg', eg'⟩ := hg.whisker_block (m j)
    refine ⟨M' + m j, (tensorPowConcatIso x (m j) M').inv ≫ (i j ⊗ₘ w'), g',
      ⟨⟨j, ⟨_, hw'⟩⟩, rfl⟩, hg', ?_⟩
    show ((tensorPowConcatIso x (m j) M).inv ≫ (i j ⊗ₘ w)) ≫
        Y ◁ (tensorPowBraiding Y n k).hom = g' ≫ _
    refine (cancel_epi (tensorPowConcatIso x (m j) M).hom).1 ?_
    rw [← reassoc_of% eg']
    simp [tensorHom_def, ← whiskerLeft_comp, eg, whisker_exchange_assoc]

variable [Preadditive C] [MonoidalPreadditive C] [Fintype ι] {p : ∀ j, Y ⟶ tensorPow x (m j)}

omit [BraidedCategory C] in
/-- Block morphisms, whiskered on the left, are jointly epimorphic when the family splits the
identity. -/
theorem eq_of_blockHoms_comp (hp : ∑ j, p j ≫ i j = 𝟙 Y) : ∀ (n : ℕ) (A : C) {T : C}
    (f f' : A ⊗ tensorPow Y n ⟶ T),
    (∀ w ∈ blockHoms x m i n, A ◁ w.2 ≫ f = A ◁ w.2 ≫ f') → f = f'
  | 0, A, T, f, f', H => by
    have h : A ◁ 𝟙 (𝟙_ C) ≫ f = A ◁ 𝟙 (𝟙_ C) ≫ f' := H ⟨0, 𝟙 _⟩ rfl
    rw [whiskerLeft_id] at h
    exact (Category.id_comp f).symm.trans (h.trans (Category.id_comp f'))
  | n + 1, A, T, f, f', H => by
    refine (cancel_epi (α_ A Y (tensorPow Y n)).hom).1
      (eq_of_blockHoms_comp hp n (A ⊗ Y) _ _ fun w hw => ?_)
    have key : ∀ j, (A ◁ i j) ▷ tensorPow x w.1 ≫
          (A ⊗ Y) ◁ w.2 ≫ (α_ A Y (tensorPow Y n)).hom ≫ f =
        (A ◁ i j) ▷ tensorPow x w.1 ≫
          (A ⊗ Y) ◁ w.2 ≫ (α_ A Y (tensorPow Y n)).hom ≫ f' := fun j => by
      have h := H _ ⟨⟨j, ⟨w, hw⟩⟩, rfl⟩
      rw [← cancel_epi ((α_ A (tensorPow x (m j)) (tensorPow x w.1)).hom ≫
        A ◁ (tensorPowConcatIso x (m j) w.1).hom)] at h
      simpa [tensorHom_def] using h
    rw [← Category.id_comp ((A ⊗ Y) ◁ w.2 ≫ _ ≫ f),
      ← Category.id_comp ((A ⊗ Y) ◁ w.2 ≫ _ ≫ f'), ← id_whiskerRight, ← whiskerLeft_id, ← hp,
      whiskerLeft_sum, sum_whiskerRight, Preadditive.sum_comp, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc, key j]

/-- Finite braid group images on the powers of `x` give a finite image on the powers of an
object split off from a finite family of powers of `x`. -/
theorem finite_range_tensorPowBraidRep_of_split (hp : ∑ j, p j ≫ i j = 𝟙 Y)
    (hx : ∀ N, Finite (tensorPowBraidRep x N).range) (n : ℕ) :
    Finite (tensorPowBraidRep Y n).range := by
  let F : Set (Σ N, tensorPow x N ⟶ tensorPow Y n) :=
    {e | ∃ M, ∃ g : tensorPow x e.1 ⟶ tensorPow x M, ∃ h, IsBraidHom x g ∧
      ⟨M, h⟩ ∈ blockHoms x m i n ∧ e.2 = g ≫ h}
  have hF : F.Finite := by
    have hsub : F ⊆ ⋃ w ∈ blockHoms x m i n, (fun g : tensorPow x w.1 ⟶ tensorPow x w.1 =>
        (⟨w.1, g ≫ w.2⟩ : Σ N, tensorPow x N ⟶ tensorPow Y n)) ''
          {g | IsBraidHom x g} := by
      rintro ⟨N, f⟩ ⟨M, g, h, hg, hw, e⟩
      obtain ⟨h', -⟩ := hg.exists_mem_range
      subst h'
      exact Set.mem_biUnion hw ⟨g, hg, by rw [show f = g ≫ h from e]⟩
    refine ((finite_blockHoms x m i n).biUnion fun w _ => Set.Finite.image _ ?_).subset hsub
    exact (finite_setOf_isBraidHom x w.1 (hx _)).preimage
      (f := fun g => (⟨w.1, g⟩ : Σ b, tensorPow x w.1 ⟶ tensorPow x b))
      (fun g _ g' _ e => eq_of_heq (Sigma.mk.inj e).2)
  let act : Aut (tensorPow Y n) →* Function.End (Σ N, tensorPow x N ⟶ tensorPow Y n) :=
    { toFun := fun a e => ⟨e.1, e.2 ≫ a.hom⟩
      map_one' := funext fun e => congrArg (Sigma.mk e.1) (Category.comp_id e.2)
      map_mul' := fun a b => funext fun e =>
        congrArg (Sigma.mk e.1) (Category.assoc e.2 b.hom a.hom).symm }
  have hmaps : ∀ γ, Set.MapsTo (act (tensorPowBraidRep Y n γ)) F F := by
    have hgen : ∀ k, Set.MapsTo (act (tensorPowBraiding Y n k)) F F := by
      rintro k ⟨N, f⟩ ⟨M, g, h, hg, hw, ef⟩
      obtain ⟨M', h', g', hw', hg', e⟩ := exists_blockHom_comp_tensorPowBraiding x m i n k hw
      refine ⟨M', g ≫ g', h', hg.comp hg', hw', ?_⟩
      show f ≫ (tensorPowBraiding Y n k).hom = (g ≫ g') ≫ h'
      rw [show f = g ≫ h from ef, Category.assoc, Category.assoc, e]
    intro γ
    induction γ using BraidGroup.induction_on with
    | one =>
      rw [map_one, map_one]
      exact Set.mapsTo_id F
    | σ_mul k γ ih =>
      rw [map_mul, map_mul, tensorPowBraidRep_σ]
      exact (hgen k).comp ih
    | inv_σ_mul k γ ih =>
      rw [map_mul, map_mul, map_inv, tensorPowBraidRep_σ]
      refine Set.MapsTo.comp ?_ ih
      intro e he
      have hinj : Set.InjOn (act (tensorPowBraiding Y n k)) F := by
        rintro ⟨N, f⟩ - ⟨N', f'⟩ - e
        have e₁ : N = N' := congrArg Sigma.fst e
        subst e₁
        exact congrArg (Sigma.mk N) ((cancel_mono _).1 (eq_of_heq (Sigma.mk.inj e).2))
      have himg : act (tensorPowBraiding Y n k) '' F = F :=
        ((hF.injOn_iff_bijOn_of_mapsTo (hgen k)).1 hinj).image_eq
      obtain ⟨e', he', rfl⟩ := himg.symm.subset he
      show (act (tensorPowBraiding Y n k)⁻¹ * act (tensorPowBraiding Y n k)) e' ∈ F
      rwa [← map_mul, inv_mul_cancel, map_one]
  have := hF.to_subtype
  refine Finite.of_injective (β := F → F) (fun a e => ⟨act a.1 e.1, ?_⟩) ?_
  · obtain ⟨_, γ, rfl⟩ := a
    exact hmaps γ e.2
  · intro a b hab
    refine Subtype.ext (Iso.ext ((cancel_epi (λ_ (tensorPow Y n)).hom).1
      (eq_of_blockHoms_comp x m i hp n (𝟙_ C) _ _ fun w hw => ?_)))
    have h := congrArg Subtype.val (congrFun hab ⟨w, w.1, 𝟙 _, w.2, .id _, hw,
      (Category.id_comp _).symm⟩)
    simpa [act] using h

end Family

/-- If every object of a braided additive monoidal category is a retract of a finite sum of
tensor powers of `x` and the braid group images on the powers of `x` are finite, then all braid
group images are finite. -/
theorem hasFiniteBraidGroupImages_of_generator [Preadditive C] [MonoidalPreadditive C] (x : C)
    (hgen : ∀ Y : C, ∃ (N : ℕ) (m : Fin N → ℕ) (p : ∀ j, Y ⟶ tensorPow x (m j))
      (i : ∀ j, tensorPow x (m j) ⟶ Y), ∑ j, p j ≫ i j = 𝟙 Y)
    (hx : ∀ n, Finite (tensorPowBraidRep x n).range) :
    HasFiniteBraidGroupImages C := fun Y n => by
  obtain ⟨N, m, p, i, hp⟩ := hgen Y
  exact finite_range_tensorPowBraidRep_of_split x m i hp hx n

/-- In a semisimple category it suffices that every simple object is a retract of a tensor
power of `x`. -/
theorem hasFiniteBraidGroupImages_of_simple_retract [Preadditive C] [MonoidalPreadditive C]
    [IsSemisimpleCategory C] (x : C)
    (hgen : ∀ s : C, Simple s → ∃ m, Nonempty (Retract s (tensorPow x m)))
    (hx : ∀ n, Finite (tensorPowBraidRep x n).range) :
    HasFiniteBraidGroupImages C := by
  refine hasFiniteBraidGroupImages_of_generator x (fun Y => ?_) hx
  obtain ⟨N, f, hf, b, ⟨hb⟩, ⟨e⟩⟩ := IsSemisimpleCategory.isSemisimpleObject Y
  choose m r using fun j => hgen (f j) (hf j)
  refine ⟨N, m, fun j => e.hom ≫ b.π j ≫ (r j).some.i, fun j => (r j).some.r ≫ b.ι j ≫ e.inv, ?_⟩
  calc ∑ j, (e.hom ≫ b.π j ≫ (r j).some.i) ≫ (r j).some.r ≫ b.ι j ≫ e.inv
      = e.hom ≫ (∑ j, b.π j ≫ b.ι j) ≫ e.inv := by
        simp [Preadditive.sum_comp, Preadditive.comp_sum]
    _ = 𝟙 Y := by rw [Limits.IsBilimit.total hb, Category.id_comp, Iso.hom_inv_id]

end Canon
