/-
Colours whose coend legs are epimorphisms, away from any finite set.
-/
import Canon.Lemmas.TensorCat.FiniteLength
import Canon.Lemmas.TensorCat.Shimizu.DualTranslation
import Canon.TensorCat.DualCoend
import Canon.TensorCat.FiniteTensorCategory
import Mathlib.CategoryTheory.Subobject.NoetherianObject

/-!
# Fresh colours with epimorphic legs

In a finite tensor category the leg of the coend `F` at some object is an epimorphism, and then
so is the leg at every object of which it is a retract, also after tensoring. There are infinitely
many such objects, so red components may be given distinct colours outside any finite set.

* `Lyubashenko.Bichrome.exists_epi_coend_leg`: some leg of the coend is an epimorphism.
* `Lyubashenko.Bichrome.exists_freshColours`: distinct fresh colours with epimorphic legs.
* `Lyubashenko.Bichrome.exists_freshColour`: one fresh colour.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace Lyubashenko.Bichrome

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C]

section Abelian

variable [Abelian C] [Linear k C]

/-- The multiples `B`, `B ⊞ B`, … of an object. -/
private noncomputable def multiple (B : C) : ℕ → C
  | 0 => B
  | m + 1 => B ⊞ multiple B m

/-- An object is a retract of each of its multiples. -/
private theorem exists_split_multiple (B : C) : ∀ m, ∃ (s : B ⟶ multiple B m)
    (r : multiple B m ⟶ B), s ≫ r = 𝟙 B
  | 0 => ⟨𝟙 _, 𝟙 _, Category.id_comp _⟩
  | _ + 1 => ⟨biprod.inl, biprod.fst, biprod.inl_fst⟩

/-- The multiples of an object with a nonzero morphism from `X` are pairwise non-isomorphic. -/
private theorem eq_of_iso_multiple {X B : C} (hfin : ∀ Z : C, FiniteDimensional k (X ⟶ Z))
    {j : X ⟶ B} (hj : j ≠ 0) {m n : ℕ} (e : multiple B m ≅ multiple B n) : m = n := by
  let d : ℕ → ℕ := fun l => Module.finrank k (X ⟶ multiple B l)
  have hd : ∀ l, d (l + 1) = Module.finrank k (X ⟶ B) + d l := fun l => by
    let E : (X ⟶ B ⊞ multiple B l) ≃ₗ[k] (X ⟶ B) × (X ⟶ multiple B l) :=
      { toFun := fun f => (f ≫ biprod.fst, f ≫ biprod.snd)
        invFun := fun f => biprod.lift f.1 f.2
        left_inv := fun f => by ext <;> simp
        right_inv := fun f => by simp
        map_add' := fun f g => by simp
        map_smul' := fun c f => by simp }
    exact E.finrank_eq.trans Module.finrank_prod
  have : Nontrivial (X ⟶ B) := ⟨⟨j, 0, hj⟩⟩
  have hpos : 0 < Module.finrank k (X ⟶ B) := Module.finrank_pos
  have hmono : StrictMono d := strictMono_nat_of_lt_succ fun l => by rw [hd]; omega
  exact hmono.injective (Linear.homCongr k (Iso.refl X) e).finrank_eq

end Abelian

variable [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- Some leg of the coend of a finite tensor category is an epimorphism, and so is the leg at
every object of which this one is a retract. -/
theorem exists_epi_coend_leg [LeftRigidCategory C] (hC : TensorCat.IsFiniteTensorCategory k C)
    {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} (hF : TensorCat.IsDualCoend (𝟭 C) F i) :
    ∃ X₀ : C, ∀ W : C, (∃ (s : X₀ ⟶ W) (r : W ⟶ X₀), s ≫ r = 𝟙 X₀) → Epi (i W) := by
  obtain ⟨a, ha⟩ := hC.2.abelian
  subst ha
  have := hC.2
  have : IsNoetherianObject F := ((TensorCat.hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject F).1
    (TensorCat.IsLocallyFinite.hasFiniteLength (k := k) F)).2
  have hretr : ∀ {X W : C} (s : X ⟶ W) (r : W ⟶ X), s ≫ r = 𝟙 X →
      i X = (s ▷ (ᘁX : C) ≫ W ◁ (ᘁr)) ≫ i W := fun s r h => by
    have hd := hF.1 r
    simp only [Functor.id_map] at hd
    rw [Category.assoc, ← hd, ← comp_whiskerRight_assoc, h, id_whiskerRight]
    exact (Category.id_comp _).symm
  obtain ⟨_, ⟨X₀, rfl⟩, hmax⟩ := wellFounded_gt.has_min
    (Set.range fun X : C => imageSubobject (i X)) ⟨_, 𝟙_ C, rfl⟩
  have hle : ∀ X : C, imageSubobject (i X) ≤ imageSubobject (i X₀) := fun X => by
    have h₀ : imageSubobject (i X₀) ≤ imageSubobject (i (X₀ ⊞ X)) := by
      rw [hretr biprod.inl biprod.fst biprod.inl_fst]
      exact imageSubobject_comp_le _ _
    have h₁ : imageSubobject (i X) ≤ imageSubobject (i (X₀ ⊞ X)) := by
      rw [hretr biprod.inr biprod.snd biprod.inr_snd]
      exact imageSubobject_comp_le _ _
    rwa [← h₀.eq_of_not_lt (hmax _ ⟨_, rfl⟩)] at h₁
  refine ⟨X₀, fun W ⟨s, r, h⟩ => ?_⟩
  have : Epi (i X₀) := Preadditive.epi_of_cancel_zero _ fun {Z} g hg => by
    have hker : imageSubobject (i X₀) ≤ kernelSubobject g :=
      imageSubobject_le _ (factorThruKernelSubobject g _ hg) (factorThruKernelSubobject_comp_arrow _ _ _)
    have hz : ∀ X : C, i X ≫ g = 0 := fun X => by
      have := kernelSubobject_factors_iff g (i X) |>.1
        (Subobject.factors_of_le _ ((hle X).trans hker)
          ((Subobject.factors_iff _ _).2 ⟨factorThruImageSubobject (i X),
            imageSubobject_arrow_comp _⟩))
      exact this
    obtain ⟨_, -, huniq⟩ := hF.2 (fun L => (0 : L ⊗ (ᘁL : C) ⟶ Z)) (fun A B f => by simp)
    exact (huniq g hz).trans (huniq 0 fun X => comp_zero).symm
  rw [hretr s r h] at this
  exact epi_of_epi (s ▷ (ᘁX₀ : C) ≫ W ◁ (ᘁr)) (i W)

/-- Outside any finite set there are distinct colours, as many as wanted, whose coend legs stay
epimorphisms after tensoring on the right. -/
theorem exists_freshColours [RigidCategory C] (hC : TensorCat.IsFiniteTensorCategory k C)
    (h1 : Simple (𝟙_ C)) {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
    (hF : TensorCat.IsDualCoend (𝟭 C) F i) (n : ℕ) (S : Set C) (hS : S.Finite) :
    ∃ Y : Fin n → C, Function.Injective Y ∧ (∀ a, Y a ∉ S) ∧
      ∀ a Z, Epi (TensorCat.toRightCoendLeg i (Y a) ▷ Z) := by
  obtain ⟨X₀, hX₀⟩ := exists_epi_coend_leg hC hF
  obtain ⟨a, ha⟩ := hC.2.abelian
  subst ha
  have := hC.2
  let B : C := X₀ ⊞ 𝟙_ C
  let G : ℕ → C := fun m => (ᘁ(multiple B m) : C)
  have hj : (biprod.inr : 𝟙_ C ⟶ B) ≠ 0 := fun h => id_nonzero (𝟙_ C) (by
    rw [← biprod.inr_snd (X := X₀), h, zero_comp])
  have hG : Function.Injective G := fun m n h => eq_of_iso_multiple (k := k)
    (fun Z => TensorCat.IsLocallyFinite.finite_hom (k := k) _ Z) hj
    ((TensorCat.rightDualOfLeftDualIso (multiple B m)).symm ≪≫
      eqToIso (congrArg (fun A : C => (Aᘁ : C)) h) ≪≫
        TensorCat.rightDualOfLeftDualIso (multiple B n))
  let emb := ((Set.infinite_range_of_injective hG).sdiff hS).natEmbedding
  refine ⟨fun a => emb a, fun a b h => Fin.ext (emb.injective (Subtype.ext h)),
    fun a => (emb a).2.2, fun a Z => ?_⟩
  obtain ⟨m, hm⟩ := (emb a).2.1
  obtain ⟨s, r, hsr⟩ := exists_split_multiple B m
  let e := TensorCat.rightDualOfLeftDualIso (multiple B m)
  have : Epi (i ((G m)ᘁ : C)) := hX₀ _
    ⟨biprod.inl ≫ s ≫ e.inv, e.hom ≫ r ≫ biprod.fst, by simp [reassoc_of% hsr]⟩
  have : Epi (TensorCat.toRightCoendLeg i (G m)) := by
    dsimp only [TensorCat.toRightCoendLeg, G]
    infer_instance
  have := (tensorRightAdjunction Z Zᘁ).isLeftAdjoint
  show Epi (TensorCat.toRightCoendLeg i (emb a : C) ▷ Z)
  rw [← hm]
  exact (tensorRight Z).map_epi _

/-- Outside any finite set there is an object. -/
theorem exists_freshColour (hC : TensorCat.IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C))
    {S : Set C} (hS : S.Finite) : ∃ ρ : C, ρ ∉ S := by
  obtain ⟨a, ha⟩ := hC.2.abelian
  subst ha
  have := hC.2
  have hG : Function.Injective (multiple (𝟙_ C)) := fun m n h => eq_of_iso_multiple (k := k)
    (fun Z => TensorCat.IsLocallyFinite.finite_hom (k := k) _ Z) (id_nonzero (𝟙_ C)) (eqToIso h)
  obtain ⟨ρ, -, hρ⟩ := (Set.infinite_range_of_injective hG).exists_notMem_finite hS
  exact ⟨ρ, hρ⟩

end Lyubashenko.Bichrome
