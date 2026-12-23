import Canon.Other.Proofs.Category.Center.Pivotal
import Canon.Other.Proofs.Category.Ribbon.Pivotal
import Canon.Other.Proofs.Category.Spherical
import Canon.Other.Proofs.Lemmas.Category.Pivotal
import Canon.Other.Proofs.Lemmas.Category.Pivotal.Trace
import Canon.Other.Proofs.Lemmas.Category.Pivotal.Balancing
import Canon.Other.Proofs.Lemmas.Category.Ribbon.Spherical

/-!
# The ribbon structure of the Drinfeld centre

The pivotal structure that the centre inherits from `C`, followed by the inverse of the Drinfeld
morphism, is a natural balancing. It is compatible with duality, so is a twist, when `C` is
spherical and its trace pairing has no kernel.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]

open PivotalCategory (pivotalIso)

namespace DrinfeldCenter

/-- The balancing of the centre induced by the pivotal structure: the pivotal isomorphism
followed by the inverse of the Drinfeld morphism. -/
noncomputable def balancing (X : DrinfeldCenter C) : X ≅ X :=
  pivotalBalancing X

theorem balancing_comp_drinfeldMorphism (X : DrinfeldCenter C) :
    (balancing X).hom ≫ drinfeldMorphism X = (pivotalIso X).hom :=
  pivotalBalancing_comp_drinfeldMorphism X

theorem balancing_naturality {X Y : DrinfeldCenter C} (f : X ⟶ Y) :
    f ≫ (balancing Y).hom = (balancing X).hom ≫ f :=
  pivotalBalancing_naturality f

theorem balancing_tensor (X Y : DrinfeldCenter C) :
    (balancing (X ⊗ Y)).hom =
      (β_ X Y).hom ≫ (β_ Y X).hom ≫ ((balancing X).hom ⊗ₘ (balancing Y).hom) :=
  pivotalBalancing_tensor X Y

theorem balancing_tensorUnit : (balancing (𝟙_ (DrinfeldCenter C))).hom = 𝟙 _ := by
  have n := balancing_naturality (λ_ (𝟙_ (DrinfeldCenter C))).hom
  rw [balancing_tensor] at n
  have e : (balancing (𝟙_ (DrinfeldCenter C))).hom =
      (balancing (𝟙_ (DrinfeldCenter C))).hom ≫ (balancing (𝟙_ (DrinfeldCenter C))).hom := by
    simpa [tensorHom_def, ← unitors_equal, ← unitors_inv_equal] using n
  exact (cancel_epi (balancing (𝟙_ (DrinfeldCenter C))).hom).1
    (e.symm.trans (Category.comp_id _).symm)

theorem catTrace_eq_balancing {X : DrinfeldCenter C} (g : X.1 ⟶ X.1) :
    catTrace g = η_ X.1 (X.1)ᘁ ≫ (g ≫ (balancing X).hom.f) ▷ (X.1)ᘁ ≫
      (X.2.β (X.1)ᘁ).hom ≫ ε_ X.1 (X.1)ᘁ := by
  have hd := congrArg (fun t => t.f) (drinfeldMorphism_whiskerRight_comp_evaluation X)
  change (drinfeldMorphism X).f ▷ (X.1)ᘁ ≫ ε_ (X.1)ᘁ ((X.1)ᘁ)ᘁ =
    (X.2.β (X.1)ᘁ).hom ≫ ε_ X.1 (X.1)ᘁ at hd
  have hp := congrArg (fun t => t.f) (balancing_comp_drinfeldMorphism X)
  change (balancing X).hom.f ≫ (drinfeldMorphism X).f = (pivotalIso X.1).hom at hp
  rw [catTrace, leftQuantumTrace, ← hp]
  refine congrArg (η_ X.1 (X.1)ᘁ ≫ ·) ?_
  erw [← Category.assoc g, comp_whiskerRight, Category.assoc]
  exact congrArg ((g ≫ (balancing X).hom.f) ▷ (X.1)ᘁ ≫ ·) hd

theorem rightCatTrace_eq_balancing {X : DrinfeldCenter C} (g : X.1 ⟶ X.1) :
    rightCatTrace g = η_ X.1 (X.1)ᘁ ≫ ((balancing X).inv.f ≫ g) ▷ (X.1)ᘁ ≫
      ((dualHalfBraiding X.2).β X.1).inv ≫ ε_ X.1 (X.1)ᘁ := by
  have hη := congrArg (fun t => t.f) (coevaluation_rightDual_eq X)
  have hinv : (β_ (Xᘁ : DrinfeldCenter C) X).inv.f = ((dualHalfBraiding X.2).β X.1).inv := by
    have h := congrArg (fun t => t.f) (β_ (Xᘁ : DrinfeldCenter C) X).hom_inv_id
    change ((dualHalfBraiding X.2).β X.1).hom ≫ (β_ (Xᘁ : DrinfeldCenter C) X).inv.f = 𝟙 _ at h
    exact (Iso.hom_comp_eq_id _).1 h
  change η_ (X.1)ᘁ ((X.1)ᘁ)ᘁ = η_ X.1 (X.1)ᘁ ≫ (β_ (Xᘁ : DrinfeldCenter C) X).inv.f ≫
    (X.1)ᘁ ◁ (drinfeldMorphism X).f at hη
  rw [hinv] at hη
  have hp : (drinfeldMorphism X).f ≫ (pivotalIso X.1).inv = (balancing X).inv.f := by
    have h : drinfeldMorphism X ≫ (pivotalIso X).inv = (balancing X).inv := by
      simp [balancing, pivotalBalancing]
    exact congrArg (fun t => t.f) h
  have hnat : ∀ {U U' : C} (a : U ⟶ U'), ((dualHalfBraiding X.2).β U).inv ≫ (X.1)ᘁ ◁ a =
      a ▷ (X.1)ᘁ ≫ ((dualHalfBraiding X.2).β U').inv := fun {U U'} a => by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact (dualHalfBraiding X.2).naturality a
  rw [rightCatTrace, rightQuantumTrace, hη]
  erw [Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
  erw [← Category.assoc (drinfeldMorphism X).f, hp, reassoc_of% (hnat ((balancing X).inv.f ≫ g))]

variable [Preadditive C] [MonoidalPreadditive C] [IsSpherical C]

/-- Turning the double balancing round the evaluation: the condition for the balancing to be
compatible with duality. -/
theorem balancing_sq_comp_evaluation (h : IsNondegenerateSpherical C) (X : DrinfeldCenter C) :
    ((balancing X).hom.f ≫ (balancing X).hom.f) ▷ (X.1)ᘁ ≫
        (X.2.β (X.1)ᘁ).hom ≫ ε_ X.1 (X.1)ᘁ =
      ((dualHalfBraiding X.2).β X.1).inv ≫ ε_ X.1 (X.1)ᘁ := by
  set δ := ((dualHalfBraiding X.2).β X.1).inv ≫ ε_ X.1 (X.1)ᘁ with hδ
  set d₀ := (balancing X).hom.f ▷ (X.1)ᘁ ≫ (X.2.β (X.1)ᘁ).hom ≫ ε_ X.1 (X.1)ᘁ with hd₀
  have hp : d₀ = (pivotalIso X.1).hom ▷ (X.1)ᘁ ≫ ε_ (X.1)ᘁ ((X.1)ᘁ)ᘁ := by
    have hd := congrArg (fun t => t.f) (drinfeldMorphism_whiskerRight_comp_evaluation X)
    change (drinfeldMorphism X).f ▷ (X.1)ᘁ ≫ ε_ (X.1)ᘁ ((X.1)ᘁ)ᘁ =
      (X.2.β (X.1)ᘁ).hom ≫ ε_ X.1 (X.1)ᘁ at hd
    have hb := congrArg (fun t => t.f) (balancing_comp_drinfeldMorphism X)
    change (balancing X).hom.f ≫ (drinfeldMorphism X).f = (pivotalIso X.1).hom at hb
    rw [hd₀, ← hd, ← hb]
    exact (comp_whiskerRight_assoc _ _ _ _).symm
  obtain ⟨a, ha⟩ : ∃ a : X.1 ⟶ X.1, a ▷ (X.1)ᘁ ≫ d₀ = δ := by
    refine ⟨((ρ_ X.1).inv ≫ X.1 ◁ η_ (X.1)ᘁ ((X.1)ᘁ)ᘁ ≫ (α_ _ _ _).inv ≫ δ ▷ ((X.1)ᘁ)ᘁ ≫
      (λ_ _).hom) ≫ (pivotalIso X.1).inv, ?_⟩
    rw [hp, comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc]
    calc
      _ = 𝟙 _ ⊗≫ X.1 ◁ η_ (X.1)ᘁ ((X.1)ᘁ)ᘁ ▷ (X.1)ᘁ ⊗≫
          (δ ▷ (((X.1)ᘁ)ᘁ ⊗ (X.1)ᘁ) ≫ 𝟙_ C ◁ ε_ (X.1)ᘁ ((X.1)ᘁ)ᘁ) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ X.1 ◁ (η_ (X.1)ᘁ ((X.1)ᘁ)ᘁ ▷ (X.1)ᘁ ⊗≫ (X.1)ᘁ ◁ ε_ (X.1)ᘁ ((X.1)ᘁ)ᘁ) ⊗≫
          δ ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
      _ = _ := by rw [evaluation_coevaluation'']; monoidal
  have htr : ∀ g : X.1 ⟶ X.1,
      catTrace g = catTrace (g ≫ a ≫ (balancing X).inv.f) := fun g => by
    have h1 : rightCatTrace g = catTrace (((balancing X).inv.f ≫ g) ≫ a) := by
      rw [rightCatTrace_eq_balancing, catTrace_eq_balancing, ← hδ, ← ha, hd₀]
      simp
    rw [IsSpherical.trace_eq, h1, Category.assoc, catTrace_comp_comm, Category.assoc]
  have hzero : a ≫ (balancing X).inv.f - 𝟙 X.1 = 0 := h _ fun g => by
    rw [Preadditive.comp_sub, catTrace_sub, Category.comp_id, ← htr g, sub_self]
  have ha' : a = (balancing X).hom.f := by
    have h2 := congrArg (fun t => t ≫ (balancing X).hom.f) (sub_eq_zero.1 hzero)
    have hi : (balancing X).inv.f ≫ (balancing X).hom.f = 𝟙 X.1 :=
      congrArg (fun t => t.f) (balancing X).inv_hom_id
    simpa [hi] using h2
  rw [← ha, ha', hd₀, comp_whiskerRight, Category.assoc]

/-- The balancing of the dual is the transpose of the balancing. -/
theorem balancing_rightDual (h : IsNondegenerateSpherical C) (X : DrinfeldCenter C) :
    (balancing (Xᘁ : DrinfeldCenter C)).hom = (balancing X).homᘁ := by
  have key : ((balancing X).hom ≫ (balancing X).hom) ▷ Xᘁ ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ =
      (β_ (Xᘁ : DrinfeldCenter C) X).inv ≫ ε_ X Xᘁ := by
    apply hom_ext
    have hinv : (β_ (Xᘁ : DrinfeldCenter C) X).inv.f = ((dualHalfBraiding X.2).β X.1).inv := by
      have h := congrArg (fun t => t.f) (β_ (Xᘁ : DrinfeldCenter C) X).hom_inv_id
      change ((dualHalfBraiding X.2).β X.1).hom ≫ (β_ (Xᘁ : DrinfeldCenter C) X).inv.f = 𝟙 _ at h
      exact (Iso.hom_comp_eq_id _).1 h
    change _ = (β_ (Xᘁ : DrinfeldCenter C) X).inv.f ≫ ε_ X.1 (X.1)ᘁ
    rw [hinv]
    exact balancing_sq_comp_evaluation h X
  rw [Iso.eq_inv_comp] at key
  have n := balancing_naturality (ε_ X Xᘁ)
  rw [balancing_tensorUnit, Category.comp_id, balancing_tensor, tensorHom_def] at n
  simp only [Category.assoc] at n
  conv_lhs at n => rw [← key, BraidedCategory.braiding_naturality_left_assoc]
  rw [cancel_epi, cancel_epi, ← whisker_exchange_assoc] at n
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, cancel_epi] at n
  apply whiskerRight_comp_evaluation_injective (X := X)
  rw [rightAdjointMate_comp_evaluation]
  exact n.symm

/-- The ribbon structure of the Drinfeld centre of a spherical category with non-degenerate trace
pairing: the twist is the inherited pivotal isomorphism followed by the inverse of the Drinfeld
morphism, so that the pivotal structure of the ribbon structure is the one inherited from `C`.
Non-degeneracy of the trace pairing is the form in which semisimplicity is used. -/
@[instance_reducible]
noncomputable def ribbonCategory (h : IsNondegenerateSpherical C) :
    RibbonCategory (DrinfeldCenter C) where
  twist := balancing
  twist_naturality := balancing_naturality
  twist_tensor := balancing_tensor
  twist_rightDual := balancing_rightDual h

end DrinfeldCenter

end Canon
