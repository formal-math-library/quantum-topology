import Canon.Lemmas.TensorCat.GCentre.Hom
import Canon.Lemmas.TensorCat.GradingDual
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Direct sums and the grading of the `G`-centre

* `Grading.GCentre.hasFiniteBiproducts`: the `G`-centre has finite direct sums when the category
  has them.
* `Grading.GCentre.exists_idem_splitting`: an idempotent of the centre splits when the category
  is idempotent complete.
* `Grading.GCentre.grading`: the `G`-centre is graded by the degrees of the underlying objects.
-/

universe w w' v u

noncomputable section

namespace TensorCat.Grading.GCentre

open CategoryTheory CategoryTheory.Limits MonoidalCategory

variable {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] {γ : Grading G C}

/-- The tensor product of the centre is additive in each variable. -/
instance monoidalPreadditive : MonoidalPreadditive γ.GCentre where
  whiskerLeft_zero := by intros; apply hom_ext; simp; rfl
  zero_whiskerRight := by intros; apply hom_ext; simp; rfl
  whiskerLeft_add := by intros; apply hom_ext; simp; rfl
  add_whiskerRight := by intros; apply hom_ext; simp; rfl

/-- The tensor product of the centre is linear in each variable. -/
instance monoidalLinear {k : Type w} [Field k] [Linear k C] [MonoidalLinear k C] :
    MonoidalLinear k γ.GCentre where
  whiskerLeft_smul := by intros; apply hom_ext; simp; rfl
  smul_whiskerRight := by intros; apply hom_ext; simp; rfl

/-- A finite sum of morphisms has the sum of the underlying morphisms as underlying morphism. -/
@[simp]
theorem sum_f {J : Type*} (s : Finset J) {A B : γ.GCentre} (f : J → (A ⟶ B)) :
    (∑ j ∈ s, f j).f = ∑ j ∈ s, (f j).f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_f, ih]

section Sum

variable {J : Type*} [Fintype J] (F : J → γ.GCentre) (b : Bicone fun j => (F j).1)

/-- The half-braiding of a direct sum. -/
def sumHom (V : C) (hV : γ.component 1 V) : b.pt ⊗ V ⟶ V ⊗ b.pt :=
  ∑ j, b.π j ▷ V ≫ ((F j).2.β V hV).hom ≫ V ◁ b.ι j

/-- The inverse half-braiding of a direct sum. -/
def sumInv (V : C) (hV : γ.component 1 V) : V ⊗ b.pt ⟶ b.pt ⊗ V :=
  ∑ j, V ◁ b.π j ≫ ((F j).2.β V hV).inv ≫ b.ι j ▷ V

@[reassoc]
theorem ι_sumHom (j : J) (V : C) (hV : γ.component 1 V) :
    b.ι j ▷ V ≫ sumHom F b V hV = ((F j).2.β V hV).hom ≫ V ◁ b.ι j := by
  rw [sumHom, Preadditive.comp_sum, Finset.sum_eq_single j]
  · rw [← comp_whiskerRight_assoc, bicone_ι_π_self, id_whiskerRight]
    exact Category.id_comp _
  · intro l _ hl
    rw [← comp_whiskerRight_assoc, bicone_ι_π_ne b (Ne.symm hl),
      MonoidalPreadditive.zero_whiskerRight, zero_comp]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

@[reassoc]
theorem ι_sumInv (j : J) (V : C) (hV : γ.component 1 V) :
    V ◁ b.ι j ≫ sumInv F b V hV = ((F j).2.β V hV).inv ≫ b.ι j ▷ V := by
  rw [sumInv, Preadditive.comp_sum, Finset.sum_eq_single j]
  · rw [← MonoidalCategory.whiskerLeft_comp_assoc, bicone_ι_π_self,
      MonoidalCategory.whiskerLeft_id]
    exact Category.id_comp _
  · intro l _ hl
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, bicone_ι_π_ne b (Ne.symm hl),
      MonoidalPreadditive.whiskerLeft_zero, zero_comp]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

theorem sumHom_π (j : J) (V : C) (hV : γ.component 1 V) :
    sumHom F b V hV ≫ V ◁ b.π j = b.π j ▷ V ≫ ((F j).2.β V hV).hom := by
  rw [sumHom, Preadditive.sum_comp, Finset.sum_eq_single j]
  · rw [Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, bicone_ι_π_self,
      MonoidalCategory.whiskerLeft_id]
    exact congrArg _ (Category.comp_id _)
  · intro l _ hl
    rw [Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      bicone_ι_π_ne b hl, MonoidalPreadditive.whiskerLeft_zero, comp_zero, comp_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

variable (hb : ∑ j, b.π j ≫ b.ι j = 𝟙 b.pt)

include hb in
theorem sum_whiskerRight_hom_ext {V T : C} {f g : b.pt ⊗ V ⟶ T}
    (h : ∀ j, b.ι j ▷ V ≫ f = b.ι j ▷ V ≫ g) : f = g := by
  have key : ∀ f' : b.pt ⊗ V ⟶ T, f' = ∑ j, b.π j ▷ V ≫ b.ι j ▷ V ≫ f' := by
    intro f'
    simp only [← comp_whiskerRight_assoc, ← Preadditive.sum_comp, ← sum_whiskerRight, hb,
      id_whiskerRight, Category.id_comp]
  rw [key f, key g]
  exact Finset.sum_congr rfl fun j _ => by rw [h j]

/-- The half-braiding isomorphism of a direct sum. -/
def sumIso (V : C) (hV : γ.component 1 V) : b.pt ⊗ V ≅ V ⊗ b.pt where
  hom := sumHom F b V hV
  inv := sumInv F b V hV
  hom_inv_id := by
    conv_lhs => rw [sumHom, Preadditive.sum_comp]
    simp only [Category.assoc, ι_sumInv, Iso.hom_inv_id_assoc]
    simp only [← comp_whiskerRight, ← sum_whiskerRight, hb, id_whiskerRight]
  inv_hom_id := by
    conv_lhs => rw [sumInv, Preadditive.sum_comp]
    simp only [Category.assoc, ι_sumHom, Iso.inv_hom_id_assoc]
    simp only [← MonoidalCategory.whiskerLeft_comp, ← whiskerLeft_sum, hb,
      MonoidalCategory.whiskerLeft_id]

/-- A direct sum of objects of the centre. -/
def sum : γ.GCentre :=
  ⟨b.pt,
    { β := sumIso F b hb
      monoidal := fun V V' hV hV' h => by
        refine sum_whiskerRight_hom_ext F b hb fun j => ?_
        change b.ι j ▷ (V ⊗ V') ≫ sumHom F b _ h = b.ι j ▷ (V ⊗ V') ≫ _ ≫
          sumHom F b V hV ▷ V' ≫ _ ≫ V ◁ sumHom F b V' hV' ≫ _
        rw [ι_sumHom, (F j).2.monoidal V V' hV hV' h, associator_inv_naturality_left_assoc,
          ← comp_whiskerRight_assoc, ι_sumHom, comp_whiskerRight_assoc,
          associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, ι_sumHom,
          MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_right]
        simp only [Category.assoc]
      naturality := fun {V V'} hV hV' f => by
        refine sum_whiskerRight_hom_ext F b hb fun j => ?_
        change b.ι j ▷ V ≫ b.pt ◁ f ≫ sumHom F b V' hV' =
          b.ι j ▷ V ≫ sumHom F b V hV ≫ f ▷ b.pt
        rw [ι_sumHom_assoc, ← whisker_exchange_assoc, ι_sumHom,
          reassoc_of% (F j).2.naturality hV hV' f, whisker_exchange] }⟩

/-- The bicone of a direct sum of objects of the centre. -/
def sumBicone : Bicone F where
  pt := sum F b hb
  π j := ⟨b.π j, fun V hV => (sumHom_π F b j V hV).symm⟩
  ι j := ⟨b.ι j, fun V hV => ι_sumHom F b j V hV⟩
  ι_π j j' := by
    refine hom_ext ?_
    by_cases h : j = j'
    · subst h
      rw [dif_pos rfl]
      exact bicone_ι_π_self b j
    · rw [dif_neg h, zero_f]
      exact bicone_ι_π_ne b h

/-- The bicone of a direct sum is a bilimit. -/
def sumIsBilimit : (sumBicone F b hb).IsBilimit :=
  isBilimitOfTotal _ <| hom_ext <| by
    rw [sum_f]
    exact hb

end Sum

/-- The centre has finite biproducts when the category has them. -/
theorem hasFiniteBiproducts [HasFiniteBiproducts C] : HasFiniteBiproducts γ.GCentre :=
  ⟨fun _ => ⟨fun F => HasBiproduct.mk
    ⟨_, sumIsBilimit F (biproduct.bicone fun j => (F j).1)
      (biproduct.total (f := fun j => (F j).1))⟩⟩⟩

omit [MonoidalPreadditive C] in
/-- An idempotent of an idempotent complete category that commutes with a half-braiding splits in
the centre. -/
theorem exists_idem_splitting [IsIdempotentComplete C] (A : γ.GCentre) (p : A.1 ⟶ A.1)
    (hp : p ≫ p = p)
    (hcomm : ∀ V hV, p ▷ V ≫ (A.2.β V hV).hom = (A.2.β V hV).hom ≫ V ◁ p) :
    ∃ (B : γ.GCentre) (i : B ⟶ A) (r : A ⟶ B), i ≫ r = 𝟙 B ∧ (r ≫ i).f = p := by
  obtain ⟨U, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split A.1 p hp
  subst hri
  exact ⟨RelativeCenter.retract A i r hir hcomm, RelativeCenter.retractIncl A i r hir hcomm,
    RelativeCenter.retractProj A i r hir hcomm, RelativeCenter.retractIncl_proj A i r hir hcomm,
    rfl⟩

/-- An object of the centre is a direct sum of homogeneous objects. -/
theorem exists_homogeneous_decomposition [IsIdempotentComplete C] (A : γ.GCentre) :
    ∃ (n : ℕ) (t : Fin n → G) (Y : Fin n → γ.GCentre) (b : Bicone Y),
      (∀ i, γ.component (t i) (Y i).1) ∧ Nonempty b.IsBilimit ∧ Nonempty (A ≅ b.pt) := by
  classical
  obtain ⟨m, d, Z, b, hZ, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition A.1
  let q : ∀ i, A.1 ⟶ Z i := fun i => e.hom ≫ b.π i
  let j : ∀ i, Z i ⟶ A.1 := fun i => b.ι i ≫ e.inv
  have hjq : ∀ i, j i ≫ q i = 𝟙 (Z i) := fun i => by simp [j, q]
  have hjq' : ∀ i l, i ≠ l → j i ≫ q l = 0 := fun i l h => by simp [j, q, bicone_ι_π_ne b h]
  have htot : ∑ i, q i ≫ j i = 𝟙 A.1 := by
    calc ∑ i, q i ≫ j i = e.hom ≫ (∑ i, b.π i ≫ b.ι i) ≫ e.inv := by
          simp [q, j, Preadditive.sum_comp, Preadditive.comp_sum]
      _ = 𝟙 _ := by rw [IsBilimit.total hb]; simp
  let p : G → (A.1 ⟶ A.1) := fun t => ∑ i with d i = t, q i ≫ j i
  have hp : ∀ t, p t ≫ p t = p t := fun t => by
    simp only [p, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_eq_single i]
    · rw [reassoc_of% hjq i]
    · intro l _ hl
      rw [reassoc_of% hjq' l i hl, zero_comp, comp_zero]
    · exact fun h => absurd hi h
  have hoff : ∀ V hV i l, d i ≠ d l →
      j i ▷ V ≫ (A.2.β V hV).hom ≫ V ◁ q l = 0 := fun V hV i l hil =>
    γ.eq_zero_of_ne (by simpa using hil) (γ.tensor_mem (hZ i) hV) (γ.tensor_mem hV (hZ l)) _
  have hcomm : ∀ t V hV, p t ▷ V ≫ (A.2.β V hV).hom = (A.2.β V hV).hom ≫ V ◁ p t := by
    intro t V hV
    have hm : (A.2.β V hV).hom =
        ∑ i, ∑ l, q i ▷ V ≫ (j i ▷ V ≫ (A.2.β V hV).hom ≫ V ◁ q l) ≫ V ◁ j l := by
      calc (A.2.β V hV).hom = (∑ i, q i ≫ j i) ▷ V ≫ (A.2.β V hV).hom ≫
            V ◁ (∑ l, q l ≫ j l) := by rw [htot]; simp
        _ = _ := by
          simp only [sum_whiskerRight, whiskerLeft_sum, Preadditive.sum_comp,
            Preadditive.comp_sum, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
            Category.assoc]
          exact Finset.sum_comm
    have hl : p t ▷ V ≫ (A.2.β V hV).hom = ∑ i with d i = t, ∑ l,
        q i ▷ V ≫ (j i ▷ V ≫ (A.2.β V hV).hom ≫ V ◁ q l) ≫ V ◁ j l := by
      calc p t ▷ V ≫ (A.2.β V hV).hom = p t ▷ V ≫ (A.2.β V hV).hom ≫
            V ◁ (∑ l, q l ≫ j l) := by rw [htot]; simp
        _ = _ := by
          simp only [p, sum_whiskerRight, whiskerLeft_sum, Preadditive.sum_comp,
            Preadditive.comp_sum, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
            Category.assoc]
          exact Finset.sum_comm
    have hr : (A.2.β V hV).hom ≫ V ◁ p t = ∑ i, ∑ l with d l = t,
        q i ▷ V ≫ (j i ▷ V ≫ (A.2.β V hV).hom ≫ V ◁ q l) ≫ V ◁ j l := by
      calc (A.2.β V hV).hom ≫ V ◁ p t = (∑ i, q i ≫ j i) ▷ V ≫ (A.2.β V hV).hom ≫
            V ◁ p t := by rw [htot]; simp
        _ = _ := by
          simp only [p, sum_whiskerRight, whiskerLeft_sum, Preadditive.sum_comp,
            Preadditive.comp_sum, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
            Category.assoc]
          exact Finset.sum_comm
    rw [hl, hr]
    simp only [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hit : d i = t
    · rw [if_pos hit]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hlt : d l = t
      · rw [if_pos hlt]
      · rw [if_neg hlt, hoff V hV i l (by rw [hit]; exact Ne.symm hlt), zero_comp, comp_zero]
    · rw [if_neg hit]
      refine (Finset.sum_eq_zero fun l _ => ?_).symm
      by_cases hlt : d l = t
      · rw [if_pos hlt, hoff V hV i l (by rw [hlt]; exact hit), zero_comp, comp_zero]
      · rw [if_neg hlt]
  let T := Finset.univ.image d
  let t : Fin T.card → G := fun a => (T.equivFin.symm a).1
  choose Y i r hir hri using fun a => exists_idem_splitting A (p (t a)) (hp _) (hcomm _)
  have hY : ∀ a, γ.component (t a) (Y a).1 := fun a =>
    γ.of_forall_hom_eq_zero fun c X hc hX f => by
      have h1 : (i a).f ≫ p (t a) ≫ (r a).f = 𝟙 _ := by
        rw [← hri, comp_f, Category.assoc, ← comp_f, hir, id_f, Category.comp_id, ← comp_f, hir,
          id_f]
      calc f = ((i a).f ≫ p (t a) ≫ (r a).f) ≫ f := by rw [h1, Category.id_comp]
        _ = 0 := by
          simp only [p, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
          refine Finset.sum_eq_zero fun l hl => ?_
          rw [γ.eq_zero_of_ne (by simpa [(Finset.mem_filter.1 hl).2] using Ne.symm hc) (hZ l) hX
            (j l ≫ (r a).f ≫ f), comp_zero, comp_zero]
  have hinj : Function.Injective t := fun x y hxy =>
    T.equivFin.symm.injective (Subtype.ext hxy)
  let B : Bicone Y :=
    { pt := A
      π := r
      ι := i
      ι_π := fun x y => by
        by_cases hxy : x = y
        · subst hxy
          rw [dif_pos rfl, hir, eqToHom_refl]
        · rw [dif_neg hxy]
          exact hom_ext (γ.eq_zero_of_ne (fun h => hxy (hinj h)) (hY x) (hY y) _) }
  refine ⟨_, t, Y, B, hY, ⟨isBilimitOfTotal B ?_⟩, ⟨Iso.refl A⟩⟩
  refine hom_ext ?_
  change (∑ a, r a ≫ i a : A ⟶ A).f = 𝟙 A.1
  rw [sum_f]
  calc ∑ a, (r a ≫ i a).f = ∑ a, p (t a) := Finset.sum_congr rfl fun a _ => hri a
    _ = ∑ c ∈ T, p c := by
      rw [← Finset.sum_coe_sort T p]
      exact Equiv.sum_comp T.equivFin.symm (fun c : T => p c.1)
    _ = 𝟙 A.1 := by
      rw [← htot]
      exact Finset.sum_fiberwise_of_maps_to
        (fun x _ => Finset.mem_image_of_mem d (Finset.mem_univ x))
        fun x => q x ≫ j x

/-- The `G`-centre is graded by the degrees of the underlying objects. -/
def grading [IsIdempotentComplete C] (γ : Grading G C) : Grading G γ.GCentre :=
  Grading.ofTensorAdditive (fun g A => γ.component g A.1)
    (fun hA hB => γ.tensor_mem hA hB)
    (fun hgh _ _ hA hB f => hom_ext (γ.eq_zero_of_ne hgh hA hB f.f))
    exists_homogeneous_decomposition
    (fun g _ Y b hb hY => γ.of_forall_hom_eq_zero fun c X hc hX f => by
      have h := congrArg RelativeCenter.Hom.f (IsBilimit.total hb)
      change (∑ l, b.π l ≫ b.ι l : b.pt ⟶ b.pt).f = 𝟙 b.pt.1 at h
      rw [sum_f] at h
      calc f = (∑ l, (b.π l ≫ b.ι l).f) ≫ f := by rw [h, Category.id_comp]
        _ = 0 := by
          rw [Preadditive.sum_comp]
          refine Finset.sum_eq_zero fun l _ => ?_
          rw [comp_f, Category.assoc, γ.eq_zero_of_ne (Ne.symm hc) (hY l) hX ((b.ι l).f ≫ f),
            comp_zero])

@[simp]
theorem grading_component [IsIdempotentComplete C] (γ : Grading G C) (g : G) (A : γ.GCentre) :
    (grading γ).component g A = γ.component g A.1 :=
  rfl

end TensorCat.Grading.GCentre
