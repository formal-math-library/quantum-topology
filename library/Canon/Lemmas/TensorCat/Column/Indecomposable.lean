import Canon.Lemmas.TensorCat.Column.CentralIdempotent
import Canon.Lemmas.TensorCat.Column.Centre

/-!
# In an indecomposable multifusion category every component meets every column

Let `U` be a simple direct summand of the unit object of a multifusion category `C`. The
components of the unit object that do not meet the column of `U` form, together, a central
summand of the unit object: a simple object with one end in this set has the other end in it,
as simple objects compose to nonzero objects and have duals. So `C` splits as a product along
this summand, and if `C` is indecomposable there is no such component.

* `TensorCat.Column.exists_mem_of_isIndecomposable`: the statement;
* `TensorCat.exists_simple_retract_unit`: a nonzero multifusion category has a simple summand
  of the unit object.
* `TensorCat.isFusion_center_of_isIndecomposable`,
  `TensorCat.hasTrivialMugerCenter_center_of_isIndecomposable`: so the centre is a fusion
  category with trivial Müger centre.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

noncomputable section

namespace TensorCat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

namespace Column

variable [MonoidalPreadditive C]

/-- The endomorphism of an object given by an endomorphism of the unit object from the left. -/
private def lAct (X : C) : (𝟙_ C ⟶ 𝟙_ C) →+ (X ⟶ X) where
  toFun f := (λ_ X).inv ≫ f ▷ X ≫ (λ_ X).hom
  map_zero' := by simp
  map_add' f g := by simp

/-- The endomorphism of an object given by an endomorphism of the unit object from the right. -/
private def rAct (X : C) : (𝟙_ C ⟶ 𝟙_ C) →+ (X ⟶ X) where
  toFun f := (ρ_ X).inv ≫ X ◁ f ≫ (ρ_ X).hom
  map_zero' := by simp
  map_add' f g := by simp

omit [MonoidalPreadditive C] in
/-- The components that act as the identity at an end of a simple object are unique. -/
private theorem exists_unique_end {n : ℕ} {c : Fin n → UnitComponent C} {S : C} [Simple S]
    (φ : (𝟙_ C ⟶ 𝟙_ C) →+ (S ⟶ S)) (hone : φ (𝟙 _) = 𝟙 S)
    (hmul : ∀ f g, φ (f ≫ g) = φ f ≫ φ g) (horth : ∀ a b, a ≠ b → (c a).idem ≫ (c b).idem = 0)
    (hsum : ∑ a, (c a).idem = 𝟙 (𝟙_ C)) [HasKernels C] :
    ∃ a, φ (c a).idem = 𝟙 S ∧ ∀ b, b ≠ a → φ (c b).idem = 0 := by
  have hid : ∀ a, φ (c a).idem = 0 ∨ φ (c a).idem = 𝟙 S := fun a =>
    UnitComponent.eq_zero_or_eq_id_of_simple _ (by rw [← hmul, (c a).idem_comp_idem])
  obtain ⟨a, ha⟩ : ∃ a, φ (c a).idem = 𝟙 S := by
    by_contra! h
    apply id_nonzero S
    rw [← hone, ← hsum, map_sum]
    exact Finset.sum_eq_zero fun a _ => (hid a).resolve_right (h a)
  refine ⟨a, ha, fun b hb => ?_⟩
  rw [← Category.comp_id (φ (c b).idem), ← ha, ← hmul, horth b a hb, map_zero]

variable [MonoidalLinear k C] [IsMultifusion k C] {U : C} (R : Retract U (𝟙_ C)) [Simple U]

include k in
omit [MonoidalLinear k C] in
/-- In an indecomposable multifusion category every component of the unit object meets the
column of every simple summand of the unit object. -/
theorem exists_mem_of_isIndecomposable (hC : MonoidalCategory.IsIndecomposable C)
    (d : UnitComponent C) :
    ∃ X, componentSubcategory d.idem (R.r ≫ R.i) X ∧ ¬ IsZero X := by
  classical
  by_contra hd
  push Not at hd
  let := IsLocallyFinite.toAbelian k C
  have : HasFiniteBiproducts C := IsLocallyFinite.hasFiniteBiproducts k C
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  obtain ⟨n, c, horth, hsum, hall⟩ := exists_fin_unitComponent k (C := C)
  -- the components that do not meet the column
  let bad : Fin n → Prop := fun a =>
    ∀ X, componentSubcategory (c a).idem (R.r ≫ R.i) X → IsZero X
  let s : Finset (Fin n) := Finset.univ.filter bad
  obtain ⟨a₀, ha₀⟩ := hall d
  have hs : a₀ ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ _, fun X hX => hd X (ha₀ ▸ hX)⟩
  -- the two ends of a simple object are both in the set or both outside
  have hends : ∀ (S : C) [Simple S] (a b : Fin n),
      componentSubcategory (c a).idem (c b).idem S → (a ∈ s ↔ b ∈ s) := by
    intro S hSi a b hS
    have key : ∀ {T : C}, ¬ IsZero T → ∀ {a b : Fin n},
        componentSubcategory (c a).idem (c b).idem T → b ∉ s → a ∉ s := by
      intro T hT a b hTab hb ha
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, bad] at hb
      push Not at hb
      obtain ⟨X, hX, hX0⟩ := hb
      have : Simple (c b).obj := (c b).simple_obj k
      let Rb : Retract (c b).obj (𝟙_ C) := ⟨(c b).ι, (c b).π, (c b).ι_comp_π⟩
      have hb' : Rb.r ≫ Rb.i = (c b).idem := (c b).π_comp_ι
      exact componentSubcategory_tensor_not_isZero Rb (hb' ▸ hTab) (hb' ▸ hX) hT hX0
        ((Finset.mem_filter.1 ha).2 _ (componentSubcategory_tensor hTab hX))
    refine ⟨fun ha => by_contra fun hb => key (Simple.not_isZero S) hS hb ha, fun hb => ?_⟩
    by_contra ha
    refine key ?_ (componentSubcategory_of_exactPairing_left S Sᘁ hS) ha hb
    intro h0
    apply id_nonzero S
    have h := ExactPairing.evaluation_coevaluation S Sᘁ
    have hη : η_ S Sᘁ = 0 := by
      have : IsZero (S ⊗ Sᘁ) := by
        rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.whiskerLeft_id, h0.eq_of_src (𝟙 _) 0,
          MonoidalPreadditive.whiskerLeft_zero]
      exact this.eq_of_tgt _ _
    rw [hη, MonoidalPreadditive.zero_whiskerRight, zero_comp] at h
    have h' : 𝟙 S = (λ_ S).inv ≫ ((λ_ S).hom ≫ (ρ_ S).inv) ≫ (ρ_ S).hom := by simp
    rw [h', ← h, zero_comp, comp_zero]
  -- hence the sum of their idempotents is central
  let f : 𝟙_ C ⟶ 𝟙_ C := ∑ a ∈ s, (c a).idem
  have hsimple : ∀ (S : C) [Simple S], lAct S f = rAct S f := by
    intro S _
    obtain ⟨a, ha, ha'⟩ := exists_unique_end (lAct S) (by simp [lAct])
      (fun f g => by simp [lAct]) horth hsum
    obtain ⟨b, hb, hb'⟩ := exists_unique_end (rAct S) (by simp [rAct])
      (fun f g => by simp [rAct]) horth hsum
    have hab := hends S a b ((componentSubcategory_iff_unitor S).2 ⟨ha, hb⟩)
    simp only [f, map_sum]
    by_cases has : a ∈ s
    · rw [Finset.sum_eq_single_of_mem a has fun x _ hx => ha' x hx,
        Finset.sum_eq_single_of_mem b (hab.1 has) fun x _ hx => hb' x hx, ha, hb]
    · rw [Finset.sum_eq_zero fun x hx => ha' x fun e => has (e ▸ hx),
        Finset.sum_eq_zero fun x hx => hb' x fun e => has (hab.2 (e ▸ hx))]
  have hcentral : ∀ X : C, lAct X f = rAct X f := by
    intro X
    obtain ⟨t, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k X
    have hι : ∀ j, (b.ι j ≫ e.inv) ≫ lAct X f = (b.ι j ≫ e.inv) ≫ rAct X f := fun j => by
      have := hS j
      have h := hsimple (S j)
      change (λ_ (S j)).inv ≫ f ▷ S j ≫ (λ_ (S j)).hom =
        (ρ_ (S j)).inv ≫ S j ◁ f ≫ (ρ_ (S j)).hom at h
      change (b.ι j ≫ e.inv) ≫ (λ_ X).inv ≫ f ▷ X ≫ (λ_ X).hom =
        (b.ι j ≫ e.inv) ≫ (ρ_ X).inv ≫ X ◁ f ≫ (ρ_ X).hom
      rw [← leftUnitor_conj_naturality, ← rightUnitor_conj_naturality, h]
    have hexp : ∀ g : X ⟶ X, g = ∑ j, e.hom ≫ b.π j ≫ (b.ι j ≫ e.inv) ≫ g := fun g => by
      have h := congrArg (fun u => e.hom ≫ u ≫ e.inv ≫ g) (IsBilimit.total hb)
      simpa [Preadditive.sum_comp, Preadditive.comp_sum] using h.symm
    rw [hexp (lAct X f), hexp (rAct X f)]
    exact Finset.sum_congr rfl fun j _ => by rw [hι j]
  have hff : f ≫ f = f := by
    simp only [f, Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_eq_single_of_mem a ha fun b _ hba => horth _ _ hba]
    exact (c a).idem_comp_idem
  have : IsIdempotentComplete C := SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite k
  rcases CentralSummand.eq_zero_or_eq_id_of_isIndecomposable hC hff hcentral with hf | hf
  · apply (c a₀).idem_ne_zero
    rw [← (c a₀).idem_comp_idem, ← zero_comp (Z := 𝟙_ C) (f := (c a₀).idem), ← hf,
      Preadditive.sum_comp, Finset.sum_eq_single_of_mem a₀ hs fun b _ hb => horth _ _ hb]
  · -- some component acts as the identity on `U`, and it meets the column
    obtain ⟨a, ha, -⟩ := exists_unique_end (lAct U) (by simp [lAct])
      (fun f g => by simp [lAct]) horth hsum
    have has : a ∈ s := by
      by_contra has
      apply (c a).idem_ne_zero
      rw [← Category.comp_id (c a).idem, ← hf, Preadditive.comp_sum]
      exact Finset.sum_eq_zero fun b hb => horth _ _ fun e => has (e ▸ hb)
    exact Simple.not_isZero U ((Finset.mem_filter.1 has).2 U
      ((componentSubcategory_iff_unitor U).2
        ⟨ha, ((componentSubcategory_iff_unitor U).1 (componentSubcategory_retract R)).2⟩))

end Column

include k in
/-- A multifusion category with a nonzero object has a simple direct summand of its unit
object. -/
theorem exists_simple_retract_unit [IsMultifusion k C] (h : ∃ X : C, ¬ IsZero X) :
    ∃ (U : C) (_ : Retract U (𝟙_ C)), Simple U := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  obtain ⟨n, c, -, hsum, -⟩ := exists_fin_unitComponent k (C := C)
  obtain _ | n := n
  · exfalso
    obtain ⟨X, hX⟩ := h
    apply hX
    rw [IsZero.iff_id_eq_zero]
    have h0 : 𝟙 (𝟙_ C) = 0 := by rw [← hsum]; exact Finset.sum_empty
    have h1 : 𝟙 (𝟙_ C ⊗ X) = 0 := by
      rw [← id_whiskerRight, h0, MonoidalPreadditive.zero_whiskerRight]
    calc 𝟙 X = (λ_ X).inv ≫ 𝟙 (𝟙_ C ⊗ X) ≫ (λ_ X).hom := by simp
      _ = 0 := by rw [h1, zero_comp, comp_zero]
  · exact ⟨(c 0).obj, ⟨(c 0).ι, (c 0).π, (c 0).ι_comp_π⟩, (c 0).simple_obj k⟩

variable [IsAlgClosed k] [CharZero k] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsMultifusion k C] (hC : MonoidalCategory.IsIndecomposable C)

include hC in
/-- The centre of an indecomposable multifusion category in characteristic zero is a fusion
category. -/
theorem isFusion_center_of_isIndecomposable : IsFusion k (DrinfeldCenter C) := by
  obtain ⟨U, R, hU⟩ := exists_simple_retract_unit k hC.1
  exact Column.isFusion_center k R (Column.exists_mem_of_isIndecomposable k R hC)

omit [CharZero k] in
include hC k in
/-- The centre of an indecomposable multifusion category has trivial Müger centre. -/
theorem hasTrivialMugerCenter_center_of_isIndecomposable :
    HasTrivialMugerCenter (DrinfeldCenter C) := by
  obtain ⟨U, R, hU⟩ := exists_simple_retract_unit k hC.1
  exact Column.hasTrivialMugerCenter_center k R (Column.exists_mem_of_isIndecomposable k R hC)

end TensorCat
