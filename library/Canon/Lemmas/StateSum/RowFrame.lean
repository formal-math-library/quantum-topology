/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.CornerFrame
import Canon.Lemmas.StateSum.RowTree

/-!
# The rows of slits form a basis

For fixed labels on the rim and at the slits the vectors of the rows, with the inner labels and
the states running over the states of all their triangles, form a basis of the morphisms from the
side at the left upper corner into the product of the other sides, when the degrees of the inner
sides are covered.  So the trace of a composition on these morphisms is the diagonal sum of its
coefficients at the rows.

## Main definitions

* `StateSum.rowSet`: the inner labels and states of the rows.
* `StateSum.IsRowCovered`: the degrees of the inner sides are covered.

## Main results

* `StateSum.isResolution_cutIota`: the blocks resolve the induced object.
* `StateSum.isResolution_rowVector`: the rows resolve the product of the sides.
* `StateSum.exists_basis_rowVector`, `StateSum.trace_rightComp_rowVector`: the basis and the
  trace.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction Pivotal TensorCat
  TensorCat.Grading.GCentre TensorNetwork

universe u u₁ v₁ w

noncomputable section

namespace StateSum

section Index

variable {J I₀ : Type*}

/-- A slot is five labels and four states. -/
def rowSlotEquiv : J × J × J × J × J × (Fin 4 → I₀) ≃ RowSlot J I₀ where
  toFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩
  invFun x := (x.cut, x.upRight, x.across, x.nextUp, x.nextLow, x.state)
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype J] [Fintype I₀] : Fintype (RowSlot J I₀) :=
  Fintype.ofEquiv _ rowSlotEquiv

/-- The slots of a row with finitely many slits, continued by a constant. -/
def slotsOfFin {n : ℕ} (x₀ : RowSlot J I₀) (y : Fin n → RowSlot J I₀) (i : ℕ) : RowSlot J I₀ :=
  if h : i < n then y ⟨i, h⟩ else x₀

theorem slotsOfFin_zero {n : ℕ} (x₀ : RowSlot J I₀) (y : Fin (n + 1) → RowSlot J I₀) :
    slotsOfFin x₀ y 0 = y 0 :=
  dif_pos n.succ_pos

theorem slotsOfFin_succ {n : ℕ} (x₀ : RowSlot J I₀) (y : Fin (n + 1) → RowSlot J I₀) :
    (fun i => slotsOfFin x₀ y (i + 1)) = slotsOfFin x₀ (Fin.tail y) := by
  funext i
  by_cases h : i < n
  · rw [slotsOfFin, slotsOfFin, dif_pos h, dif_pos (Nat.succ_lt_succ h)]
    rfl
  · rw [slotsOfFin, slotsOfFin, dif_neg h, dif_neg (fun h' => h (Nat.lt_of_succ_lt_succ h'))]

/-- An index of a row with `n` slits: the low and the across side of the first gap, its two
sides after it, the four states and the slots. -/
abbrev RowIndex (J I₀ : Type*) (n : ℕ) :=
  ((J × J) × (J × J)) × (Fin 4 → I₀) × (Fin n → RowSlot J I₀)

/-- The labels of an index. -/
def RowIndex.labels {n : ℕ} (x₀ : RowSlot J I₀) (x : RowIndex J I₀ n) : RowLabels J I₀ where
  firstLow := x.1.1.1
  firstAcross := x.1.1.2
  firstUp := x.1.2.1
  firstDown := x.1.2.2
  slot := slotsOfFin x₀ x.2.2
  state := x.2.1

variable {G : Type*} (deg : J → G) (st : J → J → J → Finset I₀) (r : RimLabels J)

/-- The triangles of a part of a row, up to the right end, have their states. -/
def IsSlotsLabels : List (G × J × J) → (ℕ → RowSlot J I₀) → J → J → I₀ → Prop
  | [], _, up, down, i => down = r.bottomRight ∧ i ∈ st r.topRight up r.rightSide
  | t :: ts, x, up, down, i =>
    (deg (x 0).cut = t.1 ∧ (x 0).state 0 ∈ st (x 0).upRight up t.2.1 ∧
      (x 0).state 1 ∈ st t.2.2 (x 0).cut down ∧
      (x 0).state 2 ∈ st (x 0).upRight (x 0).nextUp (x 0).across ∧
      (x 0).state 3 ∈ st (x 0).across (x 0).cut (x 0).nextLow) ∧
    IsSlotsLabels ts (fun j => x (j + 1)) (x 0).nextUp (x 0).nextLow i

theorem isSlotsLabels_topLeft (p : J) : ∀ (ts : List (G × J × J)) (x : ℕ → RowSlot J I₀)
    (up down : J) (i : I₀), IsSlotsLabels deg st { r with topLeft := p } ts x up down i ↔
      IsSlotsLabels deg st r ts x up down i
  | [], _, _, _, _ => Iff.rfl
  | _ :: ts, _, _, _, _ => and_congr Iff.rfl (isSlotsLabels_topLeft p ts _ _ _ _)

/-- The triangles of a row have their states and the cuts their degrees. -/
def IsRowLabels (ts : List (G × J × J)) (x : RowLabels J I₀) : Prop :=
  x.state 0 ∈ st r.topLeft x.firstUp x.firstAcross ∧
    x.state 1 ∈ st x.firstAcross x.firstLow x.firstDown ∧
      x.state 2 ∈ st r.leftSide x.firstLow r.bottomLeft ∧
        IsSlotsLabels deg st r ts x.slot x.firstUp x.firstDown (x.state 3)

/-- The inner labels and the states of the rows. -/
def rowSet [Fintype J] [Fintype I₀] [DecidableEq J] [DecidableEq I₀] (ts : List (G × J × J))
    (x₀ : RowSlot J I₀) : Finset (RowIndex J I₀ ts.length) :=
  @Finset.filter _ (fun x => IsRowLabels deg st r ts (x.labels x₀)) (Classical.decPred _)
    Finset.univ

theorem mem_rowSet [Fintype J] [Fintype I₀] [DecidableEq J] [DecidableEq I₀]
    (ts : List (G × J × J)) (x₀ : RowSlot J I₀) (x : RowIndex J I₀ ts.length) :
    x ∈ rowSet deg st r ts x₀ ↔ IsRowLabels deg st r ts (x.labels x₀) := by
  simp [rowSet]

variable [Group G]

/-- The degrees of the sides in front of a part of a row. -/
def slotsDegrees : List (G × J × J) → G × G
  | [] => (deg r.topRight * deg r.rightSide, deg r.bottomRight)
  | t :: ts => ((slotsDegrees ts).1 * ((slotsDegrees ts).2 * t.1⁻¹) * deg t.2.1,
      (deg t.2.2)⁻¹ * t.1)

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] (γ : Grading G C) (S : J → C)

/-- The degrees of the inner sides of a part of a row are covered. -/
def IsSlotsCovered : List (G × J × J) → Prop
  | [] => Graded.Covers γ deg S (deg r.topRight * deg r.rightSide)
  | t :: ts =>
    (Graded.Covers γ deg S t.1 ∧ Graded.Covers γ deg S ((slotsDegrees deg r ts).2 * t.1⁻¹) ∧
      Graded.Covers γ deg S ((slotsDegrees deg r ts).1 * ((slotsDegrees deg r ts).2 * t.1⁻¹)) ∧
      Graded.Covers γ deg S (slotsDegrees deg r (t :: ts)).1 ∧
      Graded.Covers γ deg S (slotsDegrees deg r (t :: ts)).2) ∧
    IsSlotsCovered ts

/-- The degrees of the inner sides of a row and of its side at the left upper corner are
covered. -/
def IsRowCovered (ts : List (G × J × J)) : Prop :=
  Graded.Covers γ deg S ((deg r.bottomLeft)⁻¹ * (deg r.leftSide)⁻¹) ∧
    Graded.Covers γ deg S ((slotsDegrees deg r ts).2 *
      ((deg r.bottomLeft)⁻¹ * (deg r.leftSide)⁻¹)) ∧
    Graded.Covers γ deg S ((slotsDegrees deg r ts).1 * ((slotsDegrees deg r ts).2 *
      ((deg r.bottomLeft)⁻¹ * (deg r.leftSide)⁻¹))) ∧
    IsSlotsCovered deg r γ S ts

end Index

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {G : Type w} [Group G] [DecidableEq G]
  {γ : Grading G C} {J : Type*} [Fintype J] {S S' : J → C} {deg : J → G}
  (D : ∀ j, TraceDual tr (S j) (S' j)) (hS : Graded.IsLabelFamily k γ deg S)
  {n : G → ℕ} {R : ∀ g, Fin (n g) → C} (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)]

include hS in
omit [PivotalCategoryB C] in
/-- **The blocks at the labels of one degree resolve the induced object.** -/
theorem isResolution_cutIota (t : G × J × J) (hg : Graded.Covers γ deg S t.1) :
    IsResolution (Finset.univ.filter fun j => deg j = t.1) fun j =>
      cutIota S S' D hR hS.mem t j := by
  classical
  obtain ⟨g, hi, lo⟩ := t
  dsimp only at hg ⊢
  let V := S hi ⊗ S' lo
  have hRl : Graded.IsLabelFamily k γ (fun _ : Fin (n g) => g) (R g) :=
    ⟨fun i => (hR g).mem i, fun i => (hR g).end_scalar i, fun i j h => (hR g).eq_zero i j h⟩
  have hcR : Graded.Covers γ (fun _ : Fin (n g) => g) (R g) g := fun X hX => by
    obtain ⟨m, s, b, ⟨hb⟩, ⟨e⟩⟩ := (hR g).exists_decomposition X hX
    refine ⟨m, fun l => ⟨⟨s l, rfl⟩, e.hom ≫ b.π l, b.ι l ≫ e.inv⟩, ?_⟩
    calc ∑ l, (e.hom ≫ b.π l) ≫ b.ι l ≫ e.inv = e.hom ≫ (∑ l, b.π l ≫ b.ι l) ≫ e.inv := by
          simp [Preadditive.sum_comp, Preadditive.comp_sum]
      _ = 𝟙 X := by rw [IsBilimit.total hb]; simp
  have hf : ∀ j, ∃ i : Fin (n g), deg j = g → Nonempty (S j ≅ R g i) := fun j => by
    by_cases h : deg j = g
    · obtain ⟨i, -, hi⟩ := hRl.exists_iso_of_covers hcR (h ▸ hS.mem j) (hS.isSimpleObject j)
      exact ⟨i, fun _ => hi⟩
    · exact ⟨⟨0, (hR g).nonempty⟩, fun h' => absurd h' h⟩
  choose f hf using hf
  have hbase : IsResolution (Z := fun i => ((R g i)ᘁ : C) ⊗ V ⊗ R g i)
      (Y := cutObj S S' R (g, hi, lo))
      Finset.univ fun i => inj (R g) (duals (R g)) V i :=
    ⟨fun i => prj (R g) (duals (R g)) V i, fun i _ => biproduct.ι_π_self _ _,
      fun i _ j _ h => biproduct.ι_π_ne _ h, biproduct.total⟩
  refine hbase.transport _ f ⟨fun _ _ => Finset.mem_univ _, fun j hj j' hj' he => ?_, fun i _ => ?_⟩
    fun j hj => ?_
  · obtain ⟨e⟩ := hf j (Finset.mem_filter.1 hj).2
    obtain ⟨e'⟩ := hf j' (Finset.mem_filter.1 hj').2
    exact hS.eq_of_iso ⟨e ≪≫ eqToIso (congrArg (R g) he) ≪≫ e'.symm⟩
  · obtain ⟨j, hj, ⟨e⟩⟩ := hS.exists_iso_of_covers hg ((hR g).mem i) (hRl.isSimpleObject i)
    obtain ⟨e'⟩ := hf j hj
    exact ⟨j, by simpa using hj, hRl.eq_of_iso ⟨e'.symm ≪≫ e.symm⟩⟩
  · have hd := (Finset.mem_filter.1 hj).2
    obtain ⟨e⟩ := hf j hd
    let _ := (D j).exactPairing
    refine ⟨⟨dmap V (rightMate (R g (f j)) ((R g (f j))ᘁ : C) (S j) (S' j) e.inv) e.hom,
      dmap V (rightMate (S j) (S' j) (R g (f j)) ((R g (f j))ᘁ : C) e.hom) e.inv, ?_, ?_⟩, ?_⟩
    · rw [dmap_comp, ← rightMate_comp, e.hom_inv_id, rightMate_id, dmap_id]
    · rw [dmap_comp, ← rightMate_comp, e.inv_hom_id, rightMate_id, dmap_id]
    · have key := segIota_dinatural (hR g) V (hd ▸ hS.mem j) ((hR g).mem (f j)) (S' j)
        ((R g (f j))ᘁ : C) e.hom
      rw [segIota_family] at key
      unfold cutIota
      rw [dif_pos hd]
      calc segIota (hR g) V (S j) (hd ▸ hS.mem j) (S' j) =
            dmap V (rightMate (R g (f j)) ((R g (f j))ᘁ : C) (S j) (S' j) e.inv) (𝟙 (S j)) ≫
              dmap V (rightMate (S j) (S' j) (R g (f j)) ((R g (f j))ᘁ : C) e.hom) (𝟙 (S j)) ≫
                segIota (hR g) V (S j) (hd ▸ hS.mem j) (S' j) := by
            rw [dmap_comp_assoc, Category.id_comp, ← rightMate_comp, e.hom_inv_id, rightMate_id,
              dmap_id, Category.id_comp]
        _ = _ := by rw [key, dmap_comp_assoc, Category.comp_id, Category.id_comp]

variable [DecidableEq J] {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
  {B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)} {B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b)}
  {st : J → J → J → Finset I₀} (hst : IsStateBases S B B' tr st)

include hS hst in
omit [Fintype J] [DecidableEq G] [RightRigidCategory C] [PivotalCategoryB C] [DecidableEq J]
  [Fintype I₀] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The degrees multiply along a triangle with a state. -/
theorem deg_eq_mul_of_mem {a b c : J} {i : I₀} (hi : i ∈ st a b c) :
    deg b = deg a * deg c := by
  by_contra hne
  have h1 := hst.tr_comp a b c i hi i hi
  rw [γ.eq_zero_of_ne hne (hS.mem b) (γ.tensor_mem (hS.mem a) (hS.mem c)) (B a b c i),
    Limits.zero_comp, map_zero, if_pos rfl] at h1
  exact zero_ne_one h1

include hS hst in
omit [Fintype J] [DecidableEq G] [RightRigidCategory C] [PivotalCategoryB C] [DecidableEq J]
  [Fintype I₀] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The degrees of the two sides in front of a part of a row. -/
theorem deg_eq_slotsDegrees (r : RimLabels J) : ∀ (ts : List (G × J × J))
    (x : ℕ → RowSlot J I₀) (up down : J) (i : I₀), IsSlotsLabels deg st r ts x up down i →
      (deg up, deg down) = slotsDegrees deg r ts
  | [], _, _, _, _, ⟨h, h'⟩ => by rw [slotsDegrees, h, deg_eq_mul_of_mem hS hst h']
  | t :: ts, x, up, down, i, ⟨⟨hc, h0, h1, h2, h3⟩, h⟩ => by
    have e := deg_eq_slotsDegrees r ts _ _ _ _ h
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    have d₁ := deg_eq_mul_of_mem hS hst h1
    have d₂ := deg_eq_mul_of_mem hS hst h2
    have d₃ := deg_eq_mul_of_mem hS hst h3
    simp only [slotsDegrees, ← e₁, ← e₂, ← hc, deg_eq_mul_of_mem hS hst h0]
    refine Prod.ext_iff.2 ⟨?_, ?_⟩
    · simp [d₂, d₃, mul_assoc]
    · simp [d₁]

variable (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
  (hinv : ∀ j, Graded.Covers γ deg S (deg j)⁻¹)

include hS hst hcyc hinv in
omit [DecidableEq J] in
/-- The trees of a gap resolve the sides after it. -/
theorem isResolution_gapMap (low up down : J)
    (h₁ : Graded.Covers γ deg S (deg down * (deg low)⁻¹))
    (h₂ : Graded.Covers γ deg S (deg up * (deg down * (deg low)⁻¹)))
    (s : Finset ((J × I₀) × (J × I₀)))
    (hs : ∀ x, x ∈ s ↔ x.1.2 ∈ st x.1.1 low down ∧ x.2.2 ∈ st x.2.1 up x.1.1) :
    IsResolution s fun x => gapMap S S' D B B' x.2.1 x.1.1 low up down x.2.2 x.1.2 := by
  classical
  have r₀ := (isResolution_id (ι := Unit) (S up)).tensor
    (hS.isResolution_vec201 S' D hst hcyc hinv low down h₁
      (Finset.univ.filter fun x : J × I₀ => x.2 ∈ st x.1 low down) fun x => by simp)
  have r₁ := r₀.bind (t := fun p : Unit × (J × I₀) =>
      Finset.univ.filter fun x : J × I₀ => x.2 ∈ st x.1 up p.2.1)
    (χ := fun p x => vec102 S S' D B B' x.1 up p.2.1 x.2) fun p hp => by
      have hp' : p.2.2 ∈ st p.2.1 low down := by simpa using hp
      refine hS.isResolution_vec102 S' D hst hcyc hinv up p.2.1 ?_ _ fun x => by simp
      rw [deg_eq_mul_of_mem hS hst hp'] at h₂
      simpa using h₂
  refine ((r₁.compIso (α_ (S up) (S down) (S' low)).symm).comap
    (fun x : (J × I₀) × (J × I₀) => (⟨((), x.1), x.2⟩ : Σ _ : Unit × (J × I₀), J × I₀))
    ⟨fun x hx => ?_, ?_, ?_⟩).congr fun x _ => ?_
  · simpa using (hs x).1 hx
  · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h
    simpa using h
  · rintro ⟨⟨⟨⟩, a⟩, b⟩ hab
    exact ⟨(a, b), (hs _).2 (by simpa using hab), rfl⟩
  · rfl

include hS hst hcyc hinv in
omit [DecidableEq J] in
/-- The trees of a slit and the gap after it resolve the sides after them and the block. -/
theorem isResolution_slotMap (hi lo up' down' j : J)
    (h₁ : Graded.Covers γ deg S (deg down' * (deg j)⁻¹))
    (h₂ : Graded.Covers γ deg S (deg up' * (deg down' * (deg j)⁻¹)))
    (h₃ : Graded.Covers γ deg S (deg up' * (deg down' * (deg j)⁻¹) * deg hi))
    (h₄ : Graded.Covers γ deg S ((deg lo)⁻¹ * deg j))
    (s : Finset ((((J × I₀) × (J × I₀)) × (J × I₀)) × (J × I₀)))
    (hs : ∀ x, x ∈ s ↔ x.1.1.1.2 ∈ st x.1.1.1.1 j down' ∧ x.1.1.2.2 ∈ st x.1.1.2.1 up' x.1.1.1.1 ∧
      x.1.2.2 ∈ st x.1.1.2.1 x.1.2.1 hi ∧ x.2.2 ∈ st lo j x.2.1) :
    IsResolution (Z := fun x => S x.1.2.1 ⊗ S x.2.1)
      (Y := (S up' ⊗ S down') ⊗ cutBlock S S' hi lo j) s fun x =>
      slotMap S S' D B B' hi lo x.1.2.1 x.2.1
      ⟨j, x.1.1.2.1, x.1.1.1.1, up', down', ![x.1.2.2, x.2.2, x.1.1.2.2, x.1.1.1.2]⟩ := by
  have r₀ := (isResolution_gapMap D hS hst hcyc hinv j up' down' h₁ h₂
      (Finset.univ.filter fun x : (J × I₀) × (J × I₀) =>
        x.1.2 ∈ st x.1.1 j down' ∧ x.2.2 ∈ st x.2.1 up' x.1.1) fun x => by simp).tensor
    (isResolution_id (ι := Unit) (S hi))
  have r₁ := r₀.bind (t := fun p : ((J × I₀) × (J × I₀)) × Unit =>
      Finset.univ.filter fun x : J × I₀ => x.2 ∈ st p.1.2.1 x.1 hi)
    (χ := fun p x => vec012 S S' D B B' p.1.2.1 x.1 hi x.2) fun p hp => by
      have hp' : p.1.1.2 ∈ st p.1.1.1 j down' ∧ p.1.2.2 ∈ st p.1.2.1 up' p.1.1.1 := by
        simpa using hp
      refine hS.isResolution_vec012 S' D hst hcyc p.1.2.1 hi ?_ _ fun x => by simp
      rw [deg_eq_mul_of_mem hS hst hp'.2, deg_eq_mul_of_mem hS hst hp'.1] at h₃
      simpa [mul_assoc] using h₃
  have r₂ := r₁.tensor (hS.isResolution_vec021 S' D hst hcyc hinv lo j h₄
    (Finset.univ.filter fun x : J × I₀ => x.2 ∈ st lo j x.1) fun x => by simp)
  refine ((r₂.compIso (⊗𝟙 : (((S up' ⊗ S down') ⊗ S' j) ⊗ S hi) ⊗ (S' lo ⊗ S j) ≅
      (S up' ⊗ S down') ⊗ cutBlock S S' hi lo j)).comap
    (fun x : (((J × I₀) × (J × I₀)) × (J × I₀)) × (J × I₀) =>
      ((⟨(x.1.1, ()), x.1.2⟩ : Σ _ : ((J × I₀) × (J × I₀)) × Unit, J × I₀), x.2))
    ⟨fun x hx => ?_, ?_, ?_⟩).congr fun x _ => ?_
  · simpa [and_assoc] using (hs x).1 hx
  · rintro ⟨⟨a, b⟩, c⟩ _ ⟨⟨a', b'⟩, c'⟩ _ h
    simpa [and_assoc] using h
  · rintro ⟨⟨⟨a, ⟨⟩⟩, b⟩, c⟩ hab
    exact ⟨((a, b), c), (hs _).2 (by simpa [and_assoc] using hab), rfl⟩
  · simp [slotMap, monoidalComp, node]

variable (r : RimLabels J)

include hS hst hcyc hinv hR in
/-- **The trees of a part of a row resolve the sides after it and the induced objects of its
slits.** -/
theorem isResolution_slotsMap (x₀ : RowSlot J I₀) : ∀ ts : List (G × J × J),
    IsSlotsCovered deg r γ S ts →
    ∀ s : Finset (((J × J) × I₀) × (Fin ts.length → RowSlot J I₀)),
      (∀ x, x ∈ s ↔ IsSlotsLabels deg st r ts (slotsOfFin x₀ x.2) x.1.1.1 x.1.1.2 x.1.2) →
      IsResolution s fun x => slotsMap S S' D B B' hR hS.mem ts (slotsOfFin x₀ x.2)
        (rowEnd S S' D B B' r x.1.2) x.1.1.1 x.1.1.2
  | [], h => fun s hs => by
    refine (((hS.isResolution_vec012 S' D hst hcyc r.topRight r.rightSide h
      (Finset.univ.filter fun x : J × I₀ => x.2 ∈ st r.topRight x.1 r.rightSide)
        fun x => by simp).tensor (isResolution_singleton S r.bottomRight)).comap
      (fun x : ((J × J) × I₀) × (Fin 0 → RowSlot J I₀) => ((x.1.1.1, x.1.2), x.1.1.2))
      ⟨fun x hx => ?_, ?_, ?_⟩).congr fun x hx => ?_
    · simpa [IsSlotsLabels, and_comm, eq_comm] using (hs x).1 hx
    · rintro ⟨⟨⟨a, b⟩, c⟩, y⟩ _ ⟨⟨⟨a', b'⟩, c'⟩, y'⟩ _ h
      simp_all [Subsingleton.elim y y']
    · rintro ⟨⟨a, c⟩, b⟩ hab
      refine ⟨(((a, b), c), Fin.elim0), (hs _).2 ?_, rfl⟩
      simpa [IsSlotsLabels, and_comm, eq_comm] using hab
    · have hb := ((hs x).1 hx).1
      simp [slotsMap, rowEnd, hb]
  | t :: ts, h => fun s hs => by
    classical
    obtain ⟨⟨c₀, c₁, c₂, c₃, c₄⟩, hc⟩ := h
    have r₀ := (isResolution_slotsMap x₀ ts hc
      (Finset.univ.filter fun p : ((J × J) × I₀) × (Fin ts.length → RowSlot J I₀) =>
        IsSlotsLabels deg st r ts (slotsOfFin x₀ p.2) p.1.1.1 p.1.1.2 p.1.2)
          fun x => by simp).tensor
      (isResolution_cutIota D hS hR t c₀)
    have r₁ := r₀.bind
      (t := fun p : (((J × J) × I₀) × (Fin ts.length → RowSlot J I₀)) × J =>
        Finset.univ.filter fun x : (((J × I₀) × (J × I₀)) × (J × I₀)) × (J × I₀) =>
          x.1.1.1.2 ∈ st x.1.1.1.1 p.2 p.1.1.1.2 ∧
          x.1.1.2.2 ∈ st x.1.1.2.1 p.1.1.1.1 x.1.1.1.1 ∧
          x.1.2.2 ∈ st x.1.1.2.1 x.1.2.1 t.2.1 ∧ x.2.2 ∈ st t.2.2 p.2 x.2.1)
      (χ := fun p x => slotMap S S' D B B' t.2.1 t.2.2 x.1.2.1 x.2.1
        ⟨p.2, x.1.1.2.1, x.1.1.1.1, p.1.1.1.1, p.1.1.1.2,
          ![x.1.2.2, x.2.2, x.1.1.2.2, x.1.1.1.2]⟩) fun p hp => by
        have hp' : IsSlotsLabels deg st r ts (slotsOfFin x₀ p.1.2) p.1.1.1.1 p.1.1.1.2 p.1.1.2 ∧
            deg p.2 = t.1 := by simpa using hp
        obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (deg_eq_slotsDegrees hS hst r ts _ _ _ _ hp'.1)
        dsimp only at e₁ e₂
        simp only [slotsDegrees, ← e₁, ← e₂, ← hp'.2] at c₁ c₂ c₃ c₄
        exact isResolution_slotMap D hS hst hcyc hinv t.2.1 t.2.2 p.1.1.1.1 p.1.1.1.2 p.2
          c₁ c₂ c₃ c₄ _ fun x => by simp
    refine (r₁.comap
      (fun x : ((J × J) × I₀) × (Fin (t :: ts).length → RowSlot J I₀) =>
        (⟨(((((x.2 0).nextUp, (x.2 0).nextLow), x.1.2), Fin.tail x.2), (x.2 0).cut),
          (((((x.2 0).across, (x.2 0).state 3), ((x.2 0).upRight, (x.2 0).state 2)),
            (x.1.1.1, (x.2 0).state 0)), (x.1.1.2, (x.2 0).state 1))⟩ :
          Σ _ : (((J × J) × I₀) × (Fin ts.length → RowSlot J I₀)) × J,
            (((J × I₀) × (J × I₀)) × (J × I₀)) × (J × I₀)))
      ⟨fun x hx => ?_, ?_, ?_⟩).congr fun x _ => ?_
    · have hx' := (hs x).1 hx
      simp only [IsSlotsLabels, slotsOfFin_zero, slotsOfFin_succ] at hx'
      simp
      tauto
    · rintro ⟨⟨⟨a, b⟩, i⟩, y⟩ _ ⟨⟨⟨a', b'⟩, i'⟩, y'⟩ _ h
      simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at h
      obtain ⟨⟨⟨⟨⟨hu, hd⟩, rfl⟩, ht⟩, hc'⟩, ⟨⟨⟨ha, h3⟩, hr, h2⟩, rfl, h0⟩, rfl, h1⟩ := h
      have hy : y 0 = y' 0 := by
        revert hu hd hc' ha h3 hr h2 h0 h1
        generalize y 0 = A
        generalize y' 0 = A'
        obtain ⟨_, _, _, _, _, σ⟩ := A
        obtain ⟨_, _, _, _, _, σ'⟩ := A'
        rintro rfl rfl rfl rfl h3 rfl h2 h0 h1
        simp only [RowSlot.mk.injEq, true_and]
        funext m
        fin_cases m <;> assumption
      rw [← Fin.cons_self_tail y, ← Fin.cons_self_tail y', hy, ht]
    · rintro ⟨⟨⟨⟨⟨u, d⟩, i⟩, y⟩, c⟩, ⟨⟨⟨⟨a, s3⟩, ⟨ur, s2⟩⟩, ⟨up, s0⟩⟩, ⟨down, s1⟩⟩⟩ hmem
      let q : ((J × J) × I₀) × (Fin (t :: ts).length → RowSlot J I₀) :=
        (((up, down), i), Fin.cons ⟨c, ur, a, u, d, ![s0, s1, s2, s3]⟩ y)
      refine ⟨q, (hs q).2 ?_, by simp [q]⟩
      simp at hmem
      simp [q, IsSlotsLabels, slotsOfFin_zero, slotsOfFin_succ]
      tauto
    · have key : ∀ (z : ℕ → RowSlot J I₀) (A : RowSlot J I₀) (z' : ℕ → RowSlot J I₀), z 0 = A →
          (fun i => z (i + 1)) = z' →
          slotsMap S S' D B B' hR hS.mem (t :: ts) z (rowEnd S S' D B B' r x.1.2) x.1.1.1 x.1.1.2 =
            slotMap S S' D B B' t.2.1 t.2.2 x.1.1.1 x.1.1.2 A ≫
              (slotsMap S S' D B B' hR hS.mem ts z' (rowEnd S S' D B B' r x.1.2) A.nextUp A.nextLow
                ⊗ₘ
                cutIota S S' D hR hS.mem t A.cut) := by
        rintro z _ _ rfl rfl
        rfl
      exact key _ ⟨(x.2 0).cut, (x.2 0).upRight, (x.2 0).across, (x.2 0).nextUp, (x.2 0).nextLow,
          ![(x.2 0).state 0, (x.2 0).state 1, (x.2 0).state 2, (x.2 0).state 3]⟩ _
        (by
          rw [slotsOfFin_zero]
          obtain ⟨_, _, _, _, _, σ⟩ := x.2 0
          simp only [RowSlot.mk.injEq, true_and]
          funext m
          fin_cases m <;> rfl) (slotsOfFin_succ x₀ x.2)

include hS hst hcyc hinv hR in
/-- **The rows resolve the product of the sides after the left upper corner.** -/
theorem isResolution_rowVector (ts : List (G × J × J)) (h : IsRowCovered deg r γ S ts)
    (x₀ : RowSlot J I₀) (s : Finset (J × RowIndex J I₀ ts.length))
    (hs : ∀ x, x ∈ s ↔ IsRowLabels deg st { r with topLeft := x.1 } ts (x.2.labels x₀)) :
    IsResolution (Z := fun x => S x.1)
      (Y := slotsObj S S' R ts ((S r.topRight ⊗ S r.rightSide) ⊗ S r.bottomRight) ⊗
        (S' r.bottomLeft ⊗ S' r.leftSide)) s fun x : J × RowIndex J I₀ ts.length =>
      rowVector S S' D B B' hR hS.mem { r with topLeft := x.1 } ts (x.2.labels x₀) := by
  classical
  obtain ⟨h₁, h₂, h₃, hc⟩ := h
  have r₀ := (isResolution_slotsMap D hS hR hst hcyc hinv r x₀ ts hc
      (Finset.univ.filter fun p : ((J × J) × I₀) × (Fin ts.length → RowSlot J I₀) =>
        IsSlotsLabels deg st r ts (slotsOfFin x₀ p.2) p.1.1.1 p.1.1.2 p.1.2)
          fun x => by simp).tensor
    (hS.isResolution_vec210 S' D hst hcyc hinv r.leftSide r.bottomLeft h₁
      (Finset.univ.filter fun x : J × I₀ => x.2 ∈ st r.leftSide x.1 r.bottomLeft) fun x => by simp)
  have r₁ := r₀.bind
    (t := fun p : (((J × J) × I₀) × (Fin ts.length → RowSlot J I₀)) × (J × I₀) =>
      Finset.univ.filter fun x : (J × I₀) × (J × I₀) =>
        x.1.2 ∈ st x.1.1 p.2.1 p.1.1.1.2 ∧ x.2.2 ∈ st x.2.1 p.1.1.1.1 x.1.1)
    (χ := fun p x => gapMap S S' D B B' x.2.1 x.1.1 p.2.1 p.1.1.1.1 p.1.1.1.2 x.2.2 x.1.2)
    fun p hp => by
      have hp' : IsSlotsLabels deg st r ts (slotsOfFin x₀ p.1.2) p.1.1.1.1 p.1.1.1.2 p.1.1.2 ∧
          p.2.2 ∈ st r.leftSide p.2.1 r.bottomLeft := by simpa using hp
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (deg_eq_slotsDegrees hS hst r ts _ _ _ _ hp'.1)
      dsimp only at e₁ e₂
      have e₃ : (deg p.2.1)⁻¹ = (deg r.bottomLeft)⁻¹ * (deg r.leftSide)⁻¹ := by
        simp [deg_eq_mul_of_mem hS hst hp'.2]
      simp only [← e₁, ← e₂, ← e₃] at h₂ h₃
      exact isResolution_gapMap D hS hst hcyc hinv p.2.1 p.1.1.1.1 p.1.1.1.2 h₂ h₃ _
        fun x => by simp
  refine (r₁.comap
    (fun x : J × RowIndex J I₀ ts.length =>
      (⟨((((x.2.1.2.1, x.2.1.2.2), x.2.2.1 3), x.2.2.2), (x.2.1.1.1, x.2.2.1 2)),
        ((x.2.1.1.2, x.2.2.1 1), (x.1, x.2.2.1 0))⟩ :
        Σ _ : (((J × J) × I₀) × (Fin ts.length → RowSlot J I₀)) × (J × I₀),
          (J × I₀) × (J × I₀)))
    ⟨fun x hx => ?_, ?_, ?_⟩).congr fun x _ => ?_
  · have hx' := (hs x).1 hx
    simp only [IsRowLabels, RowIndex.labels, isSlotsLabels_topLeft] at hx'
    simp
    tauto
  · rintro ⟨p, ⟨⟨a, b⟩, c, d⟩, σ, y⟩ _ ⟨p', ⟨⟨a', b'⟩, c', d'⟩, σ', y'⟩ _ h
    simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at h
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, h3⟩, rfl⟩, rfl, h2⟩, ⟨rfl, h1⟩, rfl, h0⟩ := h
    suffices σ = σ' by rw [this]
    funext m
    fin_cases m <;> assumption
  · rintro ⟨⟨⟨⟨⟨u, d⟩, s3⟩, y⟩, ⟨lw, s2⟩⟩, ⟨a, s1⟩, ⟨q, s0⟩⟩ hmem
    refine ⟨(q, ((lw, a), (u, d)), ![s0, s1, s2, s3], y), (hs _).2 ?_, by simp⟩
    simp at hmem
    simp [IsRowLabels, RowIndex.labels, isSlotsLabels_topLeft]
    tauto
  · rfl

include hS hst hcyc hinv hR in
/-- **The vectors of the rows form a basis.** -/
theorem exists_basis_rowVector (ts : List (G × J × J)) (h : IsRowCovered deg r γ S ts)
    (x₀ : RowSlot J I₀) :
    ∃ b : Module.Basis (rowSet deg st r ts x₀) k
        (S r.topLeft ⟶ slotsObj S S' R ts ((S r.topRight ⊗ S r.rightSide) ⊗ S r.bottomRight) ⊗
          (S' r.bottomLeft ⊗ S' r.leftSide)),
      ∀ x : rowSet deg st r ts x₀,
        b x = rowVector S S' D B B' hR hS.mem r ts (x.1.labels x₀) := by
  classical
  exact (isResolution_rowVector D hS hR hst hcyc hinv r ts h x₀
    (Finset.univ.filter fun x => IsRowLabels deg st { r with topLeft := x.1 } ts (x.2.labels x₀))
    fun x => by simp).exists_basis r.topLeft (hS.isSimpleObject _).id_ne_zero
      (hS.exists_smul_id_eq _) (fun q hq => hS.eq_zero _ q hq) _
      fun y => by simp [mem_rowSet]

include hS hst hcyc hinv hR in
/-- **The trace of a composition**: if the rows are carried to combinations of rows, it is the
sum of the coefficients on the diagonal. -/
theorem trace_rightComp_rowVector (ts : List (G × J × J)) (h : IsRowCovered deg r γ S ts)
    (x₀ : RowSlot J I₀)
    (f : slotsObj S S' R ts ((S r.topRight ⊗ S r.rightSide) ⊗ S r.bottomRight) ⊗
        (S' r.bottomLeft ⊗ S' r.leftSide) ⟶
      slotsObj S S' R ts ((S r.topRight ⊗ S r.rightSide) ⊗ S r.bottomRight) ⊗
        (S' r.bottomLeft ⊗ S' r.leftSide))
    (K : RowIndex J I₀ ts.length → RowIndex J I₀ ts.length → k)
    (hK : ∀ x ∈ rowSet deg st r ts x₀,
      rowVector S S' D B B' hR hS.mem r ts (x.labels x₀) ≫ f =
        ∑ y ∈ rowSet deg st r ts x₀,
          K x y • rowVector S S' D B B' hR hS.mem r ts (y.labels x₀)) :
    LinearMap.trace k _ (Linear.rightComp k (S r.topLeft) f) =
      ∑ x ∈ rowSet deg st r ts x₀, K x x := by
  classical
  exact (isResolution_rowVector D hS hR hst hcyc hinv r ts h x₀
    (Finset.univ.filter fun x => IsRowLabels deg st { r with topLeft := x.1 } ts (x.2.labels x₀))
    fun x => by simp).trace_rightComp r.topLeft (hS.isSimpleObject _).id_ne_zero
      (hS.exists_smul_id_eq _) (fun q hq => hS.eq_zero _ q hq) _
      (fun y => by simp [mem_rowSet]) f K hK

end StateSum
