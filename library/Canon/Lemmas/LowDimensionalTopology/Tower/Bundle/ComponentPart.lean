/-
The part of a product over the components of a base in one piece of a list.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.BaseSides
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.ModelLabels

/-!
# The part of a product in one piece of a list

A set of labels is saturated if a simplex with one of its labels has only such labels, as are the
labels linked with one through simplices.  The flags over such a set make up whole components of
the base, the labels over them are a separated part of the simplices in the set, with the same
special cells.  In one linked set a component without a special cell is alone.

## Main definitions

* `LowDimensionalTopology.Tower.Bundle.FlagSurface.restrict`: the flags with an invariant property.
* `LowDimensionalTopology.Tower.Bundle.IsSaturated`, `linkedLabels`, `membersIn`.
* `LowDimensionalTopology.Tower.Bundle.ProductLabels.IsPartOf.partSurface`, `partLabels`.

## Main results

* `LowDimensionalTopology.Tower.Bundle.ProductLabels.IsSeparatedPart.partLabels`: the part is separated.
* `LowDimensionalTopology.Tower.Bundle.ProductLabels.IsSeparatedPart.card_component_part_le`: **it has
  few components**.
-/

open Set Function Relation

noncomputable section

namespace LowDimensionalTopology.Tower.Bundle

/-- An invariant property lifts what the steps link to the subtype. -/
theorem eqvGen_subtype {α : Type*} {p : α → Prop} {r : α → α → Prop}
    (h : ∀ a b, r a b → (p a ↔ p b)) {a b : α} (hab : EqvGen r a b) :
    (p a ↔ p b) ∧ ∀ (ha : p a) (hb : p b),
      EqvGen (fun x y : {c // p c} => r x.1 y.1) ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction hab with
  | rel a b e => exact ⟨h a b e, fun _ _ => .rel _ _ e⟩
  | refl a => exact ⟨Iff.rfl, fun _ _ => .refl _⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, fun ha hb => (ih.2 hb ha).symm _ _⟩
  | trans _ _ _ _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun ha hc => (ih.2 ha (ih.1.1 ha)).trans _ _ _ (ih'.2 _ hc)⟩

private theorem eqvGen_map {α β : Type*} {r : α → α → Prop} {r' : β → β → Prop} (f : α → β)
    (h : ∀ a b, r a b → r' (f a) (f b)) {a b : α} (hab : EqvGen r a b) :
    EqvGen r' (f a) (f b) :=
  Quot.eqvGen_exact (congrArg (Quot.map f fun a b e => h a b e) (Quot.eqvGen_sound hab))

namespace FlagSurface

variable {Φ : Type} (B : FlagSurface Φ) {p : Φ → Prop}

/-- A property of flags kept by the three involutions. -/
def IsInvariant (p : Φ → Prop) : Prop :=
  ∀ φ, (p (B.sv φ) ↔ p φ) ∧ (p (B.se φ) ↔ p φ) ∧ (p (B.sf φ) ↔ p φ)

/-- The flags with an invariant property. -/
def restrict (h : B.IsInvariant p) : FlagSurface {φ // p φ} where
  sv φ := ⟨B.sv φ, (h φ).1.2 φ.2⟩
  se φ := ⟨B.se φ, (h φ).2.1.2 φ.2⟩
  sf φ := ⟨B.sf φ, (h φ).2.2.2 φ.2⟩
  sv_sv φ := Subtype.ext (B.sv_sv φ)
  se_se φ := Subtype.ext (B.se_se φ)
  sf_sf φ := Subtype.ext (B.sf_sf φ)
  sv_ne φ e := B.sv_ne φ (congrArg Subtype.val e)
  se_ne φ e := B.se_ne φ (congrArg Subtype.val e)
  sv_sf φ := Subtype.ext (B.sv_sf φ)
  eq_of_cells φ ψ h₀ h₁ h₂ := Subtype.ext (B.eq_of_cells φ ψ
    (eqvGen_map Subtype.val (fun _ _ e => e.imp (congrArg Subtype.val) (congrArg Subtype.val)) h₀)
    (eqvGen_map Subtype.val (fun _ _ e => e.imp (congrArg Subtype.val) (congrArg Subtype.val)) h₁)
    (eqvGen_map Subtype.val (fun _ _ e => e.imp (congrArg Subtype.val) (congrArg Subtype.val)) h₂))

variable {B}

theorem IsInvariant.iff_of_componentOf (h : B.IsInvariant p) {φ ψ : Φ}
    (e : B.componentOf φ = B.componentOf ψ) : p φ ↔ p ψ := by
  refine (eqvGen_subtype (fun a b g => ?_)
    (Quotient.exact e : EqvGen (fun a b => b = B.sv a ∨ b = B.se a ∨ b = B.sf a) φ ψ)).1
  rcases g with rfl | rfl | rfl
  exacts [(h a).1.symm, (h a).2.1.symm, (h a).2.2.symm]

theorem cellOf_restrict (h : B.IsInvariant p) {k : Fin 3} {φ ψ : {φ // p φ}} :
    (B.restrict h).cellOf k φ = (B.restrict h).cellOf k ψ ↔ B.cellOf k φ.1 = B.cellOf k ψ.1 := by
  rw [(B.restrict h).cellOf_eq_iff, B.cellOf_eq_iff]
  constructor
  · refine eqvGen_map Subtype.val fun a b e => ?_
    rcases e with ⟨hk, rfl⟩ | ⟨hk, rfl⟩ | ⟨hk, rfl⟩
    exacts [.inl ⟨hk, rfl⟩, .inr (.inl ⟨hk, rfl⟩), .inr (.inr ⟨hk, rfl⟩)]
  · intro e
    refine ((eqvGen_subtype (fun a b g => ?_) e).2 φ.2 ψ.2).mono fun a b g => ?_
    · rcases g with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
      exacts [(h a).1.symm, (h a).2.1.symm, (h a).2.2.symm]
    · rcases g with ⟨hk, g⟩ | ⟨hk, g⟩ | ⟨hk, g⟩
      exacts [.inl ⟨hk, Subtype.ext g⟩, .inr (.inl ⟨hk, Subtype.ext g⟩),
        .inr (.inr ⟨hk, Subtype.ext g⟩)]

theorem componentOf_restrict (h : B.IsInvariant p) {φ ψ : {φ // p φ}} :
    (B.restrict h).componentOf φ = (B.restrict h).componentOf ψ ↔
      B.componentOf φ.1 = B.componentOf ψ.1 := by
  refine ⟨fun e => Quotient.sound (eqvGen_map Subtype.val (fun a b g => ?_) (Quotient.exact e)),
    fun e => Quotient.sound ?_⟩
  · exact g.imp (congrArg Subtype.val) fun g =>
      g.imp (congrArg Subtype.val) (congrArg Subtype.val)
  · refine ((eqvGen_subtype (fun a b g => ?_) (Quotient.exact e)).2 φ.2 ψ.2).mono fun a b g => ?_
    · rcases g with rfl | rfl | rfl
      exacts [(h a).1.symm, (h a).2.1.symm, (h a).2.2.symm]
    · exact g.imp Subtype.ext fun g => g.imp Subtype.ext Subtype.ext

/-- Cells of flags with an invariant property are those over flags with it. -/
theorem card_cell_restrict (h : B.IsInvariant p) (k : Fin 3) :
    Nat.card ((B.restrict h).Cell k) = (B.cellOf k '' {φ | p φ}).ncard := by
  let f : (B.restrict h).Cell k → B.Cell k :=
    Quotient.lift (fun φ => B.cellOf k φ.1) fun a b e =>
      (cellOf_restrict h).1 (Quotient.sound e)
  have hinj : Injective f := fun a b => by
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    exact fun e => (cellOf_restrict h).2 e
  have hr : range f = B.cellOf k '' {φ | p φ} := by
    refine Set.ext fun c => ⟨?_, ?_⟩
    · rintro ⟨a, rfl⟩
      induction a using Quotient.inductionOn
      exact ⟨_, Subtype.prop _, rfl⟩
    · rintro ⟨φ, hφ, rfl⟩
      exact ⟨(B.restrict h).cellOf k ⟨φ, hφ⟩, rfl⟩
  rw [← hr, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.ofInjective f hinj)

end FlagSurface

/-- With one label of the set a simplex has only labels of it. -/
def IsSaturated (Ml : List (List ℕ)) (U : Set ℕ) : Prop :=
  ∀ m ∈ Ml, ∀ i ∈ m, ∀ j ∈ m, i ∈ U → j ∈ U

/-- The labels linked with one through simplices. -/
def linkedLabels (Ml : List (List ℕ)) (i₀ : ℕ) : Set ℕ :=
  {i | EqvGen (fun a b => ∃ m ∈ Ml, a ∈ m ∧ b ∈ m) i₀ i}

theorem isSaturated_linkedLabels (Ml : List (List ℕ)) (i₀ : ℕ) :
    IsSaturated Ml (linkedLabels Ml i₀) :=
  fun m hm _ hi j hj h => .trans _ _ _ h (.rel _ j ⟨m, hm, hi, hj⟩)

/-- A saturated set with one linked label has all of them. -/
theorem IsSaturated.linkedLabels_subset {Ml : List (List ℕ)} {U : Set ℕ} (hU : IsSaturated Ml U)
    {i₀ i : ℕ} (hi : i ∈ linkedLabels Ml i₀) (hiU : i ∈ U) : linkedLabels Ml i₀ ⊆ U := by
  have hiff : ∀ {a b}, EqvGen (fun a b => ∃ m ∈ Ml, a ∈ m ∧ b ∈ m) a b → (a ∈ U ↔ b ∈ U) :=
    fun h => (eqvGen_subtype (p := (· ∈ U)) (fun a b ⟨m, hm, ha, hb⟩ =>
      ⟨hU m hm a ha b hb, hU m hm b hb a ha⟩) h).1
  exact fun j hj => (hiff hj).1 ((hiff hi).2 hiU)

open Classical in
/-- The simplices with a label of the set. -/
def membersIn (Ml : List (List ℕ)) (U : Set ℕ) : List (List ℕ) :=
  Ml.filter fun m => decide (∃ i ∈ m, i ∈ U)

theorem mem_membersIn {Ml : List (List ℕ)} {U : Set ℕ} {m : List ℕ} :
    m ∈ membersIn Ml U ↔ m ∈ Ml ∧ ∃ i ∈ m, i ∈ U := by
  classical
  simp [membersIn]

namespace ProductLabels

variable {Φ : Type} {B : FlagSurface Φ} {n : ℕ} {L : ProductLabels B n} {Ml : List (List ℕ)}
  {U : Set ℕ}

variable (L U) in
/-- The flag lies over labels of the set. -/
def IsOver (φ : Φ) : Prop :=
  (L.lab φ 2 none : ℕ) ∈ U

/-- All labels of a flag are in a saturated set or none. -/
theorem IsPartOf.lab_mem_iff (hL : L.IsPartOf Ml) (hU : IsSaturated Ml U) (φ : Φ) (k : Fin 3)
    (l : Level) : (L.lab φ k l : ℕ) ∈ U ↔ L.IsOver U φ := by
  obtain ⟨m, hm, hmem⟩ := hL.chain_mem φ [(k, l), (2, none)] <| by
    simp [IsBelow]; omega
  have h₁ := hmem (k, l) (by simp)
  have h₂ := hmem (2, none) (by simp)
  exact ⟨hU m hm _ h₁ _ h₂, hU m hm _ h₂ _ h₁⟩

theorem IsPartOf.isInvariant_isOver (hL : L.IsPartOf Ml) (hU : IsSaturated Ml U) :
    B.IsInvariant (L.IsOver U) := fun φ => by
  refine ⟨?_, ?_, ?_⟩
  · rw [IsOver, IsOver, L.lab_sv φ 2 (by decide)]
  · rw [IsOver, IsOver, L.lab_se φ 2 (by decide)]
  · rw [← hL.lab_mem_iff hU (B.sf φ) 0 none, ← hL.lab_mem_iff hU φ 0 none,
      L.lab_sf φ 0 (by decide)]
    simp [flipLevel]

/-- The base over a saturated set of labels. -/
abbrev IsPartOf.partSurface (hL : L.IsPartOf Ml) (hU : IsSaturated Ml U) :
    FlagSurface {φ // L.IsOver U φ} :=
  B.restrict (hL.isInvariant_isOver hU)

/-- The labels over it. -/
def IsPartOf.partLabels (hL : L.IsPartOf Ml) (hU : IsSaturated Ml U) :
    ProductLabels (hL.partSurface hU) n where
  lab φ := L.lab φ.1
  twist φ := L.twist φ.1
  lab_sv φ := L.lab_sv φ.1
  lab_se φ := L.lab_se φ.1
  lab_sf φ := L.lab_sf φ.1
  lab_injective φ := L.lab_injective φ.1

/-- A label of the product is of the part if it is in the set. -/
theorem IsPartOf.mem_range_part (hL : L.IsPartOf Ml) (hU : IsSaturated Ml U) {i : Fin n} :
    i ∈ (hL.partLabels hU).range ↔ i ∈ L.range ∧ (i : ℕ) ∈ U := by
  constructor
  · rintro ⟨φ, k, l, rfl⟩
    exact ⟨⟨φ.1, k, l, rfl⟩, (hL.lab_mem_iff hU φ.1 k l).2 φ.2⟩
  · rintro ⟨⟨φ, k, l, rfl⟩, hi⟩
    exact ⟨⟨φ, (hL.lab_mem_iff hU φ k l).1 hi⟩, k, l, rfl⟩

/-- A simplex of the part reaches outside as it does outside the whole product. -/
theorem IsPartOf.outside_part_iff (hL : L.IsPartOf Ml) (hU : IsSaturated Ml U) {m : List ℕ}
    (hm : m ∈ membersIn Ml U) :
    (∃ j ∈ m, ∀ i ∈ (hL.partLabels hU).range, (i : ℕ) ≠ j) ↔
      ∃ j ∈ m, ∀ i ∈ L.range, (i : ℕ) ≠ j := by
  obtain ⟨hm, j₀, hj₀, hjU⟩ := mem_membersIn.1 hm
  exact exists_congr fun j => and_congr_right fun hj =>
    ⟨fun h i hi e => h i ((hL.mem_range_part hU).2 ⟨hi, e ▸ hU m hm j₀ hj₀ j hj hjU⟩) e,
      fun h i hi => h i ((hL.mem_range_part hU).1 hi).1⟩

/-- The special cells of the part are the special cells over the set. -/
theorem IsPartOf.isSpecial_part (hL : L.IsPartOf Ml) (hU : IsSaturated Ml U) {k : Fin 3}
    {φ : {φ // L.IsOver U φ}} :
    (hL.partLabels hU).IsSpecial (membersIn Ml U) k φ ↔ L.IsSpecial Ml k φ.1 := by
  constructor
  · rintro ⟨m, hm, hout, hl⟩
    exact ⟨m, (mem_membersIn.1 hm).1, (hL.outside_part_iff hU hm).1 hout, hl⟩
  · rintro ⟨m, hm, hout, l, hl⟩
    have hm' : m ∈ membersIn Ml U := mem_membersIn.2 ⟨hm, _, hl, (hL.lab_mem_iff hU _ k l).2 φ.2⟩
    exact ⟨m, hm', (hL.outside_part_iff hU hm').2 hout, l, hl⟩

/-- **The part over a saturated set is separated.** -/
theorem IsSeparatedPart.partLabels (hL : L.IsSeparatedPart Ml) (hU : IsSaturated Ml U) :
    (hL.toIsPartOf.partLabels hU).IsSeparatedPart (membersIn Ml U) where
  chain_mem φ c hc := by
    rcases c with _ | ⟨p, c⟩
    · obtain ⟨m, hm, hmem⟩ := hL.chain_mem φ.1 [(2, none)] (by simp)
      exact ⟨m, mem_membersIn.2 ⟨hm, _, hmem (2, none) (by simp), φ.2⟩, by simp⟩
    · obtain ⟨m, hm, hmem⟩ := hL.chain_mem φ.1 (p :: c) hc
      exact ⟨m, mem_membersIn.2 ⟨hm, _, hmem p (by simp), (hL.lab_mem_iff hU _ _ _).2 φ.2⟩, hmem⟩
  mem_chain m hm := by
    rintro ⟨i, hi, him⟩
    obtain ⟨hm, j₀, hj₀, hjU⟩ := mem_membersIn.1 hm
    obtain ⟨φ, c, hc, hs⟩ := hL.mem_chain m hm ⟨i, (hL.mem_range_part hU).1 hi |>.1, him⟩
    have hset : {i | i ∈ (hL.toIsPartOf.partLabels hU).range ∧ (i : ℕ) ∈ m} =
        {i | i ∈ L.range ∧ (i : ℕ) ∈ m} := Set.ext fun a =>
      ⟨fun h => ⟨((hL.mem_range_part hU).1 h.1).1, h.2⟩,
        fun h => ⟨(hL.mem_range_part hU).2 ⟨h.1, hU m hm j₀ hj₀ _ h.2 hjU⟩, h.2⟩⟩
    have hi' : i ∈ {i | i ∈ c.map fun p => L.lab φ p.1 p.2} :=
      hs ▸ ⟨((hL.mem_range_part hU).1 hi).1, him⟩
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hi'
    exact ⟨⟨φ, (hL.lab_mem_iff hU φ q.1 q.2).1 ((hL.mem_range_part hU).1 hi).2⟩, c, hc,
      hset.trans hs⟩
  kind_eq φ ψ := hL.kind_eq φ.1 ψ.1
  cell_eq φ ψ k l l' e := (hL.cell_eq φ.1 ψ.1 k l l' e).imp (FlagSurface.cellOf_restrict _).2
    fun h => ⟨(hL.isSpecial_part hU).2 h.1, (hL.isSpecial_part hU).2 h.2⟩
  level_eq φ ψ := hL.level_eq φ.1 ψ.1
  special_ne φ k h := hL.special_ne φ.1 k ((hL.isSpecial_part hU).1 h)
  corners φ ψ h₀ h₂ := (hL.corners φ.1 ψ.1 ((FlagSurface.cellOf_restrict _).1 h₀)
    ((FlagSurface.cellOf_restrict _).1 h₂)).imp Subtype.ext Subtype.ext
  edge_eq φ ψ l l' e := (FlagSurface.cellOf_restrict _).2 (hL.edge_eq φ.1 ψ.1 l l' e)
  vertex_eq φ ψ k l l' hk e h := (FlagSurface.cellOf_restrict _).2
    (hL.vertex_eq φ.1 ψ.1 k l l' hk e ((FlagSurface.cellOf_restrict _).1 h))

/-- Special cells of the part are on the boundary if those of the product are. -/
theorem IsPartOf.special_part_boundary (hL : L.IsPartOf Ml) (hU : IsSaturated Ml U)
    (hspecial : ∀ φ k, L.IsSpecial Ml k φ →
      ∃ ψ, B.cellOf k ψ = B.cellOf k φ ∧ B.sf ψ = ψ)
    (φ : {φ // L.IsOver U φ}) (k : Fin 3)
    (h : (hL.partLabels hU).IsSpecial (membersIn Ml U) k φ) :
    ∃ ψ, (hL.partSurface hU).cellOf k ψ = (hL.partSurface hU).cellOf k φ ∧
      (hL.partSurface hU).sf ψ = ψ := by
  obtain ⟨ψ, hψ, hs⟩ := hspecial φ.1 k ((hL.isSpecial_part hU).1 h)
  exact ⟨⟨ψ, ((hL.isInvariant_isOver hU).iff_of_componentOf
    (FlagSurface.componentOf_eq hψ)).2 φ.2⟩, (FlagSurface.cellOf_restrict _).2 hψ, Subtype.ext hs⟩

variable [Finite Φ]

/-- The part has no more special flags. -/
theorem IsPartOf.ncard_special_part_le (hL : L.IsPartOf Ml) (hU : IsSaturated Ml U) :
    {φ | ∃ k, (hL.partLabels hU).IsSpecial (membersIn Ml U) k φ}.ncard ≤
      {φ | ∃ k, L.IsSpecial Ml k φ}.ncard :=
  ncard_le_ncard_of_injOn Subtype.val
    (fun _ ⟨k, hk⟩ => ⟨k, (hL.isSpecial_part hU).1 hk⟩) Subtype.val_injective.injOn

/-- **The part over linked labels has few components**: one without a special cell is alone. -/
theorem IsSeparatedPart.card_component_part_le (hL : L.IsSeparatedPart Ml) {i₀ : ℕ} :
    Nat.card (hL.toIsPartOf.partSurface (isSaturated_linkedLabels Ml i₀)).Component ≤
      {φ | ∃ k, L.IsSpecial Ml k φ}.ncard + 1 := by
  classical
  set hU := isSaturated_linkedLabels Ml i₀
  set B' := hL.toIsPartOf.partSurface hU
  by_cases hall : ∀ φ, ∃ ψ, B'.componentOf ψ = B'.componentOf φ ∧
      ∃ k, L.IsSpecial Ml k ψ.1
  · calc Nat.card B'.Component = (univ : Set B'.Component).ncard := (ncard_univ _).symm
      _ ≤ (B'.componentOf '' {ψ | ∃ k, L.IsSpecial Ml k ψ.1}).ncard :=
          ncard_le_ncard (fun C _ => by
            obtain ⟨φ, rfl⟩ := Quotient.mk_surjective C
            obtain ⟨ψ, hψ, hk⟩ := hall φ
            exact ⟨ψ, hk, hψ⟩) (toFinite _)
      _ ≤ {ψ : {φ // L.IsOver _ φ} | ∃ k, L.IsSpecial Ml k ψ.1}.ncard :=
          ncard_image_le (toFinite _)
      _ ≤ {φ | ∃ k, L.IsSpecial Ml k φ}.ncard :=
          ncard_le_ncard_of_injOn Subtype.val (fun _ h => h) Subtype.val_injective.injOn
      _ ≤ _ := Nat.le_succ _
  push Not at hall
  obtain ⟨φ₀, hφ₀⟩ := hall
  have hno : ∀ ψ, B.componentOf ψ = B.componentOf φ₀.1 → ∀ k, ¬ L.IsSpecial Ml k ψ := fun ψ h =>
    hφ₀ ⟨ψ, ((hL.toIsPartOf.isInvariant_isOver hU).iff_of_componentOf h).2 φ₀.2⟩
      ((FlagSurface.componentOf_restrict _).2 h)
  -- the labels over the component are saturated
  set U' : Set ℕ := {i | ∃ ψ k l, B.componentOf ψ = B.componentOf φ₀.1 ∧
    (L.lab ψ k l : ℕ) = i}
  have hU' : IsSaturated Ml U' := by
    rintro m hm i hi j hj ⟨ψ, k, l, hψ, rfl⟩
    have hin : ∃ a ∈ L.range, (a : ℕ) = j := by
      by_contra g
      push Not at g
      exact hno ψ hψ k ⟨m, hm, ⟨j, hj, g⟩, l, hi⟩
    obtain ⟨a, ha, rfl⟩ := hin
    obtain ⟨φ, c, -, hs⟩ := hL.mem_chain m hm ⟨_, ⟨ψ, k, l, rfl⟩, hi⟩
    have h₁ : L.lab ψ k l ∈ {i | i ∈ c.map fun p => L.lab φ p.1 p.2} :=
      hs ▸ ⟨⟨ψ, k, l, rfl⟩, hi⟩
    have h₂ : a ∈ {i | i ∈ c.map fun p => L.lab φ p.1 p.2} := hs ▸ ⟨ha, hj⟩
    obtain ⟨q, -, hq⟩ := List.mem_map.1 h₁
    obtain ⟨q', -, rfl⟩ := List.mem_map.1 h₂
    obtain ⟨rfl, hcell⟩ := hL.cell_eq_or hq.symm
    refine ⟨φ, q'.1, q'.2, ?_, rfl⟩
    rcases hcell with hcell | ⟨-, hsp, -⟩
    · exact (FlagSurface.componentOf_eq hcell).symm.trans hψ
    · exact absurd hsp (hno ψ hψ 0)
  have hsub := hU'.linkedLabels_subset φ₀.2 ⟨φ₀.1, 2, none, rfl, rfl⟩
  have hone : Subsingleton B'.Component := ⟨fun C D => by
    suffices ∀ φ, B'.componentOf φ = B'.componentOf φ₀ by
      obtain ⟨φ, rfl⟩ := Quotient.mk_surjective C
      obtain ⟨ψ, rfl⟩ := Quotient.mk_surjective D
      exact (this φ).trans (this ψ).symm
    intro φ
    obtain ⟨ψ, k, l, hψ, e⟩ := hsub φ.2
    obtain ⟨rfl, hcell⟩ := hL.cell_eq_or (Fin.ext e)
    refine (FlagSurface.componentOf_restrict _).2 ?_
    rcases hcell with hcell | ⟨-, hsp, -⟩
    · exact (FlagSurface.componentOf_eq hcell).symm.trans hψ
    · exact absurd hsp (hno ψ hψ 0)⟩
  exact Finite.card_le_one_iff_subsingleton.2 hone |>.trans (Nat.le_add_left _ _)

end ProductLabels

end LowDimensionalTopology.Tower.Bundle
