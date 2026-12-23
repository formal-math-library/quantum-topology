/-
Sheets of a lifted naming and flags of the lifted summand.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.Returning
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.SummandLift

/-!
# Sheets and flags of the summand

An odd region of the lift of a naming lies over one flag of the lifted summand.  A sheet is what
lies over one component of these flags: the steps of regions go to the changes of flags, and
straight ahead the flag stays.

## Main definitions

* `LowDimensionalTopology.Tower.Carried.IsOver`: a region over a flag of the summand.

## Main results

* `LowDimensionalTopology.Tower.Carried.sheet_iff_wall`: **the sheets are the components of the summand**.
* `LowDimensionalTopology.Tower.Carried.exists_point_over`: every flag has a named point over it.
-/

open Equiv NormalSurface TetrahedralGluing FlagSurface NormalSurfaces NormalSurfaces.Haken

namespace LowDimensionalTopology.Tower.Carried

section Column

variable {τ : Type} {g : TetrahedralGluing τ} {x y : τ × Fin 10 → ℕ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} {N : Naming g hx}
  (hy : N.IsSummand y)
include hy

/-- An odd region of a column lies over the flag of its number. -/
theorem summandFlag_columnRegion (C : Column τ) {k i : ℕ} (hk : k < edgeCount x C.edge)
    (hi : i < edgeCount y C.edge)
    (hh : (N.columnRegion C k hk (2 * i + 1)).2 / 2 <
      edgeCount y (N.columnRegion C k hk (2 * i + 1)).1.edge) :
    Naming.summandFlag (N.columnRegion C k hk (2 * i + 1)).1
        (N.columnRegion C k hk (2 * i + 1)).2 hh =
      flagAt y C.edge C.face C.face_ne_fst C.face_ne_snd i hi := by
  have hT : N.columnTotal C = edgeCount y C.edge :=
    hy.count_names 2 C.edge C.face C.face_ne_fst C.face_ne_snd
  unfold Naming.summandFlag
  by_cases hc : k < arcSum x (C.edge.1.1, C.face) C.edge.1.2.1
  · have e := flagAt_of_lt (x := x) C.edge C.face C.face_ne_fst C.face_ne_snd k hk hc
    refine Naming.flagAt_congr ((congrArg CellFlag.edge e).trans rfl)
      ((congrArg CellFlag.face e).trans rfl) ?_
    simp only [Naming.columnRegion, if_pos hc]
    omega
  · obtain ⟨_, e⟩ := flagAt_of_not_lt (x := x) C.edge C.face C.face_ne_fst C.face_ne_snd k hk hc
    refine Eq.trans ?_ (flagAt_reverse C.edge C.face C.face_ne_fst C.face_ne_snd i hi)
    refine Naming.flagAt_congr ((congrArg CellFlag.edge e).trans rfl)
      ((congrArg CellFlag.face e).trans rfl) ?_
    simp only [Naming.columnRegion, if_neg hc, hT]
    unfold oppositeIndex
    omega

/-- Straight ahead the flag stays. -/
theorem summandFlag_upperRegion {φ : CellFlag x} {c : ℕ} (ht : N.IsTrace φ (2 * c))
    (h₁ : (2 * c + 1) / 2 < edgeCount y φ.edge)
    (h₂ : (N.upperRegion φ c (N.index_add_one_lt ht)).2 / 2 <
      edgeCount y (N.upperRegion φ c (N.index_add_one_lt ht)).1.edge) :
    Naming.summandFlag (N.upperRegion φ c (N.index_add_one_lt ht)).1
        (N.upperRegion φ c (N.index_add_one_lt ht)).2 h₂ =
      Naming.summandFlag φ (2 * c + 1) h₁ := by
  have hc : c < edgeCount y φ.edge := by omega
  have hT : N.total φ = edgeCount y φ.edge := hy.total_eq φ
  have e : N.upperRegion φ c (N.index_add_one_lt ht) =
      N.columnRegion (flagColumn φ) (φ.index + 1) (N.index_add_one_lt ht) (2 * c + 1) := by
    refine Prod.ext rfl ?_
    show (if φ.index + 1 < arcSum x (φ.tetrahedron, φ.face) φ.corner then 2 * c + 1 else _) =
      if φ.index + 1 < arcSum x (φ.tetrahedron, φ.face) φ.corner then 2 * c + 1 else
        2 * N.total φ - (2 * c + 1)
    split_ifs <;> omega
  generalize hq : N.upperRegion φ c (N.index_add_one_lt ht) = q at h₂ e
  subst e
  rw [summandFlag_columnRegion hy (flagColumn φ) _ hc h₂]
  exact Naming.flagAt_congr rfl rfl (by omega)

/-- At every number below the total some point has it. -/
theorem exists_point_region (C : Column τ) {i : ℕ} (hi : i < edgeCount y C.edge) :
    ∃ (k : ℕ) (hk : k < edgeCount x C.edge),
      let q := N.columnRegion C k hk (2 * i + 1)
      Odd q.2 ∧ N.IsRegion q.1 q.2 ∧ flagHeight N.point q.1 = q.2 := by
  have hT : i < Nat.count (fun j => N.columnNames C 2 j = true) (edgeCount x C.edge) :=
    lt_of_lt_of_eq hi (hy.count_names 2 C.edge C.face C.face_ne_fst C.face_ne_snd).symm
  obtain ⟨k, hk, hkn, hkc⟩ := exists_count_eq hT
  have hs : stackHeight (N.columnNames C 2) k = 2 * i + 1 := by
    rw [stackHeight, Nat.count_succ, hkc, if_pos hkn]
    omega
  have hp : flagHeight N.point (N.columnRegion C k hk (2 * i + 1)).1 =
      (N.columnRegion C k hk (2 * i + 1)).2 := hs ▸ (N.flagHeight_flagAt C 2 hk).1
  refine ⟨k, hk, ?_, hp ▸ N.isRegion_flagHeight 2 _, hp⟩
  have h := N.stackHeight_le C 2 hk
  rw [hs] at h
  simp only [Naming.columnRegion, Nat.odd_iff]
  split_ifs <;> omega

omit hy in
/-- The odd sides of an even trace and its twin are straight ahead of each other. -/
theorem traceSide_twin_even {φ : CellFlag x} {c : ℕ} (ht : N.IsTrace φ (2 * c)) :
    traceSide (φ, 2 * c) true = (φ, 2 * c + 1) ∧
      traceSide (N.twin (φ, 2 * c)) true = N.upperRegion φ c (N.index_add_one_lt ht) := by
  refine ⟨by simp [traceSide], ?_⟩
  rw [N.twin_even ht]
  unfold Naming.upperRegion Naming.upperTwin traceSide
  refine Prod.ext rfl ?_
  dsimp only
  split_ifs with h₁ h₂ h₃ <;> simp only [decide_eq_true_eq] at * <;> omega

/-- A step of regions goes to a change of the flag. -/
theorem flagSetoid_of_step (hgy : ∀ f b, arcSum y f b = arcSum y (g.partner f) (g.vertexMap f b))
    {a b : CellFlag x × ℕ} (hab : N.EndStep a b ∨ N.SideStep a b ∨ N.SheetStep a b)
    (ho : Odd a.2) (h₁ : a.2 / 2 < edgeCount y a.1.edge) (h₂ : b.2 / 2 < edgeCount y b.1.edge) :
    flagSetoid (endPerm y) (sidePerm y) (g.sheetPerm hgy) (Naming.summandFlag a.1 a.2 h₁)
      (Naming.summandFlag b.1 b.2 h₂) := by
  obtain ⟨φ, v⟩ := a
  rcases hab with ⟨hs, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  · rw [Naming.summandFlag_endFlip hy hs ho h₁ h₂, ← endPerm_apply]
    exact flagSetoid_apply₀ (endPerm y) _ _ _
  · rw [Naming.summandFlag_sideFlip hy ho h₁ h₂, ← sidePerm_apply]
    exact flagSetoid_apply₁ _ (sidePerm y) _ _
  · rw [Naming.summandFlag_sheetFlip hgy h₁ h₂, ← sheetPerm_apply]
    exact flagSetoid_apply₂ _ _ (g.sheetPerm hgy) _

end Column

variable {τ G : Type} [Group G] {g : TetrahedralGluing τ} {κ : τ × Fin 4 → G}
  {x y : τ × Fin 10 → ℕ} {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)}
  {hgy : ∀ f b, arcSum y f b = arcSum y (g.partner f) (g.vertexMap f b)}
  {N : Naming g hx} {hκ : ∀ f, κ f * κ (g.partner f) = 1}
  {a b : Site G x} {ψ ψ' : CellFlag (liftCoordinates G y)}

variable (N hκ) in
/-- An odd region over a flag of the lifted summand. -/
def IsOver (a : Site G x) (ψ : CellFlag (liftCoordinates G y)) : Prop :=
  Odd a.2 ∧ (N.lift hκ).IsRegion a.1 a.2 ∧
    ∃ h : a.2 / 2 < edgeCount (liftCoordinates G y) a.1.edge, Naming.summandFlag a.1 a.2 h = ψ

variable (hy : N.IsSummand y)
include hy

/-- Every odd region lies over a flag. -/
theorem exists_over_region (ha : (N.lift hκ).IsRegion a.1 a.2) (ho : Odd a.2) :
    ∃ ψ : CellFlag (liftCoordinates G y), IsOver N hκ a ψ :=
  ⟨_, ho, ha, (Naming.IsSummand.lift hκ hy).half_lt ha ho, rfl⟩

/-- **Every flag has a named point over it.** -/
theorem exists_point_over (ψ : CellFlag (liftCoordinates G y)) :
    ∃ a : Site G x, IsOver N hκ a ψ ∧ a.2 = flagHeight (N.lift hκ).point a.1 := by
  obtain ⟨k, hk, ho, hr, hp⟩ := exists_point_region (Naming.IsSummand.lift hκ hy)
    (flagColumn (x := liftCoordinates G y) ψ) ψ.index_lt_edgeCount
  refine ⟨_, ⟨ho, hr, (Naming.IsSummand.lift hκ hy).half_lt hr ho, ?_⟩, hp.symm⟩
  exact (summandFlag_columnRegion (Naming.IsSummand.lift hκ hy) _ hk ψ.index_lt_edgeCount _).trans
    ψ.flagAt_edge

/-- **Regions over one flag are in one sheet.** -/
theorem IsOver.sheet (ha : IsOver N hκ a ψ) (hb : IsOver N hκ b ψ) : sheetSetoid N hκ a b := by
  obtain ⟨hoa, hra, _, ea⟩ := ha
  obtain ⟨hob, hrb, _, eb⟩ := hb
  refine Quotient.exact (Naming.eq_of_summandFlag_eq (Naming.IsSummand.lift hκ hy)
    (fun φ v => Quotient.mk (sheetSetoid N hκ) (φ, v)) (fun φ c ht => Quotient.sound ?_) hra hrb
    hoa hob (ea.trans eb.symm))
  have h := sheet_twin (N := N) (hκ := hκ) (p := (φ, 2 * c)) ht
  rwa [(traceSide_twin_even ht).1, (traceSide_twin_even ht).2] at h

/-- A patch lies over one component. -/
theorem wall_of_patch (hab : (N.lift hκ).patchSetoid a b) (ha : IsOver N hκ a ψ)
    (hb : IsOver N hκ b ψ') : wallSetoid hgy hκ ψ ψ' := by
  have hy' := Naming.IsSummand.lift hκ hy
  induction hab generalizing ψ ψ' with
  | refl a =>
    obtain ⟨-, -, _, rfl⟩ := ha
    obtain ⟨-, -, _, rfl⟩ := hb
    exact Setoid.refl' _ _
  | symm a b _ ih => exact Setoid.symm' _ (ih hb ha)
  | trans a b c hab _ ih ih' =>
    obtain ⟨χ, hχ⟩ := exists_over_region hy (((N.lift hκ).isRegion_iff_of_patch hab).1 ha.2.1)
      (((N.lift hκ).odd_iff_of_patch hab).1 ha.1)
    exact Setoid.trans' _ (ih ha hχ) (ih' hχ hb)
  | rel a b hab =>
    obtain ⟨ho, -, h₁, rfl⟩ := ha
    obtain ⟨-, -, h₂, rfl⟩ := hb
    exact flagSetoid_of_step hy' (lift_matching hκ hgy) hab ho h₁ h₂

/-- A sheet lies over one component. -/
theorem wall_of_sheet (hab : sheetSetoid N hκ a b) (ha : IsOver N hκ a ψ)
    (hb : IsOver N hκ b ψ') : wallSetoid hgy hκ ψ ψ' := by
  suffices H : ((N.lift hκ).IsRegion a.1 a.2 ↔ (N.lift hκ).IsRegion b.1 b.2) ∧
      ∀ ψ ψ', IsOver N hκ a ψ → IsOver N hκ b ψ' → wallSetoid hgy hκ ψ ψ' from H.2 _ _ ha hb
  clear ha hb
  induction hab with
  | refl a =>
    exact ⟨Iff.rfl, fun ψ ψ' ha hb => wall_of_patch hy (Setoid.refl' _ a) ha hb⟩
  | symm a b _ ih => exact ⟨ih.1.symm, fun ψ ψ' ha hb => Setoid.symm' _ (ih.2 ψ' ψ hb ha)⟩
  | trans a b c hab _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, fun ψ ψ' ha hb => ?_⟩
    obtain ⟨χ, hχ⟩ := exists_over_region hy (ih.1.1 ha.2.1) ((odd_iff_of_sheet hab).1 ha.1)
    exact Setoid.trans' _ (ih.2 ψ χ ha hχ) (ih'.2 χ ψ' hχ hb)
  | rel a b hab =>
    rcases hab with hab | ⟨q, hq, rfl, rfl⟩
    · exact ⟨(N.lift hκ).isRegion_iff_of_patch hab, fun _ _ => wall_of_patch hy hab⟩
    have hy' := Naming.IsSummand.lift hκ hy
    refine ⟨iff_of_true ((N.lift hκ).isRegion_traceSide hq true)
      ((N.lift hκ).isRegion_traceSide ((N.lift hκ).isTrace_twin hq) true), ?_⟩
    -- one flag straight ahead from an even trace
    have even : ∀ {φ : CellFlag (liftCoordinates G x)} {c : ℕ},
        (N.lift hκ).IsTrace φ (2 * c) → ∀ ψ ψ' : CellFlag (liftCoordinates G y),
          IsOver N hκ (traceSide (φ, 2 * c) true) ψ →
          IsOver N hκ (traceSide ((N.lift hκ).twin (φ, 2 * c)) true) ψ' → ψ = ψ' := by
      intro φ c ht ψ ψ' ha hb
      obtain ⟨e₁, e₂⟩ := traceSide_twin_even ht
      rw [e₁] at ha
      rw [e₂] at hb
      obtain ⟨-, -, h₁, rfl⟩ := ha
      obtain ⟨-, -, h₂, rfl⟩ := hb
      exact (summandFlag_upperRegion hy' ht h₁ h₂).symm
    intro ψ ψ' ha hb
    obtain ⟨φ, v⟩ := q
    obtain ⟨c, rfl | rfl⟩ := v.even_or_odd'
    · rw [even hq ψ ψ' ha hb]
    · have hq' := (N.lift hκ).isTrace_twin hq
      have e := (N.lift hκ).twin_twin hq
      rw [(N.lift hκ).twin_odd] at hb hq' e
      rw [← e] at ha
      rw [even hq' ψ' ψ hb ha]

/-- **The sheets are the components of the lifted summand.** -/
theorem sheet_iff_wall (ha : IsOver N hκ a ψ) (hb : IsOver N hκ b ψ') :
    sheetSetoid N hκ a b ↔ wallSetoid hgy hκ ψ ψ' := by
  refine ⟨fun h => wall_of_sheet hy h ha hb, fun h => ?_⟩
  have hy' := Naming.IsSummand.lift hκ hy
  choose rep hrep _ using exists_point_over (N := N) (hκ := hκ) hy
  have step : ∀ {χ χ' : CellFlag (liftCoordinates G y)} {c d : Site G x}, IsOver N hκ c χ →
      IsOver N hκ d χ' → (N.lift hκ).patchSetoid c d →
      sheetSetoid N hκ (rep χ) (rep χ') := fun hc hd hcd =>
    Setoid.trans' _ ((hrep _).sheet hy hc)
      (Setoid.trans' _ (sheet_of_patch hcd) (hd.sheet hy (hrep _)))
  have key : sheetSetoid N hκ (rep ψ) (rep ψ') :=
    flagSetoid_le (r := (sheetSetoid N hκ).comap rep)
      (fun χ => by
        obtain ⟨φ, hh, ho, e⟩ := Naming.exists_summandFlag_piece hy' χ
        have hs : Naming.Surrounds φ (N.lift hκ).piece (N.lift hκ).arc
            (flagHeight (N.lift hκ).piece φ) :=
          ⟨min_le_left _ _, le_max_left _ _⟩
        have hstep : (N.lift hκ).EndStep (φ, flagHeight (N.lift hκ).piece φ)
            (φ.endFlip, flagHeight (N.lift hκ).piece φ) := ⟨hs, rfl⟩
        have hreg := Naming.isRegion_of_endStep hstep
        rw [Setoid.comap_rel]
        refine step (c := (φ, flagHeight (N.lift hκ).piece φ)) ⟨ho, hreg.1, hh, e⟩
          ⟨ho, hreg.2, hy'.half_lt hreg.2 ho, ?_⟩ (Relation.EqvGen.rel _ _ (Or.inl hstep))
        rw [Naming.summandFlag_endFlip hy' hs ho hh, e]
        rfl)
      (fun χ => by
        obtain ⟨φ, hh, ho, e⟩ := Naming.exists_summandFlag_piece hy' χ
        have hs : Naming.Surrounds φ (N.lift hκ).piece (N.lift hκ).point
            (flagHeight (N.lift hκ).piece φ) := ⟨min_le_left _ _, le_max_left _ _⟩
        have hstep : (N.lift hκ).SideStep (φ, flagHeight (N.lift hκ).piece φ)
            (φ.sideFlip, sideHeight φ ((N.lift hκ).total φ)
              (flagHeight (N.lift hκ).piece φ)) := ⟨hs, rfl⟩
        have hreg := Naming.isRegion_of_sideStep hstep
        have hpatch : (N.lift hκ).patchSetoid _ _ :=
          Relation.EqvGen.rel _ _ (Or.inr (Or.inl hstep))
        have ho' := ((N.lift hκ).odd_iff_of_patch hpatch).1 ho
        rw [Setoid.comap_rel]
        refine step (c := (φ, flagHeight (N.lift hκ).piece φ)) ⟨ho, hreg.1, hh, e⟩
          ⟨ho', hreg.2, hy'.half_lt hreg.2 ho', ?_⟩ hpatch
        rw [Naming.summandFlag_sideFlip hy' ho hh, e]
        rfl)
      (fun χ => by
        obtain ⟨φ, hh, ho, e⟩ := Naming.exists_summandFlag_arc hy' χ
        have hs : Naming.Surrounds φ (N.lift hκ).arc (N.lift hκ).point
            (flagHeight (N.lift hκ).arc φ) := ⟨min_le_left _ _, le_max_left _ _⟩
        have hstep : (N.lift hκ).SheetStep (φ, flagHeight (N.lift hκ).arc φ)
            ((liftGluing g κ hκ).sheetFlip (lift_matching hκ hx) φ,
              flagHeight (N.lift hκ).arc φ) := ⟨hs, rfl⟩
        have hreg := Naming.isRegion_of_sheetStep hstep
        rw [Setoid.comap_rel]
        refine step (c := (φ, flagHeight (N.lift hκ).arc φ)) ⟨ho, hreg.1, hh, e⟩
          ⟨ho, hreg.2, hy'.half_lt hreg.2 ho, ?_⟩
          (Relation.EqvGen.rel _ _ (Or.inr (Or.inr hstep)))
        rw [Naming.summandFlag_sheetFlip (lift_matching hκ hgy) hh, e]
        rfl) h
  exact Setoid.trans' _ (ha.sheet hy (hrep ψ)) (Setoid.trans' _ key ((hrep ψ').sheet hy hb))

end LowDimensionalTopology.Tower.Carried
