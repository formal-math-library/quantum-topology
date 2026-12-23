/-
The flags of doubled coordinates cover those of the coordinates twice.
-/
import Canon.Lemmas.NormalSurface.Gluing.CellHomology
import Canon.Lemmas.NormalSurfaces.Pattern.DualFlags
import Canon.Lemmas.Topology.TetrahedralGluing.EndPair
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Card

/-!
# Doubled coordinates

Halving the numbers of the arcs maps the flags of `x + x` two to one onto those of `x`.  Round each
polygon, each side and each point one of the two sheets can be told from the other, so the Euler
characteristic doubles.  Over a sphere there are therefore two components, and either meets each
point of the sphere once (`NormalSurfaces.DoubleCover.exists_sheet`).

* `NormalSurfaces.numCircles_eq_two_mul`: two to one maps that split on circles.
* `NormalSurfaces.DoubleCover.proj`, `deck`: halving, and the change of the sheet.
* `NormalSurfaces.DoubleCover.exists_sheet`: a sheet of the double of a sphere.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv StateCircles FlagSurface NormalSurface

namespace NormalSurfaces

/-- A two to one map that commutes with two maps and has a label for the sheets which both keep
doubles the circles. -/
theorem numCircles_eq_two_mul {Φ Ψ : Type*} (π : Ψ → Φ) (bit : Ψ → Bool)
    (hbij : Function.Bijective fun ψ => (π ψ, bit ψ)) {a b : Φ → Φ} {a' b' : Ψ → Ψ}
    (ha : ∀ ψ, π (a' ψ) = a (π ψ)) (hb : ∀ ψ, π (b' ψ) = b (π ψ))
    (ha' : ∀ ψ, bit (a' ψ) = bit ψ) (hb' : ∀ ψ, bit (b' ψ) = bit ψ) :
    numCircles a' b' = 2 * numCircles a b := by
  classical
  let e := Equiv.ofBijective _ hbij
  have he : ∀ φ v, π (e.symm (φ, v)) = φ ∧ bit (e.symm (φ, v)) = v := fun φ v =>
    ⟨congrArg Prod.fst (e.apply_symm_apply (φ, v)), congrArg Prod.snd (e.apply_symm_apply (φ, v))⟩
  let s := circleSetoid a b
  let s' := circleSetoid a' b'
  let F : Quotient s' → Quotient s × Bool := Quotient.lift
    (fun ψ => (Quotient.mk s (π ψ), bit ψ)) fun ψ χ h => by
      have hle : s' ≤ Setoid.ker fun ψ => (Quotient.mk s (π ψ), bit ψ) := by
        refine circleSetoid_le (fun ψ => ?_) fun ψ => ?_ <;>
          refine Prod.ext (Quotient.sound ?_) ?_
        · exact (ha ψ).symm ▸ circleSetoid_left a b (π ψ)
        · exact (ha' ψ).symm
        · exact (hb ψ).symm ▸ circleSetoid_right a b (π ψ)
        · exact (hb' ψ).symm
      exact hle h
  have hlift : ∀ {φ φ'}, s φ φ' → ∀ v, s' (e.symm (φ, v)) (e.symm (φ', v)) := by
    intro φ φ' h
    have hle : s ≤
        (⟨fun φ φ' => ∀ v, s' (e.symm (φ, v)) (e.symm (φ', v)),
          ⟨fun φ v => Setoid.refl' s' _, fun h v => Setoid.symm' s' (h v),
            fun h h' v => Setoid.trans' s' (h v) (h' v)⟩⟩ : Setoid Φ) := by
      refine circleSetoid_le (fun φ v => ?_) fun φ v => ?_
      · rw [show e.symm (a φ, v) = a' (e.symm (φ, v)) from e.symm_apply_eq.2
          (Prod.ext ((ha _).trans (congrArg a (he φ v).1)).symm
            ((ha' _).trans (he φ v).2).symm)]
        exact circleSetoid_left a' b' _
      · rw [show e.symm (b φ, v) = b' (e.symm (φ, v)) from e.symm_apply_eq.2
          (Prod.ext ((hb _).trans (congrArg b (he φ v).1)).symm
            ((hb' _).trans (he φ v).2).symm)]
        exact circleSetoid_right a' b' _
    exact hle h
  have hF : Function.Bijective F := by
    constructor
    · intro u w
      induction u using Quotient.inductionOn with
      | _ ψ =>
      induction w using Quotient.inductionOn with
      | _ χ =>
      intro h
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      have := hlift (Quotient.exact h₁) (bit ψ)
      rw [show e.symm (π ψ, bit ψ) = ψ from e.symm_apply_apply ψ,
        show e.symm (π χ, bit ψ) = χ by rw [h₂]; exact e.symm_apply_apply χ] at this
      exact Quotient.sound this
    · rintro ⟨q, v⟩
      induction q using Quotient.inductionOn with
      | _ φ =>
      exact ⟨Quotient.mk s' (e.symm (φ, v)), Prod.ext (congrArg (Quotient.mk s) (he φ v).1)
        (he φ v).2⟩
  unfold numCircles
  rw [Nat.card_congr (Equiv.ofBijective F hF), Nat.card_prod, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool, mul_comm]

namespace DoubleCover

open TetrahedralGluing

variable {τ : Type} {x : τ × Fin 10 → ℕ}

/-- The flag of `x` under a flag of `x + x`. -/
def proj (φ : CellFlag (x + x)) : CellFlag x where
  tetrahedron := φ.tetrahedron
  face := φ.face
  corner := φ.corner
  far := φ.far
  index := φ.index / 2
  face_ne_corner := φ.face_ne_corner
  face_ne_far := φ.face_ne_far
  corner_ne_far := φ.corner_ne_far
  index_lt := by
    have h := φ.index_lt
    rw [arcSum_add] at h
    omega

/-- The flag on the other sheet. -/
def deck (φ : CellFlag (x + x)) : CellFlag (x + x) :=
  { φ with
    index := φ.index + 1 - 2 * (φ.index % 2)
    index_lt := by
      have h := φ.index_lt
      rw [arcSum_add] at h ⊢
      omega }

/-- The other sheet lies over the same flag. -/
theorem proj_deck (φ : CellFlag (x + x)) : proj (deck φ) = proj φ := by
  ext <;> simp only [deck, proj]
  omega

/-- Over a flag there are two. -/
theorem eq_or_eq_deck {φ ψ : CellFlag (x + x)} (h : proj φ = proj ψ) : ψ = φ ∨ ψ = deck φ := by
  simp only [proj, CellFlag.mk.injEq] at h
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  by_cases he : ψ.index = φ.index
  · exact Or.inl (CellFlag.ext h₁.symm h₂.symm h₃.symm h₄.symm he)
  · refine Or.inr (CellFlag.ext h₁.symm h₂.symm h₃.symm h₄.symm ?_)
    simp only [deck]
    omega

/-- Every flag has one over it. -/
theorem proj_surjective : Function.Surjective (proj (x := x)) := fun φ =>
  ⟨⟨φ.tetrahedron, φ.face, φ.corner, φ.far, 2 * φ.index, φ.face_ne_corner, φ.face_ne_far,
    φ.corner_ne_far, by have := φ.index_lt; rw [arcSum_add]; omega⟩, by
    ext <;> simp only [proj]
    omega⟩

/-- The flag under the one at a point of an edge is the one at half its number. -/
theorem proj_flagAt (o : OrientedEdge τ) (c : Fin 4) (hca : c ≠ o.1.2.1) (hcb : c ≠ o.1.2.2)
    (i : ℕ) (hi : i < edgeCount (x + x) o) :
    proj (flagAt (x + x) o c hca hcb i hi) =
      flagAt x o c hca hcb (i / 2) (by rw [edgeCount_add] at hi; omega) := by
  have hD := arcSum_add x x (o.1.1, c) o.1.2.1
  by_cases h : i < arcSum (x + x) (o.1.1, c) o.1.2.1
  · rw [flagAt_of_lt _ _ _ _ _ hi h, flagAt_of_lt _ _ _ _ _ _ (show i / 2 < _ by omega)]
    rfl
  · obtain ⟨h', e⟩ := flagAt_of_not_lt o c hca hcb i hi h
    obtain ⟨h'', e'⟩ := flagAt_of_not_lt (x := x) o c hca hcb (i / 2)
      (by rw [edgeCount_add] at hi; omega) (by omega)
    rw [e, e']
    ext <;> simp only [proj]
    simp only [oppositeIndex]
    rw [edgeCount_add] at hi ⊢
    omega

/-- The sheets at the end of an arc commute. -/
theorem deck_endPerm (φ : CellFlag (x + x)) :
    deck (endPerm (x + x) φ) = endPerm (x + x) (deck φ) :=
  rfl

/-- Halving commutes with changing the end. -/
theorem proj_endPerm (φ : CellFlag (x + x)) : proj (endPerm (x + x) φ) = endPerm x (proj φ) :=
  rfl

/-- Halving commutes with changing the face. -/
theorem proj_sidePerm (φ : CellFlag (x + x)) : proj (sidePerm (x + x) φ) = sidePerm x (proj φ) :=
  proj_flagAt φ.edge _ _ _ φ.index φ.index_lt_edgeCount

/-- The sheet change at a point of an edge. -/
theorem deck_flagAt (o : OrientedEdge τ) (c : Fin 4) (hca : c ≠ o.1.2.1) (hcb : c ≠ o.1.2.2)
    (i : ℕ) (hi : i < edgeCount (x + x) o) :
    deck (flagAt (x + x) o c hca hcb i hi) = flagAt (x + x) o c hca hcb (i + 1 - 2 * (i % 2))
      (by rw [edgeCount_add] at hi ⊢; omega) := by
  have hD := arcSum_add x x (o.1.1, c) o.1.2.1
  by_cases h : i < arcSum (x + x) (o.1.1, c) o.1.2.1
  · rw [flagAt_of_lt _ _ _ _ _ hi h, flagAt_of_lt _ _ _ _ _ _
      (show i + 1 - 2 * (i % 2) < _ by omega)]
    rfl
  · obtain ⟨h', e⟩ := flagAt_of_not_lt o c hca hcb i hi h
    obtain ⟨h'', e'⟩ := flagAt_of_not_lt (x := x + x) o c hca hcb (i + 1 - 2 * (i % 2))
      (by rw [edgeCount_add] at hi ⊢; omega) (by omega)
    rw [e, e']
    ext <;> simp only [deck]
    simp only [oppositeIndex]
    rw [edgeCount_add] at hi ⊢
    omega

/-- The sheets commute with changing the face. -/
theorem deck_sidePerm (φ : CellFlag (x + x)) :
    deck (sidePerm (x + x) φ) = sidePerm (x + x) (deck φ) :=
  deck_flagAt φ.edge _ _ _ φ.index φ.index_lt_edgeCount

variable (g : TetrahedralGluing τ)
  (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b))

include hx in
/-- The doubled coordinates solve the equations. -/
theorem matching_double (f : τ × Fin 4) (b : Fin 4) :
    arcSum (x + x) f b = arcSum (x + x) (g.partner f) (g.vertexMap f b) :=
  g.arcSum_add_eq_partner hx hx f b

/-- Halving commutes with changing the tetrahedron. -/
theorem proj_sheetPerm (φ : CellFlag (x + x)) :
    proj (g.sheetPerm (matching_double g hx) φ) = g.sheetPerm hx (proj φ) :=
  rfl

/-- The sheets commute with changing the tetrahedron. -/
theorem deck_sheetPerm (φ : CellFlag (x + x)) :
    deck (g.sheetPerm (matching_double g hx) φ) = g.sheetPerm (matching_double g hx) (deck φ) :=
  rfl

/-- A label that changes with the sheet names the flags over each flag. -/
theorem bijective_proj_bit {bit : CellFlag (x + x) → Bool}
    (hbit : ∀ φ, bit (deck φ) = !bit φ) : Function.Bijective fun φ => (proj φ, bit φ) := by
  constructor
  · intro φ ψ h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    rcases eq_or_eq_deck h₁ with e | e
    · exact e.symm
    · rw [e, hbit] at h₂
      simp at h₂
  · rintro ⟨φ, v⟩
    obtain ⟨ψ, rfl⟩ := proj_surjective φ
    by_cases hv : bit ψ = v
    · exact ⟨ψ, Prod.ext rfl hv⟩
    · exact ⟨deck ψ, Prod.ext (proj_deck ψ) ((hbit ψ).trans (by cases v <;> simpa using hv))⟩

/-- A colouring of the corners of a tetrahedron by the parities on the edges at one corner. -/
def localSide (x : τ × Fin 10 → ℕ) (t : τ) (b : Fin 4) : ZMod 2 :=
  if h : (0 : Fin 4) = b then 0 else (edgeCount x ⟨(t, 0, b), h⟩ : ZMod 2)

/-- Along an edge it changes by the parity of the edge. -/
theorem localSide_add (x : τ × Fin 10 → ℕ) (o : OrientedEdge τ) :
    localSide x o.1.1 o.1.2.2 = localSide x o.1.1 o.1.2.1 + edgeCount x o := by
  obtain ⟨⟨t, b, e⟩, hbe⟩ := o
  change b ≠ e at hbe
  dsimp only
  have h2 : ∀ u : ZMod 2, u + u = 0 := fun u => CharTwo.add_self_eq_zero u
  unfold localSide
  by_cases hb : (0 : Fin 4) = b
  · subst hb
    rw [dif_pos rfl, dif_neg hbe, zero_add]
  by_cases he : (0 : Fin 4) = e
  · subst he
    rw [dif_pos rfl, dif_neg hb, show edgeCount x ⟨(t, b, 0), hbe⟩ =
      edgeCount x ⟨(t, 0, b), hb⟩ from edgeCount_reverse x ⟨(t, 0, b), hb⟩, h2]
  rw [dif_neg hb, dif_neg he]
  obtain ⟨a, ha0, hab, hae⟩ : ∃ a : Fin 4, a ≠ 0 ∧ a ≠ b ∧ a ≠ e :=
    (by decide : ∀ b e : Fin 4, ∃ a : Fin 4, a ≠ 0 ∧ a ≠ b ∧ a ≠ e) b e
  rw [edgeCount_eq x ⟨(t, 0, e), he⟩ ha0 hae, edgeCount_eq x ⟨(t, 0, b), hb⟩ ha0 hab,
    edgeCount_eq x ⟨(t, b, e), hbe⟩ hab hae]
  push_cast
  linear_combination -(h2 ((arcSum x (t, a) b : ZMod 2)))

open Classical in
include hx in
/-- **The Euler characteristic doubles.** -/
theorem eulerChar_add_self [Finite τ] (hrev : g.HasNoReversedEdge) :
    eulerChar (endPerm (x + x)) (sidePerm (x + x)) (g.sheetPerm (matching_double g hx)) =
      2 * eulerChar (endPerm x) (sidePerm x) (g.sheetPerm hx) := by
  -- round a side the numbers of the arcs stay
  have h02 : numCircles (endPerm (x + x)) (g.sheetPerm (matching_double g hx)) =
      2 * numCircles (endPerm x) (g.sheetPerm hx) := by
    refine numCircles_eq_two_mul proj (fun φ => decide (φ.index % 2 = 1))
      (bijective_proj_bit fun φ => ?_) proj_endPerm (proj_sheetPerm g hx) (fun _ => rfl)
      (fun _ => rfl)
    simp only [deck, ← decide_not]
    exact decide_eq_decide.2 (by omega)
  -- round a point the edge has a direction
  let idx := Finite.equivFin g.EndPair
  let dir : τ × Fin 4 × Fin 4 → Bool := fun p =>
    decide (idx (g.endPair p) < idx (g.reverse (g.endPair p)))
  have hdir : ∀ t b e, b ≠ e → dir (t, e, b) = !dir (t, b, e) := by
    intro t b e hbe
    have hne := idx.injective.ne (hrev t b e hbe)
    rcases lt_or_gt_of_ne hne with h | h <;> simp [dir, h] <;> exact decide_eq_false h.asymm
  let bit : CellFlag (x + x) → Bool := fun φ =>
    xor (decide (φ.index % 2 = 1)) (dir (φ.tetrahedron, φ.corner, φ.far))
  have hbit : ∀ (o : OrientedEdge τ) (c : Fin 4) (hca hcb i hi),
      bit (flagAt (x + x) o c hca hcb i hi) = xor (decide (i % 2 = 1)) (dir o.1) := by
    intro o c hca hcb i hi
    by_cases h : i < arcSum (x + x) (o.1.1, c) o.1.2.1
    · rw [flagAt_of_lt _ _ _ _ _ _ h]
    · obtain ⟨h', e⟩ := flagAt_of_not_lt o c hca hcb i hi h
      rw [e]
      simp only [bit]
      rw [hdir o.1.1 o.1.2.1 o.1.2.2 o.2, show (o.1.1, o.1.2.1, o.1.2.2) = o.1 from rfl,
        Bool.xor_not, ← Bool.not_xor, ← decide_not]
      congr 1
      refine decide_eq_decide.2 ?_
      simp only [oppositeIndex]
      rw [edgeCount_add] at hi ⊢
      omega
  have h12 : numCircles (sidePerm (x + x)) (g.sheetPerm (matching_double g hx)) =
      2 * numCircles (sidePerm x) (g.sheetPerm hx) := by
    refine numCircles_eq_two_mul proj bit (bijective_proj_bit fun φ => ?_) proj_sidePerm
      (proj_sheetPerm g hx) (fun φ => hbit φ.edge _ _ _ φ.index φ.index_lt_edgeCount)
      fun φ => ?_
    · simp only [bit, deck, ← Bool.not_xor, ← decide_not]
      congr 1
      exact decide_eq_decide.2 (by omega)
    · simp only [bit, TetrahedralGluing.sheetPerm_apply, TetrahedralGluing.sheetFlip]
      simp only [dir, g.endPair_map φ.face_ne_corner φ.face_ne_far]
  -- round a polygon the levels alternate
  let lev : CellFlag (x + x) → ZMod 2 := fun φ =>
    φ.index + (φ.index / 2 : ℕ) + localSide x φ.tetrahedron φ.corner
  have hlev : ∀ (o : OrientedEdge τ) (c : Fin 4) (hca hcb i hi),
      lev (flagAt (x + x) o c hca hcb i hi) = i + (i / 2 : ℕ) + localSide x o.1.1 o.1.2.1 := by
    intro o c hca hcb i hi
    by_cases h : i < arcSum (x + x) (o.1.1, c) o.1.2.1
    · rw [flagAt_of_lt _ _ _ _ _ _ h]
    · obtain ⟨h', e⟩ := flagAt_of_not_lt o c hca hcb i hi h
      rw [e]
      simp only [lev]
      rw [localSide_add x o, ← add_assoc, add_right_comm _ (localSide x o.1.1 o.1.2.1),
        add_left_inj]
      rw [edgeCount_add] at hi
      simp only [oppositeIndex, edgeCount_add]
      rw [← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff']
      omega
  have h01 : numCircles (endPerm (x + x)) (sidePerm (x + x)) =
      2 * numCircles (endPerm x) (sidePerm x) := by
    refine numCircles_eq_two_mul proj (fun φ => decide (lev φ = 1))
      (bijective_proj_bit fun φ => ?_) proj_endPerm proj_sidePerm (fun _ => rfl) fun φ =>
        congrArg (fun u => decide (u = (1 : ZMod 2)))
            (hlev φ.edge _ _ _ φ.index φ.index_lt_edgeCount)
    have e : lev (deck φ) = lev φ + 1 := by
      simp only [lev, deck]
      rw [add_right_comm _ (localSide x _ _) 1, add_left_inj, ← Nat.cast_add, ← Nat.cast_add,
        ← Nat.cast_add_one, ZMod.natCast_eq_natCast_iff']
      omega
    rw [e]
    exact (by decide : ∀ u : ZMod 2, decide (u + 1 = 1) = !decide (u = 1)) _
  unfold eulerChar
  rw [h02, h12, h01]
  push_cast
  ring

include hx in
/-- **A sheet of the double of a sphere.**  The double of a sphere is two spheres, and one of them
has one flag over each flag of the sphere. -/
theorem exists_sheet [Fintype τ] (hrev : g.HasNoReversedEdge) (hc : IsCompatible x)
    (hoct : ∀ t k, 7 ≤ k.val → x (t, k) ≤ 1) (hcon : g.IsConnectedCoordinates x)
    (hχ : g.HasEulerCharacteristic x 2) :
    eulerChar (endPerm (x + x)) (sidePerm (x + x)) (g.sheetPerm (matching_double g hx)) =
        2 * Nat.card (Quotient (flagSetoid (endPerm (x + x)) (sidePerm (x + x))
          (g.sheetPerm (matching_double g hx)))) ∧
      ∃ S : Set (CellFlag (x + x)),
        (∀ φ ψ, flagSetoid (endPerm (x + x)) (sidePerm (x + x))
          (g.sheetPerm (matching_double g hx)) φ ψ → φ ∈ S → ψ ∈ S) ∧
        ∀ φ : CellFlag x, ∃! ψ, proj ψ = φ ∧ ψ ∈ S := by
  set s := flagSetoid (endPerm (x + x)) (sidePerm (x + x)) (g.sheetPerm (matching_double g hx))
  have hconn := IsConnectedCoordinates.isConnected hcon hc hoct hx
  have hE := eulerChar_add_self g hx hrev
  rw [← HasEulerCharacteristic.eq_eulerChar g hx hc hoct hrev hχ] at hE
  -- paths lift
  have hlift : ∀ φ φ' : CellFlag x, ∀ ψ, proj ψ = φ → ∃ ψ', proj ψ' = φ' ∧ s ψ ψ' := by
    intro φ φ'
    let R : Setoid (CellFlag x) :=
      ⟨fun φ φ' => (∀ ψ, proj ψ = φ → ∃ ψ', proj ψ' = φ' ∧ s ψ ψ') ∧
        ∀ ψ', proj ψ' = φ' → ∃ ψ, proj ψ = φ ∧ s ψ' ψ,
      ⟨fun φ => ⟨fun ψ h => ⟨ψ, h, Setoid.refl' s _⟩, fun ψ h => ⟨ψ, h, Setoid.refl' s _⟩⟩,
        fun h => ⟨h.2, h.1⟩, fun h h' => ⟨fun ψ e => by
          obtain ⟨u, hu, hu'⟩ := h.1 ψ e
          obtain ⟨w, hw, hw'⟩ := h'.1 u hu
          exact ⟨w, hw, Setoid.trans' s hu' hw'⟩, fun ψ e => by
          obtain ⟨u, hu, hu'⟩ := h'.2 ψ e
          obtain ⟨w, hw, hw'⟩ := h.2 u hu
          exact ⟨w, hw, Setoid.trans' s hu' hw'⟩⟩⟩⟩
    have step : ∀ {p : Perm (CellFlag x)} {p' : Perm (CellFlag (x + x))},
        (∀ φ, p (p φ) = φ) → (∀ ψ, proj (p' ψ) = p (proj ψ)) → (∀ ψ, s ψ (p' ψ)) →
          ∀ φ, R φ (p φ) := fun {p p'} hp hpp hs φ =>
      ⟨fun ψ e => ⟨p' ψ, by rw [hpp, e], hs ψ⟩,
        fun ψ e => ⟨p' ψ, by rw [hpp, e, hp], hs ψ⟩⟩
    have hle : flagSetoid (endPerm x) (sidePerm x) (g.sheetPerm hx) ≤ R :=
      flagSetoid_le
        (step (g.isFlagSurface hx).invol₀ proj_endPerm fun ψ => flagSetoid_apply₀ _ _ _ ψ)
        (step (g.isFlagSurface hx).invol₁ proj_sidePerm fun ψ => flagSetoid_apply₁ _ _ _ ψ)
        (step (g.isFlagSurface hx).invol₂ (proj_sheetPerm g hx) fun ψ =>
          flagSetoid_apply₂ _ _ _ ψ)
    exact (hle (hconn φ φ')).1
  have hdeck : ∀ {ψ χ}, s ψ χ → s (deck ψ) (deck χ) := by
    intro ψ χ h
    have hle : s ≤ Setoid.comap deck s := flagSetoid_le
      (fun ψ => show s _ _ from deck_endPerm ψ ▸ flagSetoid_apply₀ _ _ _ _)
      (fun ψ => show s _ _ from deck_sidePerm ψ ▸ flagSetoid_apply₁ _ _ _ _)
      (fun ψ => show s _ _ from deck_sheetPerm g hx ψ ▸ flagSetoid_apply₂ _ _ _ _)
    exact hle h
  obtain ⟨⟨⟨t, k⟩, hk⟩, -⟩ := id hcon
  obtain ⟨seat, hseat⟩ := exists_isFlagSeat k
  obtain ⟨φ₀, -, -⟩ := CellFlag.exists_flag hc (p := (t, k, 0)) hk hseat
  obtain ⟨ψ₀, hψ₀⟩ := proj_surjective φ₀
  -- at most two components
  have htwo : ∀ ψ, s ψ₀ ψ ∨ s (deck ψ₀) ψ := by
    intro ψ
    obtain ⟨χ, hχ, hs⟩ := hlift (proj ψ) φ₀ ψ rfl
    rcases eq_or_eq_deck (hψ₀.trans hχ.symm) with rfl | rfl
    · exact Or.inl (Setoid.symm' s hs)
    · exact Or.inr (Setoid.symm' s hs)
  have hsurj : Function.Surjective fun v : Bool =>
      Quotient.mk s (if v then ψ₀ else deck ψ₀) := fun q => by
    induction q using Quotient.inductionOn with
    | _ ψ =>
    rcases htwo ψ with h | h
    · exact ⟨true, Quotient.sound h⟩
    · exact ⟨false, Quotient.sound h⟩
  have hle : Nat.card (Quotient s) ≤ 2 :=
    (Nat.card_le_card_of_surjective _ hsurj).trans (by simp)
  have hdefect : (4 : ℤ) ≤ 2 * Nat.card (Quotient s) := by
    have := FlagMove.defect_nonneg (g.isFlagSurface (matching_double g hx))
    have h' := sub_nonneg.1 this
    rw [hE] at h'
    linarith
  have hcard : Nat.card (Quotient s) = 2 := by omega
  refine ⟨by rw [hE, hcard]; norm_num, {ψ | s ψ₀ ψ}, fun φ ψ h h' => Setoid.trans' s h' h,
    fun φ => ?_⟩
  have hne : ¬ s ψ₀ (deck ψ₀) := by
    intro h
    have h1 : Nat.card (Quotient s) ≤ 1 := by
      refine Finite.card_le_one_iff_subsingleton.2 ⟨fun q q' => ?_⟩
      induction q using Quotient.inductionOn with
      | _ ψ =>
      induction q' using Quotient.inductionOn with
      | _ χ =>
      have all : ∀ ψ, s ψ₀ ψ := fun ψ =>
        (htwo ψ).elim id fun e => Setoid.trans' s h e
      exact Quotient.sound (Setoid.trans' s (Setoid.symm' s (all ψ)) (all χ))
    omega
  obtain ⟨ψ, hψ, hs⟩ := hlift φ₀ φ ψ₀ hψ₀
  refine ⟨ψ, ⟨hψ, hs⟩, fun χ ⟨hχ, hs'⟩ => ?_⟩
  rcases eq_or_eq_deck (hψ.trans hχ.symm) with e | e
  · exact e
  · exfalso
    subst e
    exact hne (Setoid.trans' s (show s ψ₀ (deck ψ) from hs') (Setoid.symm' s (hdeck hs)))

end DoubleCover

end NormalSurfaces
