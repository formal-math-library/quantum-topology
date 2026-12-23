/-
The doubles of developing coordinates develop.
-/
import Canon.Lemmas.NormalSurface.Gluing.CellParity
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.Cover
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.Developing
import Canon.Lemmas.NormalSurfaces.Haken.Normalise

/-!
# Doubles of developing coordinates

A flag of the double of coordinates is a flag with the parity of its number.  Only the change of
the face at a point can change the parity.  These changes are a cochain across the sides of the
flags; as the lift of developing coordinates is simply connected it has a potential, so the lift
of the double is two copies of that lift and develops.

## Main results

* `NormalSurfaces.FlagMove.Develops.twoFold`: a twofold cover with a potential develops.
* `NormalSurfaces.Haken.develops_two_nsmul`: doubles of developing coordinates develop.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv StateCircles

namespace NormalSurfaces.FlagMove

variable {Φ Ψ G : Type*} [Group G] {r₀ r₁ r₂ : Perm Φ} {s₀ s₁ s₂ : Perm Ψ} {shift : Φ → G}
  {shift' : Ψ → G}

/-- **A twofold cover given by a change of the copies across the faces at the points develops**
when this change is a difference on the lifts. -/
theorem Develops.twoFold (hD : Develops r₀ r₁ r₂ shift) (e : Φ × ZMod 2 ≃ Ψ) (s : Φ → ZMod 2)
    (h₀ : ∀ φ d, s₀ (e (φ, d)) = e (r₀ φ, d))
    (h₁ : ∀ φ d, s₁ (e (φ, d)) = e (r₁ φ, d + s φ))
    (h₂ : ∀ φ d, s₂ (e (φ, d)) = e (r₂ φ, d)) (hs : ∀ φ d, shift' (e (φ, d)) = shift φ)
    (R : Φ → G → ZMod 2) (hR₀ : ∀ φ k, R (r₀ φ) k = R φ k)
    (hR₁ : ∀ φ k, R (r₁ φ) k = R φ k + s φ)
    (hR₂ : ∀ φ k, R (r₂ φ) (k * shift φ) = R φ k) : Develops s₀ s₁ s₂ shift' := by
  intro H _ F hF₁ hF₂
  have key : ∀ d, ∃ P : Φ → G → H, (∀ φ k, P (r₁ φ) k = P φ k) ∧
      (∀ φ k, P (r₂ φ) (k * shift φ) = P φ k) ∧
      ∀ φ k, (P φ k)⁻¹ * P (r₀ φ) k =
        (F (e (φ, d + R φ k)) k)⁻¹ * F (e (r₀ φ, d + R φ k)) k := by
    intro d
    obtain ⟨P, hP₁, hP₂, hP⟩ := hD H (fun φ k => F (e (φ, d + R φ k)) k)
      (fun φ k => by rw [hR₁, ← add_assoc, ← h₁, hF₁]) fun φ k => by
        have h := hF₂ (e (φ, d + R φ k)) k
        rw [hs, h₂, h₀, h₀] at h
        rw [hR₀, hR₂, hR₀]
        exact h
    exact ⟨P, hP₁, hP₂, fun φ k => by rw [hP, hR₀]⟩
  choose P hP₁ hP₂ hP using key
  refine ⟨fun ψ k => P ((e.symm ψ).2 - R (e.symm ψ).1 k) (e.symm ψ).1 k, fun ψ k => ?_,
    fun ψ k => ?_, fun ψ k => ?_⟩
  · obtain ⟨⟨φ, d⟩, rfl⟩ := e.surjective ψ
    simp only [h₁, Equiv.symm_apply_apply, hR₁, hP₁, add_sub_add_right_eq_sub]
  · obtain ⟨⟨φ, d⟩, rfl⟩ := e.surjective ψ
    simp only [hs, h₂, Equiv.symm_apply_apply, hR₂, hP₂]
  · obtain ⟨⟨φ, d⟩, rfl⟩ := e.surjective ψ
    simp only [h₀, Equiv.symm_apply_apply, hR₀, hP, sub_add_cancel]

end NormalSurfaces.FlagMove

namespace NormalSurfaces.Haken

open TetrahedralGluing NormalSurface FlagSurface

variable {τ : Type} {x : τ × Fin 10 → ℕ}

/-- The double has twice the arcs. -/
theorem arcSum_two_nsmul (x : τ × Fin 10 → ℕ) (f : τ × Fin 4) (b : Fin 4) :
    arcSum (2 • x) f b = 2 * arcSum x f b := by
  rw [two_nsmul, arcSum_add, two_mul]

/-- The double crosses twice as often. -/
theorem edgeCount_two_nsmul (x : τ × Fin 10 → ℕ) (o : OrientedEdge τ) :
    edgeCount (2 • x) o = 2 * edgeCount x o := by
  rw [two_nsmul, edgeCount_add, two_mul]

/-- The flags of the double: a flag and the parity of its number. -/
def doubleFlagEquiv (x : τ × Fin 10 → ℕ) : CellFlag x × ZMod 2 ≃ CellFlag (2 • x) where
  toFun p := ⟨p.1.tetrahedron, p.1.face, p.1.corner, p.1.far, 2 * p.1.index + p.2.val,
    p.1.face_ne_corner, p.1.face_ne_far, p.1.corner_ne_far, by
      have h₁ := p.1.index_lt
      have h₂ := p.2.val_lt
      rw [arcSum_two_nsmul]
      omega⟩
  invFun ψ := (⟨ψ.tetrahedron, ψ.face, ψ.corner, ψ.far, ψ.index / 2, ψ.face_ne_corner,
    ψ.face_ne_far, ψ.corner_ne_far, by
      have h := ψ.index_lt
      rw [arcSum_two_nsmul] at h
      omega⟩, (ψ.index : ZMod 2))
  left_inv := fun ⟨φ, d⟩ => by
    have hd := d.val_lt
    refine Prod.ext (CellFlag.ext rfl rfl rfl rfl ?_) ?_
    · show (2 * φ.index + d.val) / 2 = φ.index
      omega
    · show ((2 * φ.index + d.val : ℕ) : ZMod 2) = d
      rw [Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul, zero_add,
        ZMod.natCast_val, ZMod.cast_id]
  right_inv ψ := CellFlag.ext rfl rfl rfl rfl <| by
    show 2 * (ψ.index / 2) + (ψ.index : ZMod 2).val = ψ.index
    rw [ZMod.val_natCast, Nat.div_add_mod]

/-- One when the change of the face at the end counts the points from the other end. -/
def sideTurn (φ : CellFlag x) : ZMod 2 :=
  if φ.index < arcSum x (φ.tetrahedron, fourthCorner φ.face φ.corner φ.far) φ.corner then 0 else 1

/-- The flag of the double at the same end on the other face. -/
theorem doubleFlagEquiv_sideFlip (φ : CellFlag x) (d : ZMod 2) :
    (doubleFlagEquiv x (φ, d)).sideFlip = doubleFlagEquiv x (φ.sideFlip, d + sideTurn φ) := by
  have hfc := fourthCorner_ne _ _ _ φ.face_ne_corner φ.face_ne_far φ.corner_ne_far
  have hd := d.val_lt
  have hiψ := (doubleFlagEquiv x (φ, d)).index_lt_edgeCount
  by_cases h : φ.index < arcSum x (φ.tetrahedron, fourthCorner φ.face φ.corner φ.far) φ.corner
  · have h' : (doubleFlagEquiv x (φ, d)).index <
        arcSum (2 • x) (φ.tetrahedron, fourthCorner φ.face φ.corner φ.far) φ.corner := by
      change 2 * φ.index + d.val < _
      rw [arcSum_two_nsmul]
      omega
    rw [show φ.sideFlip = _ from flagAt_of_lt φ.edge _ hfc.2.1 hfc.2.2 φ.index
        φ.index_lt_edgeCount h, show (doubleFlagEquiv x (φ, d)).sideFlip = _ from
        flagAt_of_lt (doubleFlagEquiv x (φ, d)).edge _ hfc.2.1 hfc.2.2 _ hiψ h', sideTurn, if_pos h,
      add_zero]
    rfl
  · obtain ⟨k₁, e₁⟩ := flagAt_of_not_lt φ.edge _ hfc.2.1 hfc.2.2 φ.index φ.index_lt_edgeCount h
    obtain ⟨k₂, e₂⟩ := flagAt_of_not_lt (doubleFlagEquiv x (φ, d)).edge _ hfc.2.1 hfc.2.2 _ hiψ
      (show ¬ 2 * φ.index + d.val <
        arcSum (2 • x) (φ.tetrahedron, fourthCorner φ.face φ.corner φ.far) φ.corner by
          rw [arcSum_two_nsmul]
          omega)
    rw [show φ.sideFlip = _ from e₁, show (doubleFlagEquiv x (φ, d)).sideFlip = _ from e₂,
      sideTurn, if_neg h]
    refine CellFlag.ext rfl rfl rfl rfl ?_
    change oppositeIndex (edgeCount (2 • x) φ.edge) (2 * φ.index + d.val) =
      2 * oppositeIndex (edgeCount x φ.edge) φ.index + (d + 1).val
    have hi := φ.index_lt_edgeCount
    rw [edgeCount_two_nsmul]
    unfold oppositeIndex
    rcases (by decide : ∀ e : ZMod 2, e = 0 ∨ e = 1) d with rfl | rfl <;>
      simp only [zero_add, CharTwo.add_self_eq_zero, ZMod.val_zero, ZMod.val_one] <;> omega

/-- The same edge with a direction, as a parity. -/
noncomputable def edgeDirection (g : TetrahedralGluing τ) (φ : CellFlag x) : ZMod 2 :=
  open scoped Classical in
  if WellOrderingRel (g.edgeClass φ.edge) (g.reverseClass (g.edgeClass φ.edge)) then 1 else 0

variable {g : TetrahedralGluing τ}

/-- The change of the face at the end changes the direction as it changes the counting. -/
theorem sideTurn_eq_edgeDirection (hrev : g.HasNoReversedEdge) (φ : CellFlag x) :
    sideTurn φ = edgeDirection g φ + edgeDirection g (sidePerm x φ) := by
  rw [sidePerm_apply]
  have hfc := fourthCorner_ne _ _ _ φ.face_ne_corner φ.face_ne_far φ.corner_ne_far
  by_cases h : φ.index < arcSum x (φ.tetrahedron, fourthCorner φ.face φ.corner φ.far) φ.corner
  · rw [show φ.sideFlip = _ from flagAt_of_lt φ.edge _ hfc.2.1 hfc.2.2 φ.index
      φ.index_lt_edgeCount h, sideTurn, if_pos h]
    exact (CharTwo.add_self_eq_zero _).symm
  · obtain ⟨k, e⟩ := flagAt_of_not_lt φ.edge _ hfc.2.1 hfc.2.2 φ.index φ.index_lt_edgeCount h
    rw [show φ.sideFlip = _ from e, sideTurn, if_neg h]
    set C := g.edgeClass φ.edge
    have hne : C ≠ g.reverseClass C := fun e => hrev φ.tetrahedron φ.corner φ.far
      φ.corner_ne_far (congrArg Subtype.val e)
    unfold edgeDirection
    change 1 = (open scoped Classical in
      if WellOrderingRel C (g.reverseClass C) then (1 : ZMod 2) else 0) +
      (open scoped Classical in
        if WellOrderingRel (g.reverseClass C) (g.reverseClass (g.reverseClass C)) then (1 : ZMod 2)
        else 0)
    rw [show g.reverseClass (g.reverseClass C) = C by
      simp only [C, reverseClass_edgeClass]
      rfl]
    rcases trichotomous_of WellOrderingRel C (g.reverseClass C) with h' | h' | h'
    · rw [if_pos h', if_neg (asymm h'), add_zero]
    · exact absurd h' hne
    · rw [if_neg (asymm h'), if_pos h', zero_add]

/-- The change of the face at the end changes the side of the piece as it changes the counting. -/
theorem sideTurn_eq_layerReversal (hc : IsCompatible x) (ho : ∀ t k, 7 ≤ k.val → x (t, k) = 0)
    (φ : CellFlag x) : sideTurn φ = layerReversal (φ.pieceOf hc).2.1 φ.corner +
      layerReversal ((sidePerm x φ).pieceOf hc).2.1 (sidePerm x φ).corner := by
  rw [sidePerm_apply]
  have hoct : ∀ t k, 7 ≤ k.val → x (t, k) ≤ 1 := fun t k h => (ho t k h).trans_le zero_le_one
  have hfc := fourthCorner_ne _ _ _ φ.face_ne_corner φ.face_ne_far φ.corner_ne_far
  have hq : φ.sideFlip.pieceOf hc = φ.pieceOf hc := (φ.sidePerm_pieceOf hc hoct).1
  have hp := (φ.pieceOf_spec hc).2
  have harc := hq ▸ (φ.sideFlip.pieceOf_spec hc).2
  rw [hq]
  by_cases h : φ.index < arcSum x (φ.tetrahedron, fourthCorner φ.face φ.corner φ.far) φ.corner
  · rw [show φ.sideFlip = _ from flagAt_of_lt φ.edge _ hfc.2.1 hfc.2.2 φ.index
      φ.index_lt_edgeCount h, sideTurn, if_pos h]
    exact (CharTwo.add_self_eq_zero _).symm
  · obtain ⟨h', e⟩ := flagAt_of_not_lt φ.edge _ hfc.2.1 hfc.2.2 φ.index φ.index_lt_edgeCount h
    rw [show φ.sideFlip = _ from e] at harc ⊢
    simp only [CellFlag.edge] at harc ⊢
    have hk : (φ.pieceOf hc).2.1.val < 7 := by
      by_contra hk
      have h1 := hp.1
      rw [ho _ _ (not_lt.1 hk)] at h1
      omega
    rw [sideTurn, if_neg h, layerReversal_of_arcNumber (φ.pieceOf hc).2.1 φ.face
      (fourthCorner φ.face φ.corner φ.far) φ.corner φ.far hk φ.corner_ne_far hp.2.1
      harc.2.1 φ.face_ne_far.symm hfc.2.1.symm hfc.1.symm, ← add_assoc,
      CharTwo.add_self_eq_zero, zero_add]

/-- Values that are differences telescope along a walk. -/
theorem flipValue_eq_of_difference {X : Type*} {L : Fin 3 → Perm X}
    {val : Fin 3 → X → Multiplicative (ZMod 2)} (A : X → ZMod 2) :
    ∀ (l : List (Fin 3)) (y : X),
      (∀ k ∈ l, ∀ z, val k z = Multiplicative.ofAdd (A z + A (L k z))) →
      flipValue L val y l = Multiplicative.ofAdd (A y + A (flipEnd L y l)) := by
  intro l
  induction l with
  | nil => intro y _; simp [flipValue, CharTwo.add_self_eq_zero]
  | cons k l ih =>
    intro y h
    rw [flipValue, ih _ fun k' hk' => h k' (List.mem_cons_of_mem k hk'), flipEnd_cons,
      h k List.mem_cons_self, ← ofAdd_add, ← add_assoc, add_assoc (A y),
      CharTwo.add_self_eq_zero, add_zero]

/-- Only the two flips are used going round. -/
theorem mem_roundList {i j k : Fin 3} : ∀ {n}, k ∈ roundList i j n → k = i ∨ k = j
  | 0, h => by simp [roundList] at h
  | n + 1, h => by
    simp only [roundList, List.mem_cons] at h
    rcases h with rfl | rfl | h
    exacts [Or.inl rfl, Or.inr rfl, mem_roundList h]

/-- In a simply connected flag surface changes across the second flip that are differences
round the points and round the polygons are differences. -/
theorem exists_potential_of_differences {X : Type} {L : Fin 3 → Perm X}
    (hsc : IsFlipSimplyConnected L) (hL : ∀ k, Function.Involutive (L k)) (v A B : X → ZMod 2)
    (hA₀ : ∀ z, A (L 0 z) = A z) (hA₁ : ∀ z, v z = A z + A (L 1 z))
    (hB₁ : ∀ z, v z = B z + B (L 1 z)) (hB₂ : ∀ z, B (L 2 z) = B z) :
    ∃ R : X → ZMod 2, (∀ z, R (L 0 z) = R z) ∧ (∀ z, R (L 1 z) = R z + v z) ∧
      ∀ z, R (L 2 z) = R z := by
  let val : Fin 3 → X → Multiplicative (ZMod 2) := fun k z =>
    Multiplicative.ofAdd (if k = 1 then v z else 0)
  let c : FlipCochain L (Multiplicative (ZMod 2)) :=
    { val := val
      val_flip := fun k z => by
        simp only [val, ← ofAdd_neg, ZMod.neg_eq_self_mod_two]
        by_cases hk : k = 1
        · subst hk
          rw [if_pos rfl, if_pos rfl, hA₁, hA₁, hL 1 z, add_comm]
        · rw [if_neg hk, if_neg hk]
      round := fun i j z n hij hend => by
        obtain ⟨C, hC⟩ : ∃ C : X → ZMod 2, ∀ k, k = i ∨ k = j → ∀ y,
            (if k = 1 then v y else 0) = C y + C (L k y) := by
          by_cases h2 : i = 2 ∨ j = 2
          · by_cases h0 : i = 0 ∨ j = 0
            · exact ⟨0, fun k hk y => by rw [if_neg (by omega)]; simp⟩
            · refine ⟨B, fun k hk y => ?_⟩
              obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
              · rw [if_pos rfl, hB₁]
              · rw [if_neg (by decide), hB₂, CharTwo.add_self_eq_zero]
          · refine ⟨A, fun k hk y => ?_⟩
            obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
            · rw [if_neg (by decide), hA₀, CharTwo.add_self_eq_zero]
            · rw [if_pos rfl, hA₁]
        rw [flipValue_eq_of_difference C _ z
          fun k hk y => congrArg Multiplicative.ofAdd (hC k (mem_roundList hk) y), hend,
          CharTwo.add_self_eq_zero, ofAdd_zero] }
  obtain ⟨R, hR⟩ := hsc.exists_potential hL c
  exact ⟨fun z => (R z).toAdd, fun z => by simp [hR, c, val], fun z => by simp [hR, c, val],
    fun z => by simp [hR, c, val]⟩

/-- The same on the lift of a flag surface by shifts. -/
theorem exists_lifted_potential {Φ G : Type} [Group G] {r₀ r₁ r₂ : Perm Φ} {shift : Φ → G}
    (hsc : IsFlipSimplyConnected (liftedFlips r₀ r₁ r₂ shift))
    (hL : ∀ k, Function.Involutive (liftedFlips r₀ r₁ r₂ shift k)) (v A B : Φ → ZMod 2)
    (hA₀ : ∀ φ, A (r₀ φ) = A φ) (hA₁ : ∀ φ, v φ = A φ + A (r₁ φ))
    (hB₁ : ∀ φ, v φ = B φ + B (r₁ φ)) (hB₂ : ∀ φ, B (r₂ φ) = B φ) :
    ∃ R : Φ → G → ZMod 2, (∀ φ k, R (r₀ φ) k = R φ k) ∧ (∀ φ k, R (r₁ φ) k = R φ k + v φ) ∧
      ∀ φ k, R (r₂ φ) (k * shift φ) = R φ k := by
  obtain ⟨R, h₀, h₁, h₂⟩ := exists_potential_of_differences hsc hL (fun z => v z.1)
    (fun z => A z.1) (fun z => B z.1) (fun z => hA₀ z.1) (fun z => hA₁ z.1) (fun z => hB₁ z.1)
    fun z => hB₂ z.1
  exact ⟨fun φ k => R (φ, k), fun φ k => h₀ (φ, k), fun φ k => h₁ (φ, k), fun φ k => h₂ (φ, k)⟩

/-- The direction is that of the edge, seen from both tetrahedra. -/
theorem edgeDirection_sheetFlip
    (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)) (φ : CellFlag x) :
    edgeDirection g (g.sheetPerm hx φ) = edgeDirection g φ := by
  rw [sheetPerm_apply]
  unfold edgeDirection
  rw [g.edgeClass_sheetFlip hx]

/-- **The double of developing coordinates develops.** -/
theorem develops_two_nsmul [Finite τ] {G : Type} [Group G] {κ : τ × Fin 4 → G}
    (hrev : g.HasNoReversedEdge) (hκ : IsEdgePlaced g κ) (hc : IsCompatible x)
    (ho : ∀ t k, 7 ≤ k.val → x (t, k) = 0)
    (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b))
    (hx₂ : ∀ f b, arcSum (2 • x) f b = arcSum (2 • x) (g.partner f) (g.vertexMap f b))
    (hD : FlagMove.Develops (endPerm x) (sidePerm x) (g.sheetPerm hx)
      fun φ => κ (φ.tetrahedron, φ.face)) :
    FlagMove.Develops (endPerm (2 • x)) (sidePerm (2 • x)) (g.sheetPerm hx₂)
      fun φ => κ (φ.tetrahedron, φ.face) := by
  obtain ⟨U, hUs, hU⟩ := hκ
  set shift := fun φ : CellFlag x => κ (φ.tetrahedron, φ.face) with hshift
  have hsc := isFlipSimplyConnected_of_develops hD (g.isFlagSurface hx)
    (U := fun φ => U φ.tetrahedron φ.corner φ.far)
    (fun φ => hU (φ.tetrahedron, φ.face) φ.corner φ.far φ.corner_ne_far φ.face_ne_corner
      φ.face_ne_far)
    (fun φ => by
      show U φ.sideFlip.tetrahedron φ.sideFlip.corner φ.sideFlip.far = _
      unfold CellFlag.sideFlip flagAt
      split_ifs
      exacts [rfl, hUs _ _ _])
    (fun φ => rfl)
  set L := liftedFlips (endPerm x) (sidePerm x) (g.sheetPerm hx) shift
  have hLinv : ∀ k, Function.Involutive (L k) := by
    intro k y
    fin_cases k
    · exact Prod.ext ((g.isFlagSurface hx).invol₀ _) rfl
    · exact Prod.ext ((g.isFlagSurface hx).invol₁ _) rfl
    · refine Prod.ext ((g.isFlagSurface hx).invol₂ _) ?_
      show y.2 * shift y.1 * shift (g.sheetFlip hx y.1) = y.2
      simp only [hshift]
      rw [hU (y.1.tetrahedron, y.1.face) y.1.corner y.1.far y.1.corner_ne_far y.1.face_ne_corner
          y.1.face_ne_far,
        hU ((g.sheetFlip hx y.1).tetrahedron, (g.sheetFlip hx y.1).face)
          (g.sheetFlip hx y.1).corner (g.sheetFlip hx y.1).far
          (g.sheetFlip hx y.1).corner_ne_far (g.sheetFlip hx y.1).face_ne_corner
          (g.sheetFlip hx y.1).face_ne_far]
      simp [sheetFlip, g.partner_partner, g.vertexMap_partner, mul_assoc]
  obtain ⟨R, hR₀, hR₁, hR₂⟩ := exists_lifted_potential hsc hLinv sideTurn
    (fun φ => layerReversal (φ.pieceOf hc).2.1 φ.corner) (edgeDirection g)
    (fun φ => congrArg (fun p : τ × Fin 10 × ℕ => layerReversal p.2.1 φ.corner)
      (φ.endPerm_pieceOf hc).1)
    (sideTurn_eq_layerReversal hc ho) (sideTurn_eq_edgeDirection hrev)
    (edgeDirection_sheetFlip hx)
  exact hD.twoFold (doubleFlagEquiv x) sideTurn (fun φ d => rfl)
    (fun φ d => by rw [sidePerm_apply, sidePerm_apply]; exact doubleFlagEquiv_sideFlip φ d)
    (fun φ d => rfl) (fun φ d => rfl)
    R hR₀ hR₁ hR₂

end NormalSurfaces.Haken
