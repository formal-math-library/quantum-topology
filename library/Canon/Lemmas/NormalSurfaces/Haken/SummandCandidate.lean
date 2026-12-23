/-
The candidate among the summands of least developing coordinates.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.FlatLevels
import Canon.Lemmas.NormalSurfaces.Haken.Candidates
import Canon.Lemmas.NormalSurfaces.Haken.DevelopDouble
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.Spherical
import Canon.Lemmas.NormalSurfaces.Haken.LiftGluing
import Canon.Lemmas.NormalSurfaces.Pattern.PartSum

/-!
# The candidate among the summands

An indecomposable solution whose surface develops, with all classes of the lift infinite, gives a
candidate: it or its double is connected and two-sided, develops, and is no sphere, as the lifts
of a developing sphere are finite.  A summand of least size is indecomposable.

## Main results

* `NormalSurfaces.Haken.exists_candidate_of_indecomposable`: the candidate of one solution.
* `NormalSurfaces.Haken.exists_developing_candidate`: the candidate among the summands.

This file contains lemmas and auxiliary definitions only.
-/

open FlagSurface NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken

variable {τ G : Type} [Group G] {g : TetrahedralGluing τ} {κ : τ × Fin 4 → G}
  {x : τ × Fin 10 → ℕ}

/-- The flag below a flag of the lift, with its copy. -/
def flagAndCopy (ψ : CellFlag (liftCoordinates G x)) : CellFlag x × G :=
  (⟨ψ.tetrahedron.1, ψ.face, ψ.corner, ψ.far, ψ.index, ψ.face_ne_corner, ψ.face_ne_far,
    ψ.corner_ne_far, ψ.index_lt⟩, ψ.tetrahedron.2)

omit [Group G] in
/-- A flag of the lift is told by the flag below and the copy. -/
theorem flagAndCopy_injective :
    Function.Injective (flagAndCopy (G := G) (x := x)) := fun ψ ψ' e => by
  obtain ⟨φ, h, rfl⟩ := exists_liftFlag ψ
  obtain ⟨φ', h', rfl⟩ := exists_liftFlag ψ'
  obtain ⟨rfl, rfl⟩ : φ = φ' ∧ h = h' := Prod.ext_iff.1 e
  rfl

omit [Group G] in
/-- The flag below and the copy of a flag in one copy. -/
theorem flagAndCopy_liftFlag (φ : CellFlag x) (h : G) : flagAndCopy (liftFlag φ h) = (φ, h) :=
  rfl

variable (hκ : ∀ f, κ f * κ (g.partner f) = 1)

/-- **The lifts of spherical coordinates are finite.** -/
theorem finite_class_of_isSpherical [Finite τ] (hκ' : IsEdgePlaced g κ)
    (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b))
    (hs : FlagMove.IsSpherical (endPerm x) (sidePerm x) (g.sheetPerm hx))
    (ψ : CellFlag (liftCoordinates G x)) :
    {ψ' | flagSetoid (endPerm (liftCoordinates G x)) (sidePerm (liftCoordinates G x))
      ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)) ψ ψ'}.Finite := by
  obtain ⟨U, hUs, hU⟩ := hκ'
  refine hs.finite_liftClass (g.isFlagSurface hx) (shift := fun φ => κ (φ.tetrahedron, φ.face))
    (U := fun φ => U φ.tetrahedron φ.corner φ.far)
    (fun φ => hU (φ.tetrahedron, φ.face) φ.corner φ.far φ.corner_ne_far φ.face_ne_corner
      φ.face_ne_far)
    (fun φ => by
      rw [sidePerm_apply]
      unfold CellFlag.sideFlip flagAt
      split_ifs
      exacts [rfl, hUs _ _ _])
    (fun φ => rfl) flagAndCopy flagAndCopy_injective (fun ψ => ?_) (fun ψ => ?_) (fun ψ => ?_) ψ
  all_goals obtain ⟨φ, h, rfl⟩ := exists_liftFlag ψ
  · rw [endPerm_liftFlag, flagAndCopy_liftFlag, flagAndCopy_liftFlag]
  · rw [sidePerm_liftFlag, flagAndCopy_liftFlag, flagAndCopy_liftFlag]
  · rw [sheetPerm_liftFlag hκ hx, flagAndCopy_liftFlag, flagAndCopy_liftFlag]

/-- **When a class of the lift of a double is finite, so is the class below.** -/
theorem finite_class_of_double {φ : CellFlag x} {k : G}
    (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b))
    (hx₂ : ∀ f b, arcSum (2 • x) f b = arcSum (2 • x) (g.partner f) (g.vertexMap f b))
    (hfin : {ψ' | flagSetoid (endPerm (liftCoordinates G (2 • x)))
      (sidePerm (liftCoordinates G (2 • x))) ((liftGluing g κ hκ).sheetPerm
        (lift_matching hκ hx₂)) (liftFlag (doubleFlagEquiv x (φ, 0)) k) ψ'}.Finite) :
    {ψ' | flagSetoid (endPerm (liftCoordinates G x)) (sidePerm (liftCoordinates G x))
      ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)) (liftFlag φ k) ψ'}.Finite := by
  let below : CellFlag (liftCoordinates G (2 • x)) → CellFlag (liftCoordinates G x) := fun χ =>
    liftFlag ((doubleFlagEquiv x).symm (flagAndCopy χ).1).1 (flagAndCopy χ).2
  have hbelow : ∀ φ d h, below (liftFlag (doubleFlagEquiv x (φ, d)) h) = liftFlag φ h :=
    fun φ d h => by simp only [below, flagAndCopy_liftFlag, Equiv.symm_apply_apply]
  have hsurj : ∀ χ : CellFlag (liftCoordinates G (2 • x)), ∃ (φ : CellFlag x) (d : ZMod 2) (h : G),
      χ = liftFlag (doubleFlagEquiv x (φ, d)) h := fun χ => by
    obtain ⟨ω, h, rfl⟩ := exists_liftFlag χ
    obtain ⟨⟨φ₁, d⟩, rfl⟩ := (doubleFlagEquiv x).surjective ω
    exact ⟨φ₁, d, h, rfl⟩
  set s₂ := flagSetoid (endPerm (liftCoordinates G (2 • x))) (sidePerm (liftCoordinates G (2 • x)))
    ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx₂))
  let S := {ψ' | s₂ (liftFlag (doubleFlagEquiv x (φ, 0)) k) ψ'}
  refine (hfin.image below).subset fun ψ' hψ' => ?_
  have key : ∀ a b, flagSetoid (endPerm (liftCoordinates G x)) (sidePerm (liftCoordinates G x))
      ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)) a b →
      (a ∈ below '' S ↔ b ∈ below '' S) := by
    have hle : flagSetoid (endPerm (liftCoordinates G x)) (sidePerm (liftCoordinates G x))
        ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)) ≤
        Setoid.ker fun a => a ∈ below '' S := by
      have hiff : ∀ {r : Equiv.Perm (CellFlag (liftCoordinates G x))}
          {r' : Equiv.Perm (CellFlag (liftCoordinates G (2 • x)))},
          (∀ χ, below (r' χ) = r (below χ)) → (∀ χ, s₂ χ (r' χ)) → (∀ a, r (r a) = a) →
          ∀ a, (a ∈ below '' S) = (r a ∈ below '' S) := by
        intro r r' hc hr hinv a
        have hstep : ∀ a, a ∈ below '' S → r a ∈ below '' S := by
          rintro _ ⟨χ, hχ, rfl⟩
          exact ⟨r' χ, Setoid.trans' s₂ hχ (hr χ), hc χ⟩
        exact propext ⟨hstep a, fun e => hinv a ▸ hstep _ e⟩
      have hinvol := (liftGluing g κ hκ).isFlagSurface (lift_matching hκ hx)
      refine flagSetoid_le
        (hiff (r' := endPerm (liftCoordinates G (2 • x))) (fun χ => ?_)
          (flagSetoid_apply₀ _ _ _) hinvol.invol₀)
        (hiff (r' := sidePerm (liftCoordinates G (2 • x))) (fun χ => ?_)
          (flagSetoid_apply₁ _ _ _) hinvol.invol₁)
        (hiff (r' := (liftGluing g κ hκ).sheetPerm (lift_matching hκ hx₂)) (fun χ => ?_)
          (flagSetoid_apply₂ _ _ _) hinvol.invol₂)
      all_goals obtain ⟨φ', d, h, rfl⟩ := hsurj χ
      · rw [endPerm_liftFlag, hbelow, endPerm_liftFlag,
          show endPerm (2 • x) (doubleFlagEquiv x (φ', d)) =
            doubleFlagEquiv x (endPerm x φ', d) from rfl, hbelow]
      · rw [sidePerm_liftFlag, hbelow, sidePerm_liftFlag, sidePerm_apply,
          doubleFlagEquiv_sideFlip, hbelow, sidePerm_apply]
      · rw [sheetPerm_liftFlag hκ hx₂, hbelow, sheetPerm_liftFlag hκ hx,
          show g.sheetPerm hx₂ (doubleFlagEquiv x (φ', d)) =
            doubleFlagEquiv x (g.sheetPerm hx φ', d) from rfl,
          show ((doubleFlagEquiv x (φ', d)).tetrahedron, (doubleFlagEquiv x (φ', d)).face) =
            (φ'.tetrahedron, φ'.face) from rfl, hbelow]
    exact fun a b e => iff_of_eq (hle e)
  exact (key _ _ hψ').1 ⟨_, Setoid.refl' s₂ _, hbelow φ 0 k⟩

variable {n : ℕ} {g : TetrahedralGluing (Fin n)} {κ : Fin n × Fin 4 → G}
  {x : Fin n × Fin 10 → ℕ}

/-- Coordinates other than zero have a flag. -/
theorem nonempty_cellFlag (hc : IsCompatible x) (h : x ≠ 0) : Nonempty (CellFlag x) := by
  obtain ⟨⟨t, k⟩, hk⟩ := Function.ne_iff.1 h
  obtain ⟨s, hs⟩ := exists_isFlagSeat k
  obtain ⟨φ, -⟩ := CellFlag.exists_flag hc (p := (t, k, 0)) (Nat.pos_of_ne_zero hk) hs
  exact ⟨φ⟩

/-- Connected coordinates of Euler characteristic two are spherical. -/
theorem isSpherical_of_connected (hrev : g.HasNoReversedEdge) (hx : IsFlatCoordinates g x)
    (hcon : g.IsConnectedCoordinates x) (hχ : g.HasEulerCharacteristic x 2) :
    FlagMove.IsSpherical (endPerm x) (sidePerm x) (g.sheetPerm hx.matching) := by
  have hoct : ∀ t k, 7 ≤ k.val → x (t, k) ≤ 1 := fun t k h =>
    (hx.octagon t k h).trans_le zero_le_one
  obtain ⟨p, hp⟩ := hcon.1
  obtain ⟨φ₀⟩ := nonempty_cellFlag hx.compatible fun e => by simp [e] at hp
  have h1 : Nat.card (Quotient (flagSetoid (endPerm x) (sidePerm x)
      (g.sheetPerm hx.matching))) = 1 :=
    Nat.card_eq_one_iff_unique.2 ⟨⟨fun p q => Quotient.inductionOn₂ p q fun a b =>
      Quotient.sound (hcon.isConnected hx.compatible hoct hx.matching a b)⟩,
      ⟨Quotient.mk _ φ₀⟩⟩
  unfold FlagMove.IsSpherical FlagMove.defect
  rw [h1, ← HasEulerCharacteristic.eq_eulerChar g hx.matching hx.compatible hoct hrev hχ]
  rfl

/-- **The candidate of an indecomposable solution** that develops with infinite lifted classes. -/
theorem exists_candidate_of_indecomposable (hrev : g.HasNoReversedEdge)
    (hκ : IsEdgePlaced g κ) {h : Fin n × Fin 10 → ℕ}
    (hi : IsIndecomposableSolution g.matchingEquations h) (hh : IsFlatCoordinates g h)
    (hD : FlagMove.Develops (endPerm h) (sidePerm h) (g.sheetPerm hh.matching)
      fun φ => κ (φ.tetrahedron, φ.face))
    (hinf : ∀ ψ, {ψ' | flagSetoid (endPerm (liftCoordinates G h)) (sidePerm (liftCoordinates G h))
      ((liftGluing g κ hκ.mul_partner).sheetPerm (lift_matching hκ.mul_partner hh.matching))
        ψ ψ'}.Infinite) :
    ∃ (z : Fin n × Fin 10 → ℕ) (hz : IsFlatCoordinates g z),
      coordinateList z ∈ candidateList g.numberList ∧ g.IsConnectedCoordinates z ∧
        g.IsCoorientable z ∧ ¬ g.HasEulerCharacteristic z 2 ∧
          FlagMove.Develops (endPerm z) (sidePerm z) (g.sheetPerm hz.matching)
            fun φ => κ (φ.tetrahedron, φ.face) := by
  have hoc : octagonCount h = 0 := Finset.sum_eq_zero fun t _ => by
    simp [hh.octagon t 7 (by decide), hh.octagon t 8 (by decide), hh.octagon t 9 (by decide)]
  obtain ⟨φ⟩ := nonempty_cellFlag hh.compatible hi.1
  obtain ⟨z, hzl, hz, hzcon, hzco⟩ := exists_mem_candidateList hi hh.compatible hoc
  rcases hz with rfl | rfl
  · exact ⟨z, hh, hzl, hzcon, hzco, fun e => hinf (liftFlag φ 1)
      (finite_class_of_isSpherical hκ.mul_partner hκ hh.matching
        (isSpherical_of_connected hrev hh hzcon e) _), hD⟩
  · have h2m : ∀ f b, arcSum (2 • h) f b = arcSum (2 • h) (g.partner f) (g.vertexMap f b) :=
      fun f b => by rw [arcSum_two_nsmul, arcSum_two_nsmul, hh.matching f b]
    have h2 : IsFlatCoordinates g (2 • h) :=
      ⟨h2m, fun t k l hk hl hkl => (hh.compatible t k l hk hl hkl).imp
        (fun e => by simp [e]) fun e => by simp [e], fun t k hk => by simp [hh.octagon t k hk]⟩
    exact ⟨2 • h, h2, hzl, hzcon, hzco, fun e => hinf (liftFlag φ 1)
      (finite_class_of_double hκ.mul_partner hh.matching h2m
        (finite_class_of_isSpherical hκ.mul_partner hκ h2m
          (isSpherical_of_connected hrev h2 hzcon e) _)),
      develops_two_nsmul hrev hκ hh.compatible hh.octagon hh.matching h2m hD⟩

/-- Flags of sums. -/
theorem card_cellFlag_add (y z : Fin n × Fin 10 → ℕ) :
    Nat.card (CellFlag (y + z)) = Nat.card (CellFlag y) + Nat.card (CellFlag z) := by
  simp only [card_cellFlag, arcSum_add, Finset.sum_add_distrib, mul_add]

/-- **The candidate among the summands**: when of each size of a proper summand one develops with
infinite lifted classes, as the whole does, there is a candidate whose surface develops and is no
sphere. -/
theorem exists_developing_candidate (hrev : g.HasNoReversedEdge) (hκ : IsEdgePlaced g κ)
    (hx : IsFlatCoordinates g x) (hx0 : x ≠ 0)
    (hchoice : ∀ y, y ≤ x → y ≠ 0 →
      (∀ f b, arcSum y f b = arcSum y (g.partner f) (g.vertexMap f b)) →
      ∃ (h : Fin n × Fin 10 → ℕ) (hm : ∀ f b, arcSum h f b = arcSum h (g.partner f)
          (g.vertexMap f b)), h ≤ x ∧ Nat.card (CellFlag h) = Nat.card (CellFlag y) ∧
        FlagMove.Develops (endPerm h) (sidePerm h) (g.sheetPerm hm)
          (fun φ => κ (φ.tetrahedron, φ.face)) ∧
        ∀ ψ, {ψ' | flagSetoid (endPerm (liftCoordinates G h)) (sidePerm (liftCoordinates G h))
          ((liftGluing g κ hκ.mul_partner).sheetPerm (lift_matching hκ.mul_partner hm))
            ψ ψ'}.Infinite) :
    ∃ (z : Fin n × Fin 10 → ℕ) (hz : IsFlatCoordinates g z),
      coordinateList z ∈ candidateList g.numberList ∧ g.IsConnectedCoordinates z ∧
        g.IsCoorientable z ∧ ¬ g.HasEulerCharacteristic z 2 ∧
          FlagMove.Develops (endPerm z) (sidePerm z) (g.sheetPerm hz.matching)
            fun φ => κ (φ.tetrahedron, φ.face) := by
  classical
  let S : Set ℕ := {m | ∃ y, y ≤ x ∧ y ≠ 0 ∧
    (∀ f b, arcSum y f b = arcSum y (g.partner f) (g.vertexMap f b)) ∧
      Nat.card (CellFlag y) = m}
  have hS : ∃ m, m ∈ S := ⟨_, x, le_rfl, hx0, hx.matching, rfl⟩
  obtain ⟨y, hy, hy0, hym, hycard⟩ := Nat.find_spec hS
  obtain ⟨h, hm, hhx, hcard, hD, hinf⟩ := hchoice y hy hy0 hym
  have hpos : ∀ {w}, w ≤ x → w ≠ 0 → 0 < Nat.card (CellFlag w) := fun hw hw0 =>
    Nat.card_pos_iff.2 ⟨nonempty_cellFlag (hx.compatible.mono hw) hw0, inferInstance⟩
  have hh0 : h ≠ 0 := by
    rintro rfl
    have h1 := hpos hy hy0
    rw [card_cellFlag (x := (0 : Fin n × Fin 10 → ℕ))] at hcard
    simp [arcSum] at hcard
    omega
  have hi : IsIndecomposableSolution g.matchingEquations h := by
    refine ⟨hh0, (g.solvesAll_matchingEquations_iff h).2 hm, fun w hw hwh => ?_⟩
    by_contra hne
    rw [not_or] at hne
    have hwm := (g.solvesAll_matchingEquations_iff w).1 hw
    have hrest : h - w + w = h := funext fun i => Nat.sub_add_cancel (hwh i)
    have hr0 : h - w ≠ 0 := fun e => hne.2 (by rw [← hrest, e, zero_add])
    have hlt : Nat.card (CellFlag w) < Nat.card (CellFlag h) := by
      conv_rhs => rw [← hrest, card_cellFlag_add]
      have := hpos (w := h - w) (le_trans (fun i => Nat.sub_le (h i) (w i)) hhx) hr0
      omega
    have := Nat.find_min' hS ⟨w, hwh.trans hhx, hne.1, hwm, rfl⟩
    omega
  exact exists_candidate_of_indecomposable hrev hκ hi
    ⟨hm, hx.compatible.mono hhx, fun t k hk => Nat.le_zero.1 ((hhx _).trans (hx.octagon t k hk).le)⟩
    hD hinf

end NormalSurfaces.Haken
