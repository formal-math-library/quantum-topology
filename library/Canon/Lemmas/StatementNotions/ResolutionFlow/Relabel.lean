/-
Labels away from a resolution configuration.
-/
import Canon.Lemmas.Khovanov.BurnsideBridge
import Canon.Lemmas.Khovanov.LadybugBetween
import Canon.Lemmas.StateCircles.GenusZero
import Canon.Lemmas.StatementNotions.ResolutionFlow.Moduli

/-!
# Labels away from a resolution configuration

The circles of a link diagram that meet none of the crossings at which two states `v` and `u` differ
are circles of both states, and of all states between them.  Along the order of labelled resolution
configurations their labels do not change, and they have no influence on the labels of the other
circles.

## Main results

* `StatementNotions.Precedes.relabel`: the labels of these circles can be changed along a chain.
* `StatementNotions.existsUnique_relabel`: the labelled configurations between two given ones
  correspond to those between two others with the same labels on the circles that meet the
  crossings.
-/

open Diagram KhovanovB CubeChains

namespace StatementNotions

variable {D : PD} {v u w w' : D.State}

/-- The circle `Z` of a state passes through a crossing at which the states `v` and `u` differ. -/
def IsCut (v u : D.State) (Z : D.Circle w) : Prop :=
  ∃ (c : D.Crossing) (i : ZMod 4), v c ≠ u c ∧ D.dartCircle w (c, i) = Z

section Circles

variable (h : ∀ c, v c = u c → w c = w' c)

include h

/-- A circle that meets none of the crossings is a circle of every state that differs only there. -/
theorem dartCircle_eq_iff_of_not_isCut {d : D.Dart} (hd : ¬ IsCut v u (D.dartCircle w d))
    (x : D.Dart) : D.dartCircle w x = D.dartCircle w d ↔ D.dartCircle w' x = D.dartCircle w' d := by
  have agree (x : D.Dart) (hx : D.dartCircle w x = D.dartCircle w d) :
      D.smooth w' x = D.smooth w x := by
    unfold PD.smooth
    rw [h x.1 (by_contra fun hne => hd ⟨x.1, x.2, hne, hx⟩)]
  constructor
  · intro hx
    exact (D.dartCircle_eq_iff_circleSetoid w' _ _).2 ((StateCircles.circleSetoid D.edge _).symm'
      (StateCircles.circleSetoid_of_agree (τ := D.smooth w) (d := d)
        (fun y hy => agree y ((D.dartCircle_eq_iff_circleSetoid w _ _).2 hy).symm)
        ((D.dartCircle_eq_iff_circleSetoid w _ _).1 hx.symm)
        ((StateCircles.circleSetoid D.edge _).refl' d)))
  · intro hx
    have hle : StateCircles.circleSetoid D.edge (D.smooth w') ≤
        Setoid.ker fun x => D.dartCircle w x = D.dartCircle w d := by
      refine Setoid.eqvGen_le ?_
      rintro x _ (rfl | rfl)
      · exact congrArg (· = _) (D.dartCircle_edge w x).symm
      · refine propext ⟨fun hx => ?_, fun hx => ?_⟩
        · rw [agree x hx]
          exact (D.dartCircle_smooth w x).trans hx
        · have h' := agree _ hx
          rw [D.smooth_involutive w' x] at h'
          rw [h']
          exact (D.dartCircle_smooth w _).trans hx
    exact (hle ((D.dartCircle_eq_iff_circleSetoid w' _ _).1 hx)).mpr rfl

/-- Whether a circle meets one of the crossings can be seen in every state that differs only
there. -/
theorem isCut_of_isCut {e : D.Edge} (he : IsCut v u (D.circleOf w' e)) :
    IsCut v u (D.circleOf w e) := by
  by_contra hw
  obtain ⟨c, i, hc, he⟩ := he
  obtain ⟨⟨d⟩⟩ | l := e
  · exact hw ⟨c, i, hc, (dartCircle_eq_iff_of_not_isCut h hw (c, i)).2 he⟩
  · exact D.dartCircle_ne_loopCircle w' _ l he

/-- Two arcs on one circle that meets none of the crossings are on one circle in every state that
differs only there. -/
theorem circleOf_eq_of_not_isCut {e e' : D.Edge} (he : ¬ IsCut v u (D.circleOf w e))
    (hee : D.circleOf w e' = D.circleOf w e) : D.circleOf w' e' = D.circleOf w' e := by
  obtain ⟨⟨d⟩⟩ | l := e <;> obtain ⟨⟨d'⟩⟩ | l' := e'
  · exact (dartCircle_eq_iff_of_not_isCut h he d').1 hee
  · exact absurd hee.symm (D.dartCircle_ne_loopCircle w d l')
  · exact absurd hee (D.dartCircle_ne_loopCircle w d' l)
  · exact congrArg (D.loopCircle w') (D.loopCircle_injective w hee)

end Circles

open Classical in
/-- The labels of `Z` on the circles that pass through one of the crossings at which `v` and `u`
differ, and the labels of the state `v` on the other circles. -/
noncomputable def relabel (u : D.State) (Y : D.Circle v → Bool) (Z : D.Circle w → Bool) :
    D.Circle w → Bool :=
  fun C => if IsCut v u C then Z C else
    Y (D.circleOf v (Function.surjInv (D.circleOf_surjective w) C))

open Classical in
/-- The new labels, seen on the arcs. -/
theorem relabel_circleOf (h : ∀ c, v c = u c → w c = v c) (Y : D.Circle v → Bool)
    (Z : D.Circle w → Bool) (e : D.Edge) : relabel u Y Z (D.circleOf w e) =
      if IsCut v u (D.circleOf v e) then Z (D.circleOf w e) else Y (D.circleOf v e) := by
  have hiff : IsCut v u (D.circleOf w e) ↔ IsCut v u (D.circleOf v e) :=
    ⟨isCut_of_isCut fun c hc => (h c hc).symm, isCut_of_isCut h⟩
  unfold relabel
  simp only [hiff]
  split
  · rfl
  · rename_i he
    exact congrArg Y (circleOf_eq_of_not_isCut h (mt hiff.1 he)
      (Function.surjInv_eq (D.circleOf_surjective w) _))

/-- A step between two states, seen on the arcs: it changes one crossing at which `v` and `u`
differ. -/
theorem exists_edge_of_differentialCoeff {z₁ z₂ : EnhancedState D}
    (hz : differentialCoeff D z₂ z₁ ≠ 0) (h₁ : ∀ c, v c ≤ z₁.state c)
    (h₂ : ∀ c, z₂.state c ≤ u c) : ∃ c, v c ≠ u c ∧ z₁.state c = false ∧
      z₂.state = Function.update z₁.state c true := by
  obtain ⟨c, hc, hc'⟩ := LadybugBetween.exists_update_of_incidence_ne_zero hz
  refine ⟨c, fun h => ?_, hc, hc'⟩
  have h₁' := h₁ c
  have h₂' := h₂ c
  rw [hc, h] at h₁'
  rw [hc', Function.update_self] at h₂'
  exact absurd (h₂'.trans h₁') (by decide)

/-- A state between `v` and `u` is `v` where these agree. -/
theorem state_eq_of_le (h₁ : ∀ c, v c ≤ w c) (h₂ : ∀ c, w c ≤ u c) (c : D.Crossing)
    (hc : v c = u c) : w c = v c :=
  le_antisymm ((h₂ c).trans hc.ge) (h₁ c)

/-- The labels of the circles that meet none of the crossings can be changed along a step. -/
theorem differentialCoeff_relabel {z₁ z₂ : EnhancedState D} (hz : differentialCoeff D z₂ z₁ ≠ 0)
    (h₁ : ∀ c, v c ≤ z₁.state c) (h₂ : ∀ c, z₂.state c ≤ u c) (Y : D.Circle v → Bool) :
    differentialCoeff D ⟨z₂.state, relabel u Y z₂.label⟩ ⟨z₁.state, relabel u Y z₁.label⟩ ≠ 0 := by
  classical
  obtain ⟨c, hcut, hc, hc'⟩ := exists_edge_of_differentialCoeff hz h₁ h₂
  have h := state_eq_of_le h₁ fun c => (state_le_of_differentialCoeff_ne_zero hz c).trans (h₂ c)
  have h' := state_eq_of_le (fun c => (h₁ c).trans (state_le_of_differentialCoeff_ne_zero hz c)) h₂
  obtain ⟨w, Z⟩ := z₁
  obtain ⟨w', Z'⟩ := z₂
  obtain rfl : w' = Function.update w c true := hc'
  have hp (i : ZMod 4) : IsCut v u (D.circleOf v (D.edgeOf (c, i))) := ⟨c, i, hcut, rfl⟩
  have hz' := (BurnsideBridge.incidence_ne_zero_iff_edge_zero D.isPlanar w c hc Z Z').1 hz
  refine (BurnsideBridge.incidence_ne_zero_iff_edge_zero D.isPlanar w c hc _ _).2
    ⟨fun _ _ he => congrArg (relabel u Y Z) he, fun _ _ he => congrArg (relabel u Y Z') he, ?_⟩
  simp only [Function.comp_apply, relabel_circleOf h, relabel_circleOf h', if_pos (hp _)]
  refine ⟨fun e he he' => ?_, hz'.2.2.2⟩
  split
  · exact hz'.off he he'
  · rfl

/-- **The labels of the circles that meet none of the crossings can be changed along a chain.** -/
theorem Precedes.relabel {z₁ z₂ : EnhancedState D} (hz : Precedes z₁ z₂)
    (h₁ : ∀ c, v c ≤ z₁.state c) (h₂ : ∀ c, z₂.state c ≤ u c) (Y : D.Circle v → Bool) :
    Precedes ⟨z₁.state, StatementNotions.relabel u Y z₁.label⟩
      ⟨z₂.state, StatementNotions.relabel u Y z₂.label⟩ := by
  induction hz with
  | refl => exact .refl
  | tail hb hz ih =>
    exact (ih fun c => (state_le_of_differentialCoeff_ne_zero hz c).trans (h₂ c)).tail
      (differentialCoeff_relabel hz (fun c => (h₁ c).trans (Precedes.state_le hb c)) h₂ Y)

/-- The labels of the circles that meet none of the crossings do not change along a chain. -/
theorem Precedes.label_eq {z₁ z₂ : EnhancedState D} (hz : Precedes z₁ z₂)
    (h₁ : ∀ c, v c ≤ z₁.state c) (h₂ : ∀ c, z₂.state c ≤ u c) {e : D.Edge}
    (he : ¬ IsCut v u (D.circleOf v e)) :
    z₂.label (D.circleOf z₂.state e) = z₁.label (D.circleOf z₁.state e) := by
  induction hz with
  | refl => rfl
  | @tail b z₂ hb hz ih =>
    have h₂' (c : D.Crossing) := (state_le_of_differentialCoeff_ne_zero hz c).trans (h₂ c)
    have h₁' (c : D.Crossing) := (h₁ c).trans (Precedes.state_le hb c)
    rw [← ih h₂']
    obtain ⟨c, hcut, hc, hc'⟩ := exists_edge_of_differentialCoeff hz h₁' h₂
    have h := state_eq_of_le h₁' h₂'
    obtain ⟨w, Z⟩ := b
    obtain ⟨w', Z'⟩ := z₂
    obtain rfl : w' = Function.update w c true := hc'
    have hp (i : ZMod 4) (hi : D.circleOf w e = D.circleOf w (D.edgeOf (c, i))) : False :=
      he (isCut_of_isCut (fun c hc => (h c hc).symm) ⟨c, i, hcut, hi.symm⟩)
    exact ((BurnsideBridge.incidence_ne_zero_iff_edge_zero D.isPlanar w c hc Z Z').1 hz).off (hp 0)
      (hp 2)

/-- The labels can be changed back. -/
theorem relabel_relabel {Y : D.Circle v → Bool} {Z : D.Circle w → Bool}
    (h : Precedes ⟨v, Y⟩ ⟨w, Z⟩) (hw : ∀ c, w c ≤ u c) (Y' : D.Circle v → Bool) :
    relabel u Y (relabel u Y' Z) = Z := by
  classical
  have hw' := state_eq_of_le h.state_le hw
  funext C
  obtain ⟨e, rfl⟩ := D.circleOf_surjective w C
  rw [relabel_circleOf hw', relabel_circleOf hw']
  split
  · rfl
  · rename_i he
    exact (h.label_eq (fun _ => le_rfl) hw he).symm

/-- The ends of an interval of the Khovanov flow category remain the ends of an interval if the
labels of the circles that meet none of the crossings are changed. -/
theorem isFlowInterval_relabel {s : D.State} {a b : D.Crossing} {W : D.Circle s → Bool}
    {Z : D.Circle (Function.update s a true) → Bool}
    {Z' : D.Circle (Function.update s b true) → Bool} {x : EnhancedState D}
    (h : Published3.IsFlowInterval D s a b W Z Z' x) (h₁ : ∀ c, v c ≤ s c)
    (h₂ : ∀ c, x.state c ≤ u c) (Y : D.Circle v → Bool) :
    Published3.IsFlowInterval D s a b (relabel u Y W) (relabel u Y Z) (relabel u Y Z')
      ⟨x.state, relabel u Y x.label⟩ := by
  obtain ⟨hab, ⟨hZ, hxZ⟩, ⟨hZ', hxZ'⟩, hm⟩ := h
  have le {z₁ z₂ : EnhancedState D} (hz : differentialCoeff D z₂ z₁ ≠ 0) :=
    state_le_of_differentialCoeff_ne_zero hz
  refine ⟨hab, ⟨differentialCoeff_relabel hZ h₁ (fun c => (le hxZ c).trans (h₂ c)) Y,
      differentialCoeff_relabel hxZ (fun c => (h₁ c).trans (le hZ c)) h₂ Y⟩,
    ⟨differentialCoeff_relabel hZ' h₁ (fun c => (le hxZ' c).trans (h₂ c)) Y,
      differentialCoeff_relabel hxZ' (fun c => (h₁ c).trans (le hZ' c)) h₂ Y⟩, ?_⟩
  rintro hl _ _ ⟨i, hi, rfl, rfl⟩
  have ha : v a ≠ u a := fun e => by
    have h₁' := h₁ a
    have h₂' := (le hxZ a).trans (h₂ a)
    dsimp only at h₂'
    rw [hl.2.1, e] at h₁'
    rw [Function.update_self] at h₂'
    exact absurd (h₂'.trans h₁') (by decide)
  have hZ := hm hl _ _ ⟨i, hi, rfl, rfl⟩
  unfold relabel
  rw [if_pos ⟨a, i, ha, rfl⟩, if_pos ⟨a, i, ha, rfl⟩]
  exact hZ

/-- **The labelled configurations between two given ones.**  They correspond to those between two
others over the same states that have the same labels on the circles through the crossings at which
the two states differ. -/
theorem existsUnique_relabel {Y Y' : D.Circle v → Bool} {Z : D.Circle w → Bool}
    {X X' : D.Circle u → Bool} (h₁ : Precedes ⟨v, Y⟩ ⟨w, Z⟩) (h₂ : Precedes ⟨w, Z⟩ ⟨u, X⟩)
    (h : Precedes ⟨v, Y'⟩ ⟨u, X'⟩) (hY : ∀ C : CutCircle D v u v, Y' C.1 = Y C.1)
    (hX : ∀ C : CutCircle D v u u, X' C.1 = X C.1) :
    ∃! Z' : D.Circle w → Bool, (∀ C : CutCircle D v u w, Z' C.1 = Z C.1) ∧
      Precedes ⟨v, Y'⟩ ⟨w, Z'⟩ ∧ Precedes ⟨w, Z'⟩ ⟨u, X'⟩ := by
  classical
  have hv := state_eq_of_le (w := v) (fun _ => le_rfl) h.state_le
  have hw := state_eq_of_le h₁.state_le h₂.state_le
  have hu := state_eq_of_le (w := u) h.state_le fun _ => le_rfl
  have e₁ : relabel u Y' Y = Y' := by
    funext C
    obtain ⟨e, rfl⟩ := D.circleOf_surjective v C
    rw [relabel_circleOf hv]
    split
    · rename_i he
      exact (hY ⟨_, he⟩).symm
    · rfl
  have e₂ : relabel u Y' X = X' := by
    funext C
    obtain ⟨e, rfl⟩ := D.circleOf_surjective u C
    rw [relabel_circleOf hu]
    split
    · rename_i he
      exact (hX ⟨_, isCut_of_isCut hu he⟩).symm
    · rename_i he
      exact (h.label_eq (fun _ => le_rfl) (fun _ => le_rfl) he).symm
  have h₁' := h₁.relabel (fun _ => le_rfl) h₂.state_le Y'
  have h₂' := h₂.relabel h₁.state_le (fun _ => le_rfl) Y'
  dsimp only at h₁' h₂'
  rw [e₁] at h₁'
  rw [e₂] at h₂'
  refine ⟨relabel u Y' Z, ⟨fun C => if_pos C.2, h₁', h₂'⟩, ?_⟩
  rintro Z' ⟨hZ, h₁'', -⟩
  funext C
  obtain ⟨e, rfl⟩ := D.circleOf_surjective w C
  rw [relabel_circleOf hw]
  split
  · rename_i he
    exact hZ ⟨_, isCut_of_isCut hw he⟩
  · rename_i he
    exact h₁''.label_eq (fun _ => le_rfl) h₂.state_le he

/-- **The generators between two others** correspond to the labelled configurations between the two
that these cut out. -/
theorem existsUnique_between {y x : EnhancedState D} (h : Precedes y x)
    (E : h.configuration.Between) : ∃! z : EnhancedState D, ∃ (h₁ : Precedes y z)
      (h₂ : Precedes z x), h₁.between h₂ = E := by
  obtain ⟨w, Z₀, Y, Z, X, hY, rfl, hX, h₁, h₂⟩ := E
  obtain ⟨Z', ⟨hZ, h₁', h₂'⟩, hu⟩ := existsUnique_relabel h₁ h₂ h
    (fun C => congrFun hY.symm C) fun C => congrFun hX.symm C
  refine ⟨⟨w, Z'⟩, ⟨h₁', h₂', ?_⟩, ?_⟩
  · unfold Precedes.between
    congr 1
    exact funext hZ
  · rintro ⟨w', Z''⟩ ⟨h₁'', h₂'', he⟩
    obtain ⟨rfl, he⟩ := DecoratedConfiguration.Between.mk.inj he
    rw [hu Z'' ⟨congrFun (eq_of_heq he), h₁'', h₂''⟩]

end StatementNotions
