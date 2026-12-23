import Canon.Lemmas.StateCircles.Rewire
import Canon.Lemmas.StateCircles.ThreeTransitions
import Canon.Lemmas.Perm.FirstReturn
import Canon.Lemmas.StateCircles.SubDiagram

/-!
# The closed curves of a diagram with some arcs rewired

Cut the arcs of a diagram at marked darts `att p` and choose a pairing `τ` of the darts at every
crossing.  The curves then are closed curves and strands between the free ends, so the free ends
are paired by an involution `π`.  However the ends are joined up again by a pairing `κ`, the
curves are those formed by `κ` and `π` and the closed curves of the cut diagram.

* `StateCircles.exists_rewirePartner`: the pairing `π` of the free ends.
* `StateCircles.exists_numCircles_rewire`: the count of the curves.
-/

namespace StateCircles

variable {H P : Type*} {α τ : H → H} {att : P → H}

/-- The marked darts are exactly the ends of cut arcs. -/
theorem rewire_id_eq_self_iff (hα : ∀ x, α x ≠ x) (hatt : Function.Injective att) (x : H) :
    rewire α att id x = x ↔ ∃ p, att p = x := by
  refine ⟨fun h => ?_, fun ⟨p, hp⟩ => hp ▸ rewire_att α hatt id p⟩
  by_contra hx
  rw [rewire_of_forall_ne α id fun p hp => hx ⟨p, hp⟩] at h
  exact hα x h

/-- **The pairing of the free ends.**  The strands of a diagram with the arcs at the marked darts
cut pair these darts. -/
theorem exists_rewirePartner [Finite H] (hα : ∀ x, α (α x) = x) (hα' : ∀ x, α x ≠ x)
    (hτ : ∀ x, τ (τ x) = x) (hτ' : ∀ x, τ x ≠ x) (hatt : Function.Injective att)
    (hcl : ∀ p, ∃ q, α (att p) = att q) :
    ∃ π : P → P, (∀ p, π p ≠ p) ∧ (∀ p, π (π p) = p) ∧
      (∀ p q, circleSetoid (rewire α att id) τ (att p) (att q) ↔ q = p ∨ q = π p) ∧
      ∀ χ : H → Bool, (∀ z, χ (τ z) = !χ z) → (∀ z, χ (α z) = !χ z) →
        ∀ p, χ (att (π p)) = !χ (att p) := by
  have ha : Function.Involutive (rewire α att id) :=
    rewire_rewire hα hatt hcl fun _ => rfl
  have part : ∀ p, ∃ q, q ≠ p ∧ circleSetoid (rewire α att id) τ (att p) (att q) ∧
      (∀ r, circleSetoid (rewire α att id) τ (att p) (att r) → r = p ∨ r = q) ∧
      ∀ χ : H → Bool, (∀ z, χ (τ z) = !χ z) → (∀ z, χ (α z) = !χ z) →
        χ (att q) = !χ (att p) := by
    intro p
    obtain ⟨y, hne, hy, hrel, huniq, hcol⟩ :=
      StateCircles.exists_partner (α := Function.Involutive.toPerm τ hτ)
        (τ := Function.Involutive.toPerm _ ha) hτ hτ' ha (rewire_att α hatt id p)
    have hle₁ : circleSetoid τ (rewire α att id) ≤ circleSetoid (rewire α att id) τ :=
      circleSetoid_le (fun x => circleSetoid_right _ _ x) fun x => circleSetoid_left _ _ x
    have hle₂ : circleSetoid (rewire α att id) τ ≤ circleSetoid τ (rewire α att id) :=
      circleSetoid_le (fun x => circleSetoid_right _ _ x) fun x => circleSetoid_left _ _ x
    obtain ⟨q, rfl⟩ := (rewire_id_eq_self_iff hα' hatt y).1 hy
    refine ⟨q, fun h => hne (h ▸ rfl), hle₁ hrel, fun r hr => ?_, fun χ h₁ h₂ => ?_⟩
    · exact (huniq _ (hle₂ hr) (rewire_att α hatt id r)).imp (fun h => hatt h) fun h => hatt h
    · refine hcol χ h₁ fun z hz => ?_
      have hz' : ∀ r, att r ≠ z := fun r hr => hz (hr ▸ rewire_att α hatt id r)
      show χ (rewire α att id z) = _
      rw [rewire_of_forall_ne α id hz', h₂]
  choose π hne hrel huniq hcol using part
  refine ⟨π, hne, fun p => ?_, fun p q => ⟨huniq p q, ?_⟩, fun χ h₁ h₂ p => hcol p χ h₁ h₂⟩
  · rcases huniq (π p) p (Setoid.symm' _ (hrel p)) with h | h
    · exact absurd h.symm (hne p)
    · exact h.symm
  · rintro (rfl | rfl)
    · exact Setoid.refl' _ _
    · exact hrel p

/-- **The curves of the diagram joined up again.**  If the strands of the cut diagram pair the
free ends by `π`, there is a number `c` such that, whatever the pairing `κ` of the free ends, the
diagram joined up by `κ` has the closed curves formed by `κ` and `π` and `c` more. -/
theorem exists_numCircles_rewire [Finite H] (hatt : Function.Injective att) {π : P → P}
    (hπ : ∀ p q, circleSetoid (rewire α att id) τ (att p) (att q) ↔ q = p ∨ q = π p) :
    ∃ c : ℕ, ∀ κ : P → P, numCircles (rewire α att κ) τ = numCircles κ π + c := by
  classical
  refine ⟨Nat.card (Quotient ((circleSetoid (rewire α att id) τ).comap (Subtype.val :
    {x // ∀ p, ¬ circleSetoid (rewire α att id) τ x (att p)} → H))), fun κ => ?_⟩
  set r₀ := circleSetoid (rewire α att id) τ with hr₀
  set r := circleSetoid (rewire α att κ) τ with hr
  set s := circleSetoid κ π with hs
  -- the cut curves lie inside the curves
  have hle : r₀ ≤ r := by
    refine Setoid.eqvGen_le ?_
    rintro x y (rfl | rfl)
    · by_cases hx : ∃ p, att p = x
      · obtain ⟨p, rfl⟩ := hx
        show r (att p) (rewire α att id (att p))
        rw [rewire_att α hatt]
        exact Setoid.refl' _ _
      · have hx' : ∀ p, att p ≠ x := fun p hp => hx ⟨p, hp⟩
        show r x (rewire α att id x)
        rw [rewire_of_forall_ne α id hx', ← rewire_of_forall_ne α κ hx']
        exact circleSetoid_apply_left _ τ x
    · exact circleSetoid_apply_right _ τ x
  -- the class of free ends on the cut curve through a dart
  have hwd : ∀ x p q, r₀ x (att p) → r₀ x (att q) → s p q := fun x p q hp hq => by
    rcases (hπ p q).1 (Setoid.trans' _ (Setoid.symm' _ hp) hq) with rfl | rfl
    · exact Setoid.refl' _ _
    · exact circleSetoid_apply_right κ π p
  have step : ∀ x y, r x y → ((∃ p, r₀ x (att p)) ↔ ∃ q, r₀ y (att q)) ∧
      (∀ p q, r₀ x (att p) → r₀ y (att q) → s p q) ∧
      ((∀ p, ¬ r₀ x (att p)) → r₀ x y) := by
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
      have same : r₀ x y → _ := fun h =>
        (⟨⟨fun ⟨p, hp⟩ => ⟨p, Setoid.trans' _ (Setoid.symm' _ h) hp⟩,
          fun ⟨p, hp⟩ => ⟨p, Setoid.trans' _ h hp⟩⟩,
          fun p q hp hq => hwd x p q hp (Setoid.trans' _ h hq), fun _ => h⟩ :
          ((∃ p, r₀ x (att p)) ↔ ∃ q, r₀ y (att q)) ∧
            (∀ p q, r₀ x (att p) → r₀ y (att q) → s p q) ∧
            ((∀ p, ¬ r₀ x (att p)) → r₀ x y))
      rcases hxy with rfl | rfl
      · by_cases hx : ∃ p, att p = x
        · obtain ⟨p₀, rfl⟩ := hx
          rw [rewire_att α hatt]
          refine ⟨⟨fun _ => ⟨κ p₀, Setoid.refl' _ _⟩, fun _ => ⟨p₀, Setoid.refl' _ _⟩⟩,
            fun p q hp hq => ?_, fun h => absurd (Setoid.refl' _ _) (h p₀)⟩
          exact Setoid.trans' _ (hwd _ p p₀ hp (Setoid.refl' _ _))
            (Setoid.trans' _ (circleSetoid_apply_left κ π p₀)
              (hwd _ (κ p₀) q (Setoid.refl' _ _) hq))
        · have hx' : ∀ p, att p ≠ x := fun p hp => hx ⟨p, hp⟩
          refine same ?_
          rw [rewire_of_forall_ne α κ hx', ← rewire_of_forall_ne α id hx']
          exact circleSetoid_apply_left _ τ x
      · exact same (circleSetoid_apply_right _ τ x)
    | refl x =>
      exact ⟨Iff.rfl, fun p q hp hq => hwd x p q hp hq, fun _ => Setoid.refl' _ _⟩
    | symm x y _ ih =>
      obtain ⟨h₁, h₂, h₃⟩ := ih
      refine ⟨h₁.symm, fun p q hp hq => Setoid.symm' _ (h₂ q p hq hp), fun h => ?_⟩
      refine Setoid.symm' _ (h₃ fun p hp => ?_)
      obtain ⟨q, hq⟩ := h₁.1 ⟨p, hp⟩
      exact h q hq
    | trans x y z _ _ ih₁ ih₂ =>
      obtain ⟨a₁, a₂, a₃⟩ := ih₁
      obtain ⟨b₁, b₂, b₃⟩ := ih₂
      refine ⟨a₁.trans b₁, fun p q hp hq => ?_, fun h => ?_⟩
      · obtain ⟨u, hu⟩ := a₁.1 ⟨p, hp⟩
        exact Setoid.trans' _ (a₂ p u hp hu) (b₂ u q hu hq)
      · have hy := a₃ h
        exact Setoid.trans' _ hy (b₃ fun p hp => h p (Setoid.trans' _ hy hp))
  have hPQ : ∀ p q, s p q ↔ r (att p) (att q) := by
    refine fun p q => ⟨?_, fun h => (step _ _ h).2.1 p q (Setoid.refl' _ _) (Setoid.refl' _ _)⟩
    intro h
    have : s ≤ r.comap att := by
      refine Setoid.eqvGen_le ?_
      rintro p q (rfl | rfl)
      · show r (att p) (att (κ p))
        rw [← rewire_att α hatt κ p]
        exact circleSetoid_apply_left _ τ _
      · exact hle ((hπ p (π p)).2 (Or.inr rfl))
    exact this h
  have hcount := Setoid.card_quotient_eq_add_card_not_range r s att hPQ
  rw [Setoid.card_not_range_eq_card_quotient_comap] at hcount
  have hmiss : ∀ x, (∀ p, ¬ r₀ x (att p)) ↔ ∀ p, ¬ r x (att p) := fun x =>
    ⟨fun h p hp => by
      obtain ⟨q, hq⟩ := (step _ _ hp).1.2 ⟨p, Setoid.refl' _ _⟩
      exact h q hq, fun h p hp => h p (hle hp)⟩
  have hcongr : Nat.card (Quotient (r.comap (Subtype.val : {x // ∀ p, ¬ r x (att p)} → H))) =
      Nat.card (Quotient (r₀.comap (Subtype.val : {x // ∀ p, ¬ r₀ x (att p)} → H))) := by
    refine (Nat.card_congr (Quotient.congr (Equiv.subtypeEquivRight hmiss) ?_)).symm
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨fun h => hle h, fun h => (step _ _ h).2.2 hx⟩
  unfold numCircles
  rw [hcount, hcongr]

end StateCircles
