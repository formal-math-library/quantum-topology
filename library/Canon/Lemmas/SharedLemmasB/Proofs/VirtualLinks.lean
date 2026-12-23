import Canon.Bridge.Proofs.Virtual.GaussMovesBack
import Canon.Lemmas.GaussDiagram.ToLinkGauss
import Canon.Virtual.VirtualKnot

/-!
# Virtual links and virtual knots

`VirtualLink` and `Canon.VirtualLink` are both the Gauss diagrams on any number of circles up to
the Reidemeister moves.  The first marks the tail of an arrow by `false` and compares diagrams by
the arrows that are left out, the second marks the tail by `true` and compares them by bijections.
A Gauss diagram has the same class in both.  In the same way `Canon.VirtualKnot`, the virtual
links given on one circle, is `Virtual.VirtualKnot`, the Gauss diagrams on one circle up to the
moves between diagrams on one circle: the moves on any number of circles join no more of them.

## Main results

* `SharedLemmasB.exists_virtualLink_equiv`: the virtual links agree.
* `SharedLemmasB.exists_virtualKnot_equiv`: the virtual knots agree.
-/

open Function GaussDiagramB

namespace SharedLemmasB

/-- The same Gauss diagram with the tails of the arrows marked by `true`. -/
abbrev successorForm (A : LinkGaussDiagram) : Canon.GaussDiagram where
  numArrows := A.m
  numEmptyCircles := A.free
  next := (endFlip A.m).permCongr A.next
  isPositive a := decide (A.sign a = 1)

/-- A Gauss diagram is determined by its form with the other marking. -/
theorem successorForm_injective : Injective successorForm := by
  rintro ⟨m, f, s, k⟩ ⟨m', f', s', k'⟩ h
  simp only [successorForm, Canon.GaussDiagram.mk.injEq] at h
  obtain ⟨rfl, rfl, h1, h2⟩ := h
  obtain rfl : f = f' := (endFlip m).permCongr.injective (eq_of_heq h1)
  obtain rfl : s = s' := funext fun a => by
    have := congrFun (eq_of_heq h2) a
    rcases Int.units_eq_one_or (s a) with ha | ha <;>
      rcases Int.units_eq_one_or (s' a) with hb | hb <;> simp [ha, hb] at this ⊢
  rfl

/-- Every Gauss diagram on unnumbered circles comes from one on numbered circles. -/
theorem exists_toLinkGauss_eq (A : LinkGaussDiagram) {n : ℕ}
    (h : (successorForm A).numCircles = n) : ∃ G : GaussDiagramB n, G.toLinkGauss = A := by
  obtain ⟨G, hG⟩ := exists_toSuccessor_eq (successorForm A) h
  exact ⟨G, successorForm_injective hG⟩

/-- Both forms of a Gauss diagram have the same circles. -/
theorem numCircles_successorForm (A : LinkGaussDiagram) :
    (successorForm A).numCircles = A.numCircles := by
  obtain ⟨G, hG⟩ := exists_toLinkGauss_eq A rfl
  rw [← hG, numCircles_toLinkGauss]
  exact G.numCircles_toSuccessor

/-- Steps along the circles correspond. -/
theorem successorForm_iterate (A : LinkGaussDiagram) (k : ℕ) (x : Fin A.m × Bool) :
    (successorForm A).next^[k] (endFlip A.m x) = endFlip A.m ((A.next ^ k) x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', ih, pow_succ', Equiv.Perm.mul_apply]
    exact congrArg (endFlip A.m ∘ A.next) ((endFlip A.m).symm_apply_apply _)

/-- One step along a circle. -/
theorem successorForm_next (A : LinkGaussDiagram) {x y : Fin A.m × Bool} (h : A.next x = y) :
    (successorForm A).next (endFlip A.m x) = endFlip A.m y := by
  simpa [h] using successorForm_iterate A 1 x

/-- Deleting arrows is erasing them. -/
theorem isErasure_successorForm {A B : LinkGaussDiagram} {S : Finset (Fin A.m)}
    (h : A.IsDeletion S B) : (successorForm A).IsErasure (successorForm B) S := by
  obtain ⟨e, hr, hs, hn, hc⟩ := h
  refine ⟨by rw [numCircles_successorForm, numCircles_successorForm, hc], e, fun a => ?_,
    fun a => by simp only [hs], fun x => ?_⟩
  · rw [hr]
    simp
  · obtain ⟨y, rfl⟩ := (endFlip B.m).surjective x
    obtain ⟨k, hk, hk', hj⟩ := (hn y (B.next y)).1 rfl
    refine ⟨k, hk, ?_, fun j h0 h1 => ?_⟩
    · refine (successorForm_iterate A k (Prod.map e id y)).trans ?_
      rw [hk', successorForm_next B rfl]
      rfl
    · show ((successorForm A).next^[j] (endFlip A.m (Prod.map e id y))).1 ∈ S
      rw [successorForm_iterate]
      exact hj j h0 h1

/-- The exchange of three pairs of arrow ends is its own inverse, and is the same exchange in the
other marking. -/
theorem triangle_permCongr {m : ℕ} {a b c : Fin m} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (p : Equiv.Perm (Fin m × Bool)) :
    (endFlip m).permCongr
        (Equiv.swap (a, false) (b, false) * Equiv.swap (c, false) (a, true) *
            Equiv.swap (b, true) (c, true) * p *
          (Equiv.swap (a, false) (b, false) * Equiv.swap (c, false) (a, true) *
            Equiv.swap (b, true) (c, true))⁻¹) =
      Equiv.swap (a, true) (b, true) * Equiv.swap (a, false) (c, true) *
          Equiv.swap (b, false) (c, false) * (endFlip m).permCongr p *
        (Equiv.swap (a, true) (b, true) * Equiv.swap (a, false) (c, true) *
          Equiv.swap (b, false) (c, false)) := by
  have h : ∀ x y : Fin m × Bool, (endFlip m).permCongr (Equiv.swap x y) =
      Equiv.swap (endFlip m x) (endFlip m y) := fun x y =>
    Equiv.symm_trans_swap_trans x y (endFlip m)
  have d1 := (Equiv.Perm.disjoint_swap_swap (x := (a, true)) (y := (b, true)) (z := (a, false))
    (t := (c, true)) (by simp [hab, hbc, hac])).commute
  have d2 := (Equiv.Perm.disjoint_swap_swap (x := (a, true)) (y := (b, true)) (z := (b, false))
    (t := (c, false)) (by simp [hab, hbc, hac])).commute
  have d3 := (Equiv.Perm.disjoint_swap_swap (x := (a, false)) (y := (c, true)) (z := (b, false))
    (t := (c, false)) (by simp [hab, hbc, hac])).commute
  simp only [mul_inv_rev, Equiv.swap_inv, Equiv.permCongr_mul, h, endFlip_apply, Bool.not_false,
    Bool.not_true]
  rw [Equiv.swap_comm (c, true) (a, false), ← d1.eq, ← mul_assoc (Equiv.swap (b, false) _), ← d2.eq,
    mul_assoc (Equiv.swap (a, true) _) (Equiv.swap (b, false) _), ← d3.eq, ← mul_assoc _ _
      (Equiv.swap (b, false) _)]

/-- The three arrows of a third move, with the two markings. -/
theorem isThirdMove_successorForm {A : LinkGaussDiagram} {x : Fin 3 → Fin A.m} {f : Fin 3 → ℤˣ}
    (h : A.IsTriangle x f) :
    (successorForm A).IsThirdMove (successorForm ⟨A.m,
      Equiv.swap (x 2, false) (x 1, false) * Equiv.swap (x 0, false) (x 2, true) *
          Equiv.swap (x 1, true) (x 0, true) * A.next *
        (Equiv.swap (x 2, false) (x 1, false) * Equiv.swap (x 0, false) (x 2, true) *
          Equiv.swap (x 1, true) (x 0, true))⁻¹, A.sign, A.free⟩) := by
  obtain ⟨hf, hx, h1, h2⟩ := h
  have hab : x 2 ≠ x 1 := hx.ne (by decide)
  have hbc : x 1 ≠ x 0 := hx.ne (by decide)
  have hac : x 2 ≠ x 0 := hx.ne (by decide)
  have hf0 : (f 0 = 1 → A.next (x 2, false) = (x 1, false)) ∧
    (f 0 = -1 → A.next (x 1, false) = (x 2, false)) := hf 0
  have hf1 : (f 1 = 1 → A.next (x 0, false) = (x 2, true)) ∧
    (f 1 = -1 → A.next (x 2, true) = (x 0, false)) := hf 1
  have hf2 : (f 2 = 1 → A.next (x 1, true) = (x 0, true)) ∧
    (f 2 = -1 → A.next (x 0, true) = (x 1, true)) := hf 2
  have hsign : ∀ s t u a b c : ℤˣ, s * 1 * a * -b = u * 1 * b * -c →
      u * 1 * b * -c = t * (-1) * c * -a →
      (decide (b = -1) = decide (c = 1) ↔ decide (s = 1) = decide (t = 1)) ∧
        (decide (a = 1) = decide (b = -1) ↔ decide (t = 1) = decide (u = 1)) := by decide
  have hs := hsign (A.sign (x 2)) (A.sign (x 1)) (A.sign (x 0)) (f 0) (f 1) (f 2) h1 h2
  refine ⟨x 2, x 1, x 0, hab, hbc, hac, decide (f 0 = 1), decide (f 1 = -1), decide (f 2 = 1),
    ?_, ?_, ?_, hs.1, hs.2, rfl, Equiv.refl _, fun _ => rfl, fun v => ?_⟩
  · rcases Int.units_eq_one_or (f 0) with h | h
    · simpa [h] using successorForm_next A (hf0.1 h)
    · simpa [h] using successorForm_next A (hf0.2 h)
  · rcases Int.units_eq_one_or (f 1) with h | h
    · simpa [h] using successorForm_next A (hf1.1 h)
    · simpa [h] using successorForm_next A (hf1.2 h)
  · rcases Int.units_eq_one_or (f 2) with h | h
    · simpa [h] using successorForm_next A (hf2.1 h)
    · simpa [h] using successorForm_next A (hf2.2 h)
  · exact congrArg (fun q : Equiv.Perm _ => q v) (triangle_permCongr hab hbc hac A.next)

/-- One step between Gauss diagrams is a chain of steps in the other form. -/
theorem isVirtuallyEquivalent_of_move {A B : LinkGaussDiagram} (h : A.Move B) :
    (successorForm A).IsVirtuallyEquivalent (successorForm B) := by
  rcases h with h | ⟨a, ha, h⟩ | ⟨a, b, hab, hs, ht, hh, h⟩ | ⟨x, f, hT, rfl⟩
  · have hA : A.IsDeletion ∅ A := LinkGaussDiagram.isDeletion_empty_of_equiv (Equiv.refl _)
      (fun _ => rfl) (fun _ => rfl) rfl
    exact .rel _ _ (Or.inl (Canon.GaussDiagram.isIso_of_isErasure (isErasure_successorForm hA)
      (isErasure_successorForm h)))
  · refine .rel _ _ (Or.inr (Or.inl ?_))
    rcases ha with ha | ha
    · exact ⟨a, true, successorForm_next A ha, isErasure_successorForm h⟩
    · exact ⟨a, false, successorForm_next A ha, isErasure_successorForm h⟩
  · refine .rel _ _ (Or.inr (Or.inr (Or.inl ⟨a, b, hab, ?_, ht.imp (successorForm_next A)
      (successorForm_next A), hh.imp (successorForm_next A) (successorForm_next A),
      isErasure_successorForm h⟩)))
    rcases Int.units_eq_one_or (A.sign a) with ha | ha <;> simp [hs, ha]
  · exact .rel _ _ (Or.inr (Or.inr (Or.inr (isThirdMove_successorForm hT))))

/-- **Virtual links.**  A Gauss diagram on any number of circles has the same class for the moves of
`VirtualLink` and for those of `Canon.VirtualLink`. -/
theorem exists_virtualLink_equiv :
    ∃ e : VirtualLink ≃ Canon.VirtualLink, ∀ A : LinkGaussDiagram,
      e (Quot.mk _ A) = (successorForm A).toVirtualLink := by
  let f : VirtualLink → Canon.VirtualLink :=
    Quot.lift (fun A => (successorForm A).toVirtualLink) fun A B h =>
      Quotient.sound (isVirtuallyEquivalent_of_move h)
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, fun _ => rfl⟩
  · rintro ⟨A⟩ ⟨B⟩ h
    have h' : (successorForm A).IsVirtuallyEquivalent (successorForm B) := Quotient.exact h
    obtain ⟨n, hn⟩ : ∃ n, (successorForm A).numCircles = n := ⟨_, rfl⟩
    obtain ⟨G', rfl⟩ := exists_toLinkGauss_eq B (h'.numCircles_eq.symm.trans hn)
    obtain ⟨G, rfl⟩ := exists_toLinkGauss_eq A hn
    exact quot_toLinkGauss_eq_of_virtualEquiv (virtualEquiv_of_toSuccessor h')
  · intro v
    induction v using Quotient.inductionOn with | _ H => ?_
    obtain ⟨n, hn⟩ : ∃ n, H.numCircles = n := ⟨_, rfl⟩
    obtain ⟨G, rfl⟩ := exists_toSuccessor_eq H hn
    exact ⟨Quot.mk _ G.toLinkGauss, rfl⟩

/-- **Virtual knots.**  The Gauss diagrams on one circle up to the moves between such diagrams are
the virtual links given by a Gauss diagram on one circle. -/
theorem exists_virtualKnot_equiv :
    ∃ e : Virtual.VirtualKnot ≃ Canon.VirtualKnot, ∀ G : GaussDiagramB 1,
      (e (.ofDiagram G)).toVirtualLink = G.toSuccessor.toVirtualLink := by
  let f : Virtual.VirtualKnot → Canon.VirtualKnot :=
    Quot.lift (fun G => ⟨G.toSuccessor.toVirtualLink, G.toSuccessor, rfl,
      G.numCircles_toSuccessor⟩) fun G G' h => by
        congr 1
        exact Quotient.sound h.toSuccessor
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, fun _ => rfl⟩
  · rintro ⟨G⟩ ⟨G'⟩ h
    exact Quot.sound (virtualEquiv_of_toSuccessor
      (Quotient.exact (congrArg Canon.VirtualKnot.toVirtualLink h)))
  · rintro ⟨v, H, rfl, hH⟩
    obtain ⟨G, rfl⟩ := exists_toSuccessor_eq H hH
    exact ⟨.ofDiagram G, rfl⟩

end SharedLemmasB
