/-
Every virtual link is a closed virtual braid.
-/
import Canon.Lemmas.Braid.ClosureDiagram.Relabel
import Canon.Lemmas.Diagram.Vogel.BraidForm
import Canon.Lemmas.Diagram.Vogel.Reduction
import Canon.Lemmas.Virtual.Word.Basic
import Canon.Lemmas.Virtual.Word.Marked

/-!
# Every virtual link is a closed virtual braid

Vogel's moves push one strand of a diagram across another until the Seifert circles are nested
coherently, and the diagram is then a closed braid.  Here the strands are pushed across each other
by virtual crossings, so that the classical crossings and the strands between them stay: a virtual
link diagram becomes the closure of a virtual braid by isotopies and virtual moves.

## Main results

* `Virtual.exists_detourEquivalent_closure`: every virtual link diagram becomes the closure of a
  virtual braid.
-/

open Diagram Braid

namespace Virtual

/-- A Vogel move by virtual crossings. -/
theorem exists_addsVirtualBigon_marked {X Y : Σ D : PD, D.Orientation} (h : PD.IsVogelStep X Y)
    (V : X.1.Crossing → Bool) :
    ∃ V' : Y.1.Crossing → Bool,
      OrientedDiagram.AddsVirtualBigon (marked X.1 X.2 V) (marked Y.1 Y.2 V') := by
  classical
  obtain ⟨x, e, ov, h, rfl⟩ := h
  obtain ⟨_, _, a, b, hne, e1, e2, -, -, -, -, f, r, hf, ho⟩ :=
    PD.exists_addsOrientedBigon_insertBigon (ov := ov) (hxy := h.ne_edge) (hface := h.face_eq) X.2
  have hcs : ∀ c ∈ [a.1, b.1], Function.extend f V (fun _ => true) c = true := fun c hc =>
    Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => (hf.2.2.1 c).1 hc x hx
  exact ⟨Function.extend f V fun _ => true, a, b, ⟨hne, e1, e2⟩, hcs _ (by simp), hcs _ (by simp),
    marked_erases hf (fun c => hf.2.1.extend_apply _ _ c) ho⟩

/-- Vogel moves by virtual crossings. -/
theorem exists_detourEquivalent_marked {X Y : Σ D : PD, D.Orientation}
    (h : Relation.ReflTransGen PD.IsVogelStep X Y) (V : X.1.Crossing → Bool) :
    ∃ V' : Y.1.Crossing → Bool, (marked X.1 X.2 V).DetourEquivalent (marked Y.1 Y.2 V') := by
  induction h with
  | refl => exact ⟨V, .refl _⟩
  | tail _ hs ih =>
    obtain ⟨V₁, h₁⟩ := ih
    obtain ⟨V₂, h₂⟩ := exists_addsVirtualBigon_marked hs V₁
    exact ⟨V₂, h₁.trans _ _ _ (.rel _ _ (Or.inr (Or.inr (Or.inl (Or.inl h₂)))))⟩

/-- A closed braid in which some letters are made virtual is the closure of a virtual braid. -/
theorem exists_isPlanarIsotopic_closure {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (V : Fin w.length → Bool) :
    ∃ u : BraidWord n,
      (marked (closureDiagram w) (closureOrientation w) V).IsPlanarIsotopic u.closure := by
  set u : BraidWord n := List.ofFn fun j => ((w.get j).1, if V j then none else some (w.get j).2)
    with hu
  have hlen : w.length = u.toBraid.length := by rw [u.length_toBraid, hu, List.length_ofFn]
  have hget : ∀ j, u.get ((finCongr hlen j).cast u.length_toBraid) =
      ((w.get j).1, if V j then none else some (w.get j).2) := fun j => List.getElem_ofFn _
  have hval : ∀ j, (u.toBraid.get (finCongr hlen j)).1.val = (w.get j).1.val := fun j => by
    rw [u.get_toBraid, hget]
  refine ⟨u, loops_closureDiagram_relabel (finCongr hlen) hval, finCongr hlen, fun _ => 0,
    fun c i => ?_, fun c => ?_, fun c i hc => ?_, fun c i => ?_⟩
  · change closureEdge u.toBraid (finCongr hlen c, i + 0) =
      (finCongr hlen (closureEdge w (c, i)).1, (closureEdge w (c, i)).2 + 0)
    rw [add_zero, add_zero]
    refine closureEdge_relabel (finCongr hlen) hval (fun p j k hj hjk => ?_) c i
    refine hjk.map_of_strictMonoOn (finCongr hlen) (fun m => ?_) (fun a b _ _ hab => hab) hj
    unfold Touches
    rw [hval]
  · refine (congrArg (fun a => a.2.isNone) (hget c)).trans ?_
    change (if V c then none else some (w.get c).2).isNone = V c
    cases V c <;> rfl
  · refine Eq.trans ?_ (marked_isOver (D := closureDiagram w) (o := closureOrientation w) hc i).symm
    have h : (u.toBraid.get (finCongr hlen c)).2 = (w.get c).2 := by
      refine (congrArg Prod.snd (u.get_toBraid _)).trans
        ((congrArg (fun a => a.2.getD false) (hget c)).trans ?_)
      have hc' : V c = false := hc
      simp [hc']
    change (decide (i + 0 = 1 ∨ i + 0 = 3) == (u.toBraid.get (finCongr hlen c)).2) =
      (decide (i = 1 ∨ i = 3) == (w.get c).2)
    rw [add_zero]
    exact congrArg (decide (i = 1 ∨ i = 3) == ·) h
  · exact congrArg (fun t : ZMod 4 => decide (t = 0 ∨ t = 3)) (add_zero i)

/-- **Every virtual link is a closed virtual braid.**  Isotopies and virtual moves take every
virtual link diagram to the closure of a virtual braid. -/
theorem exists_detourEquivalent_closure (X : OrientedDiagram) :
    ∃ (n : ℕ) (u : BraidWord n), X.DetourEquivalent u.closure := by
  obtain ⟨Y, hY, hD, -⟩ := PD.exists_vogel_chain ⟨X.code, X.orientation⟩
  obtain ⟨V, hV⟩ := exists_detourEquivalent_marked hY X.isVirtual
  obtain ⟨w, hl, e, r, hedge, hover, hout⟩ :=
    PD.exists_isoCarrying_closureDiagram_of_not_hasDefect hD
  obtain ⟨u, hu⟩ := exists_isPlanarIsotopic_closure w (V ∘ e.symm)
  have h := marked_isPlanarIsotopic (V := V) (V' := V ∘ e.symm) hl e r hedge
    (fun c => congrArg V (e.symm_apply_apply c)) (fun c i _ => hover c i) hout
  exact ⟨_, u, .trans _ _ _ (.rel _ _ (Or.inl (isPlanarIsotopic_marked X)))
    (.trans _ _ _ hV (.trans _ _ _ (.rel _ _ (Or.inl h)) (.rel _ _ (Or.inl hu))))⟩

end Virtual
