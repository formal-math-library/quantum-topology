/-
Tight curves are freely homotopic exactly when they have the same itinerary.
-/
import Canon.Lemmas.QuantumTrace.SLn.Classical.CrossingWords
import Canon.Lemmas.QuantumTrace.SLn.Tighten.GenericRepresentative

/-!
# The itinerary of a tight curve

The word of the sides through which a tight closed curve enters the faces of an ideal triangulation
is cyclically reduced, and freely homotopic curves have conjugate words.  So a tight curve that is
freely homotopic to another one passes the same faces with the same turns.

## Main statements

* `Surface.IdealTriangulation.IsTightLoop.homotopic_iff`: two tight curves are freely homotopic
  exactly when the itinerary of one is a rotation of that of the other.
-/

open Set

noncomputable section

namespace Surface

variable {F : Type*} {M : F × Fin 3 → F × Fin 3 → Prop}

/-- Steps each of which leaves through the side glued to the entry of the next one are a closed
route. -/
theorem isClosedRoute_of_getElem {L : List (PlacedStep F)}
    (h : ∀ i (hi : i < L.length), M (L[i].1.1, L[i].1.2.2)
      ((L[(i + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))).1.1,
        (L[(i + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))).1.2.1)) :
    IsClosedRoute M L := by
  obtain _ | ⟨s, l⟩ := L
  · trivial
  suffices ∀ (l : List (PlacedStep F)) (s : PlacedStep F) (t : F × Fin 3),
      (∀ i (hi : i < l.length), M (((s :: l)[i]'(Nat.lt_succ_of_lt hi)).1.1,
        ((s :: l)[i]'(Nat.lt_succ_of_lt hi)).1.2.2) (l[i].1.1, l[i].1.2.1)) →
      M (((s :: l).getLast (by simp)).1.1, ((s :: l).getLast (by simp)).1.2.2) t →
      Follows M s.1 l t by
    refine this l s _ (fun i hi => ?_) ?_
    · have := h i (by simpa using hi.le)
      simpa [Nat.mod_eq_of_lt (show i + 1 < l.length + 1 by omega)] using this
    · have := h l.length (by simp)
      simpa [List.getLast_eq_getElem] using this
  intro l
  induction l with
  | nil => exact fun s t _ h => h
  | cons r l ih =>
    intro s t h ht
    exact ⟨h 0 (by simp), ih r t (fun i hi => h (i + 1) (by simpa using hi)) (by simpa using ht)⟩

namespace IdealTriangulation

open Skein.SnakePaths

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {lam : IdealTriangulation S F E}
  {β β' : C(AddCircle (1 : ℝ), S)} {l l' : List (F × Fin 3 × Bool)}

/-- A tight curve leaves a face through the side glued to that by which it enters the next. -/
theorem IsTightLoop.isMate (h : lam.IsTightLoop β l) {i : ℕ} (hi : i < l.length) :
    lam.IsMate (l[i].1, exitSide l[i].2.1 l[i].2.2)
      ((l[(i + 1) % l.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))).1,
        (l[(i + 1) % l.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))).2.1) := by
  obtain ⟨-, t, η, -, h⟩ := h
  exact ⟨(h i hi).2.2.2.2.2.2.2.2, (h i hi).2.2.2.2.2.2.2.1⟩

/-- The itinerary of a tight curve can begin with any of its steps. -/
theorem IsTightLoop.rotate (h : lam.IsTightLoop β l) (k : ℕ) : lam.IsTightLoop β (l.rotate k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [← List.rotate_rotate]
    generalize l.rotate k = l at ih
    obtain ⟨hl, t, η, ht, h⟩ := ih
    have hpos : 0 < l.length := List.length_pos_iff.2 hl
    let P (s s' : F × Fin 3 × Bool) (u v : ℝ) (e : ℝ → idealTriangle) : Prop :=
      u < v ∧ ContinuousOn e (Icc u v) ∧ InjOn e (Icc u v) ∧
        (∀ r ∈ Ioo u v, ∀ k, 0 < (e r : Fin 3 → ℝ) k) ∧ (e u : Fin 3 → ℝ) (s.2.1 + 2) = 0 ∧
        (e v : Fin 3 → ℝ) (exitSide s.2.1 s.2.2 + 2) = 0 ∧
        (∀ r ∈ Icc u v, lam.faceMap s.1 (e r) = β (r : AddCircle (1 : ℝ))) ∧
        lam.side s.1 (exitSide s.2.1 s.2.2) = lam.side s'.1 s'.2.1 ∧
        (s.1, exitSide s.2.1 s.2.2) ≠ (s'.1, s'.2.1)
    have hP : ∀ i (hi : i < l.length), P l[i] (l[(i + 1) % l.length]'(Nat.mod_lt _ hpos))
      (t i) (t (i + 1)) (η i) := h
    have hshift : ∀ {s s' u v e}, P s s' u v e → P s s' (u + 1) (v + 1) fun r => e (r - 1) := by
      rintro s s' u v e ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      have hm : MapsTo (fun r : ℝ => r - 1) (Icc (u + 1) (v + 1)) (Icc u v) := fun r hr =>
        ⟨by linarith [hr.1], by linarith [hr.2]⟩
      refine ⟨by linarith, h2.comp (by fun_prop) hm, h3.comp sub_left_injective.injOn hm,
        fun r hr => h4 _ ⟨by linarith [hr.1], by linarith [hr.2]⟩, by simpa using h5,
        by simpa using h6, fun r hr => (h7 _ (hm hr)).trans (congrArg β ?_), h8⟩
      simp
    refine ⟨by simpa using hl, fun i => if i < l.length then t (i + 1) else t 1 + 1,
      fun i => if i + 1 < l.length then η (i + 1) else fun r => η 0 (r - 1), ?_, fun i hi => ?_⟩
    · simp [hpos]
    show P _ _ _ _ _
    rw [List.length_rotate] at hi
    simp only [List.getElem_rotate, List.length_rotate, Nat.mod_add_mod, if_pos hi]
    split_ifs with hi'
    · simpa only [Nat.mod_eq_of_lt hi'] using hP (i + 1) hi'
    · obtain hn : i + 1 = l.length := by omega
      have := hshift (hP 0 hpos)
      rw [← ht] at this
      simpa [hn] using this

/-- **Tight curves are freely homotopic exactly when they have the same itinerary**, up to the step
with which it begins. -/
theorem IsTightLoop.homotopic_iff (hl : lam.IsTightLoop β l) (hl' : lam.IsTightLoop β' l') :
    β.Homotopic β' ↔ l.IsRotated l' := by
  have hne : ∀ {β l}, lam.IsTightLoop β l → NeZero l.length := fun h =>
    ⟨fun h0 => h.1 (List.length_eq_zero_iff.1 h0)⟩
  have := hne hl'
  refine ⟨fun h => ?_, ?_⟩
  · have := hne hl
    obtain ⟨t, y, hy, -⟩ := hl.exists_isLiftedLoop
    obtain ⟨t', y', hy', -⟩ := hl'.exists_isLiftedLoop
    obtain ⟨lab, hlab, hwords⟩ := lam.exists_isSideLabel_crossingWord
    have hM : IsPairing lam.IsMate := ⟨IsMate.symm, fun hh => hh.1, IsMate.unique⟩
    have hconj := (hwords hy).1 hy' (AddCircle.loopHomotopic_of_homotopic h)
    have hsteps : ∀ (l : List (F × Fin 3 × Bool)) [NeZero l.length],
        (steps l.length (fun i => l[cycleIdx l.length i].1) (fun i => l[cycleIdx l.length i].2.1)
          fun i => exitSide l[cycleIdx l.length i].2.1 l[cycleIdx l.length i].2.2).map
            (fun s => lab (entry s)) = l.map fun s => lab (s.1, s.2.1) := fun l _ =>
      List.ext_getElem (by simp [steps]) fun i hi hi' => by
        have hi : i < l.length := by simpa using hi'
        simp [steps, entry, cycleIdx_natCast hi]
    rw [hsteps, hsteps] at hconj
    have hred : ∀ {β l}, lam.IsTightLoop β l →
        FreeGroup.IsCyclicallyReduced (l.map fun s => lab (s.1, s.2.1)) := fun {β l} h => by
      have := isCyclicallyReduced_entryWord hM hlab
        (l.map fun s => ((s.1, s.2.1, exitSide s.2.1 s.2.2), (0 : ℝ)))
        (isClosedRoute_of_getElem fun i hi => by simpa using h.isMate (by simpa using hi)) (by
          simp only [List.mem_map]
          rintro _ ⟨s, -, rfl⟩
          exact (by decide : ∀ (c : Fin 3) (left : Bool), c ≠ exitSide c left) _ _)
      simpa [entryWord, Function.comp_def] using this
    obtain ⟨k, hk⟩ := (hred hl).isRotated_of_isConj (hred hl') hconj
    rw [← List.map_rotate] at hk
    have hlen : (l.rotate k).length = l'.length := by simpa using congrArg List.length hk
    have hr := hl.rotate k
    refine ⟨k, ?_⟩
    generalize l.rotate k = m at hr hk hlen
    have hmate : ∀ {β l}, lam.IsTightLoop β l → ∀ i (hi : i < l.length),
        ∃ q, lam.IsMate (l[i].1, l[i].2.1) q := fun {β l} h i hi => by
      have hpos := Nat.zero_lt_of_lt hi
      have hi' : ((i + (l.length - 1)) % l.length + 1) % l.length = i := by
        rw [Nat.mod_add_mod, add_assoc, Nat.sub_add_cancel hpos, Nat.add_mod_right,
          Nat.mod_eq_of_lt hi]
      have := h.isMate (Nat.mod_lt (i + (l.length - 1)) hpos)
      simp only [hi'] at this
      exact ⟨_, this.symm⟩
    have hentry : ∀ i (hi : i < m.length), (m[i].1, m[i].2.1) = (l'[i].1, l'[i].2.1) :=
      fun i hi => by
        obtain ⟨q, hq⟩ := hmate hr i hi
        obtain ⟨q', hq'⟩ := hmate hl' i (hlen ▸ hi)
        refine hlab.inj hq hq' ?_
        simpa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hlen ▸ hi : i < l'.length)]
          using congrArg (·[i]?) hk
    refine List.ext_getElem hlen fun i hi hi' => ?_
    have h₁ := (hr.isMate hi).symm
    have h₂ := (hl'.isMate hi').symm
    rw [hentry _ (Nat.mod_lt _ (Nat.zero_lt_of_lt hi))] at h₁
    simp only [hlen] at h₁
    obtain ⟨h₃, h₄⟩ := Prod.ext_iff.1 (hentry i hi)
    have h₅ := (Prod.ext_iff.1 (h₁.unique h₂)).2
    simp only at h₃ h₄ h₅
    rw [h₄] at h₅
    exact Prod.ext h₃ (Prod.ext h₄ ((by decide : ∀ (c : Fin 3) (x y : Bool),
      exitSide c x = exitSide c y → x = y) _ _ _ h₅))
  · rintro ⟨k, rfl⟩
    obtain ⟨t, y, hy, -⟩ := (hl.rotate k).exists_isLiftedLoop
    obtain ⟨t', y', hy', -⟩ := hl'.exists_isLiftedLoop
    exact hy.homotopic_of_steps_eq hy' (fun _ => rfl) (fun _ => rfl) rfl

end IdealTriangulation

end Surface
