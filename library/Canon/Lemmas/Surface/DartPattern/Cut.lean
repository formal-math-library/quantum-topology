import Canon.Lemmas.Surface.DartPattern.Flip

/-!
# Cutting a dart pattern along an edge

Cutting a dart pattern at a dart `x` unglues the edge of `x`: the darts `x` and `tw x` become
boundary darts and nothing else changes.  The cut is *safe* when every component of the cut
pattern still has two boundary darts.

The main results: a cut creates no interior vertex; a cut commutes with a flip at another edge;
and if the cut at an interior dart is not safe, then one of the two new boundary darts is the
only boundary dart of its component.
-/

namespace Surface

namespace DartPattern

variable {D : Type*} [DecidableEq D] (P : DartPattern D)

/-- The pattern cut open along the edge of the dart `x`. -/
def cut (x : D) : DartPattern D where
  nx := P.nx
  tw d := if d = x ∨ d = P.tw x then d else P.tw d
  nx_cube := P.nx_cube
  nx_ne := P.nx_ne
  tw_tw d := by
    by_cases h : d = x ∨ d = P.tw x
    · simp [h]
    · have h' : ¬ (P.tw d = x ∨ P.tw d = P.tw x) := by
        rintro (h' | h')
        · exact h (Or.inr (by rw [← h', P.tw_tw]))
        · exact h (Or.inl (P.tw_injective h'))
      simp [h, h', P.tw_tw]

@[simp] theorem cut_nx (x d : D) : (P.cut x).nx d = P.nx d := rfl

variable {P}

theorem cut_tw_left (x : D) : (P.cut x).tw x = x := by simp [cut]

theorem cut_tw_right (x : D) : (P.cut x).tw (P.tw x) = P.tw x := by simp [cut]

theorem cut_tw_of_ne {x d : D} (h : d ≠ x) (h' : d ≠ P.tw x) : (P.cut x).tw d = P.tw d := by
  simp [cut, h, h']

/-- The boundary darts of the cut pattern are the old ones and the two darts of the cut. -/
theorem cut_tw_eq_self_iff {x d : D} : (P.cut x).tw d = d ↔ d = x ∨ d = P.tw x ∨ P.tw d = d := by
  by_cases h : d = x ∨ d = P.tw x
  · rcases h with rfl | rfl
    · simp [cut_tw_left]
    · simp [cut_tw_right]
  · push Not at h
    rw [cut_tw_of_ne h.1 h.2]
    simp [h.1, h.2]

/-- A boundary dart stays a boundary dart in the cut pattern. -/
theorem cut_tw_of_bdry {x d : D} (h : P.tw d = d) : (P.cut x).tw d = d :=
  cut_tw_eq_self_iff.2 (Or.inr (Or.inr h))

/-- An interior dart of the cut pattern is an interior dart of the pattern, other than the two
darts of the cut, and keeps its twin. -/
theorem cut_interior {x d : D} (h : (P.cut x).tw d ≠ d) :
    d ≠ x ∧ d ≠ P.tw x ∧ P.tw d ≠ d ∧ (P.cut x).tw d = P.tw d := by
  have h' := mt cut_tw_eq_self_iff.2 h
  push Not at h'
  exact ⟨h'.1, h'.2.1, h'.2.2, cut_tw_of_ne h'.1 h'.2.1⟩

/-- The rotation of the cut pattern at one of its interior darts is the old rotation. -/
theorem cut_rot {x d : D} (h : (P.cut x).tw d ≠ d) : (P.cut x).rot d = P.rot d := by
  rw [rot, rot, (cut_interior h).2.2.2, cut_nx]

/-- A fan of the pattern gives a fan of the cut pattern from the same corner. -/
theorem Reach.cut {n : ℕ} {e b : D} (h : P.Reach n e b) (x : D) :
    ∃ b' n', (P.cut x).Reach n' e b' := by
  induction h with
  | base hb => exact ⟨_, 0, Reach.base (cut_tw_of_bdry hb)⟩
  | @step n d b hd _ ih =>
    by_cases h : (P.cut x).tw d = d
    · exact ⟨d, 0, Reach.base h⟩
    · obtain ⟨b', n', ih⟩ := ih
      rw [← cut_rot h] at ih
      exact ⟨b', n' + 1, Reach.step h ih⟩

/-- A cut creates no interior vertex. -/
theorem NoPuncture.cut (hP : P.NoPuncture) (x : D) : (P.cut x).NoPuncture := fun e => by
  obtain ⟨b, n, h⟩ := hP e
  exact h.cut x

/-- The fan of a corner in the cut pattern is an initial part of its fan in the pattern. -/
theorem NoPuncture.out_eq_of_reach_cut (hP : P.NoPuncture) {x : D} {n : ℕ} {e b : D}
    (h : (P.cut x).Reach n e b) : P.out e = P.out b := by
  induction h with
  | base _ => rfl
  | @step n d b hd _ ih =>
    rw [cut_rot hd] at ih
    rw [← ih, hP.out_rot (cut_interior hd).2.2.1]

/-- A component of the cut pattern that contains neither dart of the cut is a component of the
pattern. -/
theorem Conn.cut_of_not_conn {x e d : D} (h1 : ¬ (P.cut x).Conn e x)
    (h2 : ¬ (P.cut x).Conn e (P.tw x)) (h : P.Conn e d) : (P.cut x).Conn e d := by
  have key := Conn.mem_iff (P := P) (S := {d | (P.cut x).Conn e d})
    (fun d hd => hd.trans (conn_nx (P := P.cut x) d)) (fun d hd => ?_) h
  · exact key.1 (conn_refl e)
  · have hx : d ≠ x := fun h => h1 (h ▸ hd)
    have hx' : d ≠ P.tw x := fun h => h2 (h ▸ hd)
    have := conn_tw (P := P.cut x) d
    rw [cut_tw_of_ne hx hx'] at this
    exact hd.trans this

/-- A flip and a cut at different edges commute. -/
theorem flip_cut {x y : D} (h : x ≠ y) (h' : x ≠ P.tw y) : (P.cut y).flip x = (P.flip x).cut y := by
  ext d
  · simp only [flip, cut_nx, cut_tw_of_ne h h']
    rfl
  · rfl

variable (P) in
/-- Cutting at the dart `x` is safe: every component of the cut pattern has two boundary
darts. -/
def Safe (x : D) : Prop := (P.cut x).TwoBdry

/-- A flip at another edge does not change whether a cut is safe. -/
theorem NoPuncture.safe_flip (hP : P.NoPuncture) {x y : D} (hx : P.tw x ≠ x) (h : x ≠ y)
    (h' : x ≠ P.tw y) : (P.flip x).Safe y ↔ P.Safe y := by
  have hx' : (P.cut y).tw x ≠ x := by rwa [cut_tw_of_ne h h']
  rw [Safe, Safe, ← flip_cut h h']
  constructor
  · intro H d
    obtain ⟨b, b', hbb', hb, hb', hc, hc'⟩ := H d
    exact ⟨b, b', hbb', hb, hb', ((hP.cut y).conn_flip hx').1 hc, ((hP.cut y).conn_flip hx').1 hc'⟩
  · exact (hP.cut y).twoBdry_flip hx'

/-- If the cut at an interior dart is not safe, then one of the two darts of the cut is the
only boundary dart of its component in the cut pattern. -/
theorem TwoBdry.exists_of_not_safe (hP : P.TwoBdry) {x : D} (h : ¬ P.Safe x) :
    ∃ s, (s = x ∨ s = P.tw x) ∧ ∀ b, (P.cut x).tw b = b → (P.cut x).Conn s b → b = s := by
  simp only [Safe, TwoBdry] at h
  push Not at h
  obtain ⟨e, he⟩ := h
  have he' : ∀ b b', (P.cut x).tw b = b → (P.cut x).tw b' = b' → (P.cut x).Conn e b →
      (P.cut x).Conn e b' → b = b' := by
    intro b b' hb hb' hc hc'
    by_contra hne
    exact he b b' hne hb hb' hc hc'
  by_cases h1 : (P.cut x).Conn e x
  · exact ⟨x, Or.inl rfl, fun b hb hc => he' b x hb (cut_tw_left x) (h1.trans hc) h1⟩
  by_cases h2 : (P.cut x).Conn e (P.tw x)
  · exact ⟨P.tw x, Or.inr rfl, fun b hb hc => he' b _ hb (cut_tw_right x) (h2.trans hc) h2⟩
  obtain ⟨b, b', hbb', hb, hb', hc, hc'⟩ := hP e
  exact absurd (he' b b' (cut_tw_of_bdry hb) (cut_tw_of_bdry hb') (hc.cut_of_not_conn h1 h2)
    (hc'.cut_of_not_conn h1 h2)) hbb'

end DartPattern

end Surface
