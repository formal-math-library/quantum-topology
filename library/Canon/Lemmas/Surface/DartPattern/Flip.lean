import Canon.Lemmas.Surface.DartPattern.Basic

/-!
# Flips of dart patterns

The flip of a dart pattern at an interior dart `x` replaces the common side of the two triangles
at `x` by the other diagonal of the quadrilateral that they form.  With `x' = tw x` and the
triangles `x → a → b → x` and `x' → c → d → x'`, the flipped pattern has the triangles
`x → d → a → x` and `x' → b → c → x'`; the gluing is unchanged.  The new successor map is the
conjugate of the old one by the cycle `a ↦ d ↦ c ↦ b ↦ a`, which makes the flip defined for
every dart.

The main results say that a flip keeps every corner other than those of `x` and `x'` at its
vertex, and that it preserves the absence of interior vertices.
-/

namespace Surface

namespace DartPattern

variable {D : Type*} [DecidableEq D]

/-- The permutation `a ↦ d ↦ c ↦ b ↦ a`, written as a product of transpositions so that it is
defined for any four darts. -/
def cycle4 (a b c d : D) : Equiv.Perm D :=
  Equiv.swap a b * Equiv.swap a c * Equiv.swap a d

section cycle4

variable {a b c d : D}

theorem cycle4_fst (had : a ≠ d) (hbd : b ≠ d) (hcd : c ≠ d) : cycle4 a b c d a = d := by
  simp [cycle4, Equiv.swap_apply_of_ne_of_ne, had.symm, hcd.symm, hbd.symm]

theorem cycle4_fth (hac : a ≠ c) (hbc : b ≠ c) : cycle4 a b c d d = c := by
  simp [cycle4, Equiv.swap_apply_of_ne_of_ne, hac.symm, hbc.symm]

theorem cycle4_trd (hac : a ≠ c) (hcd : c ≠ d) : cycle4 a b c d c = b := by
  simp [cycle4, Equiv.swap_apply_of_ne_of_ne, hac.symm, hcd]

theorem cycle4_snd (hab : a ≠ b) (hbc : b ≠ c) (hbd : b ≠ d) : cycle4 a b c d b = a := by
  simp [cycle4, Equiv.swap_apply_of_ne_of_ne, hab.symm, hbc, hbd]

theorem cycle4_of_ne {e : D} (ha : e ≠ a) (hb : e ≠ b) (hc : e ≠ c) (hd : e ≠ d) :
    cycle4 a b c d e = e := by
  simp [cycle4, Equiv.swap_apply_of_ne_of_ne, ha, hb, hc, hd]

end cycle4

variable (P : DartPattern D)

/-- The flip of a dart pattern at the dart `x`. -/
def flip (x : D) : DartPattern D where
  nx := cycle4 (P.nx x) (P.nx (P.nx x)) (P.nx (P.tw x)) (P.nx (P.nx (P.tw x))) * P.nx *
    (cycle4 (P.nx x) (P.nx (P.nx x)) (P.nx (P.tw x)) (P.nx (P.nx (P.tw x))))⁻¹
  tw := P.tw
  nx_cube d := by simp [P.nx_cube]
  nx_ne d := by
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, ne_eq]
    intro h
    exact P.nx_ne _ (by simpa using congrArg (⇑(cycle4 (P.nx x) (P.nx (P.nx x)) (P.nx (P.tw x))
      (P.nx (P.nx (P.tw x))))⁻¹) h)
  tw_tw := P.tw_tw

@[simp] theorem flip_tw (x d : D) : (P.flip x).tw d = P.tw d := rfl

variable {P}

namespace FlipFacts

variable {x : D} (F : FlipFacts P x)
include F

theorem cycle_a : cycle4 (P.nx x) (P.nx (P.nx x)) (P.nx (P.tw x)) (P.nx (P.nx (P.tw x)))
    (P.nx x) = P.nx (P.nx (P.tw x)) := cycle4_fst F.a_d F.b_d F.c_d

theorem cycle_d : cycle4 (P.nx x) (P.nx (P.nx x)) (P.nx (P.tw x)) (P.nx (P.nx (P.tw x)))
    (P.nx (P.nx (P.tw x))) = P.nx (P.tw x) := cycle4_fth F.a_c F.b_c

theorem cycle_c : cycle4 (P.nx x) (P.nx (P.nx x)) (P.nx (P.tw x)) (P.nx (P.nx (P.tw x)))
    (P.nx (P.tw x)) = P.nx (P.nx x) := cycle4_trd F.a_c F.c_d

theorem cycle_b : cycle4 (P.nx x) (P.nx (P.nx x)) (P.nx (P.tw x)) (P.nx (P.nx (P.tw x)))
    (P.nx (P.nx x)) = P.nx x := cycle4_snd F.a_b F.b_c F.b_d

theorem cycle_x : cycle4 (P.nx x) (P.nx (P.nx x)) (P.nx (P.tw x)) (P.nx (P.nx (P.tw x))) x = x :=
  cycle4_of_ne F.x_a F.x_b F.x_c F.x_d

theorem cycle_x' : cycle4 (P.nx x) (P.nx (P.nx x)) (P.nx (P.tw x)) (P.nx (P.nx (P.tw x)))
    (P.tw x) = P.tw x := cycle4_of_ne F.x'_a F.x'_b F.x'_c F.x'_d

/-- After the flip at `x`, the successor of `x` is the third dart of the triangle of `tw x`. -/
theorem nx_x : (P.flip x).nx x = P.nx (P.nx (P.tw x)) := by
  simp only [flip, Equiv.Perm.coe_mul, Function.comp_apply]
  rw [Equiv.Perm.inv_eq_iff_eq.2 F.cycle_x.symm, F.cycle_a]

/-- After the flip at `x`, the third dart of the triangle of `tw x` is followed by the successor
of `x`. -/
theorem nx_d : (P.flip x).nx (P.nx (P.nx (P.tw x))) = P.nx x := by
  simp only [flip, Equiv.Perm.coe_mul, Function.comp_apply]
  rw [Equiv.Perm.inv_eq_iff_eq.2 F.cycle_a.symm, F.cycle_b]

/-- After the flip at `x`, the old successor of `x` is followed by `x`. -/
theorem nx_a : (P.flip x).nx (P.nx x) = x := by
  simp only [flip, Equiv.Perm.coe_mul, Function.comp_apply]
  rw [Equiv.Perm.inv_eq_iff_eq.2 F.cycle_b.symm, P.nx_cube, F.cycle_x]

/-- After the flip at `x`, the successor of `tw x` is the third dart of the triangle of `x`. -/
theorem nx_x' : (P.flip x).nx (P.tw x) = P.nx (P.nx x) := by
  simp only [flip, Equiv.Perm.coe_mul, Function.comp_apply]
  rw [Equiv.Perm.inv_eq_iff_eq.2 F.cycle_x'.symm, F.cycle_c]

/-- After the flip at `x`, the third dart of the triangle of `x` is followed by the old
successor of `tw x`. -/
theorem nx_b : (P.flip x).nx (P.nx (P.nx x)) = P.nx (P.tw x) := by
  simp only [flip, Equiv.Perm.coe_mul, Function.comp_apply]
  rw [Equiv.Perm.inv_eq_iff_eq.2 F.cycle_c.symm, F.cycle_d]

/-- After the flip at `x`, the old successor of `tw x` is followed by `tw x`. -/
theorem nx_c : (P.flip x).nx (P.nx (P.tw x)) = P.tw x := by
  simp only [flip, Equiv.Perm.coe_mul, Function.comp_apply]
  rw [Equiv.Perm.inv_eq_iff_eq.2 F.cycle_d.symm, P.nx_cube, F.cycle_x']

end FlipFacts

/-- The flip at `x` does not change the successor of a dart outside the two triangles at `x`. -/
theorem flip_nx_of_ne {x e : D} (hx : e ≠ x) (ha : e ≠ P.nx x) (hb : e ≠ P.nx (P.nx x))
    (hx' : e ≠ P.tw x) (hc : e ≠ P.nx (P.tw x)) (hd : e ≠ P.nx (P.nx (P.tw x))) :
    (P.flip x).nx e = P.nx e := by
  simp only [flip, Equiv.Perm.coe_mul, Function.comp_apply]
  rw [Equiv.Perm.inv_eq_iff_eq.2 (cycle4_of_ne ha hb hc hd).symm]
  refine cycle4_of_ne ?_ ?_ ?_ ?_
  · exact fun h => hx (P.nx.injective h)
  · exact fun h => ha (P.nx.injective h)
  · exact fun h => hx' (P.nx.injective h)
  · exact fun h => hc (P.nx.injective h)

/-- The rotation of the flipped pattern. -/
theorem flip_rot (x d : D) : (P.flip x).rot d = (P.flip x).nx (P.tw d) := rfl

namespace FlipFacts

variable {x : D} (F : FlipFacts P x)
include F

/-- A fan of the old pattern gives a fan of the flipped pattern with the same end, from the same
corner, or from the next corner when the corner is `x` or `tw x`. -/
theorem reach_flip {n : ℕ} {e b : D} (h : P.Reach n e b) :
    ∃ n', (P.flip x).Reach n'
      (if e = x then P.nx (P.tw x) else if e = P.tw x then P.nx x else e) b := by
  have hx' : P.tw (P.tw x) ≠ P.tw x := by rw [P.tw_tw]; exact F.x_x'
  induction h with
  | @base b hb =>
    have h1 : b ≠ x := fun h => F.x_x' (by rw [← h, hb])
    have h2 : b ≠ P.tw x := fun h => hx' (by rw [← h, hb])
    rw [if_neg h1, if_neg h2]
    exact ⟨0, Reach.base hb⟩
  | @step n d b hd _ ih =>
    obtain ⟨n', ih⟩ := ih
    by_cases h1 : d = x
    · subst h1
      rw [if_pos rfl]
      rw [rot, if_neg F.x_c.symm, if_neg F.x'_c.symm] at ih
      exact ⟨n', ih⟩
    by_cases h2 : d = P.tw x
    · subst h2
      rw [if_neg h1, if_pos rfl]
      rw [rot, P.tw_tw, if_neg F.x_a.symm, if_neg F.x'_a.symm] at ih
      exact ⟨n', ih⟩
    rw [if_neg h1, if_neg h2]
    have hd' : (P.flip x).tw d ≠ d := hd
    by_cases hb : P.tw d = P.nx (P.nx x)
    · rw [rot, hb, P.nx_cube, if_pos rfl] at ih
      refine ⟨n' + 1, Reach.step hd' ?_⟩
      rw [flip_rot, hb, F.nx_b]
      exact ih
    by_cases hdd : P.tw d = P.nx (P.nx (P.tw x))
    · rw [rot, hdd, P.nx_cube, if_neg F.x_x'.symm, if_pos rfl] at ih
      refine ⟨n' + 1, Reach.step hd' ?_⟩
      rw [flip_rot, hdd, F.nx_d]
      exact ih
    by_cases ha : P.tw d = P.nx x
    · rw [rot, ha, if_neg F.x_b.symm, if_neg F.x'_b.symm] at ih
      refine ⟨n' + 2, Reach.step hd' ?_⟩
      rw [flip_rot, ha, F.nx_a]
      refine Reach.step (fun h => F.x_x' h.symm) ?_
      rw [flip_rot, F.nx_x']
      exact ih
    by_cases hc : P.tw d = P.nx (P.tw x)
    · rw [rot, hc, if_neg F.x_d.symm, if_neg F.x'_d.symm] at ih
      refine ⟨n' + 2, Reach.step hd' ?_⟩
      rw [flip_rot, hc, F.nx_c]
      refine Reach.step hx' ?_
      rw [flip_rot, P.tw_tw, F.nx_x]
      exact ih
    have hx1 : P.tw d ≠ x := fun h => h2 (by rw [← h, P.tw_tw])
    have hx2 : P.tw d ≠ P.tw x := fun h => h1 (P.tw_injective h)
    have e1 : P.rot d ≠ x := fun h => hb (by
      have := congrArg (fun y => P.nx (P.nx y)) h
      simpa [rot, P.nx_cube] using this)
    have e2 : P.rot d ≠ P.tw x := fun h => hdd (by
      have := congrArg (fun y => P.nx (P.nx y)) h
      simpa [rot, P.nx_cube] using this)
    rw [if_neg e1, if_neg e2] at ih
    refine ⟨n' + 1, Reach.step hd' ?_⟩
    rw [flip_rot, flip_nx_of_ne hx1 ha hb hx2 hc hdd]
    exact ih

/-- A corner other than those of `x` and `tw x` keeps the end of its fan under the flip. -/
theorem reach_flip_of_ne {n : ℕ} {e b : D} (h : P.Reach n e b) (he : e ≠ x) (he' : e ≠ P.tw x) :
    ∃ n', (P.flip x).Reach n' e b := by
  have := F.reach_flip h
  rwa [if_neg he, if_neg he'] at this

end FlipFacts

/-- A flip at an interior dart creates no interior vertex. -/
theorem NoPuncture.flip (hP : P.NoPuncture) {x : D} (hx : P.tw x ≠ x) :
    (P.flip x).NoPuncture := by
  have F := hP.flipFacts hx
  intro e
  by_cases h1 : e = x
  · subst h1
    obtain ⟨b, n, h⟩ := hP (P.nx (P.nx e))
    obtain ⟨n', h'⟩ := F.reach_flip_of_ne h F.x_b.symm F.x'_b.symm
    refine ⟨b, n' + 1, Reach.step hx ?_⟩
    rw [flip_rot, F.nx_x']
    exact h'
  by_cases h2 : e = P.tw x
  · subst h2
    obtain ⟨b, n, h⟩ := hP (P.nx (P.nx (P.tw x)))
    obtain ⟨n', h'⟩ := F.reach_flip_of_ne h F.x_d.symm F.x'_d.symm
    refine ⟨b, n' + 1, Reach.step (P.tw_tw_ne hx) ?_⟩
    rw [flip_rot, P.tw_tw, F.nx_x]
    exact h'
  obtain ⟨b, n, h⟩ := hP e
  obtain ⟨n', h'⟩ := F.reach_flip_of_ne h h1 h2
  exact ⟨b, n', h'⟩

/-- A flip keeps the vertex of every corner other than those of the two flipped darts. -/
theorem NoPuncture.out_flip_of_ne (hP : P.NoPuncture) {x e : D} (hx : P.tw x ≠ x) (he : e ≠ x)
    (he' : e ≠ P.tw x) : (P.flip x).out e = P.out e := by
  obtain ⟨n', h'⟩ := (hP.flipFacts hx).reach_flip_of_ne (hP.reach e) he he'
  exact h'.out_eq

/-- After the flip at `x`, the tail of `x` is the old tail of the third dart of its triangle. -/
theorem NoPuncture.out_flip_self (hP : P.NoPuncture) {x : D} (hx : P.tw x ≠ x) :
    (P.flip x).out x = P.out (P.nx (P.nx x)) := by
  have F := hP.flipFacts hx
  have h := (hP.flip hx).out_rot (d := x) hx
  rw [flip_rot, F.nx_x', hP.out_flip_of_ne hx F.x_b.symm F.x'_b.symm] at h
  exact h.symm

/-- After the flip at `x`, the tail of `tw x` is the old tail of the third dart of its
triangle. -/
theorem NoPuncture.out_flip_tw (hP : P.NoPuncture) {x : D} (hx : P.tw x ≠ x) :
    (P.flip x).out (P.tw x) = P.out (P.nx (P.nx (P.tw x))) := by
  have F := hP.flipFacts hx
  have h := (hP.flip hx).out_rot (d := P.tw x) (P.tw_tw_ne hx)
  rw [flip_rot, P.tw_tw, F.nx_x, hP.out_flip_of_ne hx F.x_d.symm F.x'_d.symm] at h
  exact h.symm

/-- A flip keeps the head of every dart other than the two flipped darts. -/
theorem NoPuncture.out_flip_nx (hP : P.NoPuncture) {x e : D} (hx : P.tw x ≠ x) (he : e ≠ x)
    (he' : e ≠ P.tw x) : (P.flip x).out ((P.flip x).nx e) = P.out (P.nx e) := by
  have F := hP.flipFacts hx
  by_cases ha : e = P.nx x
  · rw [ha, F.nx_a, hP.out_flip_self hx]
  by_cases hb : e = P.nx (P.nx x)
  · rw [hb, F.nx_b, hP.out_flip_of_ne hx F.x_c.symm F.x'_c.symm, P.nx_cube]
    exact hP.out_rot hx
  by_cases hc : e = P.nx (P.tw x)
  · rw [hc, F.nx_c, hP.out_flip_tw hx]
  by_cases hd : e = P.nx (P.nx (P.tw x))
  · rw [hd, F.nx_d, hP.out_flip_of_ne hx F.x_a.symm F.x'_a.symm, P.nx_cube]
    have := hP.out_rot (P.tw_tw_ne hx)
    rwa [P.rot_tw] at this
  rw [flip_nx_of_ne he ha hb he' hc hd]
  refine hP.out_flip_of_ne hx (fun h => hb ?_) (fun h => hd ?_)
  · have := congrArg (fun y => P.nx (P.nx y)) h
    simpa [P.nx_cube] using this
  · have := congrArg (fun y => P.nx (P.nx y)) h
    simpa [P.nx_cube] using this

/-- The components of a flipped pattern are those of the pattern. -/
theorem NoPuncture.conn_flip (hP : P.NoPuncture) {x : D} (hx : P.tw x ≠ x) {d e : D} :
    (P.flip x).Conn d e ↔ P.Conn d e := by
  have F := hP.flipFacts hx
  constructor
  · refine Conn.mono (P := P.flip x) (Q := P) (fun d => ?_) (fun d => conn_tw d)
    by_cases h1 : d = x
    · rw [h1, F.nx_x]
      exact (conn_tw x).trans (conn_nx_nx _)
    by_cases ha : d = P.nx x
    · rw [ha, F.nx_a]
      exact (conn_nx x).symm
    by_cases hb : d = P.nx (P.nx x)
    · rw [hb, F.nx_b]
      exact ((conn_nx_nx x).symm.trans (conn_tw x)).trans (conn_nx _)
    by_cases h2 : d = P.tw x
    · rw [h2, F.nx_x']
      exact (conn_tw x).symm.trans (conn_nx_nx x)
    by_cases hc : d = P.nx (P.tw x)
    · rw [hc, F.nx_c]
      exact (conn_nx _).symm
    by_cases hd : d = P.nx (P.nx (P.tw x))
    · rw [hd, F.nx_d]
      exact ((conn_nx_nx _).symm.trans (conn_tw x).symm).trans (conn_nx x)
    rw [flip_nx_of_ne h1 ha hb h2 hc hd]
    exact conn_nx d
  · have t1 : (P.flip x).Conn x (P.tw x) := conn_tw (P := P.flip x) x
    have n1 := conn_nx (P := P.flip x) x
    have n2 := conn_nx (P := P.flip x) (P.nx x)
    have n3 := conn_nx (P := P.flip x) (P.nx (P.nx x))
    have n4 := conn_nx (P := P.flip x) (P.tw x)
    have n5 := conn_nx (P := P.flip x) (P.nx (P.tw x))
    have n6 := conn_nx (P := P.flip x) (P.nx (P.nx (P.tw x)))
    rw [F.nx_x] at n1
    rw [F.nx_a] at n2
    rw [F.nx_b] at n3
    rw [F.nx_x'] at n4
    rw [F.nx_c] at n5
    rw [F.nx_d] at n6
    refine Conn.mono (P := P) (Q := P.flip x) (fun d => ?_) (fun d => conn_tw (P := P.flip x) d)
    by_cases h1 : d = x
    · rw [h1]
      exact n2.symm
    by_cases ha : d = P.nx x
    · rw [ha]
      exact (n2.trans t1).trans n4
    by_cases hb : d = P.nx (P.nx x)
    · rw [hb, P.nx_cube]
      exact (n3.trans n5).trans t1.symm
    by_cases h2 : d = P.tw x
    · rw [h2]
      exact n5.symm
    by_cases hc : d = P.nx (P.tw x)
    · rw [hc]
      exact (n5.trans t1.symm).trans n1
    by_cases hd : d = P.nx (P.nx (P.tw x))
    · rw [hd, P.nx_cube]
      exact (n6.trans n2).trans t1
    have := conn_nx (P := P.flip x) d
    rwa [flip_nx_of_ne h1 ha hb h2 hc hd] at this

/-- A flip keeps two boundary darts in every component. -/
theorem NoPuncture.twoBdry_flip (hP : P.NoPuncture) {x : D} (hx : P.tw x ≠ x)
    (h : P.TwoBdry) : (P.flip x).TwoBdry := by
  intro d
  obtain ⟨b, b', hbb', hb, hb', hc, hc'⟩ := h d
  exact ⟨b, b', hbb', hb, hb', (hP.conn_flip hx).2 hc, (hP.conn_flip hx).2 hc'⟩

end DartPattern

end Surface
