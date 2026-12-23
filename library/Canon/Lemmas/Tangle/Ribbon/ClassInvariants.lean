import Canon.Lemmas.Tangle.Ribbon.ThreeStrands
import Canon.Lemmas.Tangle.Ribbon.StackingTangles
import Canon.Lemmas.Tangle.LinkingExamples
import Canon.Lemmas.Tangle.FramedRound
import Canon.Lemmas.Tangle.WordExamples

/-!
# Classes of framed tangles that are different

Inequalities between classes of the elementary framed tangles and of their composites, each
read off from an invariant of isotopy with free ends:

* the end points that the arcs join: a crossing is not the class of two vertical strands
  (`TangleB.FramedHom.crossing_ne_strands`);
* the linking number of two arcs closed up outside the box: the two crossings of two strands
  are different classes (`TangleB.FramedHom.crossing_true_ne_false`), so a crossing followed by
  itself is not the class of the vertical strands
  (`TangleB.FramedHom.comp_crossing_crossing_ne_strands`);
* the number of turns of the framing around an arc: the classes of the strands whose framings
  make `n` and `m` full turns are equal only for `n = m`
  (`TangleB.FramedHom.mk_twist_eq_mk_twist_iff`), the full turn is not the class of the straight
  strand, and neither is the full turn followed by itself, which is the class of the strand with
  two full turns (`TangleB.FramedHom.comp_twist_twist`).
-/

namespace TangleB

namespace FramedHom

/-! ### Crossings -/

/-- The class of the crossing in which the strand from the bottom left passes in front is not
the class of the opposite crossing. -/
theorem crossing_true_ne_false (s t : Bool) : crossing true s t ≠ crossing false s t := by
  intro e
  have h : (crossing true s t).IsClassOf (FramedTangleB.crossing true (!s) (!t)) :=
    isClassOf_mk _ _
  have h' : (crossing true s t).IsClassOf (FramedTangleB.crossing false (!s) (!t)) := by
    rw [e]
    exact isClassOf_mk _ _
  have hiso : (TangleB.crossing true (!s) (!t)).FreeEndIsotopic
      (TangleB.crossing false (!s) (!t)) := (h.freeEndIsotopic h').toTangleB
  obtain ⟨T₁, ⟨f, g, hf, hg, -, -, hg0, -, ha, hc⟩, F, hF, h0, h1⟩ := hiso
  obtain ⟨σ, τ, hσ, -⟩ :=
    TangleB.exists_perm_arcLinking_eq_of_rescale hf hg hg0 ha hc h0 hF.2.1 hF.2.2.1 hF.2.2.2 h1
  exact TangleB.arcArcLinking_crossing_ne (!s) (!t) σ (hσ 0 1 (by decide))

/-- The end points of a crossing do not match those of two vertical strands: the strands of a
crossing exchange their places between the bottom line and the top line. -/
theorem not_endsMatch_crossing_strands (pos up₀ up₁ s t : Bool) (σ : Equiv.Perm (Fin 2)) :
    ¬ (TangleB.crossing pos up₀ up₁).EndsMatch (TangleB.strands [s, t]) σ := by
  intro h
  have hbot := h.2 (0, !up₀) (1, !up₁)
    (by rw [TangleB.crossing_isTopEnd, TangleB.crossing_isTopEnd]; cases up₀ <;> cases up₁ <;> simp)
    (by rw [TangleB.crossing_endPoint_zero, TangleB.crossing_endPoint_one]
        cases up₀ <;> cases up₁ <;> norm_num)
  have htop := h.2 (1, up₁) (0, up₀)
    (by rw [TangleB.crossing_isTopEnd, TangleB.crossing_isTopEnd]; simp)
    (by rw [TangleB.crossing_endPoint_zero, TangleB.crossing_endPoint_one]; norm_num)
  rw [TangleB.strands_endPoint, TangleB.strands_endPoint] at hbot htop
  have h1 : ((σ 0 : Fin 2) : ℕ) < ((σ 1 : Fin 2) : ℕ) := by
    have : (1 / 2 + (((σ 0 : Fin 2) : ℕ) : ℝ)) < 1 / 2 + (((σ 1 : Fin 2) : ℕ) : ℝ) := hbot
    exact_mod_cast (add_lt_add_iff_left _).1 this
  have h2 : ((σ 1 : Fin 2) : ℕ) < ((σ 0 : Fin 2) : ℕ) := by
    have : (1 / 2 + (((σ 1 : Fin 2) : ℕ) : ℝ)) < 1 / 2 + (((σ 0 : Fin 2) : ℕ) : ℝ) := htop
    exact_mod_cast (add_lt_add_iff_left _).1 this
  exact lt_asymm h1 h2

/-- The class of a crossing of two strands of one sign is not the class of the two vertical
strands. -/
theorem crossing_ne_strands (p s : Bool) : crossing p s s ≠ strands [s, s] := by
  intro e
  have h : (crossing p s s).IsClassOf (FramedTangleB.crossing p (!s) (!s)) := isClassOf_mk _ _
  have h' : (crossing p s s).IsClassOf (FramedTangleB.strands [s, s]) := by
    rw [e]
    exact isClassOf_mk _ _
  obtain ⟨σ, hσ⟩ := (h.freeEndIsotopic h').toTangleB.exists_endsMatch
  exact not_endsMatch_crossing_strands p (!s) (!s) s s σ hσ

/-- A crossing of two strands of one sign followed by the same crossing is not the class of the
two vertical strands: the two strands are linked. -/
theorem comp_crossing_crossing_ne_strands (s : Bool) :
    comp (crossing true s s) (crossing true s s) ≠ strands [s, s] := by
  intro e
  have hinv : comp (crossing true s s) (crossing false s s) = strands [s, s] :=
    crossing_inv_of_isComp (fun f g h => (isComp_iff f g h).1) true s s
  have h1 : crossing true s s = crossing false s s := by
    calc crossing true s s = comp (crossing true s s) (strands [s, s]) := (comp_strands _).symm
      _ = comp (crossing true s s) (comp (crossing true s s) (crossing false s s)) := by
        rw [hinv]
      _ = comp (comp (crossing true s s) (crossing true s s)) (crossing false s s) :=
        (comp_assoc _ _ _).symm
      _ = comp (strands [s, s]) (crossing false s s) := by rw [e]
      _ = crossing false s s := strands_comp _
  exact crossing_true_ne_false s s h1

/-! ### Turns of the framing -/

/-- The strand directed downwards whose framing makes `n` full turns goes from the word `[true]`
to the word `[true]`. -/
theorem twist_hasEnds (n : ℤ) : (FramedTangleB.twist n).HasEnds [true] [true] :=
  ⟨TangleB.strands_botWord [true], TangleB.strands_topWord [true]⟩

/-- Two framed tangles with one arc that are members of one class have the same framing
number. -/
theorem IsClassOf.framingNumber_eq {v w : List Bool} {f : FramedHom v w}
    {T T' : FramedTangleB 1 0} (h : f.IsClassOf T) (h' : f.IsClassOf T') :
    T'.framingNumber 0 = T.framingNumber 0 := by
  obtain ⟨T₁, ⟨f, g, hfg, harc, -⟩, F, ⟨⟨-, -, hF, -⟩, hFν, -⟩, ⟨σ₀, τ₀, φ₀, ψ₀, h₀, h₀', -⟩,
    ⟨σ₁, τ₁, φ₁, ψ₁, h₁, h₁', -⟩⟩ := h.freeEndIsotopic h'
  obtain ⟨σ, hσ⟩ := FramedTangleB.exists_perm_framingNumber_eq hfg.1 hfg.2.1 hfg.2.2.2.2.2.2.1
    harc hF hFν h₀ h₀' h₁ h₁'
  have e := hσ 0
  rwa [Subsingleton.elim (σ 0) 0] at e

/-- The framing number of the strand whose framing makes `n` full turns is `n`. -/
theorem framingNumber_twist (n : ℤ) : (FramedTangleB.twist n).framingNumber 0 = n :=
  FramedTangleB.framingNumber_of_turningFrame (FramedTangleB.twist n) 0 one_pos n
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- The framing number of the straight strand with the blackboard framing is `0`. -/
theorem framingNumber_strands : (FramedTangleB.strands [true]).framingNumber 0 = 0 := by
  have key := FramedTangleB.framingNumber_of_turningFrame (FramedTangleB.strands [true]) 0
    one_pos 0 (fun _ _ => rfl) (fun t _ => by
      simp only [TangleB.Curve.turningFrame, Int.cast_zero, mul_zero, zero_mul, Real.sin_zero,
        Real.cos_zero, neg_zero]
      rfl)
  simpa using key

/-- The classes of the strands whose framings make `n` and `m` full turns are equal only when
`n = m`. -/
theorem mk_twist_eq_mk_twist_iff (n m : ℤ) :
    mk (FramedTangleB.twist n) (twist_hasEnds n) = mk (FramedTangleB.twist m) (twist_hasEnds m) ↔
      n = m := by
  refine ⟨fun e => ?_, fun e => by subst e; rfl⟩
  have h : (mk (FramedTangleB.twist n) (twist_hasEnds n)).IsClassOf (FramedTangleB.twist n) :=
    isClassOf_mk _ _
  have h' : (mk (FramedTangleB.twist n) (twist_hasEnds n)).IsClassOf (FramedTangleB.twist m) := by
    rw [e]
    exact isClassOf_mk _ _
  have e' := h.framingNumber_eq h'
  rw [framingNumber_twist, framingNumber_twist] at e'
  exact_mod_cast e'.symm

/-- The class of a strand whose framing makes a non-zero number of full turns is not the class
of the straight strand. -/
theorem mk_twist_ne_strands {n : ℤ} (hn : n ≠ 0) :
    mk (FramedTangleB.twist n) (twist_hasEnds n) ≠ strands [true] := by
  intro e
  have h : (mk (FramedTangleB.twist n) (twist_hasEnds n)).IsClassOf (FramedTangleB.twist n) :=
    isClassOf_mk _ _
  have h' : (mk (FramedTangleB.twist n) (twist_hasEnds n)).IsClassOf
      (FramedTangleB.strands [true]) := by
    rw [e]
    exact isClassOf_mk _ _
  have e' := h.framingNumber_eq h'
  rw [framingNumber_twist, framingNumber_strands] at e'
  exact hn (by exact_mod_cast e'.symm)

/-- The class of the strand with one full turn of the framing is not the class of the straight
strand. -/
theorem twist_ne_strands : twist ≠ strands [true] :=
  mk_twist_ne_strands one_ne_zero

/-- Turns of the framing add up under composition: the class of the strand with `n` full turns
followed by the class of the strand with `m` full turns is the class of the strand with `m + n`
full turns. -/
theorem comp_mk_twist (m n : ℤ) :
    comp (mk (FramedTangleB.twist n) (twist_hasEnds n))
        (mk (FramedTangleB.twist m) (twist_hasEnds m)) =
      mk (FramedTangleB.twist (m + n)) (twist_hasEnds (m + n)) := by
  have hP : (FramedTangleB.twist m).IsProduct (FramedTangleB.twist n)
      (FramedTangleB.twistTwist m n) :=
    ⟨FramedTangleB.isProduct_toTangle_twistTwist m n,
      FramedTangleB.pairs_twistTwist m n rfl (fun _ _ => rfl) rfl (fun _ _ => rfl)⟩
  have hU : (FramedTangleB.twistTwist m n).HasEnds [true] [true] :=
    ⟨hP.1.botWord_eq.trans (twist_hasEnds n).1, hP.1.topWord_eq.trans (twist_hasEnds m).2⟩
  rw [comp_mk (twist_hasEnds n) (twist_hasEnds m) hP hU]
  exact mk_eq_mk_of_freeEndIsotopic hU (twist_hasEnds (m + n))
    (FramedTangleB.twistTwist_freeEndIsotopic m n rfl fun _ _ => rfl)

/-- The full turn followed by the full turn is the class of the strand whose framing makes two
full turns. -/
theorem comp_twist_twist :
    comp twist twist = mk (FramedTangleB.twist 2) (twist_hasEnds 2) :=
  comp_mk_twist 1 1

/-- The full turn followed by the full turn is not the class of the straight strand. -/
theorem comp_twist_twist_ne_strands : comp twist twist ≠ strands [true] := by
  rw [comp_twist_twist]
  exact mk_twist_ne_strands two_ne_zero

/-- The full turn followed by the full turn is not the full turn. -/
theorem comp_twist_twist_ne_twist : comp twist twist ≠ twist := by
  rw [comp_twist_twist]
  exact fun e => absurd ((mk_twist_eq_mk_twist_iff 2 1).1 e) (by norm_num)

end FramedHom

end TangleB
