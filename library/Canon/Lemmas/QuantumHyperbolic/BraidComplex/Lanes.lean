/-
The sides of the edges of a closed braid diagram on the boundaries of the faces.
-/
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.Charts
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.EdgeClasses

/-!
# The boundaries of the faces

Each side of an edge runs along the boundary of the face of its tetrahedron, each corner is a
point there.  These arcs and points fill the boundary circle of each face once, and on the
equator two of them meet only over one edge or one crossing.

## Main definitions

* `QuantumHyperbolic.BraidComplex.tetFace`: the face of a tetrahedron.
* `QuantumHyperbolic.BraidComplex.lanePlace`, `cornerPlace`: their places on the circle.

## Main results

* `QuantumHyperbolic.BraidComplex.chart_lanePlace`: a side lies over its edge.
* `QuantumHyperbolic.BraidComplex.lanePlace_inj`, `cornerPlace_inj`: the places are distinct.
* `QuantumHyperbolic.BraidComplex.exists_lanePlace_eq`: they fill the circle.
-/

noncomputable section

open Real Set

namespace QuantumHyperbolic.BraidComplex

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- The face named by a label. -/
def faceOfLabel : EdgeLabel w → DFace w
  | .region c => .inl c
  | .centre => .inr true
  | _ => .inr false

/-- The face in whose column a tetrahedron is. -/
def tetFace (t : Tet w) : DFace w := faceOfLabel w (regionLabel w t)

/-- The strip of a face. -/
def faceStrip : DFace w → ℕ
  | .inl c => gen w c + 1
  | .inr b => bif b then n else 0

/-- The strip beside a side of an edge. -/
def laneStrip (l : Edge w × Bool) : ℕ := slot w (source w l.1) + l.2.toNat

/-- The steps from the start of the face to the start of a side. -/
def laneShift (s : Fin w.length) (l : Edge w × Bool) : ℕ :=
  (l.1.1.val + w.length - s.val) % w.length

/-- The time along an edge. -/
def edgeTime (e : Edge w) (t : ℝ) : ℝ := startTime w e + t * offset w e

/-- The first coordinate in the disc, from the steps in a face. -/
def discCoord (s : Fin w.length) (u : ℝ) : ℝ := max (-1) (min (2 * u / stripLength w s - 1) 1)

/-- A place on the circle, from the first coordinate and the half. -/
def circlePlace (X : ℝ) (upper : Bool) : ℂ :=
  ⟨X, (if upper then 1 else -1) * √(1 - X ^ 2)⟩

/-- The place of a point of a side on the circle of its face. -/
def lanePlace (l : Edge w × Bool) (t : ℝ) : ℂ :=
  match tetFace w (.inr l) with
  | .inl s => circlePlace (discCoord w s (laneShift w s l + t * offset w l.1)) l.2
  | .inr _ => Complex.exp (timeAngle w (edgeTime w l.1 t) * Complex.I)

/-- Which end of its edge an end is. -/
def endParam (h : End w) : ℝ := if h.2.1 then 0 else 1

/-- The side on which a corner is, seen from an end. -/
def cornerLane (k : Fin w.length × Bool × Bool) (o : Bool) : Edge w × Bool :=
  (edgeAt w (cornerEnd w k o), cornerSide w k (cornerEnd w k o))

/-- The place of a corner on the circle of its face. -/
def cornerPlace (k : Fin w.length × Bool × Bool) : ℂ :=
  lanePlace w (cornerLane w k true) (endParam w (cornerEnd w k true))

variable {w}

/-- The slot of an edge is below the number of strands. -/
theorem slot_source_lt (e : Edge w) : slot w (source w e) < n := by
  have := gen_succ_lt e.1
  rcases e with ⟨c, i⟩
  cases i <;> simp [slot, source] at * <;> omega

variable (hgen : ∀ k, k + 1 < n → ∃ c, gen w c = k)

include hgen in
/-- **The face beside an edge**: around an axis point or after a crossing before the edge. -/
theorem tetFace_lane (l : Edge w × Bool) :
    (laneStrip w l = 0 ∧ tetFace w (.inr l) = .inr false) ∨
      (laneStrip w l = n ∧ tetFace w (.inr l) = .inr true) ∨
      ∃ s, gen w s + 1 = laneStrip w l ∧ tetFace w (.inr l) = .inl s ∧
        later w s (laneShift w s l) = l.1.1 ∧
        laneShift w s l + offset w l.1 ≤ stripLength w s := by
  have hK : laneStrip w l ≤ n := by
    have := slot_source_lt l.1
    unfold laneStrip
    cases l.2 <;> simp <;> omega
  have hr : regionLabel w (.inr l) = regionAt w (laneStrip w l) l.1.1 := rfl
  rcases Nat.eq_zero_or_pos (laneStrip w l) with h0 | h0
  · exact Or.inl ⟨h0, by simp [tetFace, hr, regionAt, h0, faceOfLabel]⟩
  rcases hK.eq_or_lt with hn | hn
  · exact Or.inr (Or.inl ⟨hn, by simp [tetFace, hr, regionAt, hn, faceOfLabel,
      show n ≠ 0 by omega]⟩)
  obtain ⟨c₀, hc₀⟩ := hgen (laneStrip w l - 1) (by omega)
  have he : ∃ s, IsStart w (laneStrip w l) l.1.1 s :=
    exists_isStart w (s₀ := c₀) (by simp only [Starts]; omega) _
  obtain ⟨hs, k, hk, hno⟩ := he.choose_spec
  set s := he.choose
  have hs' : gen w s + 1 = laneStrip w l := hs
  have hg := isGap_strip (m := gen w s) w (c := s) rfl
  have hkD : k < stripLength w s := by
    by_contra hle
    have h' : gen w (later w s (stripLength w s)) = gen w s := hg.mark_end
    exact hno _ hg.pos (not_lt.1 hle) (by show gen w _ + 1 = _; omega)
  have hkL : k < w.length := hkD.trans_le hg.le
  have hshift : laneShift w s l = k := by
    have h2 : (s.val + k) % w.length = l.1.1.val := congrArg Fin.val hk
    unfold laneShift
    rw [← h2]
    have := s.isLt
    rcases lt_or_ge (s.val + k) w.length with h | h
    · rw [Nat.mod_eq_of_lt h, show s.val + k + w.length - s.val = k + w.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hkL]
    · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (show s.val + k - w.length < w.length by omega),
        show s.val + k - w.length + w.length - s.val = k by omega, Nat.mod_eq_of_lt hkL]
  refine Or.inr (Or.inr ⟨s, hs', ?_, by rw [hshift]; exact hk, ?_⟩)
  · rw [tetFace, hr, regionAt, if_neg h0.ne', if_neg (not_le.2 hn), dif_pos he]
    rfl
  · rw [hshift]
    by_contra hlt
    refine not_starts_of_lt w l.2 rfl (e := l.1) (j := stripLength w s - k) (by omega) (by omega) ?_
    rw [← hk, later_later, Nat.add_sub_cancel' hkD.le]
    have h' : gen w (later w s (stripLength w s)) = gen w s := hg.mark_end
    show gen w _ + 1 = _
    rw [h']
    exact hs'

include hgen in
/-- The face fixes the strip. -/
theorem faceStrip_tetFace (l : Edge w × Bool) :
    faceStrip w (tetFace w (.inr l)) = laneStrip w l := by
  rcases tetFace_lane hgen l with ⟨h, e⟩ | ⟨h, e⟩ | ⟨s, hs, e, -⟩ <;> rw [e] <;>
    simp [faceStrip, *]

/-- A place on the circle has norm one. -/
theorem norm_circlePlace {X : ℝ} (hX : |X| ≤ 1) (b : Bool) : ‖circlePlace X b‖ = 1 := by
  rw [← sqrt_sq (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply, sqrt_eq_one]
  have h : 0 ≤ 1 - X ^ 2 := sub_nonneg.2 ((sq_le_one_iff_abs_le_one X).2 hX)
  simp only [circlePlace]
  cases b <;> simp <;> nlinarith [Real.sq_sqrt h]

/-- The first disc coordinate is in `[-1, 1]`. -/
theorem abs_discCoord_le_one (s : Fin w.length) (u : ℝ) : |discCoord w s u| ≤ 1 :=
  abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

/-- In a face the disc coordinate gives the steps back. -/
theorem discCoord_spec (s : Fin w.length) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ stripLength w s) :
    (discCoord w s u + 1) / 2 * stripLength w s = u := by
  have hD : (0 : ℝ) < stripLength w s := by
    exact_mod_cast (isGap_strip (m := gen w s) w (c := s) rfl).pos
  have h2 : 0 ≤ 2 * u / stripLength w s := by positivity
  have h3 : 2 * u / stripLength w s ≤ 2 := (div_le_iff₀ hD).2 (by linarith)
  rw [discCoord, min_eq_left (by linarith), max_eq_right (by linarith), sub_add_cancel]
  field_simp

/-- The place of a side has norm one. -/
theorem norm_lanePlace (l : Edge w × Bool) (t : ℝ) : ‖lanePlace w l t‖ = 1 := by
  unfold lanePlace
  split
  · exact norm_circlePlace (abs_discCoord_le_one _ _) _
  · exact Complex.norm_exp_ofReal_mul_I _

/-- The place of a side moves continuously. -/
theorem continuous_lanePlace (l : Edge w × Bool) : Continuous (lanePlace w l) := by
  unfold lanePlace
  rcases tetFace w (.inr l) with s | b
  · simp only
    have h : Continuous fun t : ℝ => discCoord w s (laneShift w s l + t * offset w l.1) := by
      unfold discCoord; fun_prop
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (h.prodMk (continuous_const.mul (continuous_const.sub (h.pow 2)).sqrt))
  · simp only
    unfold timeAngle edgeTime
    fun_prop

include hgen in
/-- **A side lies over its edge.** -/
theorem chart_lanePlace (l : Edge w × Bool) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    chart w (tetFace w (.inr l)) (lanePlace w l t) =
      diagramPoint w (edgeTime w l.1 t) (slotColat w (slot w (source w l.1)) (edgeTime w l.1 t)) := by
  have hw : 0 < w.length := l.1.1.pos
  have habs := fun τ => (abs_slotColat_lt_one (w := w) (slot_source_lt l.1) τ).le
  have hv := norm_lanePlace l t
  rcases tetFace_lane hgen l with ⟨hK, e⟩ | ⟨hK, e⟩ | ⟨s, hs, e, hlater, hle⟩
  case inr.inr =>
    have hd : 0 ≤ t * offset w l.1 := by positivity
    have hd1 : t * offset w l.1 ≤ offset w l.1 := mul_le_of_le_one_left (Nat.cast_nonneg _) h1
    have hle' : (laneShift w s l : ℝ) + offset w l.1 ≤ stripLength w s := by exact_mod_cast hle
    have hspec := discCoord_spec s (u := laneShift w s l + t * offset w l.1)
      (by positivity) (by linarith)
    obtain ⟨j, hj⟩ := later_time (w := w) s (laneShift w s l)
    rw [hlater] at hj
    rw [lanePlace, e]
    show diagramPoint w _ _ = _
    set X := discCoord w s (laneShift w s l + t * offset w l.1) with hX
    have hτ : stripTime w s X = edgeTime w l.1 t + j * w.length := by
      rw [stripTime, hspec, edgeTime, startTime]; linarith
    refine (diagramPoint_eq_iff hw ?_ (habs _)).2 ⟨?_, Or.inr ⟨j, hτ⟩⟩
    · exact (abs_stripColat_lt_one s (norm_circlePlace (abs_discCoord_le_one _ _) _).le).le
    have e2 := fun m => slotColat_of_time_eq (w := w) hτ m
    have hm : slot w (source w l.1) + l.2.toNat = gen w s + 1 := hs.symm
    rcases eq_or_ne (√(1 - X ^ 2)) 0 with hz | hz
    · have hX1 : X * X = 1 := by
        have h2 : 0 ≤ 1 - X ^ 2 :=
          sub_nonneg.2 ((sq_le_one_iff_abs_le_one X).2 (abs_discCoord_le_one _ _))
        have := (sqrt_eq_zero h2).1 hz
        nlinarith
      have heq := strip_eq s (u := (X + 1) / 2 * stripLength w s) (by
        rcases mul_self_eq_one_iff.1 hX1 with e1 | e1 <;> simp [e1])
      change slotColat w (gen w s + 1) (stripTime w s X) = slotColat w (gen w s) (stripTime w s X) at heq
      unfold stripColat circlePlace
      dsimp only
      rw [e2, e2] at heq ⊢
      rw [heq, sub_self, zero_div, mul_zero, add_zero]
      cases hb : l.2 <;> simp [hb] at hm
      · rw [hm, heq]; ring
      · rw [hm]; ring
    · unfold stripColat circlePlace
      dsimp only
      rw [e2, e2, mul_div_cancel_right₀ _ hz]
      cases hb : l.2 <;> simp [hb] at hm ⊢
      · rw [hm]; ring
      · rw [hm]; ring
  all_goals
    have hcol : ∀ v : ℂ, ‖v‖ = 1 → ∀ b,
        polarColat w b v = slotColat w (polarSlot (n := n) b) (polarTime w v) := fun v hv b => by
      rw [polarColat, hv]
      cases b <;> simp [polarSign]
    have hl : (w.length : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
    have hp : ∃ j : ℤ, polarTime w (Complex.exp (timeAngle w (edgeTime w l.1 t) * Complex.I)) =
        edgeTime w l.1 t + j * w.length := by
      obtain ⟨j, hj⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj
        (θ := (Complex.exp (timeAngle w (edgeTime w l.1 t) * Complex.I)).arg)
        (ψ := timeAngle w (edgeTime w l.1 t))
        (by rw [Complex.cos_arg (Complex.exp_ne_zero _), Complex.norm_exp_ofReal_mul_I, div_one,
          Complex.exp_ofReal_mul_I_re])
        (by rw [Complex.sin_arg, Complex.norm_exp_ofReal_mul_I, div_one,
          Complex.exp_ofReal_mul_I_im]))
      refine ⟨j, ?_⟩
      unfold polarTime
      unfold timeAngle at hj ⊢
      field_simp at hj ⊢
      nlinarith [pi_pos]
    obtain ⟨j, hj⟩ := hp
    rw [lanePlace, e] at hv ⊢
    show diagramPoint w _ _ = _
    rw [hcol _ hv, slotColat_of_time_eq (w := w) hj]
    unfold laneStrip at hK
    have hs0 := slot_source_lt l.1
    cases hb : l.2 <;> simp [hb] at hK <;>
      first
        | omega
        | (simp only [polarSlot, cond_true, cond_false]
           rw [show n - 1 = slot w (source w l.1) by omega]
           exact (diagramPoint_eq_iff hw (habs _) (habs _)).2 ⟨rfl, Or.inr ⟨j, hj⟩⟩)
        | (simp only [polarSlot, cond_false, hK]
           exact (diagramPoint_eq_iff hw (hK ▸ habs _) (hK ▸ habs _)).2 ⟨rfl, Or.inr ⟨j, hj⟩⟩)

/-- A crossing of a slot is at no time inside an edge of the slot. -/
theorem edgeTime_ne_crossing (e : Edge w) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (c : Fin w.length)
    (hc : MeetsSlot w c (slot w (source w e))) (j : ℤ) :
    edgeTime w e t ≠ c.val + 1 / 2 + j * w.length := fun h => by
  have hd : (1 : ℝ) ≤ offset w e := by exact_mod_cast one_le_offset w e
  obtain ⟨b, hb⟩ : ∃ b, slot w (source w (c, b)) = slot w (source w e) := by
    rcases hc with hc | hc
    · exact ⟨false, by simp [slot, source] at hc ⊢; exact hc⟩
    · exact ⟨true, by simp [slot, source] at hc ⊢; exact hc⟩
  have hg := isGap_edge w (c, b)
  rw [hb] at hg
  obtain ⟨-, hu⟩ := (isGap_edge w e).unique hg (u := t * offset w e) (u' := 0) (by positivity)
    (by nlinarith) le_rfl (by positivity) j (by rw [edgeTime, startTime] at h; linarith)
  nlinarith

/-- **Edges meet over crossings only.** -/
theorem edge_point_unique {e e' : Edge w} {t t' : ℝ} (h0 : 0 < t) (h1 : t < 1) (h0' : 0 ≤ t')
    (h1' : t' ≤ 1)
    (h : diagramPoint w (edgeTime w e t) (slotColat w (slot w (source w e)) (edgeTime w e t)) =
      diagramPoint w (edgeTime w e' t') (slotColat w (slot w (source w e')) (edgeTime w e' t'))) :
    e = e' ∧ t = t' := by
  set m := slot w (source w e) with hm
  set m' := slot w (source w e') with hm'
  have hmn : m < n := slot_source_lt e
  have hmn' : m' < n := slot_source_lt e'
  obtain ⟨hc, hj⟩ := (diagramPoint_eq_iff e.1.pos (abs_slotColat_lt_one hmn _).le
    (abs_slotColat_lt_one hmn' _).le).1 h
  obtain ⟨j, hj⟩ := hj.resolve_left (abs_slotColat_lt_one hmn _).ne
  rw [← slotColat_of_time_eq (w := w) hj] at hc
  have hno : ∀ k, k + 1 < n → (k = m ∨ k + 1 = m) →
      slotColat w (k + 1) (edgeTime w e t) < slotColat w k (edgeTime w e t) := by
    intro k hk hkm
    by_contra hle
    obtain ⟨c, hcg, i, hi⟩ := exists_crossing_of_eq hk (not_lt.1 hle)
    refine edgeTime_ne_crossing e h0 h1 c ?_ i hi
    rcases hkm with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hmm : m' = m := by
    rcases lt_trichotomy m m' with hlt | heq | hlt
    · have h2 := hno m (by omega) (Or.inl rfl)
      have h3 := slotColat_le (w := w) (show m + 1 ≤ m' by omega) hmn' (edgeTime w e t)
      linarith
    · exact heq.symm
    · obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have h2 := hno k (by omega) (Or.inr hk.symm)
      have h3 := slotColat_le (w := w) (show m' ≤ k by omega) (show k < n by omega) (edgeTime w e t)
      rw [hk] at hc
      linarith
  have hd : (1 : ℝ) ≤ offset w e := by exact_mod_cast one_le_offset w e
  have hg := isGap_edge w e'
  rw [← hm', hmm] at hg
  obtain ⟨hee, hu⟩ := (isGap_edge w e).unique hg (u := t * offset w e) (u' := t' * offset w e')
    (by positivity) (by nlinarith) (by positivity) (mul_le_of_le_one_left (Nat.cast_nonneg _) h1')
    j (by rw [edgeTime, edgeTime, startTime, startTime] at hj; linarith)
  obtain rfl : e = e' := edge_ext w hee (hm ▸ hm' ▸ hmm.symm)
  exact ⟨rfl, mul_right_cancel₀ (by linarith) hu⟩

include hgen in
/-- **A side has its places only once.** -/
theorem lanePlace_inj {l l' : Edge w × Bool} {t t' : ℝ} (h0 : 0 < t) (h1 : t < 1) (h0' : 0 ≤ t')
    (h1' : t' ≤ 1) (hF : tetFace w (.inr l) = tetFace w (.inr l'))
    (h : lanePlace w l t = lanePlace w l' t') : l = l' ∧ t = t' := by
  have hp := chart_lanePlace hgen l h0.le h1.le
  rw [hF, h, chart_lanePlace hgen l' h0' h1'] at hp
  obtain ⟨he, ht⟩ := edge_point_unique h0 h1 h0' h1' hp.symm
  have hs := congrArg (faceStrip w) hF
  rw [faceStrip_tetFace hgen, faceStrip_tetFace hgen, laneStrip, laneStrip, ← he] at hs
  refine ⟨Prod.ext he ?_, ht⟩
  cases hb : l.2 <;> cases hb' : l'.2 <;> simp [hb, hb'] at hs ⊢

/-- The time of an end of an edge is that of its crossing. -/
theorem edgeTime_endParam (h : End w) :
    ∃ j : ℤ, edgeTime w (edgeAt w h) (endParam w h) = h.1.val + 1 / 2 + j * w.length := by
  have hh := end_edgeAt w h
  cases hl : h.2.1
  · obtain ⟨j, hj⟩ := later_time (w := w) (edgeAt w h).1 (offset w (edgeAt w h))
    simp only [hl, cond_false] at hh
    rw [← target_fst, hh] at hj
    exact ⟨j, by simp [edgeTime, startTime, endParam, hl]; linarith⟩
  · simp only [hl, cond_true] at hh
    have h1 : (edgeAt w h).1 = h.1 := congrArg Prod.fst hh
    exact ⟨0, by simp [edgeTime, startTime, endParam, hl, h1]⟩

/-- The slot of the edge at an end. -/
theorem slot_edgeAt (h : End w) : slot w (source w (edgeAt w h)) = slot w h := by
  have hh := end_edgeAt w h
  cases hl : h.2.1 <;> simp only [hl, cond_false, cond_true] at hh
  · rw [← slot_target, hh]
  · rw [hh]

/-- The strip of a corner is that of its sides. -/
theorem laneStrip_cornerLane (k : Fin w.length × Bool × Bool) (o : Bool) :
    laneStrip w (cornerLane w k o) = cornerStrip w k := by
  rw [laneStrip, cornerLane, slot_edgeAt, ← cornerStrip_cornerOf]
  congr 1
  conv_rhs => rw [← cornerOf_cornerEnd w k o]
  obtain ⟨c, b, v⟩ := k
  cases b <;> simp [cornerSide, cornerOf]

include hgen in
/-- A corner is in the face of its sides. -/
theorem tetFace_cornerLane (k : Fin w.length × Bool × Bool) (o : Bool) :
    tetFace w (.inr (cornerLane w k o)) = tetFace w (.inl k) := by
  have hb : cornerOf w (cornerEnd w k o)
      (cornerSide w k (cornerEnd w k o) == (cornerEnd w k o).2.2) = k := by
    conv_rhs => rw [← cornerOf_cornerEnd w k o]
    obtain ⟨c, b, v⟩ := k
    cases b <;> simp [cornerSide, cornerOf]
  have h := edgeLabel_eq_of_edge_eq w (Homeomorph.refl _) hgen
    (edgeAtPair_poles_corner w (Homeomorph.refl _) (cornerEnd w k o)
      (cornerSide w k (cornerEnd w k o)))
  rw [hb] at h
  have e : ∀ t, edgeLabel w t (pairEdge ((0 : Fin 3), true)) = regionLabel w t := fun t => by
    rw [edgeLabel, show edgePair (pairEdge ((0 : Fin 3), true)) = (0, true) from
      edgePair.right_inv _]
    simp [pairLabel]
  rw [e, e] at h
  exact congrArg (faceOfLabel w) h.symm

/-- The leaving bits of the two ends of a corner between neighbouring slots. -/
theorem cornerEnd_leaving {k : Fin w.length × Bool × Bool} (hk : k.2.1 = false) (o : Bool) :
    (cornerEnd w k o).2.1 = k.2.2 := by
  cases o <;> simp [cornerEnd, hk]

/-- The strip of a corner tells whether it starts a face there. -/
theorem cornerStrip_eq_iff (k : Fin w.length × Bool × Bool) :
    cornerStrip w k = gen w k.1 + 1 ↔ k.2.1 = false := by
  obtain ⟨c, b, v⟩ := k
  cases b <;> cases v <;> simp [cornerStrip]

/-- The steps of an end in its face. -/
theorem laneShift_endParam {h : End w} {i : Bool} {s : Fin w.length}
    (hlater : later w s (laneShift w s (edgeAt w h, i)) = (edgeAt w h).1)
    (hle : laneShift w s (edgeAt w h, i) + offset w (edgeAt w h) ≤ stripLength w s) :
    ∃ u : ℕ, (u : ℝ) = laneShift w s (edgeAt w h, i) + endParam w h * offset w (edgeAt w h) ∧
      u ≤ stripLength w s ∧ later w s u = h.1 ∧ (h.2.1 = true → u < stripLength w s) ∧
      (h.2.1 = false → 0 < u) := by
  have hh := end_edgeAt w h
  have hd := one_le_offset w (edgeAt w h)
  cases hl : h.2.1 <;> simp only [hl, cond_false, cond_true] at hh
  · refine ⟨laneShift w s (edgeAt w h, i) + offset w (edgeAt w h), by simp [endParam, hl], hle,
      ?_, by simp, fun _ => by omega⟩
    rw [← later_later, hlater, ← target_fst, hh]
  · refine ⟨laneShift w s (edgeAt w h, i), by simp [endParam, hl], by omega, ?_,
      fun _ => by omega, by simp⟩
    rw [hlater]
    exact congrArg Prod.fst hh

include hgen in
/-- The face of a corner between the slots of the face's strip: its steps. -/
theorem lanePlace_corner (k : Fin w.length × Bool × Bool) (o : Bool) :
    lanePlace w (cornerLane w k o) (endParam w (cornerEnd w k o)) =
      match tetFace w (.inl k) with
      | .inl s => circlePlace (discCoord w s
          (if k.2.1 = false then (if k.2.2 then 0 else stripLength w s)
            else ((k.1.val + w.length - s.val) % w.length : ℕ))) k.2.2
      | .inr _ => Complex.exp (timeAngle w (k.1.val + 1 / 2) * Complex.I) := by
  set h := cornerEnd w k o with hh
  have h1 : h.1 = k.1 := cornerEnd_fst w k o
  have hF := tetFace_cornerLane hgen k o
  rcases tetFace_lane hgen (cornerLane w k o) with ⟨-, e⟩ | ⟨-, e⟩ | ⟨s, hs, e, hlater, hle⟩
  case inr.inr =>
    rw [← hF, lanePlace, e]
    dsimp only
    obtain ⟨u, hu, huD, hus, hout, hin⟩ := laneShift_endParam (h := h) hlater hle
    simp only [cornerLane, ← hh] at hu ⊢
    rw [← hu]
    have hg := isGap_strip (m := gen w s) w (c := s) rfl
    rw [laneStrip_cornerLane] at hs
    rw [h1] at hus
    cases hb : k.2.1
    · have hgk : gen w k.1 = gen w s := by
        have := (cornerStrip_eq_iff k).2 hb
        omega
      have hlv : h.2.1 = k.2.2 := cornerEnd_leaving hb o
      have hu' : u = 0 ∨ u = stripLength w s := by
        by_contra hne
        simp only [not_or] at hne
        exact hg.unmarked u (Nat.pos_of_ne_zero hne.1) (by omega) (hus ▸ hgk)
      cases hv : k.2.2
      · have := hin (hlv.trans hv)
        obtain rfl : u = stripLength w s := by omega
        have hz : √(1 - discCoord w s (stripLength w s) ^ 2) = 0 := by
          have := discCoord_spec s (u := stripLength w s) (Nat.cast_nonneg _) le_rfl
          have hD : (0 : ℝ) < stripLength w s := by exact_mod_cast hg.pos
          rw [show discCoord w s (stripLength w s) = 1 by nlinarith]
          simp
        apply Complex.ext <;> simp [circlePlace, hz]
      · have := hout (hlv.trans hv)
        obtain rfl : u = 0 := by omega
        have hz : √(1 - discCoord w s 0 ^ 2) = 0 := by
          have := discCoord_spec s (u := 0) le_rfl (Nat.cast_nonneg _)
          have hD : (0 : ℝ) < stripLength w s := by exact_mod_cast hg.pos
          rw [show discCoord w s 0 = -1 by nlinarith]
          simp
        apply Complex.ext <;> simp [circlePlace, hz]
    · have hgk : gen w k.1 ≠ gen w s := fun e => by
        have := (cornerStrip_eq_iff k).1 (by omega)
        rw [hb] at this
        simp at this
      have huL : u < w.length := by
        refine lt_of_le_of_ne (huD.trans hg.le) fun e => hgk ?_
        rw [← hus, e, later_length]
      have hu2 : (k.1.val + w.length - s.val) % w.length = u := by
        rw [← hus]
        show ((s.val + u) % w.length + w.length - s.val) % w.length = u
        have := s.isLt
        rcases lt_or_ge (s.val + u) w.length with h | h
        · rw [Nat.mod_eq_of_lt h, show s.val + u + w.length - s.val = u + w.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt huL]
        · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (show s.val + u - w.length < w.length by omega),
            show s.val + u - w.length + w.length - s.val = u by omega, Nat.mod_eq_of_lt huL]
      have hside : cornerSide w k h = k.2.2 := by
        rw [cornerSide, hh]
        cases o <;> simp [cornerEnd, hb]
      simp [hu2, hside]
  all_goals
    rw [← hF, lanePlace, e]
    dsimp only
    obtain ⟨j, hj⟩ := edgeTime_endParam (w := w) h
    rw [h1] at hj
    have hl : (w.length : ℝ) ≠ 0 := by exact_mod_cast k.1.pos.ne'
    simp only [cornerLane, ← hh]
    rw [hj, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨j, ?_⟩
    unfold timeAngle
    push_cast
    have hlc : (w.length : ℂ) ≠ 0 := by exact_mod_cast hl
    field_simp

include hgen in
/-- A corner has one place, seen from either of its ends. -/
theorem lanePlace_cornerLane (k : Fin w.length × Bool × Bool) (o : Bool) :
    lanePlace w (cornerLane w k o) (endParam w (cornerEnd w k o)) = cornerPlace w k := by
  rw [cornerPlace, lanePlace_corner hgen, lanePlace_corner hgen]

/-- Times of crossings are equal only for one crossing. -/
theorem crossing_time_inj {c c' : Fin w.length} {j : ℤ}
    (h : (c.val : ℝ) + 1 / 2 = c'.val + 1 / 2 + j * w.length) : c = c' := by
  have := later_eq_of_time (c := c) (c' := c') (k := 0) (j := j) (by push_cast; linarith)
  rwa [later_zero] at this

include hgen in
/-- The point of a corner is over its crossing. -/
theorem chart_cornerPlace (k : Fin w.length × Bool × Bool) :
    chart w (tetFace w (.inl k)) (cornerPlace w k) =
      diagramPoint w (k.1.val + 1 / 2) (slotColat w (gen w k.1) (k.1.val + 1 / 2)) := by
  obtain ⟨j, hj⟩ := edgeTime_endParam (w := w) (cornerEnd w k true)
  have h1 : (cornerEnd w k true).1 = k.1 := cornerEnd_fst w k true
  rw [h1] at hj
  rw [cornerPlace, ← tetFace_cornerLane hgen k true, chart_lanePlace hgen _
    (by unfold endParam; split_ifs <;> norm_num) (by unfold endParam; split_ifs <;> norm_num)]
  simp only [cornerLane, hj, slot_edgeAt]
  rw [slotColat_add_length, diagramPoint, diagramPoint, suspensionPoint_timeAngle_add]
  congr 1
  have hc := slotColat_crossing k.1 0
  simp only [Int.cast_zero, zero_mul, add_zero] at hc
  unfold slot
  rw [h1]
  cases (cornerEnd w k true).2.2 <;> simp only [Bool.toNat_false, Bool.toNat_true, add_zero, hc]

include hgen in
/-- **Distinct corners have distinct places.** -/
theorem cornerPlace_inj {k k' : Fin w.length × Bool × Bool}
    (hF : tetFace w (.inl k) = tetFace w (.inl k')) (h : cornerPlace w k = cornerPlace w k') :
    k = k' := by
  have hp := chart_cornerPlace hgen k
  rw [hF, h, chart_cornerPlace hgen k'] at hp
  have hm : ∀ c : Fin w.length, gen w c < n := fun c => by have := gen_succ_lt c; omega
  obtain ⟨-, hj⟩ := (diagramPoint_eq_iff k.1.pos (abs_slotColat_lt_one (hm _) _).le
    (abs_slotColat_lt_one (hm _) _).le).1 hp
  obtain ⟨j, hj⟩ := hj.resolve_left (abs_slotColat_lt_one (hm _) _).ne
  have hc := crossing_time_inj hj
  have hs := congrArg (faceStrip w) hF
  rw [← tetFace_cornerLane hgen k true, ← tetFace_cornerLane hgen k' true,
    faceStrip_tetFace hgen, faceStrip_tetFace hgen, laneStrip_cornerLane, laneStrip_cornerLane] at hs
  obtain ⟨c, b, v⟩ := k
  obtain ⟨c', b', v'⟩ := k'
  obtain rfl : c = c' := hc.symm
  by_cases hbb : b = b' ∧ v = v'
  · rw [hbb.1, hbb.2]
  cases b <;> cases b' <;> simp [cornerStrip] at hs hbb
  · have e1 := lanePlace_corner hgen (c, false, v) true
    have e2 := lanePlace_corner hgen (c, false, v') true
    rw [← cornerPlace, h, cornerPlace, e2, ← hF] at e1
    rcases hF' : tetFace w (.inl (c, false, v)) with s | b₀
    · rw [hF'] at e1
      have hX := congrArg Complex.re e1
      have hD : (0 : ℝ) < stripLength w s := by
        exact_mod_cast (isGap_strip (m := gen w s) w (c := s) rfl).pos
      have a0 := discCoord_spec s (u := 0) le_rfl (Nat.cast_nonneg _)
      have a1 := discCoord_spec s (u := stripLength w s) (Nat.cast_nonneg _) le_rfl
      cases v <;> cases v' <;> simp [circlePlace] at hX hbb
      all_goals nlinarith
    · rw [← tetFace_cornerLane hgen (c, false, v) true] at hF'
      have h3 := faceStrip_tetFace hgen (cornerLane w (c, false, v) true)
      rw [hF', laneStrip_cornerLane] at h3
      have := gen_succ_lt c
      cases b₀ <;> simp [faceStrip, cornerStrip] at h3 <;> omega
  all_goals cases v <;> cases v' <;> simp at hs hbb

include hgen in
/-- A side lies in the face that starts its strip. -/
theorem laneShift_eq_of_time {l : Edge w × Bool} {s : Fin w.length}
    (hs : gen w s + 1 = laneStrip w l) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {u : ℝ} (hu0 : 0 < u)
    (hu1 : u < stripLength w s) {j : ℤ}
    (hτ : edgeTime w l.1 t = s.val + 1 / 2 + u + j * w.length) :
    tetFace w (.inr l) = .inl s ∧ (laneShift w s l : ℝ) + t * offset w l.1 = u := by
  rcases tetFace_lane hgen l with ⟨hK, -⟩ | ⟨hK, -⟩ | ⟨s', hs', e, hlater, hle⟩
  · omega
  · have := gen_succ_lt s; omega
  · obtain ⟨i, hi⟩ := later_time (w := w) s' (laneShift w s' l)
    rw [hlater] at hi
    have hle' : (laneShift w s' l : ℝ) + offset w l.1 ≤ stripLength w s' := by exact_mod_cast hle
    have hd : t * offset w l.1 ≤ offset w l.1 := mul_le_of_le_one_left (Nat.cast_nonneg _) h1
    obtain ⟨rfl, hu⟩ := (isGap_strip (m := gen w s) w (c := s) rfl).unique
      (isGap_strip w (c := s') (show gen w s' = gen w s by omega)) hu0 hu1
      (u' := laneShift w s' l + t * offset w l.1) (by positivity) (by linarith) (-i - j)
      (by rw [edgeTime, startTime] at hτ; push_cast; linarith)
    exact ⟨e, hu.symm⟩

include hgen in
/-- **The sides fill the circle of each face.** -/
theorem exists_lanePlace_eq (hn : 2 ≤ n) (F : DFace w) {v : ℂ} (hv : ‖v‖ = 1) :
    ∃ l t, 0 ≤ t ∧ t ≤ 1 ∧ tetFace w (.inr l) = F ∧ lanePlace w l t = v := by
  have hmeet : ∀ m, m < n → ∃ c, MeetsSlot w c m := fun m hm => by
    rcases lt_or_ge (m + 1) n with h | h
    · obtain ⟨c, hc⟩ := hgen m h
      exact ⟨c, Or.inl hc⟩
    · obtain ⟨c, hc⟩ := hgen (m - 1) (by omega)
      exact ⟨c, Or.inr (by omega)⟩
  rcases F with s | b
  · have hre : |v.re| ≤ 1 := (Complex.abs_re_le_norm v).trans hv.le
    obtain ⟨hu0, hu1⟩ := stripTime_eq s hre
    set u := (v.re + 1) / 2 * stripLength w s with hu
    have hD : (0 : ℝ) < stripLength w s := by
      exact_mod_cast (isGap_strip (m := gen w s) w (c := s) rfl).pos
    have hX : discCoord w s u = v.re := by
      have := discCoord_spec s hu0 hu1
      rw [hu] at this ⊢
      have := mul_right_cancel₀ hD.ne' this
      linarith
    have hv2 : v.re ^ 2 + v.im ^ 2 = 1 := by
      have := congrArg (· ^ 2) hv
      simp [Complex.sq_norm, Complex.normSq_apply] at this
      linarith
    have hsq : √(1 - v.re ^ 2) = |v.im| := by
      rw [show 1 - v.re ^ 2 = v.im ^ 2 by linarith, sqrt_sq_eq_abs]
    by_cases hin : 0 < u ∧ u < stripLength w s
    · set up : Bool := decide (0 ≤ v.im) with hup
      obtain ⟨e, he, t, ⟨ht0, ht1⟩, j, hj⟩ :=
        exists_edge_time (hmeet (gen w s + (!up).toNat)
          (by have := gen_succ_lt s; cases up <;> simp <;> omega)) (s.val + 1 / 2 + u)
      have hs : gen w s + 1 = laneStrip w (e, up) := by
        rw [laneStrip, he]; cases up <;> simp
      obtain ⟨hF, hshift⟩ := laneShift_eq_of_time hgen hs ht0 ht1 hin.1 hin.2
        (show edgeTime w e t = _ from hj)
      refine ⟨(e, up), t, ht0, ht1, hF, ?_⟩
      rw [lanePlace, hF]
      dsimp only
      rw [hshift, hX]
      refine Complex.ext rfl ?_
      simp only [circlePlace, hsq, hup, decide_eq_true_eq]
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [abs_of_neg (not_le.1 h)]; ring
    · have hend : u = 0 ∨ u = stripLength w s := by
        by_contra hne
        simp only [not_or] at hne
        exact hin ⟨lt_of_le_of_ne hu0 (Ne.symm hne.1), lt_of_le_of_ne hu1 hne.2⟩
      have hre1 : v.re * v.re = 1 := by
        rcases hend with h | h <;> rw [hu] at h
        · have : v.re = -1 := by nlinarith
          simp [this]
        · have : v.re = 1 := by nlinarith
          simp [this]
      have him : v.im = 0 := by nlinarith
      obtain ⟨k, hk1, hk2⟩ : ∃ k : Fin w.length × Bool × Bool, k.2.1 = false ∧
          tetFace w (.inl k) = .inl s ∧
            (if k.2.2 then (0 : ℝ) else stripLength w s) = u := by
        rcases hend with h | h
        · refine ⟨(s, false, true), rfl, ?_, by simp [h]⟩
          have := gen_succ_lt s
          simp only [tetFace, regionLabel, Bool.not_false, Bool.not_true, Bool.and_false, cond_false]
          rw [regionAt_of_starts w (by simp [cornerStrip]) (by simp [cornerStrip]; omega)
            (show gen w s + 1 = cornerStrip w (s, false, true) by simp [cornerStrip])]
          rfl
        · refine ⟨(later w s (stripLength w s), false, false), rfl, ?_, by simp [h]⟩
          set c := later w s (stripLength w s)
          have hgc : gen w c = gen w s := (isGap_strip (m := gen w s) w (c := s) rfl).mark_end
          have hcs := tetFace_cornerLane hgen (c, false, false) true
          rcases tetFace_lane hgen (cornerLane w (c, false, false) true) with
            ⟨hK, -⟩ | ⟨hK, -⟩ | ⟨s', hs', e, hlater, hle⟩
          · rw [laneStrip_cornerLane] at hK; simp [cornerStrip] at hK
          · rw [laneStrip_cornerLane] at hK
            have := gen_succ_lt c
            simp [cornerStrip] at hK; omega
          · rw [laneStrip_cornerLane] at hs'
            simp [cornerStrip, hgc] at hs'
            obtain ⟨u', -, hu'D, hu's, -, hin'⟩ :=
              laneShift_endParam (h := cornerEnd w (c, false, false) true) hlater hle
            rw [cornerEnd_fst] at hu's
            have hpos := hin' (cornerEnd_leaving rfl true)
            have hg' := isGap_strip w (c := s') hs'
            have heq : u' = stripLength w s' := by
              by_contra hne
              exact hg'.unmarked u' hpos (by omega) (hu's ▸ hgc)
            rw [heq] at hu's
            have : s' = s := hg'.unique_end (isGap_strip w rfl) hu's
            rw [← hcs, e, this]
      refine ⟨cornerLane w k true, endParam w (cornerEnd w k true),
        by unfold endParam; split_ifs <;> norm_num, by unfold endParam; split_ifs <;> norm_num,
        (tetFace_cornerLane hgen k true).trans hk2.1, ?_⟩
      rw [lanePlace_corner hgen, hk2.1]
      dsimp only
      rw [if_pos hk1, hk2.2, hX]
      apply Complex.ext <;> simp [circlePlace, hsq, him]
  · have hm : polarSlot (n := n) b < n := by cases b <;> simp [polarSlot] <;> omega
    obtain ⟨e, he, t, ⟨ht0, ht1⟩, j, hj⟩ := exists_edge_time (hmeet _ hm) (polarTime w v)
    refine ⟨(e, b), t, ht0, ht1, ?_⟩
    have hK : laneStrip w (e, b) = bif b then n else 0 := by
      rw [laneStrip, he]; cases b <;> simp [polarSlot]; omega
    have hF : tetFace w (.inr (e, b)) = .inr b := by
      rcases tetFace_lane hgen (e, b) with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨s, hs, -⟩
      · cases b
        · exact h'
        · simp at hK; omega
      · cases b
        · simp at hK; omega
        · exact h'
      · have := gen_succ_lt s
        cases b <;> simp at hK <;> omega
    refine ⟨hF, ?_⟩
    rw [lanePlace, hF]
    dsimp only
    rw [show edgeTime w e t = polarTime w v + j * w.length from hj]
    have hv' : v = Complex.exp (v.arg * Complex.I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I v, hv, Complex.ofReal_one, one_mul]
    conv_rhs => rw [hv']
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨j, ?_⟩
    have hlc : (w.length : ℂ) ≠ 0 := by exact_mod_cast e.1.pos.ne'
    unfold timeAngle polarTime
    push_cast
    field_simp

end QuantumHyperbolic.BraidComplex

end
