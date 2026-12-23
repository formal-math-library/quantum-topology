import Canon.Other.Proofs.Lemmas.Knot.PolygonDiagram.Linking
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.PolygonRounding

/-!
# The visits of a component in turn

From a visit on it a component of a drawing runs through the paths from visit to visit and closes
after as many of them as it has visits.

## Main results

* `Canon.LinkDiagram.PathDrawing.exists_visitOrder`
* `Canon.LinkDiagram.PathDrawing.polygon_visit_add`,
  `Canon.LinkDiagram.PathDrawing.curve_visit_add`: from a visit a component follows its path.
* `Canon.LinkDiagram.PathDrawing.existsUnique_visit`: each visit starts one interval.
-/

noncomputable section

open Function Finset

namespace Canon.LinkDiagram.PathDrawing

variable {D : LinkDiagram} (P : D.PathDrawing)

/-- The first steps from a visit follow its path. -/
private theorem iterate_next_visit (w : Fin D.numCrossings × Bool) :
    ∀ {a : ℕ} (ha : a < P.length w), P.next^[a] (P.atVisit w) = ⟨w, ⟨a, ha⟩⟩
  | 0, _ => rfl
  | a + 1, ha => by
    rw [iterate_succ_apply', iterate_next_visit w (Nat.lt_of_succ_lt ha)]
    show P.nextFun _ = _
    rw [nextFun, dif_pos ha]

/-- The steps of whole paths lead to the visit after them. -/
private theorem iterate_next_paths (w : Fin D.numCrossings × Bool) (l : ℕ) :
    P.next^[∑ j ∈ range l, P.length (D.visitPerm^[j] w)] (P.atVisit w) =
      P.atVisit (D.visitPerm^[l] w) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [sum_range_succ, add_comm, iterate_add_apply, ih]
    set v := D.visitPerm^[l] w with hv
    have h := P.two_le_length v
    rw [show P.length v = P.length v - 1 + 1 by omega, iterate_succ_apply',
      P.iterate_next_visit v (a := P.length v - 1) (by omega)]
    show P.nextFun _ = _
    rw [nextFun, dif_neg (by simp only; omega), iterate_succ_apply']

/-- **The visits of a component in turn.** From the place of a visit on it the component runs
through the paths of the visits that follow, and closes after `visitCount` of them. -/
theorem exists_visitOrder (i : Fin P.numPolygons) (w : Fin D.numCrossings × Bool)
    (hw : Quotient.mk _ (P.atVisit w) = P.cycle i) :
    let W := fun l => D.visitPerm^[l] w
    let vt := fun l => ∑ j ∈ range l, P.length (W j)
    ∃ j₀ < P.size i, vt (P.visitCount i) = P.size i ∧ W (P.visitCount i) = w ∧
      (∀ l a (ha : a < P.length (W l)), P.place i (j₀ + (vt l + a)) = ⟨W l, ⟨a, ha⟩⟩) ∧
      ∀ k < P.size i, ∃ l < P.visitCount i, ∃ a < P.length (W l), k = vt l + a := by
  classical
  intro W vt
  set x := P.atVisit w with hx
  obtain ⟨j, j₀, hj₀, hpl⟩ := P.exists_place x
  obtain rfl : j = i := P.cycle.injective (by rw [← P.mk_place j j₀, hpl, hw])
  have hiter : ∀ k, P.place j (j₀ + k) = P.next^[k] x := fun k => by
    rw [← hpl, place, place, add_comm, iterate_add_apply]
  have hper : minimalPeriod P.next x = P.size j := by
    rw [← hpl, place, size]
    exact minimalPeriod_apply_iterate (P.next.injective.mem_periodicPts _) _
  have hshift : ∀ l a (ha : a < P.length (W l)), P.next^[vt l + a] x = ⟨W l, ⟨a, ha⟩⟩ :=
    fun l a ha => by
      rw [add_comm, iterate_add_apply, P.iterate_next_paths w l, P.iterate_next_visit _ ha]
  have hmem : w ∈ periodicPts D.visitPerm := D.visitPerm.injective.mem_periodicPts _
  set p := minimalPeriod D.visitPerm w with hp
  have hp0 : 0 < p := minimalPeriod_pos_of_mem_periodicPts hmem
  have hWp : W p = w := iterate_minimalPeriod
  have hmono : ∀ l, vt l < vt (l + 1) := fun l => by
    simp only [vt, sum_range_succ]
    have := P.two_le_length (W l)
    omega
  -- every step before the end lies on one path
  have hcover : ∀ k < vt p, ∃ l < p, ∃ a < P.length (W l), k = vt l + a := fun k hk => by
    obtain ⟨l, hl, hlk, hkl⟩ : ∃ l < p, vt l ≤ k ∧ k < vt (l + 1) := by
      have hex : ∃ l, k < vt (l + 1) :=
        ⟨p - 1, by rw [show p - 1 + 1 = p by omega]; exact hk⟩
      refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
      · have := Nat.find_min' hex (m := p - 1) (by rw [show p - 1 + 1 = p by omega]; exact hk)
        omega
      · rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
        · simp [h, vt]
        · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
          rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this
          omega
    refine ⟨l, hl, k - vt l, ?_, by omega⟩
    simp only [vt, sum_range_succ] at hkl hlk ⊢
    omega
  have hclose : IsPeriodicPt P.next (vt p) x := by
    show P.next^[vt p] x = x
    rw [P.iterate_next_paths w p]
    exact congrArg P.atVisit hWp
  have hsize : vt p = P.size j := by
    rw [← hper]
    refine le_antisymm (not_lt.1 fun hlt => ?_)
      (hclose.minimalPeriod_le (by
        have := hmono (p - 1)
        rw [Nat.sub_add_cancel hp0] at this
        omega))
    obtain ⟨l, hl, a, ha, e⟩ := hcover _ hlt
    have h0 := hshift l a ha
    rw [← e, iterate_minimalPeriod, hx, atVisit, Sigma.mk.inj_iff] at h0
    obtain ⟨h1, h2⟩ := h0
    obtain rfl : l = 0 := (iterate_injOn_Iio_minimalPeriod (Set.mem_Iio.2 hp0)
      (Set.mem_Iio.2 hl) (show D.visitPerm^[0] w = D.visitPerm^[l] w from h1)).symm
    obtain rfl : a = 0 := ((Fin.ext_iff).1 (eq_of_heq h2)).symm
    have hpos : 0 < minimalPeriod P.next x :=
      minimalPeriod_pos_of_mem_periodicPts (P.next.injective.mem_periodicPts _)
    simp [vt] at e
    omega
  have hcount : P.visitCount j = p := by
    rw [visitCount, Nat.card_eq_fintype_card, ← Fintype.card_fin p]
    refine (Fintype.card_of_bijective (f := fun l : Fin p =>
      (⟨W l, by
        rw [show P.atVisit (W l) = P.place j (j₀ + (vt l + 0)) from
          ((hiter _).trans (hshift l 0 _)).symm, P.mk_place]⟩ :
        {v : Fin D.numCrossings × Bool // Quotient.mk _ (P.atVisit v) = P.cycle j})) ⟨?_, ?_⟩).symm
    · intro l l' h
      exact Fin.ext (iterate_injOn_Iio_minimalPeriod (Set.mem_Iio.2 l.2) (Set.mem_Iio.2 l'.2)
        (congrArg Subtype.val h))
    · rintro ⟨v, hv⟩
      obtain ⟨i', k, hk, hkv⟩ := P.exists_place (P.atVisit v)
      obtain rfl : i' = j := P.cycle.injective (by rw [← P.mk_place i' k, hkv, hv])
      set k' := (k + (P.size i' - j₀)) % P.size i'
      have hk' : k' < vt p := hsize ▸ Nat.mod_lt _ (P.size_pos i')
      have e : P.next^[k'] x = P.atVisit v := by
        rw [← hiter, ← P.place_mod, Nat.add_mod_mod,
          show j₀ + (k + (P.size i' - j₀)) = k + P.size i' by omega, P.place_mod,
          P.place_add_size, hkv]
      obtain ⟨l, hl, a, ha, e'⟩ := hcover k' hk'
      rw [e', hshift l a ha, atVisit, Sigma.mk.inj_iff] at e
      exact ⟨⟨l, hl⟩, Subtype.ext e.1⟩
  refine ⟨j₀, hj₀, by rw [hcount, hsize], by rw [hcount]; exact hWp,
    fun l a ha => (hiter _).trans (hshift l a ha), fun k hk => ?_⟩
  rw [hcount]
  exact hcover k (hsize.symm ▸ hk)

/-- From the place of a visit the component follows its path. -/
theorem place_visit_add {i : Fin P.numPolygons} {m : ℕ} {w : Fin D.numCrossings × Bool}
    (hm : P.place i m = P.atVisit w) {a : ℕ} (ha : a < P.length w) :
    P.place i (m + a) = ⟨w, ⟨a, ha⟩⟩ := by
  rw [place, add_comm, iterate_add_apply, ← place, hm, P.iterate_next_visit w ha]

/-- At the end of the path of a visit the component is at the next visit. -/
theorem place_visit_length {i : Fin P.numPolygons} {m : ℕ} {w : Fin D.numCrossings × Bool}
    (hm : P.place i m = P.atVisit w) :
    P.place i (m + P.length w) = P.atVisit (D.visitPerm w) := by
  have := P.two_le_length w
  rw [show m + P.length w = m + (P.length w - 1) + 1 by omega, place_succ,
    P.place_visit_add hm (a := P.length w - 1) (by omega)]
  show P.nextFun _ = _
  rw [nextFun, dif_neg (by simp only; omega)]

/-- **From a visit the polygon follows its path** up to the next visit. -/
theorem polygon_visit_add {i : Fin P.numPolygons} {m : ℕ} {w : Fin D.numCrossings × Bool}
    (hm : P.place i m = P.atVisit w) {a : ℕ} (ha : a ≤ P.length w) :
    P.polygon i (m + a) = P.vertex w a := by
  rcases ha.lt_or_eq with ha | rfl
  · rw [polygon, P.place_visit_add hm ha]
    rfl
  · rw [polygon, P.place_visit_length hm, P.vertex_length]
    rfl

/-- Between two places on the path of a visit the curve of the component is affine. -/
theorem curve_visit_add {i : Fin P.numPolygons} {m : ℕ} {w : Fin D.numCrossings × Bool}
    (hm : P.place i m = P.atVisit w) {a : ℕ} (ha : a < P.length w) {b : ℝ}
    (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    Polygon.curve (P.size i) (P.polygon i) (Polygon.uniformTime (P.size i)) (max · 0)
        ((((m + a : ℕ) : ℝ) + b) / P.size i) =
      AffineMap.lineMap (P.vertex w a) (P.vertex w (a + 1)) b := by
  have hcurve := Polygon.curve_max_uniformTime
    (Polygon.isTimed_uniformTime (P.size_pos i) (P.polygon_size i)) ((m + a : ℕ) : ℤ) hb
  rw [Int.cast_natCast, ← Int.natCast_mod, Int.toNat_natCast] at hcurve
  rw [hcurve, AffineMap.lineMap_apply_module, ← P.polygon_visit_add hm ha.le,
    ← P.polygon_visit_add hm (show a + 1 ≤ _ from ha), ← add_assoc]
  simp only [polygon, place_succ, place_mod]

/-- **Each visit starts one interval**: when on every component the visits at the offsets `vt`
from `start` follow one another up to its size, each visit is at just one of them. -/
theorem existsUnique_visit {start : Fin P.numPolygons → ℕ} {vt : Fin P.numPolygons → ℕ → ℕ}
    {W : Fin P.numPolygons → ℕ → Fin D.numCrossings × Bool} (h0 : ∀ i, vt i 0 = 0)
    (hlast : ∀ i, vt i (P.visitCount i) = P.size i)
    (hvisit : ∀ i, ∀ l < P.visitCount i, P.place i (start i + vt i l) = P.atVisit (W i l) ∧
      vt i (l + 1) = vt i l + P.length (W i l))
    (v : Fin D.numCrossings × Bool) :
    ∃! p : Σ i, Fin (P.visitCount i), W p.1 p.2 = v := by
  have hlt : ∀ i, StrictMonoOn (vt i) (Set.Iic (P.visitCount i)) := fun i =>
    strictMonoOn_of_lt_add_one Set.ordConnected_Iic fun l _ _ hl => by
      have := P.two_le_length (W i l)
      rw [(hvisit i l (Nat.lt_of_succ_le hl)).2]
      omega
  obtain ⟨i, m, hm, hpl⟩ := P.exists_place (P.atVisit v)
  set o := (m + P.size i * (start i + 1) - start i) % P.size i with hodef
  have ho : o < P.size i := Nat.mod_lt _ (P.size_pos i)
  have hle : start i ≤ P.size i * (start i + 1) :=
    le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ (P.size_pos i))
  have hpo : P.place i (start i + o) = P.atVisit v := by
    rw [hodef, ← hpl, ← P.place_mod i (start i + _), Nat.add_mod_mod,
      show start i + (m + P.size i * (start i + 1) - start i) =
        m + P.size i * (start i + 1) by omega, Nat.add_mul_mod_self_left, P.place_mod]
  obtain ⟨l, hl, hlo, hol⟩ : ∃ l < P.visitCount i, vt i l ≤ o ∧ o < vt i (l + 1) := by
    obtain ⟨n, hn⟩ : ∃ n, P.visitCount i = n + 1 := Nat.exists_eq_add_one.2 <| by
      refine Nat.pos_of_ne_zero fun hz => ?_
      have := hlast i
      rw [hz, h0] at this
      exact (P.size_pos i).ne this
    have hex : ∃ l, o < vt i (l + 1) ∧ l < P.visitCount i :=
      ⟨n, by rw [← hn, hlast]; exact ho, by omega⟩
    obtain ⟨hf, hf'⟩ := Nat.find_spec hex
    refine ⟨Nat.find hex, hf', ?_, hf⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with hz | hp
    · simp [hz, h0]
    · by_contra hgt
      refine Nat.find_min hex (Nat.sub_lt hp one_pos) ⟨?_, by omega⟩
      rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega]
      omega
  obtain ⟨hW, hnext⟩ := hvisit i l hl
  have hWv : W i l = v := by
    have := P.place_visit_add hW (a := o - vt i l) (by omega)
    rw [show start i + vt i l + (o - vt i l) = start i + o by omega, hpo] at this
    exact (congrArg Sigma.fst this).symm
  refine ⟨⟨i, l, hl⟩, hWv, ?_⟩
  rintro ⟨i', l', hl'⟩ (hW' : W i' l' = v)
  have hsame : P.place i' (start i' + vt i' l') = P.place i (start i + vt i l) := by
    rw [(hvisit i' l' hl').1, hW, hW', hWv]
  obtain rfl : i' = i := P.cycle.injective (by
    rw [← P.mk_place i' (start i' + vt i' l'), hsame, P.mk_place])
  have hbound : ∀ {n}, n < P.visitCount i' → vt i' n < P.size i' := fun hn =>
    (hlt i' (Set.mem_Iic.2 hn.le) (Set.mem_Iic.2 le_rfl) hn).trans_eq (hlast i')
  rw [← P.place_mod i' (start i' + vt i' l'), ← P.place_mod i' (start i' + vt i' l)] at hsame
  have hmod := Nat.ModEq.add_left_cancel' (start i')
    (P.place_inj (Nat.mod_lt _ (P.size_pos i')) (Nat.mod_lt _ (P.size_pos i')) hsame).2
  obtain rfl : l' = l := (hlt i').injOn (Set.mem_Iic.2 hl'.le) (Set.mem_Iic.2 hl.le)
    (hmod.eq_of_lt_of_lt (hbound hl') (hbound hl))
  rfl

end Canon.LinkDiagram.PathDrawing
