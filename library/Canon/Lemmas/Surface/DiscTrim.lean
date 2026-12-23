/-
Cutting a strip off a marked disc along one of its sides.
-/
import Canon.Lemmas.Surface.MarkedDisc
import Canon.Lemmas.Surface.UnionDisc

/-!
# Trimming a marked disc

The main result of this file is

* `Surface.IsMarked.exists_trim`: a strip along one side of a marked disc is cut off: the disc
  is the union of a smaller marked disc and a band, meeting in one arc.  In this way a disc glued
  to another disc along a common side becomes a disc and a band, and the two discs are disjoint.

The proof needs no computation in the disc.  A model is built in `ℂ × ℝ`: the closed unit disc
lying flat in the plane `ℂ × {0}` (`Surface.flatDisc`) and a second copy of it, reflected and
raised above the plane except along one arc of its boundary circle (`Surface.raisedDisc`).  The
two copies are marked discs (`Surface.isMarked_range_closedBall`) which meet exactly in that arc,
traversed in opposite directions, so their union is a marked disc
(`Surface.IsMarked.union_disc`, `Surface.isMarked_raisedDisc_union_flatDisc`).  The given disc,
with its two sides next to the strip cut into halves (`Surface.isMarked_subdivideArc_iff`), is
matched with the model chain by chain (`Surface.IsMarked.exists_homeomorph_disc`), and the two
copies are carried back (`Surface.pullDisc`): the raised one becomes the trimmed disc, the flat
one the strip.
-/

open Set Function Metric

noncomputable section

namespace Surface

variable {X : Type*} [TopologicalSpace X]

/-- The point of the closed unit disc on the arc of its boundary circle between two angles. -/
def arcPoint (θ₀ θ₁ : ℝ) (s : unitInterval) : closedBall (0 : ℂ) 1 :=
  ⟨(angleArc θ₀ θ₁ s : ℂ), by rw [mem_closedBall, dist_zero_right, Circle.norm_coe]⟩

/-- The arcs of the boundary circle of an embedded disc, pointwise. -/
theorem discArc_apply_eq_arcPoint (e : C(closedBall (0 : ℂ) 1, X)) (θ₀ θ₁ : ℝ) (s : unitInterval) :
    discArc e θ₀ θ₁ s = e (arcPoint θ₀ θ₁ s) :=
  rfl

/-- The arcs of the boundary circle of an embedded disc cut at `m + 3` angles: the first three
arcs and the others. -/
theorem ofFn_discArc_add_three (e : C(closedBall (0 : ℂ) 1, X)) (θ : ℕ → ℝ) (m : ℕ) :
    (List.ofFn fun a : Fin (m + 3) => discArc e (θ a) (θ (a + 1))) =
      discArc e (θ 0) (θ 1) :: discArc e (θ 1) (θ 2) :: discArc e (θ 2) (θ 3) ::
        List.ofFn fun a : Fin m => discArc e (θ (a + 3)) (θ (a + 4)) := by
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
  rfl

/-- The four arcs of the boundary circle of an embedded disc cut at four angles. -/
theorem ofFn_discArc_four (e : C(closedBall (0 : ℂ) 1, X)) (θ : ℕ → ℝ) :
    (List.ofFn fun a : Fin 4 => discArc e (θ a) (θ (a + 1))) =
      [discArc e (θ 0) (θ 1), discArc e (θ 1) (θ 2), discArc e (θ 2) (θ 3),
        discArc e (θ 3) (θ 4)] := by
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  rfl

/-! ### Discs carried back by a homeomorphism of subsets -/

section Pull

variable {Y : Type*} [TopologicalSpace Y] {D : Set X} {D' : Set Y}

/-- An embedded disc inside the subset `D'`, carried into the subset `D` by the inverse of a
homeomorphism from `D` onto `D'`. -/
def pullDisc (e : ↥D ≃ₜ ↥D') (d : C(closedBall (0 : ℂ) 1, Y)) (hd : range d ⊆ D') :
    C(closedBall (0 : ℂ) 1, X) where
  toFun w := (e.symm ⟨d w, hd ⟨w, rfl⟩⟩ : X)
  continuous_toFun :=
    continuous_subtype_val.comp (e.symm.continuous.comp (d.continuous.subtype_mk _))

/-- The arcs of the boundary circle of a disc carried back are the arcs carried back. -/
theorem discArc_pullDisc (e : ↥D ≃ₜ ↥D') (d : C(closedBall (0 : ℂ) 1, Y)) (hd : range d ⊆ D')
    (θ₀ θ₁ : ℝ) (s : unitInterval) :
    discArc (pullDisc e d hd) θ₀ θ₁ s = (e.symm ⟨discArc d θ₀ θ₁ s, hd ⟨_, rfl⟩⟩ : X) :=
  rfl

/-- A disc carried back is embedded. -/
theorem injective_pullDisc (e : ↥D ≃ₜ ↥D') {d : C(closedBall (0 : ℂ) 1, Y)} (hd : range d ⊆ D')
    (hinj : Injective d) : Injective (pullDisc e d hd) := by
  intro w w' hw
  have h1 : e.symm ⟨d w, hd ⟨w, rfl⟩⟩ = e.symm ⟨d w', hd ⟨w', rfl⟩⟩ := Subtype.ext hw
  exact hinj (congrArg Subtype.val (e.symm.injective h1))

/-- Two discs which cover `D'`, carried back, cover `D`. -/
theorem range_pullDisc_union (e : ↥D ≃ₜ ↥D') {d₁ d₂ : C(closedBall (0 : ℂ) 1, Y)}
    (hd₁ : range d₁ ⊆ D') (hd₂ : range d₂ ⊆ D') (h : range d₁ ∪ range d₂ = D') :
    range (pullDisc e d₁ hd₁) ∪ range (pullDisc e d₂ hd₂) = D := by
  ext x
  constructor
  · rintro (⟨w, rfl⟩ | ⟨w, rfl⟩)
    · exact (e.symm _).2
    · exact (e.symm _).2
  · intro hx
    have hy : (e ⟨x, hx⟩ : Y) ∈ range d₁ ∪ range d₂ := h ▸ (e ⟨x, hx⟩).2
    rcases hy with ⟨w, hw⟩ | ⟨w, hw⟩
    · refine Or.inl ⟨w, ?_⟩
      have h1 : (⟨d₁ w, hd₁ ⟨w, rfl⟩⟩ : ↥D') = e ⟨x, hx⟩ := Subtype.ext hw
      change (e.symm ⟨d₁ w, hd₁ ⟨w, rfl⟩⟩ : X) = x
      rw [h1, Homeomorph.symm_apply_apply]
    · refine Or.inr ⟨w, ?_⟩
      have h1 : (⟨d₂ w, hd₂ ⟨w, rfl⟩⟩ : ↥D') = e ⟨x, hx⟩ := Subtype.ext hw
      change (e.symm ⟨d₂ w, hd₂ ⟨w, rfl⟩⟩ : X) = x
      rw [h1, Homeomorph.symm_apply_apply]

/-- Two discs which meet in an arc of the boundary circle of the first, carried back, meet in
the arc carried back. -/
theorem range_pullDisc_inter (e : ↥D ≃ₜ ↥D') {d₁ d₂ : C(closedBall (0 : ℂ) 1, Y)}
    (hd₁ : range d₁ ⊆ D') (hd₂ : range d₂ ⊆ D') {α β : ℝ}
    (h : range d₁ ∩ range d₂ = range (discArc d₁ α β)) :
    range (pullDisc e d₁ hd₁) ∩ range (pullDisc e d₂ hd₂) =
      range (discArc (pullDisc e d₁ hd₁) α β) := by
  ext x
  constructor
  · rintro ⟨⟨w, rfl⟩, ⟨w', hw'⟩⟩
    have h0 : e.symm ⟨d₂ w', hd₂ ⟨w', rfl⟩⟩ = e.symm ⟨d₁ w, hd₁ ⟨w, rfl⟩⟩ := Subtype.ext hw'
    have h1 : d₂ w' = d₁ w := congrArg Subtype.val (e.symm.injective h0)
    have h2 : d₁ w ∈ range d₁ ∩ range d₂ := ⟨⟨w, rfl⟩, ⟨w', h1⟩⟩
    rw [h] at h2
    obtain ⟨s, hs⟩ := h2
    refine ⟨s, ?_⟩
    have h3 : (⟨discArc d₁ α β s, hd₁ ⟨_, rfl⟩⟩ : ↥D') = ⟨d₁ w, hd₁ ⟨w, rfl⟩⟩ := Subtype.ext hs
    exact congrArg (fun y => (e.symm y : X)) h3
  · rintro ⟨s, rfl⟩
    refine ⟨⟨arcPoint α β s, rfl⟩, ?_⟩
    have h2 : discArc d₁ α β s ∈ range d₁ ∩ range d₂ := h ▸ ⟨s, rfl⟩
    obtain ⟨w', hw'⟩ := h2.2
    refine ⟨w', ?_⟩
    have h3 : (⟨d₂ w', hd₂ ⟨w', rfl⟩⟩ : ↥D') = ⟨discArc d₁ α β s, hd₁ ⟨_, rfl⟩⟩ := Subtype.ext hw'
    exact congrArg (fun y => (e.symm y : X)) h3

/-- If a homeomorphism between two subsets matches two lists of arcs, its inverse carries the
arcs of the second list to those of the first. -/
theorem symm_apply_eq_getElem {l : List C(unitInterval, X)} {l' : List C(unitInterval, Y)}
    (hl : ∀ c ∈ l, range c ⊆ D) (hlen : l.length = l'.length) (e : ↥D ≃ₜ ↥D')
    (he : ∀ (i : ℕ) (hi : i < l.length) (s : unitInterval) (hs : l[i] s ∈ D),
      (e ⟨l[i] s, hs⟩ : Y) = (l'[i]'(hlen ▸ hi)) s)
    (i : ℕ) (hi : i < l.length) (s : unitInterval) (y : ↥D')
    (hy : (y : Y) = (l'[i]'(hlen ▸ hi)) s) : (e.symm y : X) = l[i] s := by
  have hs : l[i] s ∈ D := hl _ (List.getElem_mem hi) ⟨s, rfl⟩
  have h1 : e ⟨l[i] s, hs⟩ = y := Subtype.ext ((he i hi s hs).trans hy.symm)
  rw [← h1, Homeomorph.symm_apply_apply]

end Pull

/-! ### The model: two discs in `ℂ × ℝ` with a common side -/

/-- The closed unit disc, lying flat in the plane `ℂ × {0}` of `ℂ × ℝ`. -/
def flatDisc : C(closedBall (0 : ℂ) 1, ℂ × ℝ) where
  toFun w := ((w : ℂ), 0)
  continuous_toFun := by fun_prop

/-- The closed unit disc, reflected in the real axis and raised above the plane `ℂ × {0}` of
`ℂ × ℝ`, except along the arc of its boundary circle between the angles `α` and `β`: the height
of a point is its distance from that arc. -/
def raisedDisc (α β : ℝ) : C(closedBall (0 : ℂ) 1, ℂ × ℝ) where
  toFun w := (starRingEnd ℂ (w : ℂ), infDist (w : ℂ) (range fun s => (angleArc α β s : ℂ)))
  continuous_toFun :=
    (Complex.continuous_conj.comp continuous_subtype_val).prodMk
      ((continuous_infDist_pt _).comp continuous_subtype_val)

/-- The flat disc is embedded. -/
theorem injective_flatDisc : Injective flatDisc := by
  intro w w' h
  exact Subtype.ext (congrArg Prod.fst h)

/-- The raised disc is embedded. -/
theorem injective_raisedDisc (α β : ℝ) : Injective (raisedDisc α β) := by
  intro w w' h
  exact Subtype.ext ((starRingEnd ℂ).injective (congrArg Prod.fst h))

/-- Along its arc the raised disc lies in the plane. -/
theorem raisedDisc_arcPoint (α β : ℝ) (s : unitInterval) :
    raisedDisc α β (arcPoint α β s) = (starRingEnd ℂ (angleArc α β s : ℂ), 0) := by
  refine Prod.ext rfl ?_
  exact infDist_zero_of_mem ⟨s, rfl⟩

/-- The raised disc meets the plane only along its arc. -/
theorem exists_arcPoint_eq_of_raisedDisc_snd_eq_zero {α β : ℝ} {w : closedBall (0 : ℂ) 1}
    (h : (raisedDisc α β w).2 = 0) : ∃ s, arcPoint α β s = w := by
  have hcl : IsClosed (range fun s : unitInterval => (angleArc α β s : ℂ)) :=
    (isCompact_range (by fun_prop)).isClosed
  have hne : (range fun s : unitInterval => (angleArc α β s : ℂ)).Nonempty := range_nonempty _
  obtain ⟨s, hs⟩ := (hcl.mem_iff_infDist_zero hne).2 h
  exact ⟨s, Subtype.ext hs⟩

/-- The raised disc and the flat disc meet exactly in the arc of the raised disc. -/
theorem range_raisedDisc_inter_range_flatDisc (α β : ℝ) :
    range (raisedDisc α β) ∩ range flatDisc = range (discArc (raisedDisc α β) α β) := by
  ext y
  constructor
  · rintro ⟨⟨w, rfl⟩, ⟨w', hw'⟩⟩
    have h0 : (raisedDisc α β w).2 = 0 := (congrArg Prod.snd hw').symm
    obtain ⟨s, rfl⟩ := exists_arcPoint_eq_of_raisedDisc_snd_eq_zero h0
    exact ⟨s, rfl⟩
  · rintro ⟨s, rfl⟩
    refine ⟨⟨arcPoint α β s, rfl⟩, ?_⟩
    refine ⟨⟨starRingEnd ℂ (angleArc α β s : ℂ), ?_⟩, ?_⟩
    · rw [mem_closedBall, dist_zero_right, RCLike.norm_conj, Circle.norm_coe]
    · rw [discArc_apply_eq_arcPoint, raisedDisc_arcPoint]
      rfl

/-- The arc of the raised disc, reversed, is an arc of the boundary circle of the flat disc. -/
theorem discArc_flatDisc_neg (α β : ℝ) :
    discArc flatDisc (-β) (-α) = reverseArc (discArc (raisedDisc α β) α β) := by
  ext1 s
  rw [reverseArc_apply, discArc_apply_eq_arcPoint, discArc_apply_eq_arcPoint, raisedDisc_arcPoint]
  refine Prod.ext ?_ rfl
  change (angleArc (-β) (-α) s : ℂ) = starRingEnd ℂ (angleArc α β (unitInterval.symm s) : ℂ)
  rw [← Circle.coe_inv_eq_conj]
  change (Circle.exp _ : ℂ) = ((Circle.exp _)⁻¹ : Circle)
  rw [← Circle.exp_neg]
  congr 2
  rw [unitInterval.coe_symm_eq]
  ring

/-- The angles at which the boundary circle of the raised disc is cut into `m + 3` equal arcs. -/
def trimAngle (m a : ℕ) : ℝ :=
  a * (2 * Real.pi / (m + 3))

/-- The angles of the raised disc increase. -/
theorem trimAngle_lt (m a : ℕ) : trimAngle m a < trimAngle m (a + 1) := by
  have h : (0 : ℝ) < 2 * Real.pi / (m + 3) := by positivity
  unfold trimAngle
  push_cast
  linarith

/-- The last angle of the raised disc is a full turn after the first. -/
theorem trimAngle_last (m : ℕ) : trimAngle m (m + 3) = trimAngle m 0 + 2 * Real.pi := by
  have h : ((m : ℝ) + 3) ≠ 0 := by positivity
  unfold trimAngle
  push_cast
  field_simp
  ring

/-- The angles at which the boundary circle of the flat disc is cut into four arcs; the third
arc is the second arc of the raised disc, reversed. -/
def stripAngle (m a : ℕ) : ℝ :=
  if a = 0 then -trimAngle m 2 - Real.pi else if a = 1 then -trimAngle m 2 - Real.pi / 2
  else if a = 2 then -trimAngle m 2 else if a = 3 then -trimAngle m 1
  else -trimAngle m 2 + Real.pi

/-- The angles of the flat disc increase. -/
theorem stripAngle_lt (m : ℕ) : ∀ a < 4, stripAngle m a < stripAngle m (a + 1) := by
  have hπ := Real.pi_pos
  have h12 := trimAngle_lt m 1
  have h : trimAngle m 2 - trimAngle m 1 < Real.pi := by
    have h3 : (3 : ℝ) ≤ (m : ℝ) + 3 := by
      have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
      linarith
    have h4 : 2 * Real.pi / ((m : ℝ) + 3) ≤ 2 * Real.pi / 3 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) h3
    unfold trimAngle
    push_cast
    linarith
  intro a ha
  interval_cases a <;> simp [stripAngle] <;> linarith

/-- The last angle of the flat disc is a full turn after the first. -/
theorem stripAngle_last (m : ℕ) : stripAngle m 4 = stripAngle m 0 + 2 * Real.pi := by
  simp [stripAngle]
  ring

/-- The third arc of the flat disc is the second arc of the raised disc, reversed. -/
theorem discArc_flatDisc_stripAngle (m : ℕ) :
    discArc flatDisc (stripAngle m 2) (stripAngle m 3) =
      reverseArc (discArc (raisedDisc (trimAngle m 1) (trimAngle m 2)) (trimAngle m 1)
        (trimAngle m 2)) := by
  have h := discArc_flatDisc_neg (trimAngle m 1) (trimAngle m 2)
  simpa [stripAngle] using h

/-- **The model.**  The union of the raised disc and the flat disc is a marked disc: its chain
consists of the first arc of the raised disc, three arcs of the flat disc, and the arcs of the
raised disc from the third on. -/
theorem isMarked_raisedDisc_union_flatDisc (m : ℕ) :
    IsMarked (range (raisedDisc (trimAngle m 1) (trimAngle m 2)) ∪ range flatDisc)
      (discArc (raisedDisc (trimAngle m 1) (trimAngle m 2)) (trimAngle m 0) (trimAngle m 1) ::
        discArc flatDisc (stripAngle m 3) (stripAngle m 4) ::
        discArc flatDisc (stripAngle m 0) (stripAngle m 1) ::
        discArc flatDisc (stripAngle m 1) (stripAngle m 2) ::
        discArc (raisedDisc (trimAngle m 1) (trimAngle m 2)) (trimAngle m 2) (trimAngle m 3) ::
        List.ofFn fun a : Fin m => discArc (raisedDisc (trimAngle m 1) (trimAngle m 2))
          (trimAngle m (a + 3)) (trimAngle m (a + 4))) 0 0 := by
  have hA := isMarked_range_closedBall (raisedDisc (trimAngle m 1) (trimAngle m 2))
    (injective_raisedDisc _ _) (r := m + 3) (by omega) (trimAngle m)
    (fun a _ => trimAngle_lt m a) (trimAngle_last m)
  have hB := isMarked_range_closedBall flatDisc injective_flatDisc (r := 4) (by norm_num)
    (stripAngle m) (stripAngle_lt m) (stripAngle_last m)
  have hB₂ := discArc_flatDisc_stripAngle m
  rw [ofFn_discArc_add_three] at hA
  rw [ofFn_discArc_four, hB₂] at hB
  have hA' := hA.rotate 1
  have hB' := hB.rotate 2
  simp only [List.rotate_cons_succ, List.rotate_zero, List.cons_append, List.nil_append]
    at hA' hB'
  have hU := (hA'.union_disc hB' (range_raisedDisc_inter_range_flatDisc _ _)).rotate (m + 1)
  have hrot := List.rotate_append_length_eq
    (discArc (raisedDisc (trimAngle m 1) (trimAngle m 2)) (trimAngle m 2) (trimAngle m 3) ::
      List.ofFn fun a : Fin m => discArc (raisedDisc (trimAngle m 1) (trimAngle m 2))
        (trimAngle m (a + 3)) (trimAngle m (a + 4)))
    [discArc (raisedDisc (trimAngle m 1) (trimAngle m 2)) (trimAngle m 0) (trimAngle m 1),
      discArc flatDisc (stripAngle m 3) (stripAngle m 4),
      discArc flatDisc (stripAngle m 0) (stripAngle m 1),
      discArc flatDisc (stripAngle m 1) (stripAngle m 2)]
  rw [List.length_cons, List.length_ofFn] at hrot
  simp only [List.cons_append, List.nil_append, List.append_assoc] at hU hrot
  rw [hrot] at hU
  exact hU

/-- **Cutting a strip off a marked disc.**  Let `E` be a marked disc with chain
`f₁ :: c :: f₂ :: P`.  Then `E` is the union of a marked disc `E'` with chain
`f₁' :: k :: f₂' :: P` and a marked disc `S` with chain `c, v, reverse k, u`, which meet exactly
in the arc `k`; the arcs `f₁'`, `f₂'` are parts of `f₁`, `f₂`, and the strip `S` does not meet
the sides of `P`. -/
theorem IsMarked.exists_trim [T2Space X] {E : Set X} {f₁ c f₂ : C(unitInterval, X)}
    {P : List C(unitInterval, X)} (hE : IsMarked E (f₁ :: c :: f₂ :: P) 0 0) :
    ∃ (E' S : Set X) (f₁' f₂' k u v : C(unitInterval, X)),
      E' ∪ S = E ∧ E' ∩ S = range k ∧
      IsMarked E' (f₁' :: k :: f₂' :: P) 0 0 ∧
      IsMarked S [c, v, reverseArc k, u] 0 0 ∧
      range f₁' ⊆ range f₁ ∧ range f₂' ⊆ range f₂ ∧
      ∀ p ∈ P, Disjoint S (range p) := by
  -- the chain of `E` with the sides `f₁` and `f₂` cut into halves
  have hE₁ : IsMarked E (f₁.comp (subInterval 2 0 (by norm_num)) ::
      f₁.comp (subInterval 2 1 (by norm_num)) :: c :: f₂.comp (subInterval 2 0 (by norm_num)) ::
      f₂.comp (subInterval 2 1 (by norm_num)) :: P) 0 0 := by
    have h1 := (isMarked_subdivideArc_iff (A := E) (l₁ := []) (l₂ := c :: f₂ :: P) (c := f₁)
      (m := 2) (g := 0) (n := 0) (by norm_num) (by simp)).2 hE
    have h2 := (isMarked_subdivideArc_iff (A := E) (l₁ := [] ++ subdivideArc 2 f₁ ++ [c])
      (l₂ := P) (c := f₂) (m := 2) (g := 0) (n := 0) (by norm_num) (by simp)).2
      (by simpa using h1)
    simpa [subdivideArc, List.ofFn_succ] using h2
  -- the model, matched with `E`
  have hM := isMarked_raisedDisc_union_flatDisc P.length
  have hlen : (f₁.comp (subInterval 2 0 (by norm_num)) ::
      f₁.comp (subInterval 2 1 (by norm_num)) :: c :: f₂.comp (subInterval 2 0 (by norm_num)) ::
      f₂.comp (subInterval 2 1 (by norm_num)) :: P).length =
      (discArc (raisedDisc (trimAngle P.length 1) (trimAngle P.length 2)) (trimAngle P.length 0)
          (trimAngle P.length 1) ::
        discArc flatDisc (stripAngle P.length 3) (stripAngle P.length 4) ::
        discArc flatDisc (stripAngle P.length 0) (stripAngle P.length 1) ::
        discArc flatDisc (stripAngle P.length 1) (stripAngle P.length 2) ::
        discArc (raisedDisc (trimAngle P.length 1) (trimAngle P.length 2)) (trimAngle P.length 2)
          (trimAngle P.length 3) ::
        List.ofFn fun a : Fin P.length =>
          discArc (raisedDisc (trimAngle P.length 1) (trimAngle P.length 2))
            (trimAngle P.length (a + 3)) (trimAngle P.length (a + 4))).length := by
    simp
  obtain ⟨h, hh⟩ := hE₁.exists_homeomorph_disc hM hlen
  have key := symm_apply_eq_getElem hE₁.subset hlen h hh
  -- the two discs of the model, carried back
  have hsub' : range (raisedDisc (trimAngle P.length 1) (trimAngle P.length 2)) ⊆
      range (raisedDisc (trimAngle P.length 1) (trimAngle P.length 2)) ∪ range flatDisc :=
    subset_union_left
  have hsubS : range flatDisc ⊆
      range (raisedDisc (trimAngle P.length 1) (trimAngle P.length 2)) ∪ range flatDisc :=
    subset_union_right
  have hf₁ : discArc (pullDisc h _ hsub') (trimAngle P.length 0) (trimAngle P.length 1) =
      f₁.comp (subInterval 2 0 (by norm_num)) := by
    ext1 s
    exact key 0 (by simp) s _ rfl
  have hc : discArc (pullDisc h _ hsubS) (stripAngle P.length 0) (stripAngle P.length 1) = c := by
    ext1 s
    exact key 2 (by simp) s _ rfl
  have hf₂ : discArc (pullDisc h _ hsub') (trimAngle P.length 2) (trimAngle P.length 3) =
      f₂.comp (subInterval 2 1 (by norm_num)) := by
    ext1 s
    exact key 4 (by simp) s _ rfl
  have hP : (List.ofFn fun a : Fin P.length => discArc (pullDisc h _ hsub')
      (trimAngle P.length (a + 3)) (trimAngle P.length (a + 4))) = P := by
    refine List.ext_getElem (by simp) fun a h1 h2 => ?_
    rw [List.getElem_ofFn]
    ext1 s
    have h3 := key (a + 5) (by simp; omega) s
      ⟨discArc (raisedDisc (trimAngle P.length 1) (trimAngle P.length 2))
        (trimAngle P.length (a + 3)) (trimAngle P.length (a + 4)) s, hsub' ⟨_, rfl⟩⟩ (by simp)
    rw [discArc_pullDisc]
    simpa using h3
  have hk : discArc (pullDisc h _ hsubS) (stripAngle P.length 2) (stripAngle P.length 3) =
      reverseArc (discArc (pullDisc h _ hsub') (trimAngle P.length 1) (trimAngle P.length 2)) := by
    ext1 s
    have h1 := DFunLike.congr_fun (discArc_flatDisc_stripAngle P.length) s
    rw [reverseArc_apply] at h1 ⊢
    rw [discArc_pullDisc, discArc_pullDisc]
    exact congrArg (fun y => (h.symm y : X)) (Subtype.ext h1)
  -- the two marked discs
  have hE' := isMarked_range_closedBall (pullDisc h _ hsub')
    (injective_pullDisc h hsub' (injective_raisedDisc _ _)) (r := P.length + 3) (by omega)
    (trimAngle P.length) (fun a _ => trimAngle_lt P.length a) (trimAngle_last P.length)
  have hS := isMarked_range_closedBall (pullDisc h _ hsubS)
    (injective_pullDisc h hsubS injective_flatDisc) (r := 4) (by norm_num)
    (stripAngle P.length) (stripAngle_lt P.length) (stripAngle_last P.length)
  rw [ofFn_discArc_add_three, hP] at hE'
  rw [ofFn_discArc_four, hc, hk] at hS
  have hinter := range_pullDisc_inter h hsub' hsubS
    (range_raisedDisc_inter_range_flatDisc (trimAngle P.length 1) (trimAngle P.length 2))
  refine ⟨_, _, _, _, _, _, _, range_pullDisc_union h hsub' hsubS rfl, hinter, hE', hS, ?_, ?_, ?_⟩
  · rw [hf₁, ContinuousMap.coe_comp]
    exact range_comp_subset_range _ _
  · rw [hf₂, ContinuousMap.coe_comp]
    exact range_comp_subset_range _ _
  · intro p hp
    rw [Set.disjoint_left]
    intro x hxS hxp
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hp
    have hxE' := hE'.subset P[a] (by simp) hxp
    have hxk : x ∈ range (discArc (pullDisc h _ hsub') (trimAngle P.length 1)
        (trimAngle P.length 2)) := hinter ▸ ⟨hxE', hxS⟩
    obtain ⟨s, hs⟩ := hxk
    obtain ⟨t, ht⟩ := hxp
    have hsep := hE'.isClosedChain.separated 1 (a + 3) (by simp) (by simp; omega) s t (by omega)
      (by simpa using hs.trans ht.symm)
    simp only [List.length_cons] at hsep
    rcases hsep with ⟨h1, -, -⟩ | ⟨h1, -, -⟩
    · rw [Nat.mod_eq_of_lt (by omega)] at h1
      omega
    · rcases Nat.lt_or_ge (a + 3 + 1) (P.length + 1 + 1 + 1) with h2 | h2
      · rw [Nat.mod_eq_of_lt h2] at h1
        omega
      · have h3 : a + 3 + 1 = P.length + 1 + 1 + 1 := by omega
        rw [h3, Nat.mod_self] at h1
        omega

end Surface
