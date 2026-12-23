/-
Pictures with other positions on the horizontal lines.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.PLPictures
import Canon.Lemmas.Links5.Proofs.StringNet.Slicing.FromDrawn
import Canon.Lemmas.Links5.Proofs.StringNet.Slicing.LevelMap

/-!
# Slices with other positions on the lines

If the upper half of a square is a sliced picture up to moves of the horizontal lines, and in the
lower half there are straight strands and one event, then the square is the picture with one more
slice, up to such moves.

## Main results

* `Links5.StringNet.IsDrawn.vertex`, `Links5.StringNet.IsDrawn.birth`,
  `Links5.StringNet.IsDrawn.death`: the three events.
-/

open CategoryTheory MonoidalCategory Set Function

noncomputable section

namespace Links5.StringNet

open Canon.StringNet (SlicedNet unitSquare)
open Canon.StringNet.SlicedNet (bottomPoint middlePoint eventPoint abscissa endSegment Segment
  PictureVertex squeeze passing outgoing incoming)

universe s v u

/-! ### The positions in a slab -/

/-- The ends of the interval and the positions `b` of `n` points in it. -/
def positions (n : ℕ) (b : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else if j = n + 1 then 1 else b (j - 1)

/-- The point number `i` is at `b i`. -/
theorem positions_succ {n : ℕ} {b : ℕ → ℝ} {i : ℕ} (hi : i < n) : positions n b (i + 1) = b i := by
  rw [positions, if_neg (Nat.succ_ne_zero i), if_neg (by omega), Nat.add_sub_cancel]

/-- A row of points and the ends of the interval. -/
theorem IsRow.isLine {n : ℕ} {b : ℕ → ℝ} (h : IsRow n b) : IsLine n (positions n b) := by
  refine ⟨if_pos rfl, by rw [positions, if_neg (Nat.succ_ne_zero n), if_pos rfl], fun j hj => ?_⟩
  rcases j with _ | j
  · rcases n with _ | n
    · norm_num [positions]
    · exact (positions_succ (b := b) n.succ_pos).symm ▸ (h.1 0 n.succ_pos).1
  · rw [positions_succ hj]
    rcases hj.lt_or_eq with hj' | rfl
    · rw [positions_succ hj']
      exact h.2 _ _ (Nat.lt_succ_self j) hj'
    · rw [positions, if_neg (by omega), if_pos rfl]
      exact (h.1 j (Nat.lt_succ_self j)).2

/-- Evenly spaced points. -/
theorem isLine_div (n : ℕ) : IsLine n fun j => (j : ℝ) / (n + 1) :=
  ⟨by simp, by push_cast; exact div_self (by positivity), fun j _ =>
    div_lt_div_of_pos_right (by push_cast; linarith) (by positivity)⟩

/-- An event between straight strands. -/
theorem IsBetween.isEvent {l r p q : ℕ} {b₀ b : ℕ → ℝ} {x : ℝ} (h : IsBetween l r p q b₀ b x)
    (hb₀ : IsRow (l + p + r) b₀) (hb : IsRow (l + q + r) b) :
    IsEvent l r p q (positions (l + p + r) b₀) (positions (l + q + r) b) x := by
  refine ⟨hb₀.isLine, hb.isLine, ?_, ?_⟩
  · rcases l with _ | l
    · simpa [positions] using h.1.1
    · rw [positions_succ (by omega), positions_succ (by omega)]
      exact h.2.1 l (Nat.lt_succ_self l)
  · rcases r with _ | r
    · rw [hb₀.isLine.last, hb.isLine.last]
      linarith [h.1.2]
    · rw [positions_succ (by omega), positions_succ (by omega)]
      exact h.2.2 0 r.succ_pos

/-- The event of a slice of a picture is between the strands. -/
theorem isEvent_eventPoint (l r p q : ℕ) :
    IsEvent l r p q (fun j => (j : ℝ) / ((l + p + r : ℕ) + 1))
      (fun j => (j : ℝ) / ((l + q + r : ℕ) + 1)) (eventPoint l r p q).re := by
  have key : ∀ s : ℕ, (l : ℝ) / (l + s + r + 1) < (l + s + 1) / (l + s + r + 1) := fun s =>
    div_lt_div_of_pos_right (by linarith [(s.cast_nonneg : (0 : ℝ) ≤ s)]) (by positivity)
  refine ⟨isLine_div _, isLine_div _, ?_, ?_⟩ <;>
    · push_cast [eventPoint]
      linarith [key p, key q]

/-! ### One more slice -/

/-- Each member of a list corresponds to a member of a related one. -/
theorem forall₂_mem {α β : Type*} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') :
    (∀ a ∈ l, ∃ b ∈ l', R a b) ∧ ∀ b ∈ l', ∃ a ∈ l, R a b := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    simp only [List.mem_cons, forall_eq_or_imp, exists_eq_or_imp]
    exact ⟨⟨.inl h, fun a ha => .inr (ih.1 a ha)⟩, .inl h, fun b hb => .inr (ih.2 b hb)⟩

/-- Lists of related values are related. -/
theorem forall₂_ofFn {α β : Type*} {R : α → β → Prop} {n : ℕ} {f : Fin n → α} {g : Fin n → β}
    (h : ∀ i, R (f i) (g i)) : List.Forall₂ R (List.ofFn f) (List.ofFn g) :=
  List.forall₂_iff_get.2 ⟨by simp, fun i hi _ => by simpa using h ⟨i, by simpa using hi⟩⟩

variable {C : Type u}

/-- A move `κ` of the horizontal lines carries the segment `s` in the lower half of the square to
the segment `s'` of the same colour. -/
def IsCarried (κ : ℝ → ℝ → ℝ) (s s' : Segment C) : Prop :=
  s.colour = s'.colour ∧ ∀ t ∈ Icc (0 : ℝ) 1, s.path t ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) (1 / 2) ∧
    (⟨κ (s.path t).im (s.path t).re, (s.path t).im⟩ : ℂ) = s'.path t

/-- The segments of ends are carried to one another if the points are. -/
theorem isCarried_endSegment {κ : ℝ → ℝ → ℝ} {p q p' q' : ℂ} {a : C × Bool}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) (1 / 2)) (hq : q ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) (1 / 2))
    (hp' : p'.im = p.im) (hq' : q'.im = q.im)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, κ ((1 - t) * p.im + t * q.im) ((1 - t) * p.re + t * q.re) =
      (1 - t) * p'.re + t * q'.re) : IsCarried κ (endSegment p q a) (endSegment p' q' a) := by
  have key : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t : ℝ) * p + (t : ℝ) * q ∈
      Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) (1 / 2) ∧ (⟨κ ((1 - t : ℝ) * p + (t : ℝ) * q).im
        ((1 - t : ℝ) * p + (t : ℝ) * q).re, ((1 - t : ℝ) * p + (t : ℝ) * q).im⟩ : ℂ) =
          (1 - t : ℝ) * p' + (t : ℝ) * q' := by
    intro t ht
    have h1 := convex_Icc (0 : ℝ) 1 hp.1 hq.1 (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
    have h2 := convex_Icc (0 : ℝ) (1 / 2) hp.2 hq.2 (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
    have h3 := h t ht
    constructor
    · constructor
      · simpa using h1
      · simpa using h2
    · apply Complex.ext
      · simpa using h3
      · simp [hp', hq']
  refine ⟨by rw [Collar.endSegment_colour, Collar.endSegment_colour], fun t ht => ?_⟩
  obtain ⟨X, _ | _⟩ := a
  · rw [Collar.path_endSegment_false, Collar.path_endSegment_false]
    exact key (1 - t) ⟨sub_nonneg.2 ht.2, sub_le_self 1 ht.1⟩
  · exact key t ht

variable {l r : List (C × Bool)} {b₀ b : ℕ → ℝ} {x : ℝ}

/-- **The last slice of a picture with other positions**: a move of the horizontal lines carries the
strands beside the event, those that leave it and those that enter it to straight strands. -/
theorem exists_isCarried {p q : ℕ} (hb₀ : IsRow (l.length + p + r.length) b₀)
    (hb : IsRow (l.length + q + r.length) b) (hx : IsBetween l.length r.length p q b₀ b x) :
    ∃ κ : ℝ → ℝ → ℝ, (Continuous fun z : ℝ × ℝ => κ z.1 z.2) ∧
      (∀ y, StrictMono (κ y) ∧ κ y 0 = 0 ∧ κ y 1 = 1) ∧
      EqOn (κ 0) (bottomChange (l.length + q + r.length) b) (Icc 0 1) ∧
      EqOn (κ (1 / 2)) (bottomChange (l.length + p + r.length) b₀) (Icc 0 1) ∧
      κ (1 / 4) (eventPoint l.length r.length p q).re = x ∧
      List.Forall₂ (IsCarried κ) (passing l r p q) (besides l r p q b₀ b) ∧
      (∀ (i : ℕ) (a : C × Bool), i < q → IsCarried κ
        (endSegment (eventPoint l.length r.length p q)
          (bottomPoint (l.length + q + r.length) (l.length + i)) a)
        (endSegment ⟨x, 1 / 4⟩ ⟨b (l.length + i), 0⟩ a)) ∧
      ∀ (i : ℕ) (a : C × Bool), i < p → IsCarried κ
        (endSegment (middlePoint (l.length + p + r.length) (l.length + i))
          (eventPoint l.length r.length p q) a)
        (endSegment ⟨b₀ (l.length + i), 1 / 2⟩ ⟨x, 1 / 4⟩ a) := by
  obtain ⟨κ, h1, h2, h3, h4, h5, h6⟩ := exists_slabMap
    (isEvent_eventPoint l.length r.length p q) (hx.isEvent hb₀ hb)
  have hmid : ∀ n i, i < n → middlePoint n i ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) (1 / 2) := fun n i hi =>
    ⟨Ioo_subset_Icc_self (Collar.abscissa_mem hi), by norm_num [middlePoint]⟩
  have hbot : ∀ n i, i < n → bottomPoint n i ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) (1 / 2) := fun n i hi =>
    ⟨Ioo_subset_Icc_self (Collar.abscissa_mem hi), by norm_num [bottomPoint]⟩
  have hev : eventPoint l.length r.length p q ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) (1 / 2) :=
    ⟨Ioo_subset_Icc_self (Collar.eventPoint_mem _ _ _ _).1, by norm_num [eventPoint]⟩
  have e : ∀ t : ℝ, (1 - t) * (1 / 2) + t * 0 = (1 - t) / 2 ∧ (1 - t) * (1 / 4) + t * 0 =
      (1 - t) / 4 ∧ (1 - t) * (1 / 2) + t * (1 / 4) = (2 - t) / 4 := fun t =>
    ⟨by ring, by ring, by ring⟩
  refine ⟨κ, h1, h2, h3, h4, h5, List.rel_append ?_ ?_, fun i a hi => ?_, fun i a hi => ?_⟩
  · refine List.forall₂_iff_get.2 ⟨by simp, fun i hi hi' => ?_⟩
    simp only [List.length_mapIdx] at hi
    simp only [List.get_eq_getElem, List.getElem_mapIdx]
    refine isCarried_endSegment (hmid _ _ (by omega)) (hbot _ _ (by omega)) rfl rfl fun t ht => ?_
    have := (h6 t ht).1 (i + 1) hi
    rw [positions_succ (by omega), positions_succ (by omega)] at this
    simp only [middlePoint, bottomPoint, abscissa, (e t).1]
    push_cast at this ⊢
    exact this
  · refine List.forall₂_iff_get.2 ⟨by simp, fun i hi hi' => ?_⟩
    simp only [List.length_mapIdx] at hi
    simp only [List.get_eq_getElem, List.getElem_mapIdx]
    refine isCarried_endSegment (hmid _ _ (by omega)) (hbot _ _ (by omega)) rfl rfl fun t ht => ?_
    have := (h6 t ht).2.1 i hi.le
    rw [positions_succ (by omega), positions_succ (by omega)] at this
    simp only [middlePoint, bottomPoint, abscissa, (e t).1]
    push_cast at this ⊢
    exact this
  · refine isCarried_endSegment hev (hbot _ _ (by omega)) rfl rfl fun t ht => ?_
    have := (h6 t ht).2.2.1 i hi
    rw [positions_succ (by omega)] at this
    simp only [bottomPoint, abscissa]
    rw [show (eventPoint l.length r.length p q).im = 1 / 4 from rfl, (e t).2.1]
    push_cast at this ⊢
    exact this
  · refine isCarried_endSegment (hmid _ _ (by omega)) hev rfl rfl fun t ht => ?_
    have := (h6 t ht).2.2.2 i hi
    rw [positions_succ (by omega)] at this
    simp only [middlePoint, abscissa]
    rw [show (eventPoint l.length r.length p q).im = 1 / 4 from rfl, (e t).2.2]
    push_cast at this ⊢
    exact this

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}
  {G : Canon.StringNet.GraphData (∅ : Canon.StringNet.BoundaryValue S C)}
  {g : ℂ → S}

/-- **One more slice**: a square is a picture up to moves of the horizontal lines if its upper half
is the picture without the last slice up to such moves and the lower half is carried to that
slice. -/
theorem IsDrawn.slice {L₀ L : List (C × Bool)} {N₀ : SlicedNet C L₀} {N : SlicedNet C L}
    {b₀ b : ℕ → ℝ} {κ : ℝ → ℝ → ℝ} {segs segs' : List (Segment C)}
    {verts verts' : List (PictureVertex C)} (hN : IsDrawn G (g ∘ squeeze) N₀ b₀)
    (hsegs : N.segments = N₀.segments.map Segment.squeeze ++ segs)
    (hverts : N.vertices = N₀.vertices.map PictureVertex.squeeze ++ verts)
    (hc : Continuous fun z : ℝ × ℝ => κ z.1 z.2)
    (hκ : ∀ y, StrictMono (κ y) ∧ κ y 0 = 0 ∧ κ y 1 = 1)
    (h0 : EqOn (κ 0) (bottomChange L.length b) (Icc 0 1))
    (h1 : EqOn (κ (1 / 2)) (bottomChange L₀.length b₀) (Icc 0 1)) (hs : IsSlab G g segs' verts')
    (hss : List.Forall₂ (IsCarried κ) segs segs')
    (hvv : List.Forall₂ (fun w w' => w.point ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) (1 / 2) ∧
      (⟨κ w.point.im w.point.re, w.point.im⟩ : ℂ) = w'.point ∧ ∃ seg',
        w'.2 = ⟨w.ends, w.colour, seg'⟩ ∧ ∀ i, IsCarried κ (w.segment i) (seg' i)) verts verts') :
    IsDrawn G g N b := by
  obtain ⟨K₀, hK₀, him, hre, hbot, hp⟩ := hN
  have hplate := isPlateMap_of_lines hK₀ him hre
  -- the two moves fit together
  let K : ℂ → ℂ := fun z => ⟨κ (min z.im (1 / 2)) z.re + ((K₀ ⟨z.re, max (2 * z.im - 1) 0⟩).re -
    bottomChange L₀.length b₀ z.re), z.im⟩
  have hlow : ∀ z ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) (1 / 2), K z = ⟨κ z.im z.re, z.im⟩ := by
    intro z hz
    have h2 : max (2 * z.im - 1) 0 = 0 := max_eq_right (by linarith [hz.2.2])
    simp only [K, min_eq_left hz.2.2, h2, hbot _ hz.1, sub_self, add_zero]
  have hup : ∀ z ∈ unitSquare, K (squeeze z) = squeeze (K₀ z) := by
    intro z hz
    have h2 : max (2 * ((1 + z.im) / 2) - 1) 0 = z.im := by
      rw [max_eq_left (by linarith [hz.2.1])]
      ring
    have h3 : min ((1 + z.im) / 2) (1 / 2) = 1 / 2 := min_eq_right (by linarith [hz.2.1])
    simp only [K, squeeze, h2, h3, h1 hz.1, him z hz, add_sub_cancel]
  have hKc : ContinuousOn K unitSquare := by
    refine Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (ContinuousOn.prodMk ?_
      Complex.continuous_im.continuousOn)
    refine ContinuousOn.add (hc.comp ((Complex.continuous_im.min continuous_const).prodMk
      Complex.continuous_re)).continuousOn (ContinuousOn.sub ?_
        ((Canon.continuous_nodeInterp _ _ _).comp Complex.continuous_re).continuousOn)
    refine Complex.continuous_re.comp_continuousOn (hK₀.comp ?_ fun z hz => ⟨hz.1, ?_⟩)
    · exact (Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop :
        Continuous fun z : ℂ => (z.re, max (2 * z.im - 1) 0))).continuousOn
    · exact ⟨le_max_right _ _, max_le (by linarith [hz.2.2]) zero_le_one⟩
  have hKl : ∀ y ∈ Icc (0 : ℝ) 1, StrictMonoOn (fun x : ℝ => (K ⟨x, y⟩).re) (Icc 0 1) ∧
      (K ⟨0, y⟩).re = 0 ∧ (K ⟨1, y⟩).re = 1 := by
    intro y hy
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    rcases le_total y (1 / 2) with h2 | h2
    · have h3 : ∀ x ∈ Icc (0 : ℝ) 1, (K ⟨x, y⟩).re = κ y x := fun x hx => by
        rw [hlow _ ⟨hx, hy.1, h2⟩]
      rw [h3 0 h0, h3 1 h1]
      exact ⟨((hκ y).1.strictMonoOn _).congr fun x hx => (h3 x hx).symm, (hκ y).2⟩
    · have h4 : 2 * y - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hy.2]⟩
      have h3 : ∀ x ∈ Icc (0 : ℝ) 1, (K ⟨x, y⟩).re = (K₀ ⟨x, 2 * y - 1⟩).re := fun x hx => by
        rw [← show squeeze (⟨x, 2 * y - 1⟩ : ℂ) = ⟨x, y⟩ by simp [squeeze], hup _ ⟨hx, h4⟩]
        rfl
      rw [h3 0 h0, h3 1 h1]
      exact ⟨(hre _ h4).1.congr fun x hx => (h3 x hx).symm, (hre _ h4).2⟩
  refine ⟨K, hKc, fun _ _ => rfl, hKl, fun x hx => ?_, ?_⟩
  · rw [hlow _ ⟨hx, by norm_num⟩]
    exact Complex.ext (h0 hx) rfl
  obtain ⟨-, -, -, -, hpt⟩ := Collar.exists_bottom N₀
  -- the pieces of the old slices and of the new one
  have hsub : ∀ {s}, s ∈ N₀.segments → ∀ t ∈ Icc (0 : ℝ) 1, s.path t ∈ unitSquare := fun hs t ht =>
    ⟨Ioo_subset_Icc_self (path_mem N₀ hs ht).1, Ico_subset_Icc_self (path_mem N₀ hs ht).2⟩
  have hold : ∀ {s}, s ∈ N₀.segments → ∀ t ∈ Icc (0 : ℝ) 1,
      K (s.squeeze.path t) = squeeze (K₀ (s.path t)) := fun {s} hs t ht => by
    rw [← hup _ (hsub hs t ht)]
    exact congrArg K (Collar.squeeze_line _ _ t).symm
  have hnew : ∀ {s s' : Segment C}, IsCarried κ s s' → ∀ t ∈ Icc (0 : ℝ) 1,
      K (s.path t) = s'.path t := fun h t ht => by
    rw [hlow _ (h.2 t ht).1, (h.2 t ht).2]
  have hrun : ∀ {s s' : Segment C}, IsCarried κ s s' → ∀ {e φ}, G.RunsAlong g s' e φ →
      G.RunsAlong (g ∘ K) s e φ := fun h _ _ ⟨r1, r2, r3, r4, r5⟩ =>
    ⟨h.1.trans r1, r2, r3, r4, fun t ht => (r5 t ht).trans (congrArg g (hnew h t ht).symm)⟩
  have hrun' : ∀ {s}, s ∈ N₀.segments → ∀ {e φ}, G.RunsAlong ((g ∘ squeeze) ∘ K₀) s e φ →
      G.RunsAlong (g ∘ K) s.squeeze e φ := fun hs _ _ ⟨r1, r2, r3, r4, r5⟩ =>
    ⟨r1, r2, r3, r4, fun t ht => (r5 t ht).trans (congrArg g (hold hs t ht).symm)⟩
  -- a point of the square is in the upper or in the lower half
  have hhalf : ∀ x ∈ (g ∘ K) '' unitSquare, x ∈ ((g ∘ squeeze) ∘ K₀) '' unitSquare ∨
      x ∈ g '' (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) (1 / 2)) := by
    rintro _ ⟨z, hz, rfl⟩
    have hw := (isPlateMap_of_lines hKc (fun _ _ => rfl) hKl).mapsTo hz
    rcases le_total (K z).im (1 / 2) with h2 | h2
    · exact .inr ⟨K z, ⟨hw.1, hw.2.1, h2⟩, rfl⟩
    · have h3 : (⟨(K z).re, 2 * (K z).im - 1⟩ : ℂ) ∈ K₀ '' unitSquare :=
        hplate.image_eq.symm ▸ ⟨hw.1, by simp only; linarith, by simp only; linarith [hw.2.2]⟩
      obtain ⟨z₀, hz₀, e⟩ := h3
      refine .inl ⟨z₀, hz₀, congrArg g ?_⟩
      rw [e]
      simp [squeeze]
  refine ⟨fun s hs' => ?_, fun e t ht hm => ?_, fun w hw => ?_, fun v hm => ?_⟩
  · rw [hsegs] at hs'
    rcases List.mem_append.1 hs' with h2 | h2
    · obtain ⟨s, h3, rfl⟩ := List.mem_map.1 h2
      obtain ⟨e, φ, h4⟩ := hp.segment s h3
      exact ⟨e, φ, hrun' h3 h4⟩
    · obtain ⟨s', h3, h4⟩ := (forall₂_mem hss).1 s h2
      obtain ⟨e, φ, h5⟩ := hs.segment s' h3
      exact ⟨e, φ, hrun h4 h5⟩
  · rw [hsegs]
    rcases hhalf _ hm with h2 | h2
    · obtain ⟨s, h3, u, hu, h4⟩ := hp.edge_mem e t ht h2
      exact ⟨s.squeeze, List.mem_append_left _ (List.mem_map_of_mem h3), u, hu,
        h4.trans (congrArg g (hold h3 u hu).symm)⟩
    · obtain ⟨s', h3, u, hu, h4⟩ := hs.edge_mem e t ht h2
      obtain ⟨s, h5, h6⟩ := (forall₂_mem hss).2 s' h3
      exact ⟨s, List.mem_append_right _ h5, u, hu, h4.trans (congrArg g (hnew h6 u hu).symm)⟩
  · rw [hverts] at hw
    rcases List.mem_append.1 hw with h2 | h2
    · obtain ⟨w, h3, rfl⟩ := List.mem_map.1 h2
      obtain ⟨v, h4, h5, h6, h7⟩ := hp.vertex w h3
      refine ⟨v, h4.trans (congrArg g (hup _ (Collar.upperPart_subset (hpt w h3))).symm), h5, h6,
        fun i => ?_⟩
      obtain ⟨a, φ, h8, h9, h10⟩ := h7 i
      exact ⟨a, φ, h8, hrun' (Collar.exists_segment_eq N₀ w h3 i).1 h9, h10⟩
    · obtain ⟨⟨P', e'⟩, h3, h4, h5, seg', h6, h7⟩ := (forall₂_mem hvv).1 w h2
      obtain rfl := h6
      obtain ⟨v, h8, h9, h10, h11⟩ := hs.vertex _ h3
      refine ⟨v, h8.trans (congrArg g ((hlow _ h4).trans h5).symm), h9, h10, fun i => ?_⟩
      obtain ⟨a, φ, h12, h13, h14⟩ := h11 i
      exact ⟨a, φ, h12, hrun (h7 i) h13, h14⟩
  · rw [hverts]
    rcases hhalf _ hm with h2 | h2
    · obtain ⟨w, h3, h4⟩ := hp.vertex_mem v h2
      exact ⟨w.squeeze, List.mem_append_left _ (List.mem_map_of_mem h3),
        h4.trans (congrArg g (hup _ (Collar.upperPart_subset (hpt w h3))).symm)⟩
    · obtain ⟨w', h3, h4⟩ := hs.vertex_mem v h2
      obtain ⟨w, h5, h6, h7, -⟩ := (forall₂_mem hvv).2 w' h3
      exact ⟨w, List.mem_append_right _ h5, h4.trans (congrArg g ((hlow _ h6).trans h7).symm)⟩

/-! ### The three events -/

/-- **A vertex below a picture**. -/
theorem IsDrawn.vertex {N : SlicedNet C (l ++ r)} {m : List (C × Bool)}
    {φ : 𝟙_ C ⟶ Canon.endsObject id m} (hN : IsDrawn G (g ∘ squeeze) N b₀)
    (hb₀ : IsRow (l.length + r.length) b₀) (hb : IsRow (l.length + m.length + r.length) b)
    (hx : IsBetween l.length r.length 0 m.length b₀ b x)
    (hs : IsSlab G g (besides l r 0 m.length b₀ b ++ List.ofFn (leaving l.length x b m))
      [⟨⟨x, 1 / 4⟩, m, φ, leaving l.length x b m⟩]) :
    IsDrawn G g (.vertex l r N m φ) b := by
  obtain ⟨κ, h1, h2, h3, h4, h5, h6, h7, -⟩ := exists_isCarried (p := 0) hb₀ hb hx
  refine hN.slice (List.append_assoc _ _ _) rfl h1 h2 ?_ ?_ hs
    (List.rel_append h6 (forall₂_ofFn fun i => h7 i _ i.2))
    (.cons ⟨?_, Complex.ext h5 rfl, _, rfl, fun i => h7 i _ i.2⟩ .nil)
  · rwa [List.length_append, List.length_append, ← add_assoc]
  · rwa [List.length_append]
  · exact ⟨Ioo_subset_Icc_self (Collar.eventPoint_mem _ _ _ _).1, by norm_num [eventPoint]⟩

/-- **A birth below a picture**. -/
theorem IsDrawn.birth {N : SlicedNet C (l ++ r)} {a : C × Bool}
    (hN : IsDrawn G (g ∘ squeeze) N b₀) (hb₀ : IsRow (l.length + r.length) b₀)
    (hb : IsRow (l.length + 2 + r.length) b) (hx : IsBetween l.length r.length 0 2 b₀ b x)
    (hs : IsSlab G g (besides l r 0 2 b₀ b ++
      List.ofFn (leaving l.length x b [a, Canon.TangleEnd.flip a])) []) :
    IsDrawn G g (.birth l r N a) b := by
  obtain ⟨κ, h1, h2, h3, h4, -, h6, h7, -⟩ := exists_isCarried (p := 0) hb₀ hb hx
  refine hN.slice (List.append_assoc _ _ _) (List.append_nil _).symm h1 h2 ?_ ?_ hs
    (List.rel_append h6 (forall₂_ofFn fun i => h7 i _ i.2)) .nil
  · rwa [List.length_append, List.length_append, ← add_assoc]
  · rwa [List.length_append]

/-- **A death below a picture**. -/
theorem IsDrawn.death {a : C × Bool} {N : SlicedNet C (l ++ ([a, Canon.TangleEnd.flip a] ++ r))}
    (hN : IsDrawn G (g ∘ squeeze) N b₀) (hb₀ : IsRow (l.length + 2 + r.length) b₀)
    (hb : IsRow (l.length + r.length) b) (hx : IsBetween l.length r.length 2 0 b₀ b x)
    (hs : IsSlab G g (besides l r 2 0 b₀ b ++
      List.ofFn (entering l.length x b₀ [a, Canon.TangleEnd.flip a])) []) :
    IsDrawn G g (.death l r a N) b := by
  obtain ⟨κ, h1, h2, h3, h4, -, h6, -, h7⟩ := exists_isCarried (q := 0) hb₀ hb hx
  refine hN.slice (List.append_assoc _ _ _) (List.append_nil _).symm h1 h2 ?_ ?_ hs
    (List.rel_append h6 (forall₂_ofFn fun i => h7 i _ i.2)) .nil
  · rwa [List.length_append]
  · rwa [List.length_append, List.length_append, ← add_assoc]

end Links5.StringNet

end
