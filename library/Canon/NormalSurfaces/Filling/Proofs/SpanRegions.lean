/-
The component of a vanishing step, drawn on the boundaries of the tetrahedra.
-/
import Canon.Lemmas.NormalSurfaces.BallCells.CornerZones
import Canon.Lemmas.NormalSurfaces.Shrink.Vanishing
import Canon.NormalSurfaces.BallJoins.Proofs.Union

/-!
# An interval of an edge as a part of the other side

An interval of uncoloured points on an edge is drawn as a segment of the edge.  The part of the
interval consists of two regions, one in each face at the edge; they are discs that meet in the
segment, whose two ends lie on one and the same part of the coloured side.

## Main definitions

* `NormalSurfaces.spanArc`: the segment.
* `NormalSurfaces.State.spanRegion`: the region in a face.

## Main results

* `NormalSurfaces.isBallPair_spanArc`: the segment is an arc.
* `NormalSurfaces.State.IsSpan.isBallPair_spanRegion`: a region is a disc.
* `NormalSurfaces.State.IsSpan.exists_neighbour`: the only part of the coloured side that meets
  the two regions.
-/

open Set Metric Topology NormalSurface BallCut

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {a b c d : Fin 4} {i j : ℕ}

/-- The segment of the edge from `a` to `b` that the points with weights from `i` to `j` own. -/
def spanArc (N : ℕ) (a b : Fin 4) (i j : ℕ) : Set (stdSimplex ℝ (Fin 4)) :=
  {x | (∀ c, c ≠ a → c ≠ b → (x : Fin 4 → ℝ) c = 0) ∧
    (i : ℝ) - 1 / 2 ≤ ((N : ℝ) + 1) * (x : Fin 4 → ℝ) b ∧
    ((N : ℝ) + 1) * (x : Fin 4 → ℝ) b ≤ j + 1 / 2}

/-- Places of one edge with the same weight at one end are equal. -/
theorem eq_of_coord_eq (hab : a ≠ b) {x y : stdSimplex ℝ (Fin 4)}
    (hx : ∀ c, c ≠ a → c ≠ b → (x : Fin 4 → ℝ) c = 0)
    (hy : ∀ c, c ≠ a → c ≠ b → (y : Fin 4 → ℝ) c = 0)
    (h : (x : Fin 4 → ℝ) b = (y : Fin 4 → ℝ) b) : x = y := by
  refine DFunLike.ext _ _ fun c => ?_
  rcases eq_or_ne c b with rfl | hcb
  · exact h
  rcases eq_or_ne c a with rfl | hca
  · linarith [coord_add_eq_one hab hx, coord_add_eq_one hab hy]
  · rw [hx c hca hcb, hy c hca hcb]

/-- A segment inside an edge lies on exactly the two faces at the edge. -/
theorem pos_of_mem_spanArc (hab : a ≠ b) (hi : 1 ≤ i) (hj : j ≤ N) {x : stdSimplex ℝ (Fin 4)}
    (hx : x ∈ spanArc N a b i j) : 0 < (x : Fin 4 → ℝ) a ∧ 0 < (x : Fin 4 → ℝ) b := by
  obtain ⟨h0, h1, h2⟩ := hx
  have hn : (0 : ℝ) < N + 1 := by positivity
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hj' : (j : ℝ) ≤ N := by exact_mod_cast hj
  have hsum := coord_add_eq_one hab h0
  constructor <;> refine (mul_pos_iff_of_pos_left hn).1 ?_
  · rw [show (x : Fin 4 → ℝ) a = 1 - (x : Fin 4 → ℝ) b by linarith]
    linarith
  · linarith

/-- The segment consists of the arcs of its points. -/
theorem iUnion_arc_edgeSpan (hab : a ≠ b) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N) :
    ⋃ p ∈ Point.edgeSpan N a b i j, p.arc = spanArc N a b i j := by
  have hn : (0 : ℝ) < N + 1 := by positivity
  ext x
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨p, ⟨h0, h1, h2⟩, ⟨u, v, huv⟩, hd⟩
    have hi' : (i : ℝ) ≤ p.1 b := by exact_mod_cast h1
    have hj' : (p.1 b : ℝ) ≤ j := by exact_mod_cast h2
    have hsum : (p.1 a : ℝ) + p.1 b = N + 1 := by exact_mod_cast Point.weight_add hab h0
    have hb := abs_le.1 (hd b)
    have ha := abs_le.1 (hd a)
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have hj1 : (j : ℝ) ≤ N := by exact_mod_cast hj
    have hne : ∀ e, e = a ∨ e = b → (x : Fin 4 → ℝ) e ≠ 0 := by
      intro e he h
      rcases he with rfl | rfl
      · rw [h, mul_zero] at ha
        linarith
      · rw [h, mul_zero] at hb
        linarith
    refine ⟨fun e hea heb => huv e (fun he => ?_) (fun he => ?_), by linarith, by linarith⟩ <;>
    · have key : ∀ a b u v : Fin 4, a ≠ b → (∀ e, e ≠ u → e ≠ v → e ≠ a ∧ e ≠ b) →
          ∀ e, (e = u ∨ e = v) → e = a ∨ e = b := by decide
      exact (key a b u v hab (fun e h h' => ⟨fun he => hne e (.inl he) (huv e h h'),
        fun he => hne e (.inr he) (huv e h h')⟩) e
          (by first | exact .inl he | exact .inr he)).elim hea heb
  · rintro ⟨h0, h1, h2⟩
    set y := ((N : ℝ) + 1) * (x : Fin 4 → ℝ) b
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
    set k := min j ⌊y + 1 / 2⌋₊
    have hy : 0 ≤ y + 1 / 2 := by linarith
    have hfl : i ≤ ⌊y + 1 / 2⌋₊ := Nat.le_floor (by linarith)
    have hk1 : i ≤ k := le_min hij hfl
    have hk2 : k ≤ j := min_le_left _ _
    have hbound : |y - k| ≤ 1 / 2 := by
      rw [abs_le]
      rcases le_total ⌊y + 1 / 2⌋₊ j with e | e
      · rw [show k = ⌊y + 1 / 2⌋₊ from min_eq_right e]
        have := Nat.floor_le hy
        have := Nat.lt_floor_add_one (y + 1 / 2)
        constructor <;> linarith
      · rw [show k = j from min_eq_left e]
        have : (j : ℝ) ≤ y + 1 / 2 := (Nat.le_floor_iff hy).1 e
        constructor <;> linarith
    obtain ⟨p, hp0, hpb⟩ := Point.exists_of_weight (N := N) hab (k := k) (by omega)
    refine ⟨p, ⟨hp0, hpb.symm ▸ hk1, hpb.symm ▸ hk2⟩, ⟨a, b, h0⟩, fun e => ?_⟩
    rcases eq_or_ne e b with rfl | heb
    · rwa [hpb]
    rcases eq_or_ne e a with rfl | hea
    · have hsum : (p.1 e : ℝ) = N + 1 - k := by
        have h := Point.weight_add hab hp0
        rw [hpb] at h
        rw [eq_sub_iff_add_eq]
        exact_mod_cast h
      rw [hsum, show (x : Fin 4 → ℝ) e = 1 - (x : Fin 4 → ℝ) b by
        linarith [coord_add_eq_one hab h0]]
      rw [show ((N : ℝ) + 1) * (1 - (x : Fin 4 → ℝ) b) - ((N : ℝ) + 1 - k) = -(y - k) by
        simp only [y]; ring, abs_neg]
      exact hbound
    · rw [h0 e hea heb, hp0 e hea heb, mul_zero, Nat.cast_zero, sub_zero, abs_zero]
      norm_num

/-- Relabellings carry segments along. -/
theorem image_permPoint_spanArc (σ : Equiv.Perm (Fin 4)) :
    permPoint σ '' spanArc N a b i j = spanArc N (σ a) (σ b) i j := by
  ext y
  obtain ⟨x, rfl⟩ := (permPoint σ).surjective y
  rw [(permPoint σ).injective.mem_set_image]
  simp only [spanArc, mem_ofPred_eq, permPoint_apply]
  refine and_congr_left fun _ => ?_
  rw [← σ.forall_congr_right (q := fun c => c ≠ σ a → c ≠ σ b → _)]
  simp only [σ.injective.ne_iff, permPoint_apply]

/-- The ends of a segment. -/
def spanEnds (N : ℕ) (b : Fin 4) (i j : ℕ) : Set (stdSimplex ℝ (Fin 4)) :=
  {x | ((N : ℝ) + 1) * (x : Fin 4 → ℝ) b = i - 1 / 2 ∨
    ((N : ℝ) + 1) * (x : Fin 4 → ℝ) b = j + 1 / 2}

/-- **A segment is an arc with its two ends.** -/
theorem isBallPair_spanArc (hab : a ≠ b) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N) :
    IsBallPair ℝ (spanArc N a b i j) (spanArc N a b i j ∩ spanEnds N b i j) := by
  classical
  have hn : (0 : ℝ) < N + 1 := by positivity
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hj' : (j : ℝ) ≤ N := by exact_mod_cast hj
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  set m : ℝ := (i + j) / 2
  set r : ℝ := (j - i + 1) / 2
  have hs : ∀ s : closedBall (0 : ℝ) 1, -1 ≤ (s : ℝ) ∧ (s : ℝ) ≤ 1 := fun s => by
    have := s.2
    rwa [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le] at this
  have hbounds : ∀ s : closedBall (0 : ℝ) 1,
      (i : ℝ) - 1 / 2 ≤ m + r * s ∧ m + r * (s : ℝ) ≤ j + 1 / 2 := fun s => by
    obtain ⟨h1, h2⟩ := hs s
    simp only [m, r]
    constructor <;> nlinarith
  let w : closedBall (0 : ℝ) 1 → Fin 4 → ℝ := fun s =>
    (Pi.single a (1 - (m + r * s) / (N + 1)) : Fin 4 → ℝ) + Pi.single b ((m + r * s) / (N + 1))
  have hwa : ∀ s, w s a = 1 - (m + r * s) / (N + 1) := fun s => by simp [w, hab]
  have hwb : ∀ s, w s b = (m + r * s) / (N + 1) := fun s => by simp [w, hab.symm]
  have hw0 : ∀ s c, c ≠ a → c ≠ b → w s c = 0 := fun s c h h' => by simp [w, h, h']
  have hmem : ∀ s, w s ∈ stdSimplex ℝ (Fin 4) := fun s => by
    obtain ⟨h1, h2⟩ := hbounds s
    refine ⟨fun e => ?_, by simp [w, Finset.sum_add_distrib]⟩
    rcases eq_or_ne e a with rfl | hea
    · rw [hwa, sub_nonneg, div_le_one hn]
      linarith
    rcases eq_or_ne e b with rfl | heb
    · rw [hwb]
      exact div_nonneg (by linarith) hn.le
    · rw [hw0 s e hea heb]
  have hcont : Continuous fun s => (⟨w s, hmem s⟩ : (stdSimplex ℝ (Fin 4))) := by
    refine Continuous.subtype_mk (continuous_pi fun e => ?_) _
    rcases eq_or_ne e a with rfl | hea
    · simp only [hwa]
      fun_prop
    rcases eq_or_ne e b with rfl | heb
    · simp only [hwb]
      fun_prop
    · rw [show (fun s => w s e) = fun _ => (0 : ℝ) from funext fun s => hw0 s e hea heb]
      exact continuous_const
  have hy : ∀ s, ((N : ℝ) + 1) * w s b = m + r * s := fun s => by
    rw [hwb]
    field_simp
  have hr : 0 < r := by simp only [r]; linarith
  refine isBallPair_of_isEmbedding (φ := fun s => (⟨w s, hmem s⟩ : (stdSimplex ℝ (Fin 4))))
    (hcont.isClosedEmbedding fun s u e => ?_).isEmbedding ?_ ?_
  · have h := congrArg (fun z : (stdSimplex ℝ (Fin 4)) => ((N : ℝ) + 1) * (z : Fin 4 → ℝ) b) e
    change ((N : ℝ) + 1) * w s b = ((N : ℝ) + 1) * w u b at h
    rw [hy, hy] at h
    exact Subtype.ext (mul_left_cancel₀ hr.ne' (add_left_cancel h))
  · refine subset_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨s, rfl⟩
      refine ⟨hw0 s, ?_⟩
      show _ ≤ ((N : ℝ) + 1) * w s b ∧ ((N : ℝ) + 1) * w s b ≤ _
      rw [hy]
      exact hbounds s
    · obtain ⟨h0, h1, h2⟩ := hx
      refine ⟨⟨(((N : ℝ) + 1) * (x : Fin 4 → ℝ) b - m) / r, ?_⟩, ?_⟩
      · rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le, div_le_one hr, le_div_iff₀ hr]
        simp only [m, r]
        constructor <;> linarith
      · refine eq_of_coord_eq hab (hw0 _) h0 ?_
        show w _ b = _
        rw [hwb]
        field_simp
        ring
  · ext x
    simp only [mem_image, mem_ofPred_eq, spanEnds, mem_inter_iff]
    constructor
    · rintro ⟨s, hs1, rfl⟩
      refine ⟨⟨hw0 s, ?_⟩, ?_⟩
      · show _ ≤ ((N : ℝ) + 1) * w s b ∧ ((N : ℝ) + 1) * w s b ≤ _
        rw [hy]
        exact hbounds s
      · show ((N : ℝ) + 1) * w s b = _ ∨ ((N : ℝ) + 1) * w s b = _
        rw [hy]
        rcases abs_eq (one_pos.le : (0 : ℝ) ≤ 1) |>.1 hs1 with e | e <;> rw [e] <;>
          simp only [m, r]
        · exact .inr (by ring)
        · exact .inl (by ring)
    · rintro ⟨⟨h0, h1, h2⟩, he⟩
      refine ⟨⟨(((N : ℝ) + 1) * (x : Fin 4 → ℝ) b - m) / r, ?_⟩, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le, div_le_one hr, le_div_iff₀ hr]
        simp only [m, r]
        constructor <;> linarith
      · show |_| = (1 : ℝ)
        rw [abs_div, abs_of_pos hr, div_eq_one_iff_eq hr.ne', abs_eq hr.le]
        simp only [m, r]
        rcases he with e | e <;> rw [e]
        · exact .inr (by ring)
        · exact .inl (by ring)
      · refine eq_of_coord_eq hab (hw0 _) h0 ?_
        show w _ b = _
        rw [hwb]
        field_simp
        ring

/-- A place in the face and on one more face is on its rim. -/
theorem spanArc_subset_faceSet (hca : c ≠ a) (hcb : c ≠ b) :
    spanArc N a b i j ⊆ faceSet c := fun _ hx => hx.1 c hca hcb

namespace State

/-- The region of the other side at an interval, in a face at its edge. -/
noncomputable def spanRegion (Q : State g N) (t : τ) (a b : Fin 4) (i j : ℕ) (c : Fin 4) :
    Set (stdSimplex ℝ (Fin 4)) :=
  ⋃ p ∈ Point.edgeSpan N a b i j, Q.dual.faceRegion (t, c) p

namespace IsSpan

variable {Q : State g N} {P : τ → Set (Point N)} {e : g.EndPair} {t : τ}
  (h : Q.IsSpan P e i j)
include h

/-- An interval has a point. -/
theorem exists_mem_edgeSpan (he : g.endPair (t, a, b) = e) :
    ∃ p : Point N, p ∈ Point.edgeSpan N a b i j ∧ p.1 b = i := by
  obtain ⟨p, hp0, hpb⟩ := Point.exists_of_weight (N := N) (h.ne t a b he) (k := i)
    (by have := h.le; have := h.le_order; omega)
  exact ⟨p, ⟨hp0, hpb.ge, hpb.le.trans h.le⟩, hpb⟩

/-- The region is that of any point of the interval. -/
theorem spanRegion_eq (he : g.endPair (t, a, b) = e) (hca : c ≠ a) (hcb : c ≠ b) {p : Point N}
    (hp : p ∈ Point.edgeSpan N a b i j) :
    Q.spanRegion t a b i j c = Q.dual.faceRegion (t, c) p := by
  refine subset_antisymm (iUnion₂_subset fun q hq => ?_) (subset_biUnion_of_mem hp)
  rw [faceRegion_congr ((h.dual_rel_iff he hca hcb hp).2 hq)]

/-- A region lies in its face. -/
theorem spanRegion_subset (he : g.endPair (t, a, b) = e) (hca : c ≠ a) (hcb : c ≠ b) :
    Q.spanRegion t a b i j c ⊆ faceSet c := by
  obtain ⟨p, hp, -⟩ := h.exists_mem_edgeSpan he
  exact h.spanRegion_eq he hca hcb hp ▸ faceRegion_subset _ _ _

/-- The region meets the rim of its face in the segment. -/
theorem spanRegion_inter_faceBoundary (he : g.endPair (t, a, b) = e) (hca : c ≠ a)
    (hcb : c ≠ b) :
    Q.spanRegion t a b i j c ∩ faceBoundary c = spanArc N a b i j := by
  obtain ⟨p, hp, -⟩ := h.exists_mem_edgeSpan he
  rw [h.spanRegion_eq he hca hcb hp, Q.dual.faceRegion_inter_faceBoundary (t, c) p,
    show {q | Q.dual.rel (t, c) p q} = Point.edgeSpan N a b i j from
      Set.ext fun q => h.dual_rel_iff he hca hcb hp,
    iUnion_arc_edgeSpan (h.ne t a b he) h.one_le h.le h.le_order,
    inter_eq_right.2 (spanArc_subset_faceSet hca hcb)]

/-- The segment lies in the region. -/
theorem spanArc_subset (he : g.endPair (t, a, b) = e) (hca : c ≠ a) (hcb : c ≠ b) :
    spanArc N a b i j ⊆ Q.spanRegion t a b i j c :=
  (h.spanRegion_inter_faceBoundary he hca hcb).superset.trans inter_subset_left

/-- The two regions meet in the segment. -/
theorem spanRegion_inter_spanRegion (he : g.endPair (t, a, b) = e) (hca : c ≠ a) (hcb : c ≠ b)
    (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c) :
    Q.spanRegion t a b i j c ∩ Q.spanRegion t a b i j d = spanArc N a b i j := by
  refine subset_antisymm (fun x hx => (h.spanRegion_inter_faceBoundary he hca hcb).subset ⟨hx.1,
    mem_faceBoundary_of_mem hdc (h.spanRegion_subset he hca hcb hx.1)
      (h.spanRegion_subset he hda hdb hx.2)⟩)
    (subset_inter (h.spanArc_subset he hca hcb) (h.spanArc_subset he hda hdb))

/-- The part of a point of the interval consists of the two regions. -/
theorem boundaryPart_eq (he : g.endPair (t, a, b) = e) (hca : c ≠ a) (hcb : c ≠ b)
    (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c) {p : Point N}
    (hp : p ∈ Point.edgeSpan N a b i j) :
    Q.dual.boundaryPart t p = Q.spanRegion t a b i j c ∪ Q.spanRegion t a b i j d := by
  have hab := h.ne t a b he
  refine subset_antisymm (iUnion₂_subset fun q hq => iUnion_subset fun f x hx => ?_) ?_
  · have hq' := h.conn t a b p q he hp hq
    have hf : q.OnFace f := (Q.dual.rel_mem' (rel_self_of_mem_faceRegion hx)).1
    have hin := Point.inner_of_mem_edgeSpan hab h.one_le h.le_order hq'
    have hsum := Point.weight_add hab hq'.1
    have key : ∀ a b c d f : Fin 4, a ≠ b → c ≠ a → c ≠ b → d ≠ a → d ≠ b → d ≠ c →
        f = a ∨ f = b ∨ f = c ∨ f = d := by decide
    rcases key a b c d f hab hca hcb hda hdb hdc with rfl | rfl | rfl | rfl
    · exact absurd (show q.1 b = N + 1 by change q.1 f = 0 at hf; omega) (hin b)
    · exact absurd (show q.1 a = N + 1 by change q.1 f = 0 at hf; omega) (hin a)
    · exact .inl (mem_biUnion hq' hx)
    · exact .inr (mem_biUnion hq' hx)
  · have hX := h.notMem t p (h.subset t a b he hp)
    have hc : ∀ f, f ≠ a → f ≠ b → Q.spanRegion t a b i j f ⊆ Q.dual.boundaryPart t p := by
      intro f hfa hfb
      rw [h.spanRegion_eq he hfa hfb hp]
      exact fun x hx => mem_biUnion (show p ∈ {r | Q.dual.Conn t p r} from Q.dual.conn_refl hX)
        (mem_iUnion.2 ⟨f, hx⟩)
    exact union_subset (hc c hca hcb) (hc d hda hdb)

/-- Coloured places of the segment are its ends. -/
theorem spanArc_inter_faceSides_subset (he : g.endPair (t, a, b) = e) :
    spanArc N a b i j ∩ Q.faceSides t true ⊆ spanEnds N b i j := by
  rintro x ⟨hxA, hxY⟩
  have hab := h.ne t a b he
  obtain ⟨c, hca, hcb⟩ := (by decide : ∀ a b : Fin 4, ∃ c, c ≠ a ∧ c ≠ b) a b
  obtain ⟨p, hp, hxp⟩ :=
    mem_iUnion₂.1 ((iUnion_arc_edgeSpan hab h.one_le h.le h.le_order).superset hxA)
  have hxc : x ∈ faceSet c := spanArc_subset_faceSet hca hcb hxA
  obtain ⟨r, hr⟩ := mem_iUnion.1 ((Q.faceSides_inter_faceSet t true c).subset ⟨hxY, hxc⟩)
  obtain ⟨-, hm⟩ := (Q.faceRegion_inter_faceBoundary (t, c) r).subset
    ⟨hr, ((h.spanRegion_inter_faceBoundary he hca hcb).superset hxA).2⟩
  obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 hm
  have hqY : q ∈ Q.pts t := (Q.rel_mem' hq).2.2.2
  have hpX := h.notMem t p (h.subset t a b he hp)
  obtain ⟨hadj, -⟩ := Point.adj_of_mem_arc hxp hxq fun e' => hpX (e' ▸ hqY)
  obtain ⟨hq0, hqb⟩ := Point.weight_of_adj hab hp.1
    (Point.inner_of_mem_edgeSpan hab h.one_le h.le_order hp) hadj
  have hout : ¬ (i ≤ q.1 b ∧ q.1 b ≤ j) := fun hq' =>
    h.notMem t q (h.subset t a b he ⟨hq0, hq'⟩) hqY
  obtain ⟨hpi, hpj⟩ := hp.2
  have hd := abs_le.1 (hxp.2 b)
  have hd' := abs_le.1 (hxq.2 b)
  rcases hqb with e' | e'
  · have : p.1 b = j := by omega
    rw [this] at hd
    rw [e', this, Nat.cast_add, Nat.cast_one] at hd'
    exact .inr (by linarith)
  · have : p.1 b = i := by omega
    rw [this] at hd e'
    have e'' : (q.1 b : ℝ) + 1 = i := by exact_mod_cast e'
    exact .inl (by linarith)

/-- The ends of a segment lie on the coloured side. -/
theorem mem_faceSides_of_mem_spanEnds (he : g.endPair (t, a, b) = e) {x : stdSimplex ℝ (Fin 4)}
    (hx : x ∈ spanArc N a b i j) (hend : x ∈ spanEnds N b i j) : x ∈ Q.faceSides t true := by
  have hab := h.ne t a b he
  obtain ⟨c, hca, hcb⟩ := (by decide : ∀ a b : Fin 4, ∃ c, c ≠ a ∧ c ≠ b) a b
  have := h.one_le
  have := h.le
  have := h.le_order
  obtain ⟨k, hk, hk1, hk2⟩ : ∃ k : ℕ, (k + 1 = i ∨ k = j + 1) ∧ k ≤ N + 1 ∧
      |((N : ℝ) + 1) * (x : Fin 4 → ℝ) b - k| ≤ 1 / 2 := by
    rcases hend with e' | e'
    · refine ⟨i - 1, .inl (by omega), by omega, ?_⟩
      rw [e', Nat.cast_sub h.one_le, Nat.cast_one,
        show (i : ℝ) - 1 / 2 - (i - 1) = 1 / 2 by ring, abs_of_pos (by norm_num)]
    · refine ⟨j + 1, .inr rfl, by omega, ?_⟩
      rw [e', Nat.cast_add, Nat.cast_one, show (j : ℝ) + 1 / 2 - (j + 1) = -(1 / 2) by ring,
        abs_neg, abs_of_pos (by norm_num)]
  obtain ⟨q, hq0, rfl⟩ := Point.exists_of_weight (N := N) hab hk1
  refine mem_iUnion₂.2 ⟨c, q, faceSet_inter_arc_subset_faceRegion (f := (t, c)) (hq0 c hca hcb)
    (h.mem_pts t a b q he hq0 hk) ⟨hx.1 c hca hcb, ⟨a, b, hx.1⟩, fun f => ?_⟩⟩
  rcases eq_or_ne f b with rfl | hfb
  · exact hk2
  rcases eq_or_ne f a with rfl | hfa
  · have hsum : (q.1 f : ℝ) = N + 1 - q.1 b := by
      rw [eq_sub_iff_add_eq]
      exact_mod_cast Point.weight_add hab hq0
    rw [hsum, show (x : Fin 4 → ℝ) f = 1 - (x : Fin 4 → ℝ) b by
      linarith [coord_add_eq_one hab hx.1],
      show ((N : ℝ) + 1) * (1 - (x : Fin 4 → ℝ) b) - ((N : ℝ) + 1 - q.1 b) =
        -(((N : ℝ) + 1) * (x : Fin 4 → ℝ) b - q.1 b) by ring, abs_neg]
    exact hk2
  · rw [hx.1 f hfa hfb, hq0 f hfa hfb, mul_zero, Nat.cast_zero, sub_zero, abs_zero]
    norm_num

/-- **A region is a disc, bounded by the segment and the coloured side.** -/
theorem isBallPair_spanRegion (he : g.endPair (t, a, b) = e) (hca : c ≠ a) (hcb : c ≠ b) :
    IsBallPair (EuclideanSpace ℝ (Fin 2)) (Q.spanRegion t a b i j c)
      (spanArc N a b i j ∪ Q.spanRegion t a b i j c ∩ Q.faceSides t true) := by
  obtain ⟨p, hp, -⟩ := h.exists_mem_edgeSpan he
  have hball := isBallPair_faceRegion (Q := Q.dual) ((h.dual_rel_iff he hca hcb hp).2 hp)
  rw [dual_dual, ← h.spanRegion_eq he hca hcb hp,
    h.spanRegion_inter_faceBoundary he hca hcb, ← inter_iUnion] at hball
  convert hball using 2
  rw [← inter_eq_left.2 (h.spanRegion_subset he hca hcb), inter_assoc, inter_assoc,
    inter_comm (faceSet c), Q.faceSides_inter_faceSet t true c]
  congr 1
  exact (inter_eq_right.2 (iUnion_subset fun r => Q.faceRegion_subset (t, c) r)).symm

/-- **One part of the coloured side only meets the two regions.** -/
theorem exists_neighbour (he : g.endPair (t, a, b) = e) :
    ∃ u ∈ Q.pts t, (∀ p ∈ Point.edgeSpan N a b i j,
      (Q.dual.boundaryPart t p ∩ Q.boundaryPart t u).Nonempty) ∧
      ∀ p ∈ Point.edgeSpan N a b i j, ∀ q, (Q.dual.boundaryPart t p ∩ Q.boundaryPart t q).Nonempty →
        Q.Conn t u q := by
  have hab := h.ne t a b he
  obtain ⟨c, d, hca, hcb, hda, hdb, hdc⟩ :=
    (by decide : ∀ a b : Fin 4, ∃ c d, c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c) a b
  -- an end of the segment
  obtain ⟨φ, -, -, hφ⟩ :=
    exists_isEmbedding_of_isBallPair (isBallPair_spanArc hab h.one_le h.le h.le_order)
  obtain ⟨hx₀, -, hx₀E⟩ := hφ.subset (mem_image_of_mem φ
    (show (⟨1, by simp⟩ : closedBall (0 : ℝ) 1) ∈
      {z : closedBall (0 : ℝ) 1 | ‖(z : ℝ)‖ = 1} by simp))
  set x₀ := φ ⟨1, by simp⟩
  have hx₀Y := h.mem_faceSides_of_mem_spanEnds he hx₀ hx₀E
  obtain ⟨u, hu⟩ := mem_iUnion.1 ((Q.faceSides_inter_faceSet t true c).subset
    ⟨hx₀Y, spanArc_subset_faceSet hca hcb hx₀⟩)
  have huY : u ∈ Q.pts t := (Q.rel_mem' (rel_self_of_mem_faceRegion hu)).2.2.1
  have hu' : x₀ ∈ Q.boundaryPart t u :=
    mem_biUnion (show u ∈ {q | Q.Conn t u q} from Q.conn_refl huY) (mem_iUnion.2 ⟨c, hu⟩)
  refine ⟨u, huY, fun p hp => ⟨x₀, ?_, hu'⟩, fun p hp q ⟨x, hxp, hxq⟩ => ?_⟩
  · exact (h.boundaryPart_eq he hca hcb hda hdb hdc hp).superset
      (.inl (h.spanArc_subset he hca hcb hx₀))
  -- a region of the coloured side that meets one of the regions reaches both ends
  have key : ∀ f, f ≠ a → f ≠ b → x ∈ Q.spanRegion t a b i j f →
      x₀ ∈ Q.boundaryPart t q := by
    intro f hfa hfb hxf
    obtain ⟨r, hr, f', hxr⟩ : ∃ r, Q.Conn t q r ∧ ∃ f', x ∈ Q.faceRegion (t, f') r := by
      simpa [boundaryPart] using hxq
    obtain ⟨s, hrs, hxs⟩ := exists_mem_faceRegion_of_mem hxr (h.spanRegion_subset he hfa hfb hxf)
    rw [h.spanRegion_eq he hfa hfb hp] at hxf
    obtain ⟨γ, -, hinj, hrange, hend⟩ := exists_arc_faceRegion_inter
      (Q := Q) (f := (t, f)) (p := s) (r := p) ⟨x, hxs, hxf⟩
    have hw : ∀ z : unitInterval, z = 0 ∨ z = 1 →
        γ z ∈ spanArc N a b i j ∧ γ z ∈ spanEnds N b i j ∧ γ z ∈ Q.faceRegion (t, f) s := by
      intro z hz
      obtain ⟨h1, h2⟩ := hrange.subset (mem_range_self z)
      rw [← h.spanRegion_eq he hfa hfb hp] at h2
      have hA := (h.spanRegion_inter_faceBoundary he hfa hfb).subset ⟨h2, (hend z).2 hz⟩
      exact ⟨hA, h.spanArc_inter_faceSides_subset he ⟨hA, mem_iUnion₂.2 ⟨f, s, h1⟩⟩, h1⟩
    obtain ⟨h0A, h0E, h0s⟩ := hw 0 (.inl rfl)
    obtain ⟨h1A, h1E, h1s⟩ := hw 1 (.inr rfl)
    have hn : ((N : ℝ) + 1) ≠ 0 := by positivity
    have heq : ∀ {y z : (stdSimplex ℝ (Fin 4))}, y ∈ spanArc N a b i j → z ∈ spanArc N a b i j →
        ((N : ℝ) + 1) * (y : Fin 4 → ℝ) b = ((N : ℝ) + 1) * (z : Fin 4 → ℝ) b → y = z :=
      fun hy hz e' => eq_of_coord_eq hab hy.1 hz.1 (mul_left_cancel₀ hn e')
    have hne : γ 0 ≠ γ 1 := fun e' => zero_ne_one (hinj e')
    have hs : x₀ ∈ Q.faceRegion (t, f) s := by
      rcases h0E with e0 | e0 <;> rcases h1E with e1 | e1 <;>
        first
        | exact absurd (heq h0A h1A (e0.trans e1.symm)) hne
        | rcases hx₀E with e2 | e2 <;>
            first
            | exact heq hx₀ h0A (e2.trans e0.symm) ▸ h0s
            | exact heq hx₀ h1A (e2.trans e1.symm) ▸ h1s
    exact mem_biUnion (show s ∈ {r | Q.Conn t q r} from hr.trans (Q.conn_of_rel hrs))
      (mem_iUnion.2 ⟨f, hs⟩)
  have hq₀ : x₀ ∈ Q.boundaryPart t q :=
    ((h.boundaryPart_eq he hca hcb hda hdb hdc hp).subset hxp).elim (key c hca hcb) (key d hda hdb)
  by_contra hne
  exact disjoint_left.1 (disjoint_boundaryPart hne) hu' hq₀

end IsSpan

end State

end NormalSurfaces
