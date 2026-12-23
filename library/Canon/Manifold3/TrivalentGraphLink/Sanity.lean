/-
Tests for the links attached to trivalent graphs.
-/
import Canon.Manifold3.TrivalentGraphLink
import Canon.Knot.UnitFramed
import Canon.Clasper.Graph.Sanity
import Canon.Lemmas.Clasper.GraphLink.Admissible
import Canon.Lemmas.Clasper.SlotDir
import Canon.Lemmas.Clasper.ThetaStrands
import Canon.Lemmas.Clasper.TurnOver
import Canon.Lemmas.Manifold3.OrientedSurgeryTwist
import Canon.Lemmas.Knot.TubePreservesOrientation
import Canon.Lemmas.Knot.TubeFlip
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Manifold3.OrientedSurgery

/-!
# Tests for links attached to trivalent graphs

* The turns: their end points, their position in the disc, the over and under crossings of the
  rotated turns; these crossings, of one hand, occur around every vertex of an attached link.
* An attached link in the 3-sphere is algebraically split and has a bracket.
* Strand pairs: the two straight segments are one; a pair whose strands change sides and a pair
  that does not start at the ends of the turn are none.
* The empty graph has the empty link; the theta graph has a link with three components, in the
  3-sphere, for the framings `+1`.
* Marked edges: turning a vertex over reverses its cyclic order, keeps the form of its turns and
  changes the marking of the edges that end at it, so the link of the theta graph is also that of
  the theta graph with one vertex reversed and all three edges marked.
* The source's notion: without marked edges every band joins the oriented discs at its two ends
  preserving their orientations, and every vertex has the figure's turns.
* Counts: one component for each edge, two components for three vertices.
* Non-examples: the Y-clasper, tubes with another framing or the other orientation, a non-empty
  link for the empty graph.
-/

noncomputable section

namespace Clasper.TrivalentGraphLinkSanity

open scoped Manifold ContDiff

open Set

/-! ### The turns -/

/-- A turn ends at the two points `(0, 2 ± i√3)` of the chord of its slot. -/
theorem endpoints_mem_stdTurn :
    ((0 : ℝ), (⟨2, Real.sqrt 3⟩ : ℂ)) ∈ stdTurn ∧
      ((0 : ℝ), (⟨2, -Real.sqrt 3⟩ : ℂ)) ∈ stdTurn := by
  have hπ := Real.pi_pos
  have h1 : (5 : ℝ) * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 := by ring
  constructor
  · refine ⟨Real.pi / 3, ⟨le_rfl, by linarith⟩, ?_⟩
    obtain ⟨a1, a2, a3⟩ := stdTube_coords (Real.pi / 3) 0
    have e : (stdTube (Real.pi / 3, 0)).1 = 0 := by
      rw [a1, show 3 * (Real.pi / 3) = Real.pi by ring, Real.sin_pi]
      simp
    refine Prod.ext (by simp [e]) (Complex.ext ?_ ?_)
    · show (stdTube (Real.pi / 3, 0)).2.re = 2
      rw [a2, Real.cos_pi_div_three]
      simp; norm_num
    · show (stdTube (Real.pi / 3, 0)).2.im = Real.sqrt 3
      rw [a3, Real.sin_pi_div_three]
      simp
      ring
  · refine ⟨5 * Real.pi / 3, ⟨by linarith, le_rfl⟩, ?_⟩
    obtain ⟨a1, a2, a3⟩ := stdTube_coords (5 * Real.pi / 3) 0
    have e : (stdTube (5 * Real.pi / 3, 0)).1 = 0 := by
      rw [a1, show 3 * (5 * Real.pi / 3) = ((5 : ℕ) : ℝ) * Real.pi by push_cast; ring,
        Real.sin_nat_mul_pi]
      simp
    refine Prod.ext (by simp [e]) (Complex.ext ?_ ?_)
    · show (stdTube (5 * Real.pi / 3, 0)).2.re = 2
      rw [a2, h1, Real.cos_two_pi_sub, Real.cos_pi_div_three]
      simp; norm_num
    · show (stdTube (5 * Real.pi / 3, 0)).2.im = -Real.sqrt 3
      rw [a3, h1, Real.sin_two_pi_sub, Real.sin_pi_div_three]
      simp
      ring

/-- A turn stays on the disc's side of the chord of its slot and reaches back beyond the
centre. -/
theorem stdTurn_re_le :
    (∀ p ∈ stdTurn, p.2.re ≤ 2) ∧ ((0 : ℝ), (-1 : ℂ)) ∈ stdTurn := by
  constructor
  · rintro p ⟨t, ht, rfl⟩
    have := turnX_le_two ht
    have e := congrArg (fun q : ℝ × ℂ => q.2.re) (halfTurn_eq_stdTube ht)
    simp only [halfTurn] at e
    exact e ▸ this
  · refine ⟨Real.pi, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    obtain ⟨a1, a2, a3⟩ := stdTube_coords Real.pi 0
    have e : (stdTube (Real.pi, 0)).1 = 0 := by
      rw [a1, show 3 * Real.pi = ((3 : ℕ) : ℝ) * Real.pi by norm_num, Real.sin_nat_mul_pi]
      simp
    refine Prod.ext (by simp [e]) (Complex.ext ?_ ?_)
    · show (stdTube (Real.pi, 0)).2.re = (-1 : ℂ).re
      rw [a2, Real.cos_pi]
      simp; norm_num
    · show (stdTube (Real.pi, 0)).2.im = (-1 : ℂ).im
      rw [a3, Real.sin_pi]
      simp

/-- The point of the turn at `t = π/2`, over `1 + 2i`, is at height `1/4`, above the middle
surface of the disc. -/
theorem quarter_mem_stdTurn : ((1 / 4 : ℝ), (⟨1, 2⟩ : ℂ)) ∈ stdTurn := by
  refine ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
  obtain ⟨a1, a2, a3⟩ := stdTube_coords (Real.pi / 2) 0
  have e : (stdTube (Real.pi / 2, 0)).1 = 1 / 4 := by
    rw [a1, show 3 * (Real.pi / 2) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two]
    simp
    norm_num
  refine Prod.ext (by norm_num [e]) (Complex.ext ?_ ?_)
  · show (stdTube (Real.pi / 2, 0)).2.re = 1
    rw [a2, Real.cos_pi_div_two]
    simp
  · show (stdTube (Real.pi / 2, 0)).2.im = 2
    rw [a3, Real.sin_pi_div_two]
    simp

/-- The hand is read: the mirror image of the turn in the middle surface of the disc is another
set. -/
theorem stdTurn_ne_mirror : stdTurn ≠ (fun p : ℝ × ℂ => (-p.1, p.2)) '' stdTurn := by
  intro h
  have h1 : ((-(1 / 4) : ℝ), (⟨1, 2⟩ : ℂ)) ∈ stdTurn := by
    rw [h]
    exact ⟨_, quarter_mem_stdTurn, rfl⟩
  obtain ⟨t, ht, he⟩ := h1
  obtain ⟨a1, a2, a3⟩ := stdTube_coords t 0
  simp only [Prod.ext_iff, Complex.ext_iff] at he
  rw [a1, a2, a3] at he
  obtain ⟨e1, e2, e3⟩ := he
  simp at e1 e2 e3
  have hc : Real.cos t = 0 := by linarith
  have hs : Real.sin t = 1 := by linarith
  rw [Real.sin_three_mul, hs] at e1
  norm_num at e1

/-- The rotated turns form Borromean rings: where two of them cross, the turn at slot `k` is over
the one at slot `k + 1`. -/
theorem stdTurn_crossing (k : Fin 3) {p q : ℝ × ℂ} (hp : p ∈ slotRot k '' stdTurn)
    (hq : q ∈ slotRot (k + 1) '' stdTurn) (h : p.2 = q.2) : q.1 < p.1 := by
  obtain ⟨_, ⟨t, -, rfl⟩, rfl⟩ := hp
  obtain ⟨_, ⟨s, -, rfl⟩, rfl⟩ := hq
  have := slotRot_core_above k (t := t) (s := s) (by simpa [slotRot] using h)
  simpa [slotRot] using this

/-- The turns at two consecutive slots do cross: they pass over one point of the plane. -/
theorem exists_stdTurn_crossing (k : Fin 3) :
    ∃ p ∈ slotRot k '' stdTurn, ∃ q ∈ slotRot (k + 1) '' stdTurn, p.2 = q.2 := by
  have h13 : Real.sqrt 13 * Real.sqrt 13 = 13 := Real.mul_self_sqrt (by norm_num)
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hlo : 3 < Real.sqrt 13 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhi : Real.sqrt 13 < 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  set c := (Real.sqrt 13 - 3) / 8 with hc
  set t := Real.arccos c with ht
  have hcos : Real.cos t = c := Real.cos_arccos (by linarith) (by linarith)
  have hsin : Real.sin t = Real.sqrt 3 * (1 + Real.sqrt 13) / 8 := by
    rw [ht, Real.sin_arccos, Real.sqrt_eq_iff_eq_sq (by nlinarith) (by positivity)]
    rw [hc]
    linear_combination -(1 / 64) * h13 - (1 + Real.sqrt 13) ^ 2 / 64 * h3 - 3 / 64 * h13
  have htlo : Real.pi / 3 ≤ t := by
    have := Real.arccos_le_arccos (x := c) (y := 1 / 2) (by linarith)
    rwa [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
      at this
  have hthi : t ≤ Real.pi := Real.arccos_le_pi c
  refine ⟨_, ⟨_, ⟨t, ⟨htlo, by linarith [Real.pi_pos]⟩, rfl⟩, rfl⟩,
    _, ⟨_, ⟨2 * Real.pi - t, ⟨by linarith [Real.pi_pos], by linarith⟩, rfl⟩, rfl⟩, ?_⟩
  obtain ⟨-, a2, a3⟩ := stdTube_coords t 0
  obtain ⟨-, b2, b3⟩ := stdTube_coords (2 * Real.pi - t) 0
  rw [Real.cos_two_pi_sub] at b2
  rw [Real.sin_two_pi_sub] at b3
  show slotDir k * _ = slotDir (k + 1) * _
  rw [slotDir_add k 1, mul_assoc]
  congr 1
  have h1 : slotDir 1 = ⟨-1 / 2, Real.sqrt 3 / 2⟩ := by simpa using slotDir_eq_cases 1
  simp only [h1, Complex.ext_iff, Complex.mul_re, Complex.mul_im]
  simp only [a2, a3, b2, b3, hcos, hsin, Complex.zero_re, zero_div, add_zero]
  constructor
  · rw [hc]
    linear_combination (-(1 + Real.sqrt 13) / 8) * h3
  · rw [hc]
    ring

/-! ### Strand pairs -/

/-- The square root of `3` is between `0` and `11/5`. -/
theorem sqrt_three_mem : Real.sqrt 3 ∈ Ioo 0 (11 / 5 : ℝ) :=
  ⟨Real.sqrt_pos.2 (by norm_num), by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num⟩

/-- The two straight segments at height `0` from the ends of the turn form a strand pair. -/
theorem isStrandPair_straightPair :
    IsStrandPair (⋃ b : Bool, (fun s : ℝ =>
      ((0 : ℝ), (⟨s, if b then Real.sqrt 3 else -Real.sqrt 3⟩ : ℂ))) '' Icc 2 (13 / 5)) :=
  ⟨fun _ _ => 0, fun b _ => if b then Real.sqrt 3 else -Real.sqrt 3,
    fun _ => ⟨continuousOn_const, continuousOn_const⟩, fun _ => ⟨rfl, rfl⟩,
    fun _ _ _ => by simp,
    fun _ _ => ⟨sqrt_three_mem, by simpa using neg_lt_neg sqrt_three_mem.2,
      by simp⟩, rfl⟩

/-- A strand pair lies in the thickened half band and avoids its middle plane. -/
theorem strandPair_im_ne_zero {S : Set (ℝ × ℂ)} (h : IsStrandPair S) {p : ℝ × ℂ} (hp : p ∈ S) :
    p.2.im ≠ 0 ∧ |p.1| < 1 ∧ p.2.re ∈ Icc (2 : ℝ) (13 / 5) ∧ |p.2.im| < 11 / 5 := by
  obtain ⟨f, g, -, -, hf, hg, rfl⟩ := h
  simp only [mem_iUnion, mem_image] at hp
  obtain ⟨b, s, hs, rfl⟩ := hp
  obtain ⟨⟨g1, g2⟩, ⟨g3, g4⟩⟩ := hg s hs
  refine ⟨?_, hf b s hs, hs, ?_⟩
  · cases b <;> simp only <;> linarith
  · rw [abs_lt]
    cases b <;> simp only <;> constructor <;> linarith

/-- The strands do not jump: a strand pair is compact. -/
theorem isCompact_strandPair : ∀ S, IsStrandPair S → IsCompact S :=
  fun _ h => h.isCompact

/-- Two strands that change sides in the band, such as the two diagonals, are no strand pair. -/
theorem not_isStrandPair_crossing :
    ¬ IsStrandPair (⋃ b : Bool, (fun s : ℝ => ((if b then (1 : ℝ) else -1) * (s - 2) / 2,
      (⟨s, (if b then (1 : ℝ) else -1) * Real.sqrt 3 * (1 - (s - 2) * (10 / 3))⟩ : ℂ))) ''
        Icc 2 (13 / 5)) := by
  intro h
  refine (strandPair_im_ne_zero h (p := ((3 : ℝ) / 20, (⟨23 / 10, 0⟩ : ℂ))) ?_).1 rfl
  refine mem_iUnion.2 ⟨true, 23 / 10, ⟨by norm_num, by norm_num⟩, ?_⟩
  refine Prod.ext (by norm_num) (Complex.ext rfl ?_)
  show (if true then (1 : ℝ) else -1) * Real.sqrt 3 * (1 - (23 / 10 - 2) * (10 / 3)) = 0
  norm_num

/-- A strand pair continues the turn: it contains its two end points and no other point over
`Re ζ = 2`. -/
theorem strandPair_start {S : Set (ℝ × ℂ)} (h : IsStrandPair S) {p : ℝ × ℂ} :
    (p ∈ S ∧ p.2.re = 2) ↔ p = (0, ⟨2, Real.sqrt 3⟩) ∨ p = (0, ⟨2, -Real.sqrt 3⟩) := by
  obtain ⟨f, g, -, h2, -, -, rfl⟩ := h
  have hm : (2 : ℝ) ∈ Icc (2 : ℝ) (13 / 5) := ⟨le_rfl, by norm_num⟩
  constructor
  · rintro ⟨hp, hre⟩
    simp only [mem_iUnion, mem_image] at hp
    obtain ⟨b, s, hs, rfl⟩ := hp
    have hs2 : s = 2 := hre
    subst hs2
    cases b
    · exact Or.inr (by simp [h2])
    · exact Or.inl (by simp [h2])
  · rintro (rfl | rfl)
    · exact ⟨mem_iUnion.2 ⟨true, 2, hm, by simp [h2]⟩, rfl⟩
    · exact ⟨mem_iUnion.2 ⟨false, 2, hm, by simp [h2]⟩, rfl⟩

/-! ### Consequences of the definition -/

section Basic

variable {G : GraphClasper (Manifold.sphereOrientation 3)
    (∅ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))}
  {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
    Fin G.numEdges × Bool} {marked : Fin G.numEdges → Bool}
  {m : ℕ} {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L}

/-- There is one component for each edge, and there are three components for two vertices. -/
theorem counts (h : G.IsTrivalentGraphLink ends marked T) :
    m = G.numEdges ∧ 2 * m = 3 * G.numNodes := by
  obtain ⟨hl, hd, -, -, -, σ, -⟩ := h
  have h1 := Fintype.card_congr ends
  have h2 := Fintype.card_congr σ
  simp [hl, hd] at h1 h2
  omega

/-- The framings are `+1`; in particular the framed link is unit-framed. -/
theorem framing (h : G.IsTrivalentGraphLink ends marked T) :
    (∀ i, T.HasFraming i 1) ∧ T.HasUnitFraming :=
  ⟨h.2.2.2.1, fun _ => 1, fun i => by simpa using h.2.2.2.1 i⟩

/-- The tube preserves the orientation. -/
theorem preservesOrientation (h : G.IsTrivalentGraphLink ends marked T) :
    T.PreservesOrientation (Manifold.sphereOrientation 3) :=
  h.2.2.1

/-- A graph clasper with a leaf is no ribbon neighbourhood of a trivalent graph. -/
theorem numLeaves_eq_zero (h : G.IsTrivalentGraphLink ends marked T) :
    G.numLeaves = 0 ∧ G.numDiskLeaves = 0 :=
  ⟨h.1, h.2.1⟩

/-- In one star chart around a vertex `v`, which carries the standard disc onto the disc of `v` and
each band onto an edge, the turn at each slot lies on the component of the edge there; the turns at
consecutive slots cross, and where they do the one at slot `k` is over the one at slot `k + 1`: the
alternating Borromean pattern of the figure's hand. -/
theorem exists_node_chart (h : G.IsTrivalentGraphLink ends marked T)
    (v : Fin G.numNodes) :
    ∃ χ : ℝ × ℂ → (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ χ nodeDomain ∧
      InjOn χ {p | |p.1| < 1 ∧ ‖p.2‖ ≤ 17 / 10} ∧
      (∀ p ∈ nodeDomain, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).PreservesAt (Manifold.sphereOrientation 3) χ p) ∧
      G.node v = χ '' stdDisc ∧
      (∀ k : Fin 3, ∃ i : Fin m,
        G.edge (ends (Sum.inr (Sum.inr (v, k)))).1 = χ '' (slotRot k '' stdBand) ∧
        χ '' (slotRot k '' stdTurn) ⊆ range (L i)) ∧
      ∀ k : Fin 3,
        (∃ p ∈ slotRot k '' stdTurn, ∃ q ∈ slotRot (k + 1) '' stdTurn, p.2 = q.2) ∧
        ∀ p ∈ slotRot k '' stdTurn, ∀ q ∈ slotRot (k + 1) '' stdTurn,
          p.2 = q.2 → q.1 < p.1 := by
  obtain ⟨-, -, -, -, χ, σ, S, hχ, -, hr⟩ := h
  obtain ⟨hs, ho, -, -, hn, he, hi, -⟩ := hχ
  refine ⟨χ (Sum.inr (Sum.inr v)), hs _, fun p hp q hq hpq => ?_,
    fun p hp => (ho (Sum.inr (Sum.inr v)) p hp).2, hn v,
    fun k => ⟨σ.symm (ends (Sum.inr (Sum.inr (v, k)))).1,
      he (Sum.inr (Sum.inr (v, k))), ?_⟩, fun k => ⟨?_, ?_⟩⟩
  · have hmem : ∀ z : ℝ × ℂ, |z.1| < 1 ∧ ‖z.2‖ ≤ 17 / 10 → z ∈ nodeDomain := fun z hz =>
      Or.inl ⟨hz.1, by linarith [hz.2]⟩
    rcases (hi (Sum.inr (Sum.inr v)) (Sum.inr (Sum.inr v)) p q (hmem p hp) (hmem q hq)).1 hpq
      with ⟨-, h⟩ | ⟨x, y, -, -, -, -, z, hz, rfl, -⟩
    · exact h
    · have h1 : z.2.re ≤ ‖z.2‖ := Complex.re_le_norm _
      have h2 : ‖(slotRot (endSlot x) z).2‖ = ‖z.2‖ := by
        simp only [slotRot, norm_mul, slotDir, Complex.norm_exp_ofReal_mul_I, one_mul]
      linarith [hp.2, hz.2.1]
  · rw [hr]
    intro y hy
    refine mem_biUnion (x := (v, k)) (by simp) ?_
    exact image_mono (image_mono subset_union_left) hy
  · exact exists_stdTurn_crossing k
  · exact fun p hp q hq hpq => stdTurn_crossing k hp hq hpq

/-- Without marked edges a band joins the oriented discs at its two ends preserving their
orientations: in the charts positive for the 3-sphere at the two ends it is read by the half turn
of the band in its plane, which keeps the height and hence the side of the surface. -/
theorem unmarked_preserves (h : G.IsTrivalentGraphLink ends marked T) :
    ∃ χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ →
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (∀ c, ∀ p ∈ chartDomain c, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).PreservesAt (Manifold.sphereOrientation 3) (χ c) p) ∧
      (∀ v, G.node v = χ (Sum.inr (Sum.inr v)) '' stdDisc) ∧
      (∀ x, G.edge (ends x).1 = χ (endConstituent x) '' (slotRot (endSlot x) '' stdBand)) ∧
      ∀ x y, x ≠ y → (ends x).1 = (ends y).1 → marked (ends x).1 = false → ∀ q ∈ stdOverlap,
        χ (endConstituent x) (slotRot (endSlot x) q) =
            χ (endConstituent y) (slotRot (endSlot y) (stdFlip false q)) ∧
          (stdFlip false q).1 = q.1 := by
  obtain ⟨hl, hd, -, -, χ, -, -, hχ, -⟩ := h
  obtain ⟨-, ho, -, -, hn, he', hi, -⟩ := hχ
  have hdom : ∀ x (p : ℝ × ℂ), p ∈ stdOverlap →
      slotRot (endSlot x) p ∈ chartDomain (endConstituent x :
        Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes) := by
    rintro (l | d | a) p ⟨q1, q2, q3, q4⟩
    · exact (Fin.cast hl l).elim0
    · exact (Fin.cast hd d).elim0
    · exact Or.inr (mem_iUnion.2 ⟨a.2, p, ⟨q1, by linarith, by linarith, q4⟩, rfl⟩)
  exact ⟨χ, fun c p hp => (ho c p hp).2, hn, he', fun x y hxy he hm q hq => ⟨(hi _ _ _ _ (hdom x q hq)
    (hdom y _ (stdFlip_mem_box false hq))).2 (Or.inr ⟨x, y, hxy, he, rfl, rfl, q,
    hq, rfl, by rw [hm]⟩), by simp [stdFlip]⟩⟩

/-- A component stays in the neighbourhood of the graph covered by the charts of the vertices:
each of its points is the image of a point of a node domain. -/
theorem range_subset_charts (h : G.IsTrivalentGraphLink ends marked T) (i : Fin m) :
    ∃ χ : Fin G.numNodes → ℝ × ℂ → (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (∀ v, G.node v = χ v '' stdDisc) ∧
      range (L i) ⊆ ⋃ v, χ v '' (⋃ k : Fin 3, slotRot k ''
        {p | |p.1| < 1 ∧ p.2.re ≤ 13 / 5}) := by
  obtain ⟨-, -, -, -, χ, σ, S, hχ, hS, hr⟩ := h
  obtain ⟨-, -, -, -, hn, -⟩ := hχ
  refine ⟨fun v => χ (Sum.inr (Sum.inr v)), hn, ?_⟩
  rw [hr i]
  rintro y hy
  simp only [mem_iUnion] at hy
  obtain ⟨⟨v, k⟩, -, p, ⟨q, hq, rfl⟩, rfl⟩ := hy
  refine mem_iUnion.2 ⟨v, _, mem_iUnion.2 ⟨k, q, ?_, rfl⟩, rfl⟩
  obtain ⟨h1, h2, -⟩ := vertexSlot_bounds (hS (v, k)) false (s := 0) (t := 0) (by simp)
    (by simp) (by rwa [vertexTurn_false])
  rw [shrinkSlot_zero] at h1 h2
  exact ⟨h1, h2⟩

end Basic

/-! ### The empty graph -/

/-- The empty graph has the empty link. -/
theorem isTrivalentGraphLink_empty :
    ∃ ends, (GraphClasper.empty (Manifold.sphereOrientation 3)
        (∅ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))).IsTrivalentGraphLink ends
      (fun e => e.elim0)
      (TubeSurgery.emptyTube (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  obtain ⟨ends, twist, χ, hχ⟩ := (GraphClasper.empty (Manifold.sphereOrientation 3)
    (∅ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))).exists_atlas'
  have e : twist = fun e => e.elim0 := funext fun e => e.elim0
  exact ⟨ends, rfl, rfl, fun i => i.elim0, fun i => i.elim0, χ, Equiv.refl _, _, e ▸ hχ,
    fun _ => isStrandPair_straightPair, fun i => i.elim0⟩

/-! ### The theta graph -/

/-- A component of the link along the theta graph, cut at the vertices. -/
theorem range_theta_nodes (i : Fin 3) :
    range (sphereThetaLink i) = ⋃ a ∈ {a : Fin 2 × Fin 3 |
      (thetaEnds (Sum.inr (Sum.inr a))).1 = i},
      (modelToSphere ∘ thetaChart (Sum.inr (Sum.inr a.1))) ''
        (slotRot a.2 '' (stdTurn ∪ thetaStrands)) := by
  rw [range_sphereThetaLink_eq_iUnion i]
  ext p
  simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨x | x | a, hx, hp⟩
    · exact x.elim0
    · exact x.elim0
    · exact ⟨a, hx, hp⟩
  · rintro ⟨a, ha, hp⟩
    exact ⟨Sum.inr (Sum.inr a), ha, hp⟩

/-- The link along the theta graph in the 3-sphere, with a positively oriented tube of framing
`+1`, is attached to the theta graph: two vertices and three edges, none marked. -/
theorem isTrivalentGraphLink_theta (T : Knot.Tube sphereThetaLink)
    (ho : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hf : ∀ i, T.HasFraming i 1) :
    sphereTheta.IsTrivalentGraphLink thetaEnds (fun _ => false) T := by
  refine ⟨rfl, rfl, ho, hf, fun c => modelToSphere ∘ thetaChart c, Equiv.refl _,
    fun _ => thetaStrands, isAtlas_sphereTheta, fun _ => exists_graph_thetaStrands,
    fun i => (range_theta_nodes i).trans ?_⟩
  exact iUnion₂_congr fun a _ => rfl

/-- The theta graph has an attached link. -/
theorem exists_isTrivalentGraphLink_theta :
    sphereTheta.numNodes = 2 ∧ ∃ T : Knot.Tube sphereThetaLink,
      sphereTheta.IsTrivalentGraphLink thetaEnds (fun _ => false) T := by
  refine ⟨rfl, ?_⟩
  obtain ⟨T, h0, ho, -⟩ := Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere
    sphereThetaLink isOpen_univ (subset_univ _)
  refine ⟨T.twist fun _ => 1, isTrivalentGraphLink_theta _
    (fun i => (Knot.Tube.twist_preserves_iff _).2 (ho i)) fun i => ?_⟩
  have := (T.hasFraming_twist_iff (fun _ => 1) i 0).2
    ((T.isZeroFramed_iff_forall_hasFraming_zero).1 h0 i)
  simpa using this

/-! ### Marked edges and cyclic orders -/

/-- The turn looks the same from the other side of the disc: the half turn about the axis of its
slot maps it onto itself. -/
theorem turn_image_stdTurn (b : Bool) : Clasper.turn b '' stdTurn = stdTurn := by
  refine turn_image (fun p hp => ?_) b
  obtain ⟨t, ht, rfl⟩ := hp
  refine ⟨2 * Real.pi - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
  obtain ⟨a1, a2, a3⟩ := stdTube_coords t 0
  obtain ⟨b1, b2, b3⟩ := stdTube_coords (2 * Real.pi - t) 0
  have e : Real.sin (3 * (2 * Real.pi - t)) = -Real.sin (3 * t) := by
    rw [show 3 * (2 * Real.pi - t) = -(3 * t) + ((3 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_neg]
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · show (stdTube (2 * Real.pi - t, 0)).1 = (turnOver (stdTube (t, 0))).1
    simp [turnOver, a1, b1, e, neg_div]
  · show (stdTube (2 * Real.pi - t, 0)).2.re = (turnOver (stdTube (t, 0))).2.re
    simp [turnOver, a2, b2, Real.cos_two_pi_sub]
  · show (stdTube (2 * Real.pi - t, 0)).2.im = (turnOver (stdTube (t, 0))).2.im
    simp [turnOver, a3, b3, Real.sin_two_pi_sub]

/-- A strand pair turned over is a strand pair: the two strands change places. -/
theorem isStrandPair_turn {S : Set (ℝ × ℂ)} (h : IsStrandPair S) (b : Bool) :
    IsStrandPair (Clasper.turn b '' S) := by
  cases b
  · have e : Clasper.turn false '' S = S := image_id S
    rwa [e]
  obtain ⟨f, g, hc, h2, hf, hg, rfl⟩ := h
  refine ⟨fun b s => -f (!b) s, fun b s => -g (!b) s, fun b => ⟨(hc _).1.neg, (hc _).2.neg⟩,
    fun b => ?_, fun b s hs => by simpa using hf (!b) s hs, fun s hs => ?_, ?_⟩
  · cases b <;> simp [(h2 _).1, (h2 _).2]
  · obtain ⟨⟨p1, p2⟩, ⟨n1, n2⟩⟩ := hg s hs
    simp only [Bool.not_true, Bool.not_false, Set.mem_Ioo]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rw [image_iUnion]
    refine Subset.antisymm (iUnion_subset fun b => ?_) (iUnion_subset fun b => ?_) <;>
      refine subset_iUnion_of_subset (!b) ?_
    · rw [image_image]
      exact subset_of_eq (image_congr fun s _ => by
        simp [Clasper.turn, turnOver, Complex.ext_iff])
    · rw [image_image]
      exact subset_of_eq (image_congr fun s _ => by
        simp [Clasper.turn, turnOver, Complex.ext_iff])

/-- Reversing the cyclic orders at the vertices marked by `A` and changing the marking of each
edge once for each of its ends at such a vertex gives a graph with the same attached links. -/
theorem turn_vertices {G : GraphClasper (Manifold.sphereOrientation 3)
      (∅ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))}
    {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
      Fin G.numEdges × Bool} {marked : Fin G.numEdges → Bool}
    {m : ℕ} {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {T : Knot.Tube L}
    (h : G.IsTrivalentGraphLink ends marked T)
    (A : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → Bool) :
    G.IsTrivalentGraphLink ((turnPlace A).trans ends) (turnTwist ends marked A) T := by
  obtain ⟨hl, hd, ho, hf, χ, σ, S, hχ, hS, hr⟩ := h
  let w : Fin G.numNodes × Fin 3 → Fin G.numNodes × Fin 3 := fun a =>
    (a.1, if A (Sum.inr (Sum.inr a.1)) then -a.2 else a.2)
  have hw : ∀ a, w (w a) = a := fun a => by
    by_cases h : A (Sum.inr (Sum.inr a.1)) <;> simp [w, h]
  refine ⟨hl, hd, ho, hf, _, σ, fun a => Clasper.turn (A (Sum.inr (Sum.inr a.1))) '' S (w a),
    hχ.turn A, fun a => isStrandPair_turn (hS _) _, fun i => ?_⟩
  rw [hr i]
  have key : ∀ a, (χ (Sum.inr (Sum.inr a.1)) ∘ Clasper.turn (A (Sum.inr (Sum.inr a.1)))) ''
      (slotRot a.2 '' (stdTurn ∪
        Clasper.turn (A (Sum.inr (Sum.inr a.1))) '' S (w a))) =
      χ (Sum.inr (Sum.inr (w a).1)) '' (slotRot (w a).2 ''
        (stdTurn ∪ S (w a))) := by
    intro a
    rw [image_comp]
    congr 1
    conv_lhs => rw [← turn_image_stdTurn (A (Sum.inr (Sum.inr a.1)))]
    rw [← image_union, image_image, image_image]
    refine image_congr fun p _ => ?_
    rw [turn_slotRot, turn_turn]
  ext p
  simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨a, ha, hp⟩
    refine ⟨w a, ?_, ?_⟩
    · show (ends (Sum.inr (Sum.inr (w (w a))))).1 = σ i
      rw [hw]
      exact ha
    · rw [key, hw]
      exact hp
  · rintro ⟨a, ha, hp⟩
    exact ⟨w a, ha, by rw [key] at hp; exact hp⟩

/-- Marked edges: with the second vertex of the theta graph turned over, which reverses its cyclic
order, all three edges are marked and the link is the same. -/
theorem isTrivalentGraphLink_theta_halfTwisted :
    ∃ (T : Knot.Tube sphereThetaLink) (ends : Fin 0 ⊕ Fin 0 ⊕ Fin 2 × Fin 3 ≃ Fin 3 × Bool),
      sphereTheta.IsTrivalentGraphLink ends (fun _ => true) T ∧
        ends ≠ thetaEnds := by
  obtain ⟨T, hT⟩ := exists_isTrivalentGraphLink_theta.2
  let A : Fin 0 ⊕ Fin 0 ⊕ Fin 2 → Bool :=
    Sum.elim (fun l => l.elim0) (Sum.elim (fun d => d.elim0) fun v => decide (v = 1))
  have h := turn_vertices hT A
  have e : turnTwist thetaEnds (fun _ => false) A = fun _ => true := by
    funext e
    fin_cases e <;> rfl
  refine ⟨T, _, e ▸ h, fun he => ?_⟩
  have := congrFun (congrArg DFunLike.coe he) (Sum.inr (Sum.inr (1, 1)))
  revert this
  decide

/-! ### Algebraically split links -/

/-- A link attached to a trivalent graph in the 3-sphere is algebraically split, the rings at each
vertex being Borromean, and its alternating sum of surgeries is defined. -/
theorem isAlgebraicallySplit_of_isTrivalentGraphLink
    {G : GraphClasper (Manifold.sphereOrientation 3)
      (∅ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))}
    {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
      Fin G.numEdges × Bool} {marked : Fin G.numEdges → Bool}
    {m : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}
    (h : G.IsTrivalentGraphLink ends marked T) :
    Manifold3.IsAlgebraicallySplit L ∧ ∃ x, Manifold3.IsLinkBracket ℚ
      (M := { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
              orientation := Manifold.sphereOrientation 3 }) T x :=
  ⟨h.isAlgebraicallySplit, h.exists_isLinkBracket ℚ⟩

/-- The three components of the link along the theta graph are pairwise unlinked, in an attached
framed link. -/
theorem isAlgebraicallySplit_theta : ∃ T : Knot.Tube sphereThetaLink,
    sphereTheta.IsTrivalentGraphLink thetaEnds (fun _ => false) T ∧
      Manifold3.IsAlgebraicallySplit sphereThetaLink :=
  let ⟨T, hT⟩ := exists_isTrivalentGraphLink_theta.2
  ⟨T, hT, hT.isAlgebraicallySplit⟩

/-! ### Non-examples -/

/-- The Y-clasper, which has leaves, has no attached link. -/
theorem not_isTrivalentGraphLink_sphereY {m : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Knot.Tube L) :
    ∀ ends marked, ¬ sphereY.IsTrivalentGraphLink ends marked T :=
  fun _ _ h => by
  simpa using (numLeaves_eq_zero h).1

/-- A link of the theta graph is attached to no empty graph. -/
theorem not_isTrivalentGraphLink_empty_theta (T : Knot.Tube sphereThetaLink) :
    ∀ ends marked,
      ¬ (GraphClasper.empty (Manifold.sphereOrientation 3) ∅).IsTrivalentGraphLink
        ends marked T :=
  fun _ _ h => by
  simpa using (counts h).1

/-- In the 3-sphere a tube with a framing other than `+1` is not attached to a graph. -/
theorem not_isTrivalentGraphLink_of_hasFraming {m : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}
    (G : GraphClasper (Manifold.sphereOrientation 3) ∅) (i : Fin m) {a : ℤ}
    (hT : T.HasFraming i a) (ha : a ≠ 1) :
    ∀ ends marked, ¬ G.IsTrivalentGraphLink ends marked T := fun _ _ h =>
  ha (hT.unique_sphere ((framing h).1 i))

/-- The conjugate of the tube of an attached link, which reverses the orientation, is not
attached. -/
theorem not_isTrivalentGraphLink_conj {m : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}
    (G : GraphClasper (Manifold.sphereOrientation 3) ∅) (i : Fin m) {ends marked}
    (h : G.IsTrivalentGraphLink ends marked T) :
    ¬ G.IsTrivalentGraphLink ends marked T.conj := fun h' =>
  T.conj.not_preserves_neg i (preservesOrientation h' i)
    (Knot.Tube.conj_preserves_neg (preservesOrientation h i))

end Clasper.TrivalentGraphLinkSanity

end
