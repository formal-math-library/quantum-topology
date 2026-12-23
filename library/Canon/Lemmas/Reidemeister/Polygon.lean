/-
Closed polygons given by their vertices: embeddedness is an open condition, and configurations
joined by a path of embedded polygons are joined by moving one vertex at a time.
-/
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Logic.Relation

/-!
# Polygonal configurations and slides

A *configuration* is a family of points `v : ι → E` of a real normed space together with a
successor map `next : ι → ι` on the index type; the configuration is read as the union of the
straight edges from `v a` to `v (next a)`.  When `next` is a permutation this is a finite family
of closed polygons, one for each cycle of `next`.

* `Reidemeister.edgePoint`: the point at parameter `s` on the edge starting at a vertex.
* `Reidemeister.IsEmbedded`: the polygons are injectively parametrised, that is, pairwise
  disjoint and without self-intersections.
* `Reidemeister.Slide`: one vertex moves along a straight segment through embedded
  configurations.
* `Reidemeister.SlideChain`: finitely many slides in a row.

The main results are `Reidemeister.isOpen_setOf_isEmbedded` (embedded configurations form an open
set), `Reidemeister.slideChain_of_ball` (two configurations in a ball of embedded configurations
are joined by slides) and `Reidemeister.slideChain_of_path` (so are the two ends of a continuous
path of embedded configurations).
-/

open Set

namespace Reidemeister

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The point at parameter `s` on the edge of the configuration `v` that runs from the vertex
`v a` to the vertex `v (next a)`. -/
def edgePoint (next : ι → ι) (v : ι → E) (a : ι) (s : ℝ) : E :=
  (1 - s) • v a + s • v (next a)

/-- A configuration is embedded when the parametrisation of its edges by the half-open parameter
interval is injective: two edge points agree only if they lie on the same edge at the same
parameter. -/
def IsEmbedded (next : ι → ι) (v : ι → E) : Prop :=
  ∀ a b : ι, ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1,
    edgePoint next v a s = edgePoint next v b t → a = b ∧ s = t

/-- A slide: the configuration `w` arises from `v` by moving one vertex to a new position, and
every configuration met while that vertex runs along the straight segment to its new position is
embedded. -/
def Slide [DecidableEq ι] (next : ι → ι) (v w : ι → E) : Prop :=
  ∃ (a : ι) (p : E), w = Function.update v a p ∧
    ∀ τ ∈ Icc (0 : ℝ) 1, IsEmbedded next (Function.update v a ((1 - τ) • v a + τ • p))

/-- Two configurations are joined by a chain of slides. -/
def SlideChain [DecidableEq ι] (next : ι → ι) (v w : ι → E) : Prop :=
  Relation.ReflTransGen (Slide next) v w

theorem edgePoint_zero (next : ι → ι) (v : ι → E) (a : ι) : edgePoint next v a 0 = v a := by
  simp [edgePoint]

theorem edgePoint_one (next : ι → ι) (v : ι → E) (a : ι) :
    edgePoint next v a 1 = v (next a) := by
  simp [edgePoint]

/-- An edge point is the start vertex plus a multiple of the edge vector. -/
theorem edgePoint_eq_add (next : ι → ι) (v : ι → E) (a : ι) (s : ℝ) :
    edgePoint next v a s = v a + s • (v (next a) - v a) := by
  simp only [edgePoint, sub_smul, one_smul, smul_sub]
  abel

/-- An edge point is the end vertex plus a multiple of the reversed edge vector. -/
theorem edgePoint_eq_add' (next : ι → ι) (v : ι → E) (a : ι) (s : ℝ) :
    edgePoint next v a s = v (next a) + (1 - s) • (v a - v (next a)) := by
  simp only [edgePoint, sub_smul, one_smul, smul_sub]
  abel

/-- Edge points with parameter in the closed unit interval lie on the closed segment between the
two vertices of the edge. -/
theorem edgePoint_mem_segment (next : ι → ι) (v : ι → E) (a : ι) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    edgePoint next v a s ∈ segment ℝ (v a) (v (next a)) :=
  ⟨1 - s, s, sub_nonneg.2 hs.2, hs.1, sub_add_cancel _ _, rfl⟩

/-- Every point of the closed segment between the two vertices of an edge is an edge point. -/
theorem exists_edgePoint_of_mem_segment (next : ι → ι) (v : ι → E) (a : ι) {x : E}
    (hx : x ∈ segment ℝ (v a) (v (next a))) : ∃ s ∈ Icc (0 : ℝ) 1, edgePoint next v a s = x := by
  obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hx
  refine ⟨q, ⟨hq, (le_add_of_nonneg_left hp).trans_eq hpq⟩, ?_⟩
  have : p = 1 - q := eq_sub_iff_add_eq.2 hpq
  simp [edgePoint, this]

/-- In an embedded configuration no edge is degenerate. -/
theorem IsEmbedded.ne_next {next : ι → ι} {v : ι → E} (h : IsEmbedded next v) (a : ι) :
    v a ≠ v (next a) := by
  intro hv
  have h0 : edgePoint next v a 0 = edgePoint next v a (1 / 2) := by
    simp [edgePoint, ← hv, ← add_smul]
  have := (h a a 0 ⟨le_rfl, zero_lt_one⟩ (1 / 2) ⟨by norm_num, by norm_num⟩ h0).2
  norm_num at this

/-- The three conditions that characterise embedded configurations when the successor map is
injective: no edge is degenerate, two distinct edges that are not consecutive are disjoint, and
two consecutive edges do not fold back onto each other. -/
theorem isEmbedded_iff {next : ι → ι} (hnext : Function.Injective next) (v : ι → E) :
    IsEmbedded next v ↔
      (∀ a, v a ≠ v (next a)) ∧
      (∀ a b, a ≠ b → next a ≠ b → next b ≠ a →
        Disjoint (segment ℝ (v a) (v (next a))) (segment ℝ (v b) (v (next b)))) ∧
      (∀ a, ‖v (next (next a)) - v (next a)‖ • (v a - v (next a)) ≠
        ‖v a - v (next a)‖ • (v (next (next a)) - v (next a))) := by
  constructor
  · intro h
    refine ⟨h.ne_next, ?_, ?_⟩
    · intro a b hab hnab hnba
      rw [Set.disjoint_left]
      intro x hxa hxb
      obtain ⟨s, hs, rfl⟩ := exists_edgePoint_of_mem_segment next v a hxa
      obtain ⟨t, ht, hst⟩ := exists_edgePoint_of_mem_segment next v b hxb
      -- reduce the parameters to the half-open interval
      rcases eq_or_lt_of_le hs.2 with hs1 | hs1
      · rcases eq_or_lt_of_le ht.2 with ht1 | ht1
        · subst hs1 ht1
          rw [edgePoint_one, edgePoint_one, ← edgePoint_zero next v (next a),
            ← edgePoint_zero next v (next b)] at hst
          have := (h (next b) (next a) 0 ⟨le_rfl, zero_lt_one⟩ 0 ⟨le_rfl, zero_lt_one⟩ hst).1
          exact hab (hnext this).symm
        · subst hs1
          rw [edgePoint_one, ← edgePoint_zero next v (next a)] at hst
          have := (h b (next a) t ⟨ht.1, ht1⟩ 0 ⟨le_rfl, zero_lt_one⟩ hst).1
          exact hnab this.symm
      · rcases eq_or_lt_of_le ht.2 with ht1 | ht1
        · subst ht1
          rw [edgePoint_one, ← edgePoint_zero next v (next b)] at hst
          have := (h (next b) a 0 ⟨le_rfl, zero_lt_one⟩ s ⟨hs.1, hs1⟩ hst).1
          exact hnba this
        · exact hab (h b a t ⟨ht.1, ht1⟩ s ⟨hs.1, hs1⟩ hst).1.symm
    · intro a hfold
      have hxy : v a ≠ v (next a) := h.ne_next a
      have hyz : v (next a) ≠ v (next (next a)) := h.ne_next (next a)
      have hx : 0 < ‖v a - v (next a)‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
      have hz : 0 < ‖v (next (next a)) - v (next a)‖ := norm_pos_iff.2 (sub_ne_zero.2 hyz.symm)
      have hab : a ≠ next a := fun hh => hxy (congrArg v hh)
      -- a common point of the two consecutive edges other than the shared vertex
      set lx := ‖v a - v (next a)‖ with hlx
      set lz := ‖v (next (next a)) - v (next a)‖ with hlz
      have hlt1 : lz / (2 * (lx + lz)) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      have hlt2 : lx / (2 * (lx + lz)) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      have key : edgePoint next v a (1 - lz / (2 * (lx + lz))) =
          edgePoint next v (next a) (lx / (2 * (lx + lz))) := by
        rw [edgePoint_eq_add', edgePoint_eq_add]
        congr 1
        have h2 : (2 * (lx + lz)) ≠ 0 := by positivity
        rw [sub_sub_cancel, div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, hfold]
      have := (h a (next a) _ ⟨sub_nonneg.2 hlt1.le, by
        have : 0 < lz / (2 * (lx + lz)) := by positivity
        exact sub_lt_self _ this⟩ _ ⟨by positivity, hlt2⟩ key).1
      exact hab this
  · rintro ⟨h1, h2, h3⟩ a b s hs t ht hst
    by_cases hab : a = b
    · subst hab
      refine ⟨rfl, ?_⟩
      rw [edgePoint_eq_add, edgePoint_eq_add, add_right_inj] at hst
      have : (s - t) • (v (next a) - v a) = 0 := by rw [sub_smul, hst, sub_self]
      rcases smul_eq_zero.1 this with h | h
      · exact sub_eq_zero.1 h
      · exact absurd (sub_eq_zero.1 h).symm (h1 a)
    · exfalso
      by_cases hnab : next a = b
      · subst hnab
        -- consecutive edges `a`, `next a`
        rw [edgePoint_eq_add', edgePoint_eq_add] at hst
        have hst' : (1 - s) • (v a - v (next a)) = t • (v (next (next a)) - v (next a)) :=
          add_left_cancel hst
        have hs' : 0 < 1 - s := sub_pos.2 hs.2
        rcases eq_or_lt_of_le ht.1 with ht0 | ht0
        · rw [← ht0, zero_smul] at hst'
          rcases smul_eq_zero.1 hst' with h | h
          · exact hs'.not_ge h.le
          · exact h1 a (sub_eq_zero.1 h)
        · apply h3 a
          have hn : (1 - s) * ‖v a - v (next a)‖ = t * ‖v (next (next a)) - v (next a)‖ := by
            have := congrArg norm hst'
            rwa [norm_smul, norm_smul, Real.norm_of_nonneg hs'.le, Real.norm_of_nonneg ht0.le]
              at this
          have hz : v (next (next a)) - v (next a) = (t⁻¹ * (1 - s)) • (v a - v (next a)) := by
            rw [mul_smul, hst', smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
          have hnz : ‖v (next (next a)) - v (next a)‖ = t⁻¹ * (1 - s) * ‖v a - v (next a)‖ := by
            rw [mul_assoc, hn, ← mul_assoc, inv_mul_cancel₀ ht0.ne', one_mul]
          rw [hnz, hz, smul_smul, mul_comm]
      · by_cases hnba : next b = a
        · subst hnba
          -- consecutive edges `b`, `next b`
          rw [edgePoint_eq_add, edgePoint_eq_add'] at hst
          have hst' : (1 - t) • (v b - v (next b)) = s • (v (next (next b)) - v (next b)) :=
            (add_left_cancel hst).symm
          have ht' : 0 < 1 - t := sub_pos.2 ht.2
          rcases eq_or_lt_of_le hs.1 with hs0 | hs0
          · rw [← hs0, zero_smul] at hst'
            rcases smul_eq_zero.1 hst' with h | h
            · exact ht'.not_ge h.le
            · exact h1 b (sub_eq_zero.1 h)
          · apply h3 b
            have hn : (1 - t) * ‖v b - v (next b)‖ = s * ‖v (next (next b)) - v (next b)‖ := by
              have := congrArg norm hst'
              rwa [norm_smul, norm_smul, Real.norm_of_nonneg ht'.le, Real.norm_of_nonneg hs0.le]
                at this
            have hz : v (next (next b)) - v (next b) = (s⁻¹ * (1 - t)) • (v b - v (next b)) := by
              rw [mul_smul, hst', smul_smul, inv_mul_cancel₀ hs0.ne', one_smul]
            have hnz : ‖v (next (next b)) - v (next b)‖ =
                s⁻¹ * (1 - t) * ‖v b - v (next b)‖ := by
              rw [mul_assoc, hn, ← mul_assoc, inv_mul_cancel₀ hs0.ne', one_mul]
            rw [hnz, hz, smul_smul, mul_comm]
        · exact Set.disjoint_left.1 (h2 a b hab hnab hnba)
            (edgePoint_mem_segment next v a ⟨hs.1, hs.2.le⟩)
            (hst ▸ edgePoint_mem_segment next v b ⟨ht.1, ht.2.le⟩)

/-- Disjointness of two closed segments is an open condition on their four end points. -/
theorem isOpen_setOf_disjoint_segment :
    IsOpen {p : (E × E) × (E × E) |
      Disjoint (segment ℝ p.1.1 p.1.2) (segment ℝ p.2.1 p.2.2)} := by
  let f : ((E × E) × (E × E)) × (ℝ × ℝ) → E := fun q =>
    ((1 - q.2.1) • q.1.1.1 + q.2.1 • q.1.1.2) - ((1 - q.2.2) • q.1.2.1 + q.2.2 • q.1.2.2)
  have hf : Continuous f := by fun_prop
  have hU : IsOpen {q | f q ≠ 0} := isOpen_ne_fun hf continuous_const
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have key : ∀ p : (E × E) × (E × E),
      Disjoint (segment ℝ p.1.1 p.1.2) (segment ℝ p.2.1 p.2.2) ↔
        ({p} : Set _) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ⊆ {q | f q ≠ 0} := by
    intro p
    rw [Set.disjoint_left, segment_eq_image, segment_eq_image]
    constructor
    · rintro h ⟨p', s, t⟩ ⟨hp', hs, ht⟩
      rw [Set.mem_singleton_iff] at hp'
      subst hp'
      intro h0
      exact h ⟨s, hs, rfl⟩ ⟨t, ht, (sub_eq_zero.1 h0).symm⟩
    · rintro h x ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
      exact h (show (p, s, t) ∈ _ from ⟨rfl, hs, ht⟩) (sub_eq_zero.2 hst.symm)
  rw [isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨u, w, hu, -, hpu, hKw, huw⟩ :=
    generalized_tube_lemma isCompact_singleton hK hU ((key p).1 hp)
  refine Filter.mem_of_superset (hu.mem_nhds (hpu rfl)) fun p' hp' => (key p').2 ?_
  rintro ⟨p'', st⟩ ⟨hp'', hst⟩
  rw [Set.mem_singleton_iff] at hp''
  subst hp''
  exact huw ⟨hp', hKw hst⟩

/-- Embedded configurations form an open set in the space of all configurations. -/
theorem isOpen_setOf_isEmbedded [Finite ι] {next : ι → ι} (hnext : Function.Injective next) :
    IsOpen {v : ι → E | IsEmbedded next v} := by
  have h1 : IsOpen (⋂ a, {v : ι → E | v a ≠ v (next a)}) :=
    isOpen_iInter_of_finite fun a =>
      isOpen_ne_fun (continuous_apply a) (continuous_apply (next a))
  have h2 : IsOpen (⋂ a, ⋂ b, {v : ι → E | a ≠ b → next a ≠ b → next b ≠ a →
      Disjoint (segment ℝ (v a) (v (next a))) (segment ℝ (v b) (v (next b)))}) := by
    refine isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => ?_
    by_cases h : a ≠ b ∧ next a ≠ b ∧ next b ≠ a
    · have hc : Continuous fun v : ι → E => ((v a, v (next a)), (v b, v (next b))) := by fun_prop
      have := (isOpen_setOf_disjoint_segment (E := E)).preimage hc
      convert this using 1
      ext v
      constructor
      · intro hv
        exact hv h.1 h.2.1 h.2.2
      · intro hv _ _ _
        exact hv
    · convert isOpen_univ using 1
      ext v
      constructor
      · intro _
        trivial
      · intro _ h1 h2 h3
        exact absurd ⟨h1, h2, h3⟩ h
  have h3 : IsOpen (⋂ a, {v : ι → E |
      ‖v (next (next a)) - v (next a)‖ • (v a - v (next a)) ≠
        ‖v a - v (next a)‖ • (v (next (next a)) - v (next a))}) :=
    isOpen_iInter_of_finite fun a => isOpen_ne_fun (by fun_prop) (by fun_prop)
  have heq : {v : ι → E | IsEmbedded next v} =
      (⋂ a, {v : ι → E | v a ≠ v (next a)}) ∩
      ((⋂ a, ⋂ b, {v : ι → E | a ≠ b → next a ≠ b → next b ≠ a →
        Disjoint (segment ℝ (v a) (v (next a))) (segment ℝ (v b) (v (next b)))}) ∩
      (⋂ a, {v : ι → E |
        ‖v (next (next a)) - v (next a)‖ • (v a - v (next a)) ≠
          ‖v a - v (next a)‖ • (v (next (next a)) - v (next a))})) := by
    ext v
    constructor
    · intro hv
      obtain ⟨e1, e2, e3⟩ := (isEmbedded_iff hnext v).1 hv
      exact ⟨mem_iInter.2 e1, mem_iInter.2 fun a => mem_iInter.2 fun b => e2 a b, mem_iInter.2 e3⟩
    · rintro ⟨e1, e2, e3⟩
      exact (isEmbedded_iff hnext v).2
        ⟨mem_iInter.1 e1, fun a b => mem_iInter.1 (mem_iInter.1 e2 a) b, mem_iInter.1 e3⟩
  rw [heq]
  exact h1.inter (h2.inter h3)

/-- The reverse of a slide is a slide. -/
theorem Slide.symm [DecidableEq ι] {next : ι → ι} {v w : ι → E} (h : Slide next v w) :
    Slide next w v := by
  obtain ⟨a, p, rfl, hp⟩ := h
  refine ⟨a, v a, by simp, fun τ hτ => ?_⟩
  have := hp (1 - τ) ⟨sub_nonneg.2 hτ.2, sub_le_self _ hτ.1⟩
  simpa [add_comm] using this

/-- Chains of slides can be reversed. -/
theorem SlideChain.symm [DecidableEq ι] {next : ι → ι} {v w : ι → E} (h : SlideChain next v w) :
    SlideChain next w v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head hbc.symm ih

/-- Chains of slides can be concatenated. -/
theorem SlideChain.trans [DecidableEq ι] {next : ι → ι} {u v w : ι → E}
    (h : SlideChain next u v) (h' : SlideChain next v w) : SlideChain next u w :=
  Relation.ReflTransGen.trans h h'

/-- Every configuration is joined to itself by the empty chain of slides. -/
theorem SlideChain.refl [DecidableEq ι] (next : ι → ι) (v : ι → E) : SlideChain next v v :=
  Relation.ReflTransGen.refl

/-- If every configuration whose vertices lie within `ε` of those of `c` is embedded, then any two
such configurations are joined by a chain of slides: move the vertices one after the other along
straight segments. -/
theorem slideChain_of_ball [Finite ι] [DecidableEq ι] {next : ι → ι} {c : ι → E} {ε : ℝ}
    (hball : ∀ v : ι → E, (∀ a, ‖v a - c a‖ ≤ ε) → IsEmbedded next v) {v w : ι → E}
    (hv : ∀ a, ‖v a - c a‖ ≤ ε) (hw : ∀ a, ‖w a - c a‖ ≤ ε) : SlideChain next v w := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ S : Finset ι, SlideChain next v (fun a => if a ∈ S then w a else v a) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using SlideChain.refl next v
    | insert a S ha ih =>
      refine Relation.ReflTransGen.tail ih ⟨a, w a, ?_, fun τ hτ => hball _ fun b => ?_⟩
      · funext b
        by_cases hb : b = a
        · subst hb
          simp
        · simp [Finset.mem_insert, hb]
      · by_cases hb : b = a
        · subst hb
          simp only [Function.update_self, if_neg ha]
          have : (1 - τ) • v b + τ • w b - c b = (1 - τ) • (v b - c b) + τ • (w b - c b) := by
            simp only [smul_sub, sub_smul, one_smul]
            abel
          rw [this]
          calc ‖(1 - τ) • (v b - c b) + τ • (w b - c b)‖
              ≤ ‖(1 - τ) • (v b - c b)‖ + ‖τ • (w b - c b)‖ := norm_add_le _ _
            _ = (1 - τ) * ‖v b - c b‖ + τ * ‖w b - c b‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hτ.2),
                  Real.norm_of_nonneg hτ.1]
            _ ≤ (1 - τ) * ε + τ * ε := by
                gcongr
                · exact sub_nonneg.2 hτ.2
                · exact hv b
                · exact hτ.1
                · exact hw b
            _ = ε := by ring
        · rw [Function.update_of_ne hb]
          split_ifs
          · exact hw b
          · exact hv b
  simpa using key Finset.univ

/-- Around an embedded configuration there is a ball all of whose configurations are embedded
and joined to the centre by a chain of slides. -/
theorem IsEmbedded.exists_ball_slideChain [Finite ι] [DecidableEq ι] {next : ι → ι}
    (hnext : Function.Injective next) {v : ι → E} (hv : IsEmbedded next v) :
    ∃ ε > 0, ∀ w : ι → E, (∀ a, ‖w a - v a‖ ≤ ε) → IsEmbedded next w ∧ SlideChain next v w := by
  have := Fintype.ofFinite ι
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_setOf_isEmbedded (E := E) hnext) v hv
  have hb : ∀ w : ι → E, (∀ a, ‖w a - v a‖ ≤ ε / 2) → IsEmbedded next w := by
    intro w hw
    apply hball
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro a
    rw [dist_eq_norm]
    exact (hw a).trans_lt (half_lt_self hε)
  refine ⟨ε / 2, by positivity, fun w hw => ⟨hb w hw, ?_⟩⟩
  exact slideChain_of_ball hb (fun a => by simp; positivity) hw

/-- The two ends of a continuous path of embedded configurations are joined by a chain of
slides. -/
theorem slideChain_of_path [Finite ι] [DecidableEq ι] {next : ι → ι}
    (hnext : Function.Injective next) {γ : ℝ → ι → E} (hγ : ContinuousOn γ (Icc 0 1))
    (hemb : ∀ u ∈ Icc (0 : ℝ) 1, IsEmbedded next (γ u)) : SlideChain next (γ 0) (γ 1) := by
  have := Fintype.ofFinite ι
  refine isPreconnected_Icc.induction₂ (fun u u' => SlideChain next (γ u) (γ u')) ?_ ?_ ?_
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  · intro u hu
    obtain ⟨ε, hε, hball⟩ := (hemb u hu).exists_ball_slideChain hnext
    have : ∀ᶠ u' in nhdsWithin u (Icc 0 1), γ u' ∈ Metric.ball (γ u) ε :=
      hγ u hu (Metric.ball_mem_nhds _ hε)
    filter_upwards [this] with u' hu'
    refine (hball _ fun a => ?_).2
    rw [Metric.mem_ball, dist_pi_lt_iff hε] at hu'
    rw [← dist_eq_norm]
    exact (hu' a).le
  · intro x y z _ _ _ hxy hyz
    exact hxy.trans hyz
  · intro x y _ _ hxy
    exact hxy.symm

end Reidemeister
