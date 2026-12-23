/-
Pictures without incidences: two edges meet at most once, the fixed points are finitely many, and
the condition is open.
-/
import Canon.Lemmas.Reidemeister.EventAnalysis
import Canon.Lemmas.Reidemeister.IncidenceStable
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Convex.StrictConvexBetween

/-!
# Pictures without incidences

Consequences of `Reidemeister.IncidenceFree` for a picture `x : ι → ℝ²` whose successor map has no
fixed points and no cycles of length two (as is the case for embedded polygons):

* `Reidemeister.IncidenceFree.injective`: different vertices are different points;
* `Reidemeister.IncidenceFree.pair`: two different edges with a common point either cross
  transversally at an interior point of both, or are consecutive and meet at their common vertex;
* `Reidemeister.IncidenceFree.subsingleton_inter`: two different edges have at most one common
  point;
* `Reidemeister.IncidenceFree.finite_fixedPoint`: the fixed points for a moving vertex are
  finitely many;
* `Reidemeister.isOpen_setOf_incidenceFree`: pictures without incidences form an open set.
-/

open Set Diagram

namespace Reidemeister

variable {ι : Type*}

section Embedded

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In an embedded configuration no vertex is its own successor. -/
theorem IsEmbedded.next_ne {next : ι → ι} {v : ι → E} (h : IsEmbedded next v) (a : ι) :
    next a ≠ a := fun h' => h.ne_next a (by rw [h'])

end Embedded

variable {next : ι → ι} {x : ι → EuclideanSpace ℝ (Fin 2)}

/-- In a picture without incidences a vertex on an edge is an end point of that edge. -/
theorem IncidenceFree.eq_or_eq_of_mem (h : IncidenceFree next x) {c e : ι}
    (hc : x c ∈ segment ℝ (x e) (x (next e))) : c = e ∨ c = next e := by
  by_contra hne
  rw [not_or] at hne
  exact h.1 c e ⟨hne.1, hne.2, hc⟩

/-- In a picture without incidences different vertices are different points. -/
theorem IncidenceFree.injective (h : IncidenceFree next x) (h2 : ∀ a, next (next a) ≠ a) :
    Function.Injective x := by
  intro c c' hcc
  by_contra hne
  have h1 : c' = next c := by
    rcases h.eq_or_eq_of_mem (c := c') (e := c) (hcc ▸ left_mem_segment ℝ _ _) with h' | h'
    · exact absurd h'.symm hne
    · exact h'
  rcases h.eq_or_eq_of_mem (c := c) (e := c') (hcc ▸ left_mem_segment ℝ _ _) with h' | h'
  · exact hne h'
  · exact h2 c (by rw [← h1]; exact h'.symm)

/-- **Two edges of a picture without incidences.**  Two different edges with a common point
either have independent directions and meet at an interior point of both, or are consecutive and
meet at their common vertex. -/
theorem IncidenceFree.pair (h : IncidenceFree next x) (hinj : Function.Injective next)
    (h1 : ∀ a, next a ≠ a) (h2 : ∀ a, next (next a) ≠ a) {b d : ι} (hbd : b ≠ d)
    {p : EuclideanSpace ℝ (Fin 2)} (hpb : p ∈ segment ℝ (x b) (x (next b)))
    (hpd : p ∈ segment ℝ (x d) (x (next d))) :
    (planeDet (x (next b) - x b) (x (next d) - x d) ≠ 0 ∧ p ≠ x b ∧ p ≠ x (next b) ∧ p ≠ x d ∧
        p ≠ x (next d)) ∨
      (d = next b ∧ p = x d) ∨ (b = next d ∧ p = x b) := by
  have hx := h.injective h2
  by_cases e1 : p = x b
  · rw [e1] at hpd
    rcases h.eq_or_eq_of_mem hpd with h' | h'
    · exact absurd h' hbd
    · exact Or.inr (Or.inr ⟨h', e1⟩)
  by_cases e2 : p = x (next b)
  · rw [e2] at hpd
    rcases h.eq_or_eq_of_mem hpd with h' | h'
    · exact Or.inr (Or.inl ⟨h'.symm, by rw [e2, h']⟩)
    · exact absurd (hinj h') hbd
  by_cases e3 : p = x d
  · rw [e3] at hpb
    rcases h.eq_or_eq_of_mem hpb with h' | h'
    · exact absurd h'.symm hbd
    · exact Or.inr (Or.inl ⟨h', e3⟩)
  by_cases e4 : p = x (next d)
  · rw [e4] at hpb
    rcases h.eq_or_eq_of_mem hpb with h' | h'
    · exact Or.inr (Or.inr ⟨h'.symm, by rw [e4, h']⟩)
    · exact absurd (hinj h').symm hbd
  refine Or.inl ⟨?_, e1, e2, e3, e4⟩
  intro hdet
  have hB : x b ≠ x (next b) := fun h' => h1 b (hx h').symm
  have hD : x d ≠ x (next d) := fun h' => h1 d (hx h').symm
  obtain ⟨hD0, hD1⟩ := onLine_of_parallel hdet (onLine_of_mem_segment hpb)
    (onLine_of_mem_segment hpd) hD
  obtain ⟨α, hα⟩ := hD0.exists_param hB
  obtain ⟨β, hβ⟩ := hD1.exists_param hB
  obtain ⟨π₀, hπ⟩ := (onLine_of_mem_segment hpb).exists_param hB
  have hdir : x (next b) - x b ≠ 0 := sub_ne_zero.2 (Ne.symm hB)
  have hB0 : x b = x b + (0 : ℝ) • (x (next b) - x b) := by simp
  have hB1 : x (next b) = x b + (1 : ℝ) • (x (next b) - x b) := by simp
  have hinjp : ∀ s t : ℝ, x b + s • (x (next b) - x b) = x b + t • (x (next b) - x b) → s = t := by
    intro s t hst
    have h' : (s - t) • (x (next b) - x b) = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact add_left_cancel hst
    exact sub_eq_zero.1 ((smul_eq_zero.1 h').resolve_right hdir)
  -- the parameter of `p` is strictly between `0` and `1` and strictly between `α` and `β`
  have hp01 : π₀ ∈ uIcc (0 : ℝ) 1 := (mem_segment_iff_of_param hdir hB0 hB1 hπ).1 hpb
  have hpαβ : π₀ ∈ uIcc α β := (mem_segment_iff_of_param hdir hα hβ hπ).1 hpd
  have n0 : π₀ ≠ 0 := fun h' => e1 (by rw [hπ, h', zero_smul, add_zero])
  have n1 : π₀ ≠ 1 := fun h' => e2 (by rw [hπ, h', one_smul, add_sub_cancel])
  have nα : π₀ ≠ α := fun h' => e3 (by rw [hπ, hα, h'])
  have nβ : π₀ ≠ β := fun h' => e4 (by rw [hπ, hβ, h'])
  -- what the absence of incidences says about the four end points
  have fa : α ∈ Icc (0 : ℝ) 1 → d = next b := by
    intro hmem
    have : x d ∈ segment ℝ (x b) (x (next b)) :=
      (mem_segment_iff_of_param hdir hB0 hB1 hα).2 (by rwa [uIcc_of_le zero_le_one])
    rcases h.eq_or_eq_of_mem this with h' | h'
    · exact absurd h'.symm hbd
    · exact h'
  have fb : β ∈ Icc (0 : ℝ) 1 → b = next d := by
    intro hmem
    have : x (next d) ∈ segment ℝ (x b) (x (next b)) :=
      (mem_segment_iff_of_param hdir hB0 hB1 hβ).2 (by rwa [uIcc_of_le zero_le_one])
    rcases h.eq_or_eq_of_mem this with h' | h'
    · exact h'.symm
    · exact absurd (hinj h').symm hbd
  have fc : (0 : ℝ) ∈ uIcc α β → b = next d := by
    intro hmem
    have : x b ∈ segment ℝ (x d) (x (next d)) :=
      (mem_segment_iff_of_param hdir hα hβ hB0).2 hmem
    rcases h.eq_or_eq_of_mem this with h' | h'
    · exact absurd h' hbd
    · exact h'
  have fd : (1 : ℝ) ∈ uIcc α β → d = next b := by
    intro hmem
    have : x (next b) ∈ segment ℝ (x d) (x (next d)) :=
      (mem_segment_iff_of_param hdir hα hβ hB1).2 hmem
    rcases h.eq_or_eq_of_mem this with h' | h'
    · exact h'.symm
    · exact absurd (hinj h') hbd
  have hA : d = next b → α = 1 := by
    intro h'
    apply hinjp
    rw [← hα, ← hB1, h']
  have hBn : b = next d → β = 0 := by
    intro h'
    apply hinjp
    rw [← hβ, ← hB0, ← h']
  have hAB : d = next b → b = next d → False := by
    intro h' h''
    apply h2 b
    rw [← h', ← h'']
  rw [mem_uIcc] at hp01 hpαβ
  have hp01' : 0 < π₀ ∧ π₀ < 1 := by
    rcases hp01 with h' | h'
    · exact ⟨lt_of_le_of_ne h'.1 (Ne.symm n0), lt_of_le_of_ne h'.2 n1⟩
    · linarith [h'.1, h'.2]
  rcases hpαβ with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · have ha' : α < π₀ := lt_of_le_of_ne ha (Ne.symm nα)
    have hb' : π₀ < β := lt_of_le_of_ne hb nβ
    by_cases c1 : 0 ≤ α
    · have := hA (fa ⟨c1, ha'.le.trans hp01'.2.le⟩)
      exact hp01'.2.not_ge (this.ge.trans ha'.le)
    · by_cases c2 : β ≤ 1
      · have := hBn (fb ⟨hp01'.1.le.trans hb'.le, c2⟩)
        exact hp01'.1.not_ge (hb'.le.trans this.le)
      · exact hAB (fd (mem_uIcc.2 (Or.inl ⟨by linarith, (not_le.1 c2).le⟩)))
          (fc (mem_uIcc.2 (Or.inl ⟨(not_le.1 c1).le, by linarith⟩)))
  · have ha' : π₀ < α := lt_of_le_of_ne ha nα
    have hb' : β < π₀ := lt_of_le_of_ne hb (Ne.symm nβ)
    by_cases c1 : 0 ≤ β
    · have hb0 := fb ⟨c1, hb'.le.trans hp01'.2.le⟩
      by_cases c2 : α ≤ 1
      · exact hAB (fa ⟨hp01'.1.le.trans ha'.le, c2⟩) hb0
      · exact hAB (fd (mem_uIcc.2 (Or.inr ⟨hb'.le.trans hp01'.2.le, (not_le.1 c2).le⟩))) hb0
    · have hb0 := fc (mem_uIcc.2 (Or.inr ⟨(not_le.1 c1).le, hp01'.1.le.trans ha'.le⟩))
      by_cases c2 : α ≤ 1
      · exact hAB (fa ⟨hp01'.1.le.trans ha'.le, c2⟩) hb0
      · exact hAB (fd (mem_uIcc.2 (Or.inr ⟨by linarith, (not_le.1 c2).le⟩))) hb0

/-- Two different edges of a picture without incidences have at most one common point. -/
theorem IncidenceFree.subsingleton_inter (h : IncidenceFree next x)
    (hinj : Function.Injective next) (h1 : ∀ a, next a ≠ a) (h2 : ∀ a, next (next a) ≠ a)
    {b d : ι} (hbd : b ≠ d) :
    (segment ℝ (x b) (x (next b)) ∩ segment ℝ (x d) (x (next d))).Subsingleton := by
  rintro p ⟨hpb, hpd⟩ p' ⟨hpb', hpd'⟩
  by_contra hne
  have hx := h.injective h2
  have hB : x b ≠ x (next b) := fun h' => h1 b (hx h').symm
  have hD : x d ≠ x (next d) := fun h' => h1 d (hx h').symm
  have a1 : OnLine p p' (x b) :=
    OnLine.mono hB (onLine_of_mem_segment hpb) (onLine_of_mem_segment hpb') (onLine_left _ _)
  have a2 : OnLine p p' (x (next b)) :=
    OnLine.mono hB (onLine_of_mem_segment hpb) (onLine_of_mem_segment hpb') (onLine_right _ _)
  have a3 : OnLine p p' (x d) :=
    OnLine.mono hD (onLine_of_mem_segment hpd) (onLine_of_mem_segment hpd') (onLine_left _ _)
  have a4 : OnLine p p' (x (next d)) :=
    OnLine.mono hD (onLine_of_mem_segment hpd) (onLine_of_mem_segment hpd') (onLine_right _ _)
  have hdet : planeDet (x (next b) - x b) (x (next d) - x d) = 0 :=
    planeDet_sub_eq_zero_of_onLine hne a1 a2 a3 a4
  rcases h.pair hinj h1 h2 hbd hpb hpd with ⟨hd', -⟩ | ⟨e, hp⟩ | ⟨e, hp⟩
  · exact hd' hdet
  · rcases h.pair hinj h1 h2 hbd hpb' hpd' with ⟨hd', -⟩ | ⟨e', hp'⟩ | ⟨e', hp'⟩
    · exact hd' hdet
    · exact hne (hp.trans hp'.symm)
    · exact h2 b (by rw [← e, ← e'])
  · rcases h.pair hinj h1 h2 hbd hpb' hpd' with ⟨hd', -⟩ | ⟨e', hp'⟩ | ⟨e', hp'⟩
    · exact hd' hdet
    · exact h2 b (by rw [← e', ← e])
    · exact hne (hp.trans hp'.symm)

/-- In a picture without incidences the fixed points for a moving vertex are finitely many. -/
theorem IncidenceFree.finite_fixedPoint [Finite ι] (h : IncidenceFree next x)
    (hinj : Function.Injective next) (h1 : ∀ a, next a ≠ a) (h2 : ∀ a, next (next a) ≠ a)
    (m : ι) : {p | FixedPoint next x m p}.Finite := by
  have hsub : {p | FixedPoint next x m p} ⊆ range x ∪ ⋃ b, ⋃ d, ⋃ (_ : b ≠ d),
      segment ℝ (x b) (x (next b)) ∩ segment ℝ (x d) (x (next d)) := by
    rintro p (⟨c, -, rfl⟩ | ⟨b, d, hbd, -, -, hpb, hpd⟩)
    · exact Or.inl (mem_range_self c)
    · exact Or.inr (mem_iUnion.2 ⟨b, mem_iUnion.2 ⟨d, mem_iUnion.2 ⟨hbd, hpb, hpd⟩⟩⟩)
  refine ((finite_range x).union (finite_iUnion fun b => finite_iUnion fun d =>
    finite_iUnion fun hbd => (h.subsingleton_inter hinj h1 h2 hbd).finite)).subset hsub

/-- The condition that a point lies on the segment between two others is closed. -/
theorem isClosed_setOf_mem_segment {X : Type*} [TopologicalSpace X]
    {f g k : X → EuclideanSpace ℝ (Fin 2)} (hf : Continuous f) (hg : Continuous g)
    (hk : Continuous k) : IsClosed {q | f q ∈ segment ℝ (g q) (k q)} := by
  have e : {q | f q ∈ segment ℝ (g q) (k q)} =
      {q | dist (g q) (f q) + dist (f q) (k q) = dist (g q) (k q)} := by
    ext q
    simp only [mem_ofPred_eq]
    rw [mem_segment_iff_wbtw, dist_add_dist_eq_iff]
  rw [e]
  exact isClosed_eq ((hg.dist hf).add (hf.dist hk)) (hg.dist hk)

/-- Pictures without incidences form an open set in the space of all pictures. -/
theorem isOpen_setOf_incidenceFree [Finite ι] (next : ι → ι) :
    IsOpen {x : ι → EuclideanSpace ℝ (Fin 2) | IncidenceFree next x} := by
  have hV : ∀ c e, IsClosed {x : ι → EuclideanSpace ℝ (Fin 2) | VertexOnEdge next x c e} := by
    intro c e
    by_cases hce : c ≠ e ∧ c ≠ next e
    · have : {x : ι → EuclideanSpace ℝ (Fin 2) | VertexOnEdge next x c e} =
          {x | x c ∈ segment ℝ (x e) (x (next e))} := by
        ext x
        exact ⟨fun h => h.2.2, fun h => ⟨hce.1, hce.2, h⟩⟩
      rw [this]
      exact isClosed_setOf_mem_segment (continuous_apply c) (continuous_apply e)
        (continuous_apply (next e))
    · have : {x : ι → EuclideanSpace ℝ (Fin 2) | VertexOnEdge next x c e} = ∅ := by
        ext x
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun h => hce ⟨h.1, h.2.1⟩
      rw [this]
      exact isClosed_empty
  have hT : ∀ a b d, IsClosed {x : ι → EuclideanSpace ℝ (Fin 2) | TriplePoint next x a b d} := by
    intro a b d
    by_cases habd : a ≠ b ∧ a ≠ d ∧ b ≠ d
    · let C : Set ((ι → EuclideanSpace ℝ (Fin 2)) × Icc (0 : ℝ) 1) :=
        {q | edgePoint next q.1 a q.2 ∈ segment ℝ (q.1 b) (q.1 (next b))} ∩
          {q | edgePoint next q.1 a q.2 ∈ segment ℝ (q.1 d) (q.1 (next d))}
      have hep : Continuous fun q : (ι → EuclideanSpace ℝ (Fin 2)) × Icc (0 : ℝ) 1 =>
          edgePoint next q.1 a q.2 := by
        unfold edgePoint
        fun_prop
      have hC : IsClosed C :=
        (isClosed_setOf_mem_segment hep ((continuous_apply b).comp continuous_fst)
          ((continuous_apply (next b)).comp continuous_fst)).inter
        (isClosed_setOf_mem_segment hep ((continuous_apply d).comp continuous_fst)
          ((continuous_apply (next d)).comp continuous_fst))
      have : {x : ι → EuclideanSpace ℝ (Fin 2) | TriplePoint next x a b d} = Prod.fst '' C := by
        ext x
        constructor
        · rintro ⟨-, -, -, p, hpa, hpb, hpd⟩
          obtain ⟨s, hs, rfl⟩ := exists_edgePoint_of_mem_segment next x a hpa
          exact ⟨(x, ⟨s, hs⟩), ⟨hpb, hpd⟩, rfl⟩
        · rintro ⟨⟨x', s⟩, ⟨hpb, hpd⟩, rfl⟩
          exact ⟨habd.1, habd.2.1, habd.2.2, _, edgePoint_mem_segment next x' a s.2, hpb, hpd⟩
      rw [this]
      exact isClosedMap_fst_of_compactSpace C hC
    · have : {x : ι → EuclideanSpace ℝ (Fin 2) | TriplePoint next x a b d} = ∅ := by
        ext x
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun h => habd ⟨h.1, h.2.1, h.2.2.1⟩
      rw [this]
      exact isClosed_empty
  have hcl : IsClosed ((⋃ c, ⋃ e, {x : ι → EuclideanSpace ℝ (Fin 2) | VertexOnEdge next x c e}) ∪
      ⋃ a, ⋃ b, ⋃ d, {x : ι → EuclideanSpace ℝ (Fin 2) | TriplePoint next x a b d}) :=
    (isClosed_iUnion_of_finite fun c => isClosed_iUnion_of_finite fun e => hV c e).union
      (isClosed_iUnion_of_finite fun a => isClosed_iUnion_of_finite fun b =>
        isClosed_iUnion_of_finite fun d => hT a b d)
  have e : {x : ι → EuclideanSpace ℝ (Fin 2) | IncidenceFree next x} =
      ((⋃ c, ⋃ e, {x : ι → EuclideanSpace ℝ (Fin 2) | VertexOnEdge next x c e}) ∪
        ⋃ a, ⋃ b, ⋃ d, {x : ι → EuclideanSpace ℝ (Fin 2) | TriplePoint next x a b d})ᶜ := by
    ext x
    simp only [mem_ofPred_eq, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists,
      IncidenceFree]
  rw [e]
  exact hcl.isOpen_compl

end Reidemeister
