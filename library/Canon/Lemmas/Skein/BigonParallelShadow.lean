/-
Shadows of the two parallel arcs of the bigon.
-/
import Canon.Skein.SimpleTangleDiagram
import Canon.Lemmas.Skein.BigonCrossingPosition
import Canon.Lemmas.Skein.BigonArcs

/-!
# Parallel arcs of the bigon as a simple tangle diagram

The shadow of the `∞`-smoothing of the crossing of two arcs of the bigon consists of two disjoint
arcs, each of which joins the two edges.  So it is a simple tangle diagram, and so is each of the
two arcs alone.

## Main statements

* `Skein.Bigon.image_fst_inftyDiagram`: the shadow is the union of the two arcs
  `Skein.Bigon.sideArc (-1)` and `Skein.Bigon.sideArc 1`.
* `Skein.Bigon.isSimpleTangleDiagram_sideArcs`: it and its components are simple.
-/

open scoped Manifold ContDiff
open Set Skein.StripBoundary

noncomputable section

namespace Skein.Bigon

/-- The arc of the strip over the curve `s ↦ (xi s, k · smoothAbs s)`, `-8 ≤ s ≤ 8`. -/
def sideArc (k : ℝ) (t : unitInterval) : Icc (0 : ℝ) 1 × ℝ :=
  (⟨xi (16 * (t : ℝ) - 8), xi_nonneg _, xi_le_one _⟩, k * smoothAbs (16 * (t : ℝ) - 8))

/-- The points of an arc `sideArc k`. -/
theorem mem_range_sideArc {k : ℝ} {z : Icc (0 : ℝ) 1 × ℝ} :
    z ∈ range (sideArc k) ↔
      ∃ s ∈ Icc (-8 : ℝ) 8, (z.1 : ℝ) = xi s ∧ z.2 = k * smoothAbs s := by
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩, rfl, rfl⟩
  · rintro ⟨s, hs, e1, e2⟩
    refine ⟨⟨(s + 8) / 16, by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
    have e : 16 * ((s + 8) / 16) - 8 = s := by ring
    refine Prod.ext (Subtype.ext ?_) ?_
    · change xi (16 * ((s + 8) / 16) - 8) = (z.1 : ℝ)
      rw [e, e1]
    · change k * smoothAbs (16 * ((s + 8) / 16) - 8) = z.2
      rw [e, e2]

/-- Each of these arcs is properly embedded and joins the two edges of the strip. -/
theorem isEmbedding_sideArc (k : ℝ) :
    Topology.IsEmbedding (sideArc k) ∧
      (∀ t, sideArc k t ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) ↔
        t = 0 ∨ t = 1) ∧
      ((sideArc k 0).1 : ℝ) = 0 ∧ ((sideArc k 1).1 : ℝ) = 1 := by
  have hc : Continuous (sideArc k) := by
    have h1 : Continuous fun t : unitInterval => 16 * (t : ℝ) - 8 := by fun_prop
    exact ((contDiff_xi.continuous.comp h1).subtype_mk _).prodMk
      (continuous_const.mul (contDiff_smoothAbs.continuous.comp h1))
  refine ⟨hc.isClosedEmbedding ?_ |>.isEmbedding, fun t => ?_, ?_, ?_⟩
  · intro t t' e
    have := xi_injOn (⟨by linarith [t.2.1], by linarith [t.2.2]⟩)
      (⟨by linarith [t'.2.1], by linarith [t'.2.2]⟩) (congrArg (fun z => (z.1 : ℝ)) e)
    exact Subtype.ext (by linarith)
  · rw [mem_boundary_strip_iff]
    change xi _ = 0 ∨ xi _ = 1 ↔ _
    rw [xi_eq_zero_iff, xi_eq_one_iff]
    refine or_congr ⟨fun h => Subtype.ext ?_, fun h => ?_⟩ ⟨fun h => Subtype.ext ?_, fun h => ?_⟩
    · change (t : ℝ) = 0
      linarith [t.2.1]
    · subst h
      norm_num
    · change (t : ℝ) = 1
      linarith [t.2.2]
    · subst h
      norm_num
  · exact xi_eq_zero_iff.2 (by norm_num)
  · exact xi_eq_one_iff.2 (by norm_num)

/-- An arc between the two edges of the strip is not trivial in any diagram. -/
theorem not_isTrivialArcOf_sideArc (k : ℝ) (D : Set (Icc (0 : ℝ) 1 × ℝ)) :
    ¬ IsTrivialArcOf ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) D (sideArc k) := fun h => by
  obtain ⟨-, hb, h0, h1⟩ := isEmbedding_sideArc k
  obtain ⟨g, -, -, hends, -, x, hx⟩ := h
  have e0 := hx 0
  have e1 := hx 1
  rw [(hends 1).1] at e0
  rw [(hends 1).2] at e1
  exact connectedComponentIn_boundary_ne h0 h1
    ((connectedComponentIn_eq e0).symm.trans (connectedComponentIn_eq e1))

/-- The shadow of the two parallel arcs. -/
theorem image_fst_inftyDiagram (σ : Fin 2 → Bool → ℤˣ) :
    Prod.fst '' (inftyDiagram σ).1.1.1 = range (sideArc (-1)) ∪ range (sideArc 1) := by
  change Prod.fst '' (inftyTangle σ).1.1 = _
  rw [inftyTangle_fst]
  ext z
  simp only [mem_union, mem_range_sideArc, neg_one_mul, one_mul]
  constructor
  · rintro ⟨q, hq | hq, rfl⟩
    · obtain ⟨s, hs, e0, e1, -⟩ := mem_inftyLower.1 hq
      exact Or.inl ⟨s, hs, e0, e1⟩
    · obtain ⟨s, hs, e0, e1, -⟩ := mem_inftyUpper.1 hq
      exact Or.inr ⟨s, hs, e0, e1⟩
  · rintro (⟨s, hs, e0, e1⟩ | ⟨s, hs, e0, e1⟩)
    · exact ⟨(z, -orise s), Or.inl (mem_inftyLower.2 ⟨s, hs, e0, e1, by norm_num⟩), rfl⟩
    · exact ⟨(z, orise s), Or.inr (mem_inftyUpper.2 ⟨s, hs, e0, e1, by norm_num⟩), rfl⟩

/-- The two parallel arcs and each of them alone are simple tangle diagrams. -/
theorem isSimpleTangleDiagram_sideArcs :
    IsSimpleTangleDiagram ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (range (sideArc (-1)) ∪ range (sideArc 1)) ∧
      ∀ x ∈ range (sideArc (-1)) ∪ range (sideArc 1),
        IsSimpleTangleDiagram ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
          (connectedComponentIn (range (sideArc (-1)) ∪ range (sideArc 1)) x) := by
  have hneg : ∀ z ∈ range (sideArc (-1)), z.2 < 0 := by
    intro z hz
    obtain ⟨s, -, -, e⟩ := mem_range_sideArc.1 hz
    linarith [smoothAbs_pos s]
  have hpos : ∀ z ∈ range (sideArc 1), 0 < z.2 := by
    intro z hz
    obtain ⟨s, -, -, e⟩ := mem_range_sideArc.1 hz
    linarith [smoothAbs_pos s]
  have hdisj : Disjoint (range (sideArc (-1))) (range (sideArc 1)) :=
    disjoint_left.2 fun z h h' => (hneg z h).not_gt (hpos z h')
  refine ⟨⟨0, 2, Fin.elim0, ![sideArc (-1), sideArc 1], fun i => i.elim0, ?_,
    fun i => i.elim0, ?_, fun i => i.elim0, ?_⟩, fun x hx => ?_⟩
  · intro j
    fin_cases j <;>
      exact ⟨(isEmbedding_sideArc _).1, (isEmbedding_sideArc _).2.1,
        not_isTrivialArcOf_sideArc _ _⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | exact hdisj | exact hdisj.symm
  · rw [iUnion_of_empty, empty_union]
    ext z
    simp [Fin.exists_fin_two]
  · have hone : ∀ k, IsSimpleTangleDiagram ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (range (sideArc k)) :=
      fun k => ⟨0, 1, Fin.elim0, fun _ => sideArc k, fun i => i.elim0,
        fun _ => ⟨(isEmbedding_sideArc k).1, (isEmbedding_sideArc k).2.1,
          not_isTrivialArcOf_sideArc k _⟩,
        fun i => i.elim0, fun i j hij => absurd (Subsingleton.elim i j) hij, fun i => i.elim0,
        by rw [iUnion_of_empty, empty_union, iUnion_const]⟩
    have hpre : ∀ k, IsPreconnected (range (sideArc k)) := fun k =>
      isPreconnected_range (isEmbedding_sideArc k).1.continuous
    have hsep : ∀ z ∈ range (sideArc (-1)) ∪ range (sideArc 1), z.2 ≠ 0 :=
      fun z hz => hz.elim (fun h => (hneg z h).ne) fun h => (hpos z h).ne'
    have hdiff : ∀ {x y}, x ∈ range (sideArc (-1)) → y ∈ range (sideArc 1) →
        connectedComponentIn (range (sideArc (-1)) ∪ range (sideArc 1)) x ≠
          connectedComponentIn (range (sideArc (-1)) ∪ range (sideArc 1)) y := by
      intro x y hx hy e
      have hx' := mem_connectedComponentIn (show x ∈ range (sideArc (-1)) ∪ range (sideArc 1) from Or.inl hx)
      have hy' := mem_connectedComponentIn (show y ∈ range (sideArc (-1)) ∪ range (sideArc 1) from Or.inr hy)
      rw [← e] at hy'
      obtain ⟨z, hz, e0⟩ := (isPreconnected_connectedComponentIn.image Prod.snd
        continuous_snd.continuousOn).Icc_subset (mem_image_of_mem _ hx') (mem_image_of_mem _ hy')
        (⟨(hneg x hx).le, (hpos y hy).le⟩ : (0 : ℝ) ∈ Icc x.2 y.2)
      exact hsep z (connectedComponentIn_subset _ _ hz) e0
    rcases hx with hx | hx
    · rw [show connectedComponentIn _ x = range (sideArc (-1)) from ?_]
      · exact hone _
      refine Subset.antisymm (fun y hy => ?_)
        ((hpre _).subset_connectedComponentIn hx subset_union_left)
      exact (connectedComponentIn_subset _ _ hy).resolve_right fun h =>
        hdiff hx h (connectedComponentIn_eq hy)
    · rw [show connectedComponentIn _ x = range (sideArc 1) from ?_]
      · exact hone _
      refine Subset.antisymm (fun y hy => ?_)
        ((hpre _).subset_connectedComponentIn hx subset_union_right)
      exact (connectedComponentIn_subset _ _ hy).resolve_left fun h =>
        hdiff h hx (connectedComponentIn_eq hy).symm

end Skein.Bigon
