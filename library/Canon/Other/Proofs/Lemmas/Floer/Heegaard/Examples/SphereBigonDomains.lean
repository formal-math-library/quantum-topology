import Canon.Other.Proofs.Floer.Heegaard.Domain
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Examples.SphereBigon

/-!
# The generators and domains of two great circles with two base points

There are two generators, one at each crossing, and the domains between them without base points
are combinations of the two free lunes.
-/

noncomputable section

open Metric Set Function Module
open scoped Manifold ContDiff

namespace Canon.Floer.Heegaard.Examples

/-- The generator at one of the two crossings. -/
def poleGenerator (s : Bool) : sphereBigon.Generator :=
  ⟨fun _ => pole s, 1, fun _ => ⟨by simp [sphereBigon, pole], by simp [sphereBigon, pole]⟩⟩

theorem poleGenerator_surjective : Surjective poleGenerator := by
  intro x
  obtain ⟨σ, hσ⟩ := x.exists_perm
  have hx : x.point 0 ∈ sphereBigon.crossings :=
    ⟨mem_iUnion.2 ⟨0, (hσ 0).1⟩, mem_iUnion.2 ⟨σ 0, (hσ 0).2⟩⟩
  rw [crossings_sphereBigon] at hx
  obtain ⟨s, hs⟩ := hx
  refine ⟨s, CurveSystem.Generator.ext (funext fun i => ?_)⟩
  rw [Subsingleton.elim i 0]
  exact hs

theorem poleGenerator_injective : Injective poleGenerator := fun _ _ h =>
  pole_injective (congrFun (congrArg CurveSystem.Generator.point h) 0)

theorem indicator_poleGenerator (s t : Bool) :
    (poleGenerator s).indicator (pole t) = if s = t then 1 else 0 := by
  simp [CurveSystem.Generator.indicator, poleGenerator, pole_injective.eq_iff, eq_comm]

theorem isBasepointFreeDomain_sphereBigon_iff (s t : Bool) (φ : sphereBigon.Chain) :
    sphereBigon.IsBasepointFreeDomain roundSphere (poleGenerator s) (poleGenerator t) φ ↔
      φ (luneRegion (true, true)) = 0 ∧ φ (luneRegion (false, false)) = 0 ∧
        φ (luneRegion (false, true)) + φ (luneRegion (true, false)) =
          (if s then 1 else 0) - if t then 1 else 0 := by
  constructor
  · intro h
    have h0 := h.base 0
    have h1 := h.base 1
    have h2 := h.boundary (pole true) (crossings_sphereBigon.symm ▸ mem_range_self true)
    rw [mult_sphereBigon_base] at h0 h1
    rw [alphaVertexBoundary_pole, indicator_poleGenerator, indicator_poleGenerator] at h2
    simp at h0 h1 h2
    refine ⟨h0, h1, ?_⟩
    rw [h0, h1] at h2
    split_ifs at h2 ⊢ <;> linarith
  · rintro ⟨h0, h1, h2⟩
    refine ⟨fun p hp => ?_, fun i => ?_⟩
    · rw [crossings_sphereBigon] at hp
      obtain ⟨u, rfl⟩ := hp
      rw [alphaVertexBoundary_pole, indicator_poleGenerator, indicator_poleGenerator]
      cases u <;> cases s <;> cases t <;> simp [h0, h1] at h2 ⊢ <;> linarith
    · rw [mult_sphereBigon_base]
      fin_cases i <;> simp [h0, h1]

/-- The 2-chain consisting of one lune. -/
def luneChain (s : Bool × Bool) : sphereBigon.Chain := fun R => if regionPair R = s then 1 else 0

theorem luneChain_apply (s t : Bool × Bool) :
    luneChain s (luneRegion t) = if t = s then 1 else 0 := by
  simp [luneChain, regionPair_luneRegion]

theorem luneChain_eq_regionChain (s : Bool × Bool) :
    luneChain s = sphereBigon.regionChain (luneRegion s) := by
  funext R
  obtain ⟨t, rfl⟩ := luneRegion_surjective R
  simp [luneChain_apply, CurveSystem.regionChain, luneRegion_injective.eq_iff]

theorem support_luneChain (s : Bool × Bool) :
    sphereBigon.support (luneChain s) = closedLune s := by
  have : {z | sphereBigon.mult (luneChain s) z ≠ 0} = openLune s := by
    ext z
    by_cases hz : z ∈ sphereBigon.complement
    · rw [mem_ofPred_eq, mult_of_mem_openLune _ (mem_openLune_sidePair hz), luneChain_apply]
      refine ⟨fun h => ?_, fun h => by simp [sidePair_eq_of_mem h]⟩
      have : sidePair z = s := by by_contra h'; simp [h'] at h
      exact this ▸ mem_openLune_sidePair hz
    · simp only [mem_ofPred_eq, CurveSystem.mult, dif_neg hz, ne_eq, not_true_eq_false,
        false_iff]
      exact fun h => hz (openLune_subset_complement s h)
  rw [CurveSystem.support, this, closure_openLune]

theorem pole_notMem_interior (u : Bool) (s : Bool × Bool) :
    pole u ∉ interior (closedLune s) := by
  intro h
  have hc := (poleChart u).continuous_symm
  have h0 : (poleChart u).chart.symm 0 = pole u := (poleChart u).symm_zero
  obtain ⟨q, hq⟩ : ∃ q, (quadrantPair u q).2 ≠ s.2 := by
    cases hb : s.2
    · exact ⟨0, by simp [quadrantPair]⟩
    · exact ⟨2, by simp [quadrantPair]⟩
  have ht : Filter.Tendsto (fun t : ℝ => (poleChart u).chart.symm (t • CurveSystem.quadrant q))
      (nhdsWithin 0 (Ioi 0)) (nhds (pole u)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have := (hc.comp (continuous_id.smul
      (continuous_const (y := CurveSystem.quadrant q)))).tendsto (0 : ℝ)
    simpa [h0, Function.comp_def] using this
  obtain ⟨t, ht', htpos⟩ :=
    ((ht.eventually (isOpen_interior.mem_nhds h)).and self_mem_nhdsWithin).exists
  have htpos : (0 : ℝ) < t := htpos
  have hin : t • CurveSystem.quadrant q ∈ CurveSystem.openQuadrant q := by
    constructor <;> fin_cases q <;> simp [CurveSystem.quadrant, htpos]
  have h1 := (poleChart u).mult_symm_eq_quadrantMult (luneChain (quadrantPair u q)) hin
  rw [quadrantMult_pole, luneChain_apply, if_pos rfl] at h1
  have hmem : (poleChart u).chart.symm (t • CurveSystem.quadrant q) ∈
      openLune (quadrantPair u q) := by
    by_cases hz : (poleChart u).chart.symm (t • CurveSystem.quadrant q) ∈ sphereBigon.complement
    · rw [mult_of_mem_openLune _ (mem_openLune_sidePair hz), luneChain_apply] at h1
      have : sidePair ((poleChart u).chart.symm (t • CurveSystem.quadrant q)) =
          quadrantPair u q := by
        by_contra h'; simp [h'] at h1
      exact this ▸ mem_openLune_sidePair hz
    · simp [CurveSystem.mult, hz] at h1
  have h2 := (interior_subset ht').2
  have h3 := hmem.2
  cases hb : s.2 <;> cases hb' : (quadrantPair u q).2 <;> simp [hb, hb', sign'] at h2 h3 hq <;>
    linarith

end Canon.Floer.Heegaard.Examples
