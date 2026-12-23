/-
A winding frame about the meridian of a triple in subordinate position.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Slide.Proofs.PeriodicDiscs
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.Isotopy
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.FrameExists
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.Realisation
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.ThetaAdmissible

/-!
# Winding frames about the meridian

In a triple of the turned two-handle the framing meets the meridian once, and the other circles of
the last two families are small translates of each other.  If a periodic domain of the first two
families jumps by one across the framing and spans all others, these families have a winding frame
with one direction, about the meridian.

## Main definition

* `RefinedNotions.OpenBookClass.IsFramingDomain`: the periodic domain of the framing.

## Main results

* `RefinedNotions.OpenBookClass.exists_isotopy_family`: translates of a core.
* `RefinedNotions.OpenBookClass.exists_windFrame_turned`: the frame.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerTheory.TorsionNonvanishing
open FloerTheory.AbsoluteGrading (exists_ambientIsotopy_translate isPointedTriple_of_isDiagramFamily)
open FloerAnalysis.Surgery (graphCircle)

noncomputable section

namespace RefinedNotions.OpenBookClass

section Translate

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {d k : ℕ}
  {F : WindFrame X d k}

/-- **Small translates of a core** that is not wound are isotopic to it. -/
theorem exists_isotopy_family {n : ℤ} {g : Fin d → ℝ → ℝ} (hg : F.IsSmallTranslate n g)
    (A : Finset (Fin k)) {l : Fin d} (hl : l ∉ range F.idx) :
    ∃ f : X ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ X, Manifold.IsSmoothlyIsotopicRefl f ∧
      f '' range (F.core l) = range (F.family A n g l) := by
  have := F.isOfType.compactSpace
  have := F.isOfType.t2Space
  have hc := F.isAttachingFamily_core.1
  have hband : F.windBand A n l = F.band l := F.windBand_of_notMem_range A n hl
  have h0 : (fun u => graphCircle (F.band l) (fun s => ((0 : unitInterval) : ℝ) * g l s) u) =
      F.core l := by
    simp only [Icc.coe_zero, zero_mul]
    rfl
  have h1 : (fun u => graphCircle (F.band l) (fun s => ((1 : unitInterval) : ℝ) * g l s) u) =
      F.family A n g l := by
    simp only [Icc.coe_one, one_mul, WindFrame.family, hband]
  obtain ⟨L, -, -, I, hI⟩ := FloerTheory.AbsoluteGrading.exists_ambientIsotopy_of_homotopic
    (W := {F.z}) isClosed_singleton (singleton_nonempty _) (hc.1 l)
    (F.isSmoothEmbedding_family A n (hg.contDiff l) (hg.periodic l) (hg.abs_lt l))
    (FloerTheory.AbsoluteGrading.isPreconnected_compl_range hc l)
    (F := fun p => graphCircle (F.band l) (fun s => (p.1 : ℝ) * g l s) p.2)
    ((WindFrame.continuous_graphCircle_mul (F.isBand_band l) (hg.contDiff l).continuous
      (hg.periodic l)).comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    (h0 ▸ (hc.1 l).isEmbedding.injective)
    (h1 ▸ (hg.isCurveFamily A).injective l) (congrArg range h0) (congrArg range h1)
    (fun p hp => by
      obtain ⟨s, hs⟩ := Circle.exp_surjective p.2
      have hlt : |(p.1 : ℝ) * g l s| < 1 := by
        rw [abs_mul, abs_of_nonneg p.1.2.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) p.1.2.2).trans_lt (hg.abs_lt l s)
      refine F.z_notMem_band l (s, (p.1 : ℝ) * g l s) hlt ?_
      rw [← mem_singleton_iff.1 hp, ← hs, graphCircle, Manifold.circleDescent_exp
        ((F.isBand_band l).periodic_graph (h := fun x => (p.1 : ℝ) * g l x) fun x =>
          congrArg ((p.1 : ℝ) * ·) (hg.periodic l x))])
  exact ⟨I.map 1, Manifold.IsSmoothlyIsotopicRefl.of_family I.contMDiff_map I.map_zero
    fun _ => rfl, hI⟩

end Translate

/-- The *domain of the framing* of a triple in subordinate position: the periodic domain `P` of the
first two families jumps by one across the circle that meets the meridian once, and spans all
others. -/
structure IsFramingDomain (D : MultiDiagram 3) (m : Fin D.k) (P : D.Surface → ℤ) : Prop where
  /-- It is a periodic domain. -/
  isPeriodicDomain : IsPeriodicDomain univ (circleSet (D.curve 0)) (circleSet (D.curve 1)) {D.w m} P
  /-- It jumps by one across the framing. -/
  exists_hasJump : ∃ i j, (range (D.curve 2 i) ∩ range (D.curve 1 j)).ncard = 1 ∧ ∀ θ,
    D.curve 1 j (Circle.exp θ) ∉ circleSet (D.curve 0) → HasJump P (D.curve 1 j) θ 1
  /-- It spans all periodic domains. -/
  exists_eq_mul : ∀ f : D.Surface → ℤ,
    IsPeriodicDomain univ (circleSet (D.curve 0)) (circleSet (D.curve 1)) {D.w m} f →
      ∃ c : ℤ, ∀ x ∉ circleSet (D.curve 0) ∪ circleSet (D.curve 1), f x = c * P x

/-- **A frame about the meridian** of a triple in subordinate position: if one periodic domain,
which jumps by one across the framing, spans those of the first two families, then these families
have a frame whose dual circles are isotopic to the meridian. -/
theorem exists_windFrame_turned {D : MultiDiagram 3} (hk : D.k = 1) {m : Fin D.k}
    (hs : HasSubordinatePosition (D.curve 2) (D.curve 1) (D.w m) 1) {P : D.Surface → ℤ}
    (hP : IsFramingDomain D m P) :
    ∃ (F : WindFrame D.Surface D.d 1) (σ : Equiv.Perm (Fin D.d)), F.lower = D.curve 0 ∧
      F.z = D.w m ∧ (∀ j, range (F.core j) = range (D.curve 1 j)) ∧
      ∀ A : Finset (Fin 1), 0 ∉ A → ∀ (n : ℤ) (g : Fin D.d → ℝ → ℝ), F.IsSmallTranslate n g →
        g (F.idx 0) = 0 → ∀ i, ∃ f : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface,
          Manifold.IsSmoothlyIsotopicRefl f ∧
            f '' range (D.curve 2 i) = range (F.family A n g (σ i)) := by
  have hfam : ∀ l, Isotopy.IsDiagramFamily (D.pair 0 1 (by decide)) (D.curve l) := fun l =>
    ⟨D.curve_isSmoothEmbedding l, D.curve_disjoint l, fun k => D.w_notMem k l, D.component l⟩
  obtain ⟨hS, ha, hc, hb, -, hab, hcb, h3⟩ := isPointedTriple_of_isDiagramFamily
    (D := D.pair 0 1 (by decide)) hk m (hfam 0) (hfam 2) (hfam 1)
    (D.transverse 0 2 (by decide)) (D.transverse 0 1 (by decide)) (D.transverse 2 1 (by decide))
    (D.no_triple_point 0 2 1 (by decide) (by decide) (by decide))
  obtain ⟨σ, L, hL, hdis, hone, htwo⟩ := exists_ambientIsotopy_translate hc hb hs
  obtain ⟨l₀, rfl⟩ := Finset.card_eq_one.1 hL
  have h1 := hone l₀ (Finset.mem_singleton_self l₀)
  obtain ⟨i, j, hij, hjump⟩ := hP.exists_hasJump
  obtain rfl : j = σ i := by_contra fun h => by
    rw [(hdis i j h).inter_eq, ncard_empty] at hij
    exact zero_ne_one hij
  obtain rfl : l₀ = i := by_contra fun h => by
    rw [(htwo i (Finset.notMem_singleton.2 (Ne.symm h))).1] at hij
    exact absurd hij (by norm_num)
  let idx : Fin 1 ↪ Fin D.d := ⟨fun _ => σ l₀, injective_of_subsingleton _⟩
  have hidx {j : Fin D.d} (hj : j ∉ range idx) : j ≠ σ l₀ := fun h => hj ⟨0, h.symm⟩
  have hμz : D.w m ∉ circleSet fun _ : Fin 1 => D.curve 2 l₀ := fun h =>
    D.w_notMem m 2 (mem_iUnion.2 ⟨l₀, (mem_iUnion.1 h).elim fun _ => id⟩)
  obtain ⟨F, hFl, hFz, hFi, hFc, -, hFd⟩ := exists_windFrame_of_dual hS ha hb hab idx
    (P := fun _ => P) (fun _ => hP.isPeriodicDomain) (fun p q θ hθ => by
      rw [if_pos (Subsingleton.elim p q)]
      exact hjump θ hθ)
    (fun f hf => (hP.exists_eq_mul f hf).imp' (fun c _ => c) fun c hc x hx => by
      rw [Fin.sum_univ_one]
      exact hc x hx)
    (μ := fun _ => D.curve 2 l₀) (fun _ => D.curve_isSmoothEmbedding 2 l₀)
    (Subsingleton.pairwise) ⟨fun i j hij => absurd (Subsingleton.elim i j) hij,
      fun _ => (ncard_eq_one.1 h1).imp fun p hp => by
        rw [inter_comm] at hp
        exact hp, fun i j s t e =>
          FloerTheory.GradingAgreement.isTransversePair_comm hcb _ _ s t e⟩
    (fun i j hj => (hdis l₀ j (hidx hj)).symm) hμz
    (disjoint_left.2 fun x hx h => (h3.le ⟨⟨hx.1, iUnion_subset
      (fun _ => subset_iUnion (fun c => range (D.curve 2 c)) l₀) h⟩, hx.2⟩).elim) ha.2.2.2
    hb.2.2.2 hμz
  refine ⟨F, σ, hFl, hFz, hFc, fun A hA n g hg hg0 i => ?_⟩
  have hidx0 : F.idx 0 = σ l₀ := by rw [hFi]; rfl
  rcases eq_or_ne i l₀ with rfl | hi
  · obtain ⟨f, hf, hfr⟩ := hFd 0 (-3 / 4) (by norm_num)
    refine ⟨f, hf, hfr.trans ?_⟩
    rw [← hidx0, ← Circle.exp_surjective.range_comp]
    refine congrArg range (funext fun s => ?_)
    rw [comp_apply, F.family_exp A n (hg.periodic _), F.windBand_of_notMem n hA, hg0,
      WindFrame.nearBand, subBand]
    simp
  · obtain ⟨-, L', -, -, -, -, I, hI⟩ := htwo i (Finset.notMem_singleton.2 hi)
    obtain ⟨f, hf, hfr⟩ := exists_isotopy_family hg A (l := σ i) fun ⟨q, hq⟩ => hi (σ.injective (by
      rw [← hq, Subsingleton.elim q 0, hidx0]))
    refine ⟨(I.map 1).trans f, .trans (.of_family I.contMDiff_map I.map_zero fun _ => rfl) hf, ?_⟩
    rw [← hfr, hFc, ← hI, image_image]
    rfl

end RefinedNotions.OpenBookClass

end
