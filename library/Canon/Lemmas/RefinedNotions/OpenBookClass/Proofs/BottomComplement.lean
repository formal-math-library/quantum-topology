/-
The circles about the tunnels of a book do not separate the surface below the page.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.PageFold

/-!
# The surface of a book below the page

Circles made of arcs over the page and their mirror images, and a meridian beside them, are moved
into general position while the last lower circle and the parallel stay fixed.  If they do not
separate the surface, then they do not separate the part between these two circles below the page.

## Main results

* `FurtherProofs.ContactClass.BookFrame.IsFrame.isPreconnected_bottom_diff_circleSet`: this part
  is connected off the circles.
-/

open Set Filter Function Topology Manifold3 FloerAnalysis FloerAnalysis.Surgery HeegaardFloer Metric
open FarFloer.LensSpace Diag
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass.BookFrame

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} (B : BookFrame S)

/-- **The part between the last lower circle and the parallel stays** where it is when the surface
is moved and these circles are fixed. -/
theorem mem_bottom_iff_of_isotopy {e : unitInterval → B.Surface ≃ₜ B.Surface}
    (he : Continuous fun p : unitInterval × B.Surface => e p.1 p.2) (he0 : ∀ p, e 0 p = p)
    (hfix : ∀ t p, pageAngle ρ (B.inclusion p) = 0 ∨ pageAngle ρ (B.inclusion p) = -B.angle →
      e t p = p) (p : B.Surface) :
    pageAngle ρ (B.inclusion (e 1 p)) ∈ Ioo (-B.angle) 0 ↔
      pageAngle ρ (B.inclusion p) ∈ Ioo (-B.angle) 0 := by
  have hs := B.isUpperBands.angle_mem
  have hπ := Real.pi_pos
  by_cases hp : pageAngle ρ (B.inclusion p) = 0 ∨ pageAngle ρ (B.inclusion p) = -B.angle
  · rw [hfix 1 p hp]
  have hne : ∀ t, ¬(pageAngle ρ (B.inclusion (e t p)) = 0 ∨
      pageAngle ρ (B.inclusion (e t p)) = -B.angle) := fun t ht => hp (by
    rwa [← (e t).injective (hfix t _ ht)])
  have hexp : ∀ q, -ρ (B.inclusion q) = Circle.exp (pageAngle ρ (B.inclusion q)) := fun q =>
    neg_eq_iff_eq_neg.2 (B.angle_eq q)
  have ho : IsOpen {q | pageAngle ρ (B.inclusion q) ∈ Ioo (-B.angle) 0} := by
    refine isOpen_iff_mem_nhds.2 fun q hq => ?_
    have h1 : -ρ (B.inclusion q) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff_arg.2 ⟨(hq.2.trans hπ).ne, hexp q ▸ Circle.coe_ne_zero _⟩
    exact ((Complex.continuousAt_arg h1).comp (f := fun q => -ρ (B.inclusion q))
      B.continuous_angle.neg.continuousAt).preimage_mem_nhds (Ioo_mem_nhds hq.1 hq.2)
  have hc : IsClosed {q | pageAngle ρ (B.inclusion q) ∈ Icc (-B.angle) 0} := by
    have h1 : IsClosed ((fun s => (Circle.exp s : ℂ)) '' Icc (-B.angle) 0) :=
      (isCompact_Icc.image (continuous_subtype_val.comp Circle.exp.continuous)).isClosed
    convert h1.preimage B.continuous_angle.neg using 1
    ext q
    refine ⟨fun h => ⟨_, h, (hexp q).symm⟩, fun ⟨s, hs', h⟩ => ?_⟩
    replace h : (Circle.exp s : ℂ) = -ρ (B.inclusion q) := h
    rwa [mem_ofPred_eq, pageAngle, ← h, Circle.arg_exp (by linarith [hs'.1, hs.2])
      (hs'.2.trans hπ.le)]
  have hγ : Continuous fun t => e t p := he.comp (Continuous.prodMk_left p)
  have hcl : IsClopen {t | pageAngle ρ (B.inclusion (e t p)) ∈ Ioo (-B.angle) 0} := by
    refine ⟨?_, ho.preimage hγ⟩
    convert hc.preimage hγ using 1
    ext t
    refine ⟨fun h => Ioo_subset_Icc_self h, fun h => ⟨lt_of_le_of_ne h.1 fun h' => ?_,
      lt_of_le_of_ne h.2 fun h' => hne t (Or.inl h')⟩⟩
    exact hne t (Or.inr h'.symm)
  rcases isClopen_iff.1 hcl with h | h
  · have h0 : (0 : unitInterval) ∉ {t | pageAngle ρ (B.inclusion (e t p)) ∈ Ioo (-B.angle) 0} :=
      h ▸ notMem_empty _
    have h1 : (1 : unitInterval) ∉ {t | pageAngle ρ (B.inclusion (e t p)) ∈ Ioo (-B.angle) 0} :=
      h ▸ notMem_empty _
    rw [mem_ofPred_eq, he0] at h0
    exact iff_of_false h1 h0
  · have h0 : (0 : unitInterval) ∈ {t | pageAngle ρ (B.inclusion (e t p)) ∈ Ioo (-B.angle) 0} :=
      h ▸ mem_univ _
    have h1 : (1 : unitInterval) ∈ {t | pageAngle ρ (B.inclusion (e t p)) ∈ Ioo (-B.angle) 0} :=
      h ▸ mem_univ _
    rw [mem_ofPred_eq, he0] at h0
    exact iff_of_true h1 h0

/-- **The bottom is connected** off the image of a symmetric set under such a motion. -/
theorem isPreconnected_bottom_diff_image {e : unitInterval → B.Surface ≃ₜ B.Surface}
    (he : Continuous fun p : unitInterval × B.Surface => e p.1 p.2) (he0 : ∀ p, e 0 p = p)
    (hfix : ∀ t p, pageAngle ρ (B.inclusion p) = 0 ∨ pageAngle ρ (B.inclusion p) = -B.angle →
      e t p = p) {Z : Set B.Surface} (hZc : IsClosed Z) (hZ : IsPreconnected (e 1 '' Z)ᶜ)
    (hm : B.IsDoubledSet Z) :
    IsPreconnected ({p | pageAngle ρ (B.inclusion p) ∈ Ioo (-B.angle) 0} \ e 1 '' Z) := by
  have h1 : IsPreconnected Zᶜ := by
    rwa [← (e 1).image_compl, (e 1).isPreconnected_image] at hZ
  convert (B.isPreconnected_bottom_diff hZc h1 hm).image _ (e 1).continuous.continuousOn using 1
  rw [image_sdiff (e 1).injective]
  congr 1
  ext p
  obtain ⟨q, rfl⟩ := (e 1).surjective p
  rw [(e 1).injective.mem_set_image]
  exact B.mem_bottom_iff_of_isotopy he he0 hfix q

variable {B} {F : WindingFrame B.Surface (B.number + 1)}

/-- The parallels of the meridian in its band are the other meridians. -/
theorem IsFrame.exists_mem_parallel_iff (hF : B.IsFrame F) {t : ℝ} (ht : |t| < 1) :
    ∃ a : ℝ, ∀ p, p ∈ range (graphCircle (F.band F.μ) fun _ => t) ↔
      ∃ u : Circle, B.inclusion p = B.tube 0 (a, (u : ℂ)) := by
  obtain ⟨δ, σ, hT⟩ := hF.exists_isTubeFrame
  have hexp : ∀ s, graphCircle (F.band F.μ) (fun _ => t) (Circle.exp s) = F.band F.μ (s, t) :=
    fun s => Manifold.circleDescent_exp ((F.isBand F.μ).periodic_graph fun _ => rfl) s
  have hband : ∀ s, B.inclusion (F.band F.μ (s, t)) =
      rimPoint B.tube (B.place - δ * t, -σ (s, t)) := fun s => by
    rw [hT.level_band (s, t) ht, B.backTube_eq_rimPoint]
  refine ⟨B.place - δ * t, fun p => ⟨?_, fun ⟨u, hu⟩ => ?_⟩⟩
  · rintro ⟨u, rfl⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    exact ⟨-Circle.exp (-σ (s, t)), by rw [hexp, hband, rimPoint]; rfl⟩
  · obtain ⟨θ, hθ⟩ := Circle.exp_surjective (-u)
    have h1 : Continuous fun s => σ (s, t) :=
      hT.contDiff_angle.continuous.comp (Continuous.prodMk_left t)
    obtain ⟨θ', hθ', e⟩ := Circle.periodic_exp.exists_mem_Ico Real.two_pi_pos (-θ) (σ (0, t))
    have h2 := hT.angle_add_two_pi 0 t
    rw [zero_add] at h2
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc Real.two_pi_pos.le h1.continuousOn
      ⟨hθ'.1, hθ'.2.le.trans_eq h2.symm⟩
    refine ⟨Circle.exp s, B.injective_inclusion ?_⟩
    rw [hexp, hband, show σ (s, t) = θ' from hs, hu, rimPoint, Circle.exp_neg, ← e, Circle.exp_neg,
      inv_inv, hθ, Circle.coe_neg, neg_neg]

/-- **The bottom is connected off a family of doubled arcs** in general position. -/
theorem IsFrame.isPreconnected_bottom_diff_circleSet (hF : B.IsFrame F)
    {a : Fin B.number → Circle → B.Surface} (ha : ∀ j, Continuous (a j))
    (ham : ∀ j, ∀ p ∈ range (a j), ∀ q, B.inclusion q = mirror ρ B.turn (B.inclusion p) →
      q ∈ range (a j))
    (hab : ∀ j u, |pageAngle ρ (B.inclusion (a j u))| < π / 2)
    {e : unitInterval → B.Surface ≃ₜ B.Surface}
    (he : Continuous fun p : unitInterval × B.Surface => e p.1 p.2) (he0 : ∀ p, e 0 p = p)
    (hfix : ∀ t, ∀ p ∈ range (F.lower (Fin.last _)) ∪ range F.long, e t p = p)
    {V : Fin (B.number + 1) → Circle → B.Surface}
    (hVe : ∀ j : Fin B.number, range (V j.castSucc) = e 1 '' range (a j))
    (hVl : e 1 '' range (V (Fin.last _)) = range (V (Fin.last _)))
    {t : ℝ} (ht : |t| < 1) (hlast : V (Fin.last B.number) = graphCircle (F.band F.μ) fun _ => t)
    (hV : IsPreconnected (circleSet V)ᶜ) :
    IsPreconnected ({p | pageAngle ρ (B.inclusion p) ∈ Ioo (-B.angle) 0} \ circleSet V) := by
  have := X.t2Space
  have hs := B.isUpperBands.angle_mem
  obtain ⟨c, hc⟩ := hF.exists_mem_parallel_iff ht
  rw [← hlast] at hc
  have hVZ : circleSet V = e 1 '' ((⋃ j, range (a j)) ∪ range (V (Fin.last _))) := by
    rw [image_union, image_iUnion, hVl, circleSet]
    refine subset_antisymm (iUnion_subset fun i => ?_) (union_subset (iUnion_subset fun j => ?_) ?_)
    · induction i using Fin.lastCases with
      | last => exact subset_union_right
      | cast j => exact subset_union_of_subset_left (subset_iUnion_of_subset j (hVe j).le) _
    · exact subset_iUnion_of_subset j.castSucc (hVe j).ge
    · exact subset_iUnion (fun i => range (V i)) _
  have hre : ∀ j, ∀ p ∈ range (a j), (ρ (B.inclusion p)).re < 0 := by
    rintro j _ ⟨u, rfl⟩
    have h1 := (Complex.abs_arg_lt_pi_div_two_iff.1 (hab j u)).resolve_right (by
      rw [B.angle_eq, neg_neg]
      exact Circle.coe_ne_zero _)
    rwa [Complex.neg_re, neg_pos] at h1
  have hl : Continuous (V (Fin.last _)) := by
    rw [hlast]
    exact ((F.isBand F.μ).isSmoothEmbedding_graph contDiff_const (fun _ => rfl)
      fun _ => ht).contMDiff.continuous
  rw [hVZ] at hV ⊢
  refine B.isPreconnected_bottom_diff_image he he0 (fun t p hp => hfix t p ?_)
    ((isClosed_iUnion_of_finite fun j => (isCompact_range (ha j)).isClosed).union
      (isCompact_range hl).isClosed) hV ⟨?_, ?_⟩
  · refine hp.imp (fun h => (hF.mem_last_iff p).2 ?_) fun h => ?_
    · rw [B.angle_eq, h, Circle.exp_zero, Circle.coe_one]
    · obtain ⟨δ, σ, hT⟩ := hF.exists_isTubeFrame
      obtain ⟨x, hx⟩ := B.exists_eq_tube (p := p) (by
        rw [B.angle_eq, h, Complex.neg_re, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
          Real.cos_neg, neg_nonneg]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le hs.1.le (by linarith [hs.2, Real.pi_pos]))
      obtain ⟨u, hu⟩ := hT.level_long.ge ⟨x, rfl⟩
      refine ⟨u, B.injective_inclusion (hu.trans ?_)⟩
      simp only
      rw [hF.s₀_eq, B.backTube_eq_rimPoint, rimPoint, ← h, ← B.angle_eq, ← hx]
  · rintro p (hp | hp) q hq
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hp
      exact Or.inl (mem_iUnion.2 ⟨j, ham j p hj q hq⟩)
    · obtain ⟨u, hu⟩ := (hc p).1 hp
      refine Or.inr ((hc q).2 ⟨Circle.exp (-2 * pageAngle ρ (B.inclusion p)) * u, ?_⟩)
      rw [hq, mirror]
      nth_rw 2 [hu]
      rw [B.isPageTunnels.turn_tube _ _ _ (Circle.norm_coe u).le, Circle.coe_mul]
  · rintro x u v p q hu hv hp hq (hpZ | hpZ)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hpZ
      have h1 := hre j p hj
      rw [hp, B.isPageTunnels.angle_tube _ _ (Circle.coe_ne_zero u), Circle.norm_coe,
        Complex.ofReal_one, div_one] at h1
      exact absurd h1 hu.not_gt
    · obtain ⟨u', hu'⟩ := (hc p).1 hpZ
      obtain ⟨-, -, k, hk⟩ := B.tube.injective (hp.symm.trans hu')
      refine Or.inr ((hc q).2 ⟨v, ?_⟩)
      rw [hq, eq_add_of_sub_eq' hk, B.tube.apply_add_int_mul 0 c k]

end FurtherProofs.ContactClass.BookFrame

end
