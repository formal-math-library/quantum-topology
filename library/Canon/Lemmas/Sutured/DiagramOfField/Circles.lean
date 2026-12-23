/-
The circles of the saddles on the middle level of a gradient-like field.
-/
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.Sutured.DiagramOfField.Circle
import Canon.Lemmas.Sutured.DiagramOfField.LevelSurface

/-!
# Trajectories from a zero to the middle level

Where the slowed field agrees with the field, the backward trajectories of the field from the
middle level that tend to a zero are orbits of the height flow.  So the points they start from are
the ascending circle, which is a smoothly embedded circle of the level surface.

## Main definitions

* `Sutured.ascendingTrace w f p`: the points of level zero whose backward trajectory tends to `p`.

## Main results

* `Sutured.IsHeightFlow.ascendingTrace_eq`.
* `Sutured.exists_circle_of_immersion`.
* `Sutured.im_conj_velocity_mul_ne_zero_at`: transversality at a crossing from curves through it.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- The interior points of level zero from which a trajectory of `w` runs backwards to `p`. -/
def ascendingTrace (w : ∀ q : M, TangentSpace (𝓡∂ 3) q) (f : M → ℝ) (p : M) : Set M :=
  {q | q ∈ (𝓡∂ 3).interior M ∧ f q = 0 ∧
    ∃ c : ℝ → M, IsMIntegralCurveOn c w (Iic 0) ∧ c 0 = q ∧ Tendsto c atBot (𝓝 p)}

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- For the opposite field and height it consists of the points whose forward trajectory tends to
the zero. -/
theorem mem_ascendingTrace_neg {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {f : M → ℝ} {p q : M} :
    q ∈ ascendingTrace (fun x => -w x) (fun x => -f x) p ↔
      q ∈ (𝓡∂ 3).interior M ∧ f q = 0 ∧
        ∃ c : ℝ → M, IsMIntegralCurveOn c w (Ici 0) ∧ c 0 = q ∧ Tendsto c atTop (𝓝 p) := by
  constructor
  · rintro ⟨hq, hf, c, hc, hc0, hct⟩
    refine ⟨hq, neg_eq_zero.1 hf, c ∘ fun t => t * (-1), ?_, by simpa using hc0,
      hct.comp (by simpa using tendsto_neg_atTop_atBot (G := ℝ))⟩
    intro t ht
    have h1 := (hc.comp_mul (-1)) t (show t * (-1) ∈ Iic (0 : ℝ) by simpa using ht)
    simp only [Pi.smul_apply, neg_one_smul, neg_neg] at h1
    exact h1.mono fun s hs => show s * (-1) ∈ Iic (0 : ℝ) by simpa using hs
  · rintro ⟨hq, hf, c, hc, hc0, hct⟩
    refine ⟨hq, neg_eq_zero.2 hf, c ∘ fun t => t * (-1), ?_, by simpa using hc0,
      hct.comp (by simpa using tendsto_neg_atBot_atTop (G := ℝ))⟩
    intro t ht
    have h1 := (hc.comp_mul (-1)) t (show t * (-1) ∈ Ici (0 : ℝ) by simpa using ht)
    simp only [Pi.smul_apply, neg_one_smul] at h1
    exact h1.mono fun s hs => show s * (-1) ∈ Ici (0 : ℝ) by simpa using hs

variable [T2Space M]

/-- The backward trajectories of `w` from level zero that tend to a point of the band where `w`
is the slowed field are orbits. -/
theorem IsHeightFlow.ascendingTrace_eq {v w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ}
    {Θ : ℝ → M → M} (h : IsHeightFlow v g Θ) {s : ℝ} (hs : 0 ≤ s)
    (hvw : ∀ q, |g q| ≤ s → v q = w q)
    (hmono : ∀ (c : ℝ → M) (t : ℝ), IsMIntegralCurveAt c w t →
      0 ≤ (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g (c t) (w (c t))))
    {p : M} (hp : |g p| ≤ s) :
    ascendingTrace w g p =
      {q | q ∈ (𝓡∂ 3).interior M ∧ g q = 0 ∧ Tendsto (fun t => Θ t q) atBot (𝓝 p)} := by
  have hgc := h.contMDiff_height.continuous
  have hband : ∀ x, g p ≤ g x → g x ≤ 0 → |g x| ≤ s := fun x h1 h2 =>
    abs_le.2 ⟨(abs_le.1 hp).1.trans h1, h2.trans hs⟩
  ext q
  refine and_congr_right fun hq => and_congr_right fun hq0 => ⟨?_, fun ht => ?_⟩
  · rintro ⟨c, hc, hc0, hct⟩
    have hgm : MonotoneOn (fun t => g (c t)) (Iic 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic 0)
        (hgc.comp_continuousOn hc.continuousOn) (f' := fun t =>
          (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g (c t) (w (c t)))) ?_ ?_ <;>
        intro t ht <;> rw [interior_Iic] at ht
      · exact (Manifold.hasDerivAt_comp_of_hasMFDerivAt
          ((h.contMDiff_height (c t)).mdifferentiableAt (by simp))
          (hc.isMIntegralCurveAt (Iic_mem_nhds ht)).hasMFDerivAt).hasDerivWithinAt
      · exact hmono c t (hc.isMIntegralCurveAt (Iic_mem_nhds ht))
    have hlo : ∀ t ≤ 0, g p ≤ g (c t) := fun t ht =>
      le_of_tendsto ((hgc.tendsto p).comp hct)
        ((eventually_le_atBot t).mono fun u hu => hgm (hu.trans ht) ht hu)
    have hhi : ∀ t ≤ 0, g (c t) ≤ 0 := fun t ht =>
      (hgm ht self_mem_Iic ht).trans_eq (by simp only [hc0, hq0])
    refine hct.congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    have hcv : IsMIntegralCurveOn c v (Icc t 0) := fun u hu => by
      rw [hvw _ (hband _ (hlo u hu.2) (hhi u hu.2))]
      exact (hc u hu.2).mono Icc_subset_Iic_self
    have h1 := h.eq_flow_of_Icc hcv (right_mem_Icc.2 ht)
    rw [hc0] at h1
    rw [h1, zero_sub, h.flow_flow_neg]
  · refine ⟨fun t => Θ t q, fun t ht' => ?_, h.map_zero q, ht⟩
    have h1 : g p ≤ g (Θ t q) := (h.monotone_height q).le_of_tendsto ((hgc.tendsto p).comp ht) t
    have h2 : g (Θ t q) ≤ 0 := by
      have := h.monotone_height q (show t ≤ 0 from ht')
      simpa [h.map_zero, hq0] using this
    rw [← hvw _ (hband _ h1 h2)]
    exact (h.isMIntegralCurve q t).hasMFDerivWithinAt

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {ι : S → M}

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] in
/-- An immersed circle without double points in a surface that is smoothly included with smooth
retractions is a smoothly embedded circle of the surface. -/
theorem exists_circle_of_immersion (hιe : Topology.IsEmbedding ι)
    (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ ι)
    (hπ : ∀ z, ∃ π : M → ℂ, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ π (ι z) ∧
      ∀ᶠ x in 𝓝 z, π (ι x) = chartAt ℂ z x)
    {L : Circle → M} (hL : ContMDiff (𝓡 1) (𝓡∂ 3) ∞ L) (hinj : Injective L)
    (hd : ∀ z, Injective (mfderiv (𝓡 1) (𝓡∂ 3) L z)) (hsub : range L ⊆ range ι) :
    ∃ c : Circle → S, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c ∧ ι ∘ c = L := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  choose c hc using fun z => hsub ⟨z, rfl⟩
  have hcomp : ι ∘ c = L := funext hc
  have hcc : Continuous c := by
    rw [hιe.isInducing.continuous_iff, hcomp]; exact hL.continuous
  have hcs : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c := fun z => by
    obtain ⟨π, hπs, hπe⟩ := hπ (c z)
    refine contMDiffAt_iff_target.2 ⟨hcc.continuousAt, ?_⟩
    refine ((hc z ▸ hπs : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ π (L z)).comp z (hL z)).congr_of_eventuallyEq
      ?_
    filter_upwards [hcc.continuousAt.eventually hπe] with x hx
    simp only [comp_apply, mfld_simps, ← hc x, hx]
  refine ⟨c, Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) hcs ?_ fun z => ?_, hcomp⟩
  · intro x y hxy
    exact hinj (by rw [← hc x, ← hc y, hxy])
  · have h1 := mfderiv_comp z ((hι (c z)).mdifferentiableAt (by simp))
      ((hcs z).mdifferentiableAt (by simp))
    rw [hcomp] at h1
    have h2 := hd z
    rw [h1] at h2
    exact Injective.of_comp (f := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι (c z)) h2

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] in
/-- Two circles of the surface cross transversally at a common point, if two curves along their
images that start there with the same velocity have velocity zero. -/
theorem im_conj_velocity_mul_ne_zero_at (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ ι)
    (hdι : ∀ z, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι z)) {A B : Circle → S}
    (hA : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ A)
    (hB : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ B)
    {s t : Circle} (hst : A s = B t)
    (h : ∀ c c' : ℝ → M, range c ⊆ range (ι ∘ A) → range c' ⊆ range (ι ∘ B) →
      MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c 0 → MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c' 0 →
      c 0 = c' 0 → c 0 = ι (A s) →
      (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c 0 (1 : ℝ)) =
        (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c' 0 (1 : ℝ)) →
      (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c' 0 (1 : ℝ)) = 0) :
    ((starRingEnd ℂ) (HeegaardFloer.velocity A s) * HeegaardFloer.velocity B t).im ≠ 0 := by
  intro him
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have hne : ∀ {C : Circle → S}, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ C → ∀ z,
      HeegaardFloer.velocity C z ≠ 0 := fun hC z =>
    (FloerAnalysis.Diag.isCurveFamily_of_isSmoothEmbedding (c := fun _ : Fin 1 => _)
      (fun _ => hC) (fun i j hij => (hij (Subsingleton.elim i j)).elim)).velocity_ne_zero 0 z
  set u := HeegaardFloer.velocity A s
  set v := HeegaardFloer.velocity B t
  set r : ℝ := ((starRingEnd ℂ) u * v).re / Complex.normSq u
  have hn : Complex.normSq u ≠ 0 := by simpa using hne hA s
  have hv : v = r • u := by
    have h2 : (starRingEnd ℂ) u * v = (((starRingEnd ℂ) u * v).re : ℂ) :=
      Complex.ext rfl (by simpa using him)
    have h3 : (Complex.normSq u : ℂ) * v = u * ((starRingEnd ℂ) u * v) := by
      rw [← mul_assoc, Complex.mul_conj]
    rw [h2] at h3
    rw [Complex.real_smul, show (r : ℂ) * u = (Complex.normSq u : ℂ)⁻¹ *
      (u * (((starRingEnd ℂ) u * v).re : ℂ)) by
        simp only [r, Complex.ofReal_div]; ring, ← h3, ← mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hn), one_mul]
  have hAs := hA.contMDiff
  have hBs := hB.contMDiff
  set a : ℝ → S := fun x => A (s * Circle.exp (r * x))
  set b : ℝ → S := fun x => B (t * Circle.exp x)
  have hb := FloerAnalysis.MOV.mdifferentiableAt_angle hBs t 0
  have hr : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => r * x) 0
      (r • ContinuousLinearMap.id ℝ ℝ) :=
    hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id (0 : ℝ)).const_mul r)
  have hA0 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ => A (s * Circle.exp θ)) (r * 0) := by
    rw [mul_zero]; exact FloerAnalysis.MOV.mdifferentiableAt_angle hAs s 0
  have ha : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) a 0 := hA0.comp 0 hr.mdifferentiableAt
  have hae : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) a 0 (1 : ℝ) = v := by
    rw [hv, show u = _ from
      FloerAnalysis.MOV.velocity_eq_mfderiv (FloerAnalysis.MOV.mdifferentiableAt_angle hAs s 0)]
    rw [show a = (fun θ => A (s * Circle.exp θ)) ∘ fun x => r * x from rfl,
      mfderiv_comp 0 hA0 hr.mdifferentiableAt, hr.mfderiv]
    show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ => A (s * Circle.exp θ)) (r * 0) (r * (1 : ℝ)) = _
    rw [mul_zero, show r * (1 : ℝ) = r • (1 : ℝ) from rfl]
    exact (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ => A (s * Circle.exp θ)) 0).map_smul r _
  have hbe : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) b 0 (1 : ℝ) = v :=
    (FloerAnalysis.MOV.velocity_eq_mfderiv hb).symm
  have hιd : ∀ z, MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 3) ι z := fun z =>
    (hι z).mdifferentiableAt (by simp)
  have hab : a 0 = b 0 := by simp [a, b, hst]
  have hchain : ∀ {e : ℝ → S}, MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) e 0 →
      (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (ι ∘ e) 0 (1 : ℝ)) =
        (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι (e 0)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) e 0 (1 : ℝ))) := fun he => by
    rw [mfderiv_comp 0 (hιd _) he]; rfl
  have heq : (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (ι ∘ a) 0 (1 : ℝ)) =
      (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (ι ∘ b) 0 (1 : ℝ)) := by
    rw [hchain ha, hchain hb, hae, hbe, hab]
  have hz := h (ι ∘ a) (ι ∘ b) (by rintro _ ⟨x, rfl⟩; exact ⟨s * Circle.exp (r * x), rfl⟩)
    (by rintro _ ⟨x, rfl⟩; exact ⟨t * Circle.exp x, rfl⟩) ((hιd _).comp 0 ha) ((hιd _).comp 0 hb)
    (congrArg ι hab) (by simp [a]) heq
  rw [hchain hb, hbe] at hz
  exact hne hB t (hdι (b 0) (hz.trans (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι (b 0)).map_zero.symm))

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] in
/-- Two circles of the surface cross transversally at a common point, if two curves along their
images with the same velocity there have velocity zero. -/
theorem im_conj_velocity_mul_ne_zero (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ ι)
    (hdι : ∀ z, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι z)) {A B : Circle → S}
    (hA : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ A)
    (hB : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ B)
    (h : ∀ c c' : ℝ → M, range c ⊆ range (ι ∘ A) → range c' ⊆ range (ι ∘ B) →
      MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c 0 → MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c' 0 →
      c 0 = c' 0 →
      (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c 0 (1 : ℝ)) =
        (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c' 0 (1 : ℝ)) →
      (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c' 0 (1 : ℝ)) = 0)
    {s t : Circle} (hst : A s = B t) :
    ((starRingEnd ℂ) (HeegaardFloer.velocity A s) * HeegaardFloer.velocity B t).im ≠ 0 :=
  im_conj_velocity_mul_ne_zero_at hι hdι hA hB hst fun c c' hc hc' h1 h2 h3 _ =>
    h c c' hc hc' h1 h2 h3

end Sutured
