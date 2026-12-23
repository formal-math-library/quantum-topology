/-
The family from the hybrid germ at an event of the shadows to the germ of the later time.
-/
import Canon.Lemmas.Skein.Fibred.ClosedPictureFamily
import Canon.Lemmas.Skein.Fibred.ClosedPictureRegular
import Canon.Lemmas.Skein.Fibred.HybridSlope
import Canon.Lemmas.Diagram.EventFreeze
import Canon.Lemmas.Reidemeister.Smooth.GenericIsotopy

/-!
# The hybrid family at an event

* `Skein.Fibred.IsLocalFamily.exists_hybrid_family_of_bump`: the statement below for the slope
  function of a given bump function.
* `Skein.Fibred.IsLocalFamily.exists_hybrid_family`: let a smooth family of band germs move only
  over a disc of the base chart of a fibre chart, with regular shadows of the cores at all times
  of `[a, b]` except one time `c`, at which the shadows are regular away from one point.  For
  times `a' < c < b'` close to `c` the hybrid germ, which is the germ of the time `b'` near the
  point and the germ of the time `a'` away from it, is joined to the germ of the time `b'` by a
  smooth family of band germs which moves only over the disc and has regular shadows at all
  times.

The proof freezes the closed picture of the cores (`Diagram.eventually_freeze`): the frozen
picture is a closed picture of the cores of the hybrid family.
-/

open scoped Manifold ContDiff Topology

open Set Filter

noncomputable section

namespace Skein.Fibred

open Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-- **The hybrid family of a bump.**  Let a smooth family of band germs move only over a disc
of the base chart `e` of a fibre chart, with regular shadows of the cores at all times of
`[a, b]` except one time `c` strictly in between, at which the shadows are regular away from the
point `e.symm x₀`.  Let `ρ > 0` and let `χ` be a smooth function of the plane with values in
`[0, 1]`, equal to `1` on the closed disc of radius `ρ / 2` about `x₀` and to `0` outside the
open disc of radius `ρ`.  Then the slope function `σ` which reads `χ` along the shadows of the
cores at the time `c` in the chart, and vanishes where the shadow is not in the domain of the
chart, is smooth of period `1` with values in `[0, 1]`, and there is `δ > 0` such that for all
times `c - δ < a' < c < b' < c + δ` the germs
`H v i (s, t) = G (a' + (b' - a') (σ i s + v (1 - σ i s))) i (s, t)`, `0 ≤ v ≤ 1`, form a smooth
family of band germs which moves only over the disc and whose cores have regular shadows at all
times.  At `v = 0` this is the hybrid germ, which is the germ of the time `b'` near the point
and the germ of the time `a'` away from it; at `v = 1` it is the germ of the time `b'`. -/
theorem IsLocalFamily.exists_hybrid_family_of_bump [T2Space M] [T2Space F]
    {o : Manifold.Orientation I M} {p : M → F} (hp : IsFibred o p)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : IsFibreChart o p e ψ) {r : ℝ} {n : ℕ}
    {G : ℝ → Fin n → ℝ × ℝ → M} (hG : IsGermFamily I G) (hloc : IsLocalFamily p e r G)
    {a b c : ℝ} (ha : 0 ≤ a) (hac : a < c) (hcb : c < b) (hb : b ≤ 1)
    (hreg : ∀ u ∈ Set.Icc a b, u ≠ c → IsRegularOver o p (fun i s => G u i (s, 0)) Set.univ)
    {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hc : IsRegularOver o p (fun i s => G c i (s, 0)) {e.symm x₀}ᶜ) {ρ : ℝ} (hρ : 0 < ρ)
    {χ : EuclideanSpace ℝ (Fin 2) → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ01 : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) (hχ1 : ∀ x ∈ Metric.closedBall x₀ (ρ / 2), χ x = 1)
    (hχ0 : ∀ x, x ∉ Metric.ball x₀ ρ → χ x = 0) :
    ∃ (σ : Fin n → ℝ → ℝ) (δ : ℝ),
      (∀ i s, p (G c i (s, 0)) ∈ e.source → σ i s = χ (e (p (G c i (s, 0))))) ∧
      (∀ i s, p (G c i (s, 0)) ∉ e.source → σ i s = 0) ∧
      0 < δ ∧ (∀ i, ContDiff ℝ ∞ (σ i)) ∧
      (∀ i s, σ i (s + 1) = σ i s) ∧ (∀ i s, σ i s ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i s, p (G c i (s, 0)) ∈ e.symm '' Metric.closedBall x₀ (ρ / 2) → σ i s = 1) ∧
      (∀ i s, p (G c i (s, 0)) ∉ e.symm '' Metric.ball x₀ ρ → σ i s = 0) ∧
      ∀ a' b' : ℝ, c - δ < a' → a' < c → c < b' → b' < c + δ →
        a ≤ a' ∧ b' ≤ b ∧
        IsGermFamily I
          (fun v i (q : ℝ × ℝ) => G (a' + (b' - a') * (σ i q.1 + v * (1 - σ i q.1))) i q) ∧
        IsLocalFamily p e r
          (fun v i (q : ℝ × ℝ) => G (a' + (b' - a') * (σ i q.1 + v * (1 - σ i q.1))) i q) ∧
        ∀ v ∈ Set.Icc (0 : ℝ) 1, IsRegularOver o p
          (fun i s => G (a' + (b' - a') * (σ i s + v * (1 - σ i s))) i (s, 0)) Set.univ := by
  have hc01 : c ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have ha01 : a ∈ Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
  -- the cores
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ → Fin n → ℝ → M, C = fun u i s => G u i (s, 0) := ⟨_, rfl⟩
  have hC : IsCoreFamily I C := hCdef ▸ hG.isCoreFamily
  have hlocC : IsLocalCoreFamily p e r C := hCdef ▸ hloc.isLocalCoreFamily
  have hCG : ∀ u i s, C u i s = G u i (s, 0) := fun u i s => by rw [hCdef]
  have hregC : ∀ u ∈ Icc a b, u ≠ c → IsRegularOver o p (C u) univ := fun u hu huc => by
    rw [hCdef]
    exact hreg u hu huc
  have hcC : IsRegularOver o p (C c) {e.symm x₀}ᶜ := by
    rw [hCdef]
    exact hc
  -- the slope function
  obtain ⟨σ, w₀, hσχ, hσout, hw₀, hσsm, hσper, hσ01, hσ1, hσ0, hfam⟩ :=
    hψ.exists_slope_of_bump hp hG hc01 hχ hχ01 hχ1 hχ0
  -- the closed picture
  obtain ⟨ρK, hρK⟩ : ∃ ρK : ℝ, ρK = max r (‖x₀‖ + ρ) + 1 := ⟨_, rfl⟩
  have hrρ : r < ρK := by
    have := le_max_left r (‖x₀‖ + ρ)
    linarith
  have hxρ : ‖x₀‖ + ρ < ρK := by
    have := le_max_right r (‖x₀‖ + ρ)
    linarith
  have hrega : IsRegularOver o p (C a) univ := hregC a ⟨le_rfl, by linarith⟩ (ne_of_lt hac)
  obtain ⟨K, hKsm, hKper, hK₁, hK₂, hK₃, hK₄⟩ :=
    hlocC.exists_closedPicture hp hψ hC ha01 (hrega.mono (subset_univ _)) hrρ
  have htarget : ∀ y : EuclideanSpace ℝ (Fin 2), y ∈ e.target := fun y => by
    rw [hψ.target_eq]
    exact mem_univ y
  -- the picture of the time `c` is in general position away from `x₀`
  have hgenc : Reidemeister.IsGenericOn (2 * Real.pi) (K c) fun i => {τ | K c i τ ≠ x₀} := by
    refine (hlocC.isGenericOn_closedPicture hp hψ hC hrρ hK₁ hK₂ hK₃ hK₄ hc01 hcC).mono
      fun i τ hτ heq => hτ ?_
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have heq' : p (C c i (τ / (2 * Real.pi))) = e.symm x₀ := heq
    have hmem : p (C c i (τ / (2 * Real.pi))) ∈ e.symm '' Metric.closedBall 0 ρK := by
      rw [heq']
      refine mem_image_of_mem _ (mem_closedBall_zero_iff.2 ?_)
      linarith
    have h1 := hK₁ c hc01 i _ hmem
    rw [mul_div_cancel₀ τ hpi, heq', e.right_inv (htarget x₀)] at h1
    exact h1
  -- the closed picture lifted to space, frozen at the time `c`
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3),
      L = fun u i t => Reidemeister.Smooth.horizLift (K u i t) := ⟨_, rfl⟩
  have hLsm : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => L q.1 i q.2 := fun i => by
    rw [hLdef]
    exact Reidemeister.Smooth.horizLift.contDiff.comp (hKsm i)
  have hLper : ∀ u i, Function.Periodic (L u i) (2 * Real.pi) := fun u i t => by
    rw [hLdef]
    simp only
    rw [hKper u i t]
  have hvL : ∀ u i t, vertProj (L u i t) = K u i t := fun u i t => by
    rw [hLdef]
    ext j
    fin_cases j <;> simp [vertProj, Reidemeister.Smooth.horizLift]
  have hfreeze := eventually_freeze (F := L) (e := c) (χ := χ) hLsm hLper (x₀ := x₀)
    (ρ := ρ / 2) (half_pos hρ) hχ (fun x hx => hχ1 x (Metric.ball_subset_closedBall hx))
    (by simpa only [hvL] using hgenc)
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.eventually_nhds_iff.1 hfreeze
  -- `σ` reads `χ` along the closed picture of the time `c`
  have hσK : ∀ i s, χ (K c i (2 * Real.pi * s)) = σ i s := by
    intro i s
    by_cases hin : p (C c i s) ∈ e.symm '' Metric.closedBall 0 ρK
    · rw [hK₁ c hc01 i s hin, hCG]
      exact (hσχ i s (hCG c i s ▸ (hψ.mem_symm_image_iff.1 hin).1)).symm
    · have h1 := hK₂ c hc01 i s hin
      have h2 : K c i (2 * Real.pi * s) ∉ Metric.ball x₀ ρ := by
        intro hmem
        rw [Metric.mem_ball, dist_eq_norm] at hmem
        have h3 := norm_sub_norm_le (K c i (2 * Real.pi * s)) x₀
        linarith
      rw [hχ0 _ h2]
      symm
      apply hσ0
      intro hmem
      apply hin
      rw [hCG]
      obtain ⟨y, hy, hye⟩ := hmem
      refine ⟨y, mem_closedBall_zero_iff.2 ?_, hye⟩
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have h3 := norm_sub_norm_le y x₀
      linarith
  have hclosed : IsClosed (e.symm '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) :=
    (hψ.isCompact_symm_image (isCompact_closedBall 0 r)).isClosed
  refine ⟨σ, min (min δ₁ (w₀ / 2)) (min (c - a) (b - c)), hσχ, hσout, ?_, hσsm, hσper, hσ01,
    hσ1, hσ0, fun a' b' ha' ha'c hcb' hb' => ?_⟩
  · exact lt_min (lt_min hδ₁ (half_pos hw₀)) (lt_min (by linarith) (by linarith))
  have hδ1 : min (min δ₁ (w₀ / 2)) (min (c - a) (b - c)) ≤ δ₁ :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : min (min δ₁ (w₀ / 2)) (min (c - a) (b - c)) ≤ w₀ / 2 :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : min (min δ₁ (w₀ / 2)) (min (c - a) (b - c)) ≤ c - a :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hδ4 : min (min δ₁ (w₀ / 2)) (min (c - a) (b - c)) ≤ b - c :=
    (min_le_right _ _).trans (min_le_right _ _)
  generalize min (min δ₁ (w₀ / 2)) (min (c - a) (b - c)) = δ at ha' hb' hδ1 hδ2 hδ3 hδ4
  have haa' : a ≤ a' := by linarith
  have hb'b : b' ≤ b := by linarith
  have ha'0 : 0 ≤ a' := by linarith
  have hb'01 : b' ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  -- the family from the hybrid to the germ of the time `b'`
  obtain ⟨hGfam, hlocfam⟩ := hfam a' (b' - a') ha'0 (by linarith) (by linarith) (by linarith)
  obtain ⟨G', hG'def⟩ : ∃ G' : ℝ → Fin n → ℝ × ℝ → M,
      G' = fun v i q => G (a' + (b' - a') * (σ i q.1 + v * (1 - σ i q.1))) i q := ⟨_, rfl⟩
  have hG'fam : IsGermFamily I G' := hG'def ▸ hGfam
  have hG'loc : IsLocalFamily p e r G' := hG'def ▸ hlocfam r hloc
  have hG'C : ∀ v i s, G' v i (s, 0) = C (a' + (b' - a') * (σ i s + v * (1 - σ i s))) i s :=
    fun v i s => by rw [hG'def, hCdef]
  have htime : ∀ v ∈ Icc (0 : ℝ) 1, ∀ i s,
      a' + (b' - a') * (σ i s + v * (1 - σ i s)) ∈ Icc (0 : ℝ) 1 := by
    intro v hv i s
    obtain ⟨h0, h1⟩ := hσ01 i s
    have h2 : 0 ≤ σ i s + v * (1 - σ i s) := by nlinarith [hv.1, hv.2]
    have h3 : σ i s + v * (1 - σ i s) ≤ 1 := by nlinarith [hv.1, hv.2]
    have h4 : 0 ≤ b' - a' := by linarith
    exact ⟨by nlinarith, by nlinarith [hb'01.2]⟩
  -- the picture of the time `b'` is in general position
  have hregb' : IsRegularOver o p (C b') univ := hregC b' ⟨by linarith, hb'b⟩ (ne_of_gt hcb')
  have hgenb' : Reidemeister.IsGenericOn (2 * Real.pi) (fun i τ => vertProj (L b' i τ))
      fun _ => univ := by
    simp only [hvL]
    exact (hlocC.isGenericOn_closedPicture hp hψ hC hrρ hK₁ hK₂ hK₃ hK₄ hb'01 hregb').mono
      fun i τ _ => mem_univ _
  have hdist : dist ((a', b') : ℝ × ℝ) (c, c) < δ₁ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩)
  have hfr := hδ₁' hdist hgenb'
  -- the frozen picture is the closed picture of the hybrid family
  have hfrz : ∀ v i s, vertProj (freeze L c χ i ((a', b', v), 2 * Real.pi * s)) =
      K (a' + (b' - a') * (σ i s + v * (1 - σ i s))) i (2 * Real.pi * s) := by
    intro v i s
    simp only [freeze, hvL, hσK]
  -- the shadows of the hybrid family are regular
  have hregG' : ∀ v ∈ Icc (0 : ℝ) 1, IsRegularOver o p (fun i s => G' v i (s, 0)) univ := by
    intro v hv
    have hcs : IsCoreSystem I fun i s => G' v i (s, 0) := (hG'fam.2 v hv).isCoreSystem
    have hin : IsRegularOver o p (fun i s => G' v i (s, 0)) (e.symm '' Metric.ball 0 ρK) := by
      refine isRegularOver_of_isGenericOn hp hψ hcs
        (σ := fun i τ => vertProj (freeze L c χ i ((a', b', v), τ))) Metric.isOpen_ball
        (fun i s hs => ?_) ((hfr v hv).mono fun i τ _ => mem_univ _)
      rw [hfrz, hG'C]
      rw [hG'C] at hs
      exact hK₁ _ (htime v hv i s) i s (image_mono Metric.ball_subset_closedBall hs)
    have hout : IsRegularOver o p (fun i s => G' v i (s, 0))
        (e.symm '' Metric.closedBall 0 r)ᶜ := by
      refine (hrega.mono (subset_univ _)).congr_of_eventuallyEq fun i s hs => ?_
      have hcont : Continuous fun s => p (G' v i (s, 0)) := hp.continuous_comp_core hcs i
      filter_upwards [(hclosed.isOpen_compl.preimage hcont).mem_nhds hs] with s' hs'
      have hs'' : p (G' v i (s', 0)) ∉ e.symm '' Metric.closedBall 0 r := hs'
      rw [hG'C] at hs''
      have hst := hlocC.eq_zero_of_notMem (htime v hv i s') hs''
      rw [hG'C, hst _ (htime v hv i s'), hst a ha01]
    refine (hin.union hout).mono fun y _ => ?_
    by_cases hy : y ∈ e.symm '' Metric.closedBall 0 r
    · exact Or.inl (image_mono (Metric.closedBall_subset_ball hrρ) hy)
    · exact Or.inr hy
  refine ⟨haa', hb'b, ?_, ?_, fun v hv => ?_⟩
  · rw [← hG'def]
    exact hG'fam
  · rw [← hG'def]
    exact hG'loc
  · have h1 := hregG' v hv
    rw [hG'def] at h1
    exact h1

/-- **The hybrid family at an event.**  Let a smooth family of band germs move only over a disc
of the base chart `e` of a fibre chart, with regular shadows of the cores at all times of
`[a, b]` except one time `c` strictly in between, at which the shadows are regular away from the
point `e.symm x₀`.  Then for every `ρ > 0` there are a smooth slope function `σ` of period `1`
on the parameter lines, with values in `[0, 1]`, equal to `1` where the shadow of the core at
the time `c` lies within `ρ / 2` of `x₀` in the chart and to `0` where it does not lie within
`ρ`, and `δ > 0` such that for all times `c - δ < a' < c < b' < c + δ` the germs
`H v i (s, t) = G (a' + (b' - a') (σ i s + v (1 - σ i s))) i (s, t)`, `0 ≤ v ≤ 1`, form a smooth
family of band germs which moves only over the disc and whose cores have regular shadows at all
times.  At `v = 0` this is the hybrid germ, which is the germ of the time `b'` near the point
and the germ of the time `a'` away from it; at `v = 1` it is the germ of the time `b'`. -/
theorem IsLocalFamily.exists_hybrid_family [T2Space M] [T2Space F]
    {o : Manifold.Orientation I M} {p : M → F} (hp : IsFibred o p)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : IsFibreChart o p e ψ) {r : ℝ} {n : ℕ}
    {G : ℝ → Fin n → ℝ × ℝ → M} (hG : IsGermFamily I G) (hloc : IsLocalFamily p e r G)
    {a b c : ℝ} (ha : 0 ≤ a) (hac : a < c) (hcb : c < b) (hb : b ≤ 1)
    (hreg : ∀ u ∈ Set.Icc a b, u ≠ c → IsRegularOver o p (fun i s => G u i (s, 0)) Set.univ)
    {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hc : IsRegularOver o p (fun i s => G c i (s, 0)) {e.symm x₀}ᶜ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (σ : Fin n → ℝ → ℝ) (δ : ℝ), 0 < δ ∧ (∀ i, ContDiff ℝ ∞ (σ i)) ∧
      (∀ i s, σ i (s + 1) = σ i s) ∧ (∀ i s, σ i s ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i s, p (G c i (s, 0)) ∈ e.symm '' Metric.closedBall x₀ (ρ / 2) → σ i s = 1) ∧
      (∀ i s, p (G c i (s, 0)) ∉ e.symm '' Metric.ball x₀ ρ → σ i s = 0) ∧
      ∀ a' b' : ℝ, c - δ < a' → a' < c → c < b' → b' < c + δ →
        a ≤ a' ∧ b' ≤ b ∧
        IsGermFamily I
          (fun v i (q : ℝ × ℝ) => G (a' + (b' - a') * (σ i q.1 + v * (1 - σ i q.1))) i q) ∧
        IsLocalFamily p e r
          (fun v i (q : ℝ × ℝ) => G (a' + (b' - a') * (σ i q.1 + v * (1 - σ i q.1))) i q) ∧
        ∀ v ∈ Set.Icc (0 : ℝ) 1, IsRegularOver o p
          (fun i s => G (a' + (b' - a') * (σ i s + v * (1 - σ i s))) i (s, 0)) Set.univ := by
  -- a bump function at `x₀`
  let χ : ContDiffBump x₀ := ⟨ρ / 2, ρ, by positivity, by linarith⟩
  obtain ⟨σ, δ, -, -, h⟩ := hloc.exists_hybrid_family_of_bump hp hψ hG ha hac hcb hb hreg hc hρ
    χ.contDiff (fun x => ⟨χ.nonneg, χ.le_one⟩) (fun x hx => χ.one_of_mem_closedBall hx)
    (fun x hx => χ.zero_of_le_dist (not_lt.1 fun h => hx (Metric.mem_ball.2 h)))
  exact ⟨σ, δ, h⟩

end Skein.Fibred
