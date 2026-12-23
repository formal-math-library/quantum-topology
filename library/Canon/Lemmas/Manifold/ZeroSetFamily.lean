/-
Supported families of diffeomorphisms along homotopies of functions.
-/
import Canon.Lemmas.Analysis.BoundedFlow
import Canon.Lemmas.Analysis.DiracSystem.OpenSet
import Canon.Lemmas.Manifold.SupportedFamily
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Moving zero sets

Let `G t` be a smooth homotopy of functions on a finite-dimensional space whose zero sets stay
still away from a compact subset `C` of an open set `O`, and let one field cross them in `C`.
Then a family of diffeomorphisms supported in `O` carries the zero set of `G 0` onto that of
`G t` at every time of the unit interval.  The zero sets need not be compact.

## Main results

* `Manifold.exists_isSupportedFamily_zeroSet`: the family.
-/

open Set Filter Topology
open scoped ContDiff NNReal

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Moving zero sets by a supported family.** -/
theorem exists_isSupportedFamily_zeroSet {G : ℝ → E → ℝ}
    (hG : ContDiff ℝ ∞ fun p : ℝ × E => G p.1 p.2) {O C : Set E} (hO : IsOpen O)
    (hC : IsCompact C) (hCO : C ⊆ O)
    (hfix : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, G t x = 0 → x ∈ C ∨ ∀ s, G s x = 0)
    {v : E → E} (hv : ContDiff ℝ ∞ v)
    (htr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ C, G t x = 0 → fderiv ℝ (G t) x (v x) ≠ 0) :
    ∃ Θ, IsSupportedFamily O Θ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, G t (Θ t x) = 0 ↔ G 0 x = 0 := by
  set g : ℝ × E → ℝ := fun p => G p.1 p.2 with hg
  have hgd : ∀ p, DifferentiableAt ℝ g p := fun p => hG.contDiffAt.differentiableAt (by simp)
  have hslice : ∀ t x, fderiv ℝ g (t, x) (0, v x) = fderiv ℝ (G t) x (v x) := fun t x => by
    have h := ((hgd (t, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)).fderiv
    exact (DFunLike.congr_fun h (v x)).symm
  have hdg : ContDiff ℝ ∞ fun p => fderiv ℝ g p := hG.fderiv_right (by simp)
  set den : ℝ × E → ℝ := fun p => fderiv ℝ g p (0, v p.2)
  have hden : ContDiff ℝ ∞ den := hdg.clm_apply (contDiff_const.prodMk (hv.comp contDiff_snd))
  set Z : Set (ℝ × E) := (Icc (0 : ℝ) 1 ×ˢ C) ∩ {p | g p = 0}
  have hZ : IsCompact Z :=
    (isCompact_Icc.prod hC).inter_right (isClosed_eq hG.continuous continuous_const)
  have hU : IsOpen ({p | den p ≠ 0} ∩ Prod.snd ⁻¹' O) :=
    (isOpen_ne_fun hden.continuous continuous_const).inter (hO.preimage continuous_snd)
  obtain ⟨χ, hχ, hχc, hχU, -, W, hW, hZW, hχ1⟩ :=
    DiracSystem.exists_cutoff hZ hU fun p hp => by
      obtain ⟨⟨ht, hx⟩, h0⟩ := hp
      refine ⟨?_, hCO hx⟩
      show den (p.1, p.2) ≠ 0
      simp only [den, hslice]
      exact htr p.1 ht p.2 hx h0
  -- the moving field on space-time
  set f : ℝ × E → ℝ := fun p => χ p • (-fderiv ℝ g p (1, 0) / den p)
  have hf : ContDiff ℝ ∞ f :=
    DiracSystem.contDiff_smul_of_contDiffOn hU hχ hχU
      ((hdg.clm_apply contDiff_const).neg.contDiffOn.div hden.contDiffOn fun p hp => hp.1)
  set Y : ℝ × E → ℝ × E := fun p => (0, f p • v p.2)
  have hY : ContDiff ℝ ∞ Y := contDiff_const.prodMk (hf.smul (hv.comp contDiff_snd))
  have hYsupp : Function.support Y ⊆ Function.support χ := fun p hp => by
    rw [Function.mem_support] at hp ⊢
    intro h0
    exact hp (by simp [Y, f, h0])
  have hYc : HasCompactSupport Y := hχc.mono hYsupp
  obtain ⟨K, B, hK, hB⟩ :=
    SmoothFlow.exists_lipschitzWith_bound (hY.of_le (by simp)) hYc
  set V : ℝ × E → ℝ × E := fun p => (1, 0) + Y p
  have hVK : LipschitzWith K V := LipschitzWith.of_dist_le_mul fun x y => by
    simpa [V, dist_add_left] using hK.dist_le_mul x y
  have hVB : ∀ p, ‖V p‖ ≤ ((‖((1, 0) : ℝ × E)‖₊ + B : ℝ≥0) : ℝ) := fun p => by
    push_cast
    exact (norm_add_le _ _).trans (add_le_add le_rfl (hB p))
  obtain ⟨Φ, hΦs, h0, hΦ, hadd⟩ :=
    SmoothFlow.exists_contDiff_flow_of_bounded (contDiff_const.add hY) hVK hVB
  have hfst : ∀ t p, (Φ t p).1 = p.1 + t := fun t p => by
    have hd : ∀ s, HasDerivAt (fun s => (Φ s p).1 - s) 0 s := fun s => by
      refine ((((hΦ s p).hasFDerivAt.fst).hasDerivAt).sub (hasDerivAt_id s)).congr_deriv ?_
      simp [Y]
    have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t 0
    simp only [h0, sub_zero] at h
    exact le_antisymm (sub_le_iff_le_add.1 h.le) (le_sub_iff_add_le.1 h.ge)
  have hpair : ∀ t x, Φ t (0, x) = (t, (Φ t (0, x)).2) := fun t x =>
    Prod.ext (by rw [hfst, zero_add]) rfl
  have hback : ∀ t y, Φ (-t) (t, y) = (0, (Φ (-t) (t, y)).2) := fun t y =>
    Prod.ext (by rw [hfst, add_neg_cancel]) rfl
  refine ⟨fun t x => (Φ t (0, x)).2, ⟨?_, fun x => by simp [h0],
    ⟨fun t y => (Φ (-t) (t, y)).2, ?_, fun t x => ⟨?_, ?_⟩⟩,
    Prod.snd '' tsupport Y, hYc.image continuous_snd, ?_, fun t x hx => ?_⟩, fun t ht x => ?_⟩
  · exact contDiff_snd.comp (hΦs.comp (contDiff_fst.prodMk
      (contDiff_const.prodMk contDiff_snd)))
  · exact contDiff_snd.comp (hΦs.comp (contDiff_fst.neg.prodMk
      (contDiff_fst.prodMk contDiff_snd)))
  · show (Φ (-t) (t, (Φ t (0, x)).2)).2 = x
    rw [← hpair, ← hadd, neg_add_cancel, h0]
  · show (Φ t (0, (Φ (-t) (t, x)).2)).2 = x
    rw [← hback, ← hadd, add_neg_cancel, h0]
  · rintro _ ⟨p, hp, rfl⟩
    exact (hχU (closure_mono hYsupp hp)).2
  · have hYx : ∀ s, Y (s, x) = 0 := fun s =>
      image_eq_zero_of_notMem_tsupport fun h => hx ⟨(s, x), h, rfl⟩
    have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => ((s, x) : ℝ × E)) (V (s, x)) s := fun s => by
      have h := (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
      simpa [V, hYx] using h
    have h : (fun s : ℝ => ((s, x) : ℝ × E)) = fun s => Φ s (0, x) :=
      LipschitzFlow.IsSol.eq_of_eq (v := fun _ => V) (fun _ => hVK) (fun s => hd s)
        (g := fun s => Φ s (0, x)) (fun s => hΦ s (0, x)) (s := 0) (by simp [h0])
    exact congrArg Prod.snd (congrFun h t).symm
  -- along an orbit the function is constant near its zeros
  set u : ℝ → ℝ := fun r => g (Φ r (0, x))
  have hc : Continuous fun r => Φ r (0, x) :=
    hΦs.continuous.comp (continuous_id.prodMk continuous_const)
  have hu : ∀ r, Φ r (0, x) ∈ W → HasDerivAt u 0 r := fun r hrW => by
    refine ((hgd (Φ r (0, x))).hasFDerivAt.comp_hasDerivAt r (hΦ r (0, x))).congr_deriv ?_
    have hsplit : V (Φ r (0, x)) =
        ((1, 0) : ℝ × E) + f (Φ r (0, x)) • ((0 : ℝ), v (Φ r (0, x)).2) := by
      simp [V, Y]
    show fderiv ℝ g (Φ r (0, x)) (V (Φ r (0, x))) = 0
    rw [hsplit, map_add, map_smul]
    have hd0 : den (Φ r (0, x)) ≠ 0 := (hχU (subset_tsupport _ (by simp [hχ1 _ hrW]))).1
    simp only [f, hχ1 _ hrW, smul_eq_mul, one_mul, den] at hd0 ⊢
    rw [div_mul_cancel₀ _ hd0]
    exact add_neg_cancel _
  -- a point where all the functions vanish does not move
  have hrest : ∀ a, (∀ s, G s (Φ a (0, x)).2 = 0) → ∀ r, u r = 0 := fun a hs r => by
    set x₀ := (Φ a (0, x)).2
    have hY0 : ∀ s, Y (s, x₀) = 0 := fun s => by
      have h : HasDerivAt (fun s' => g (s', x₀)) (fderiv ℝ g (s, x₀) (1, 0)) s :=
        HasFDerivAt.comp_hasDerivAt (f := fun s' : ℝ => (s', x₀)) s (hgd (s, x₀)).hasFDerivAt
          ((hasDerivAt_id s).prodMk (hasDerivAt_const s x₀))
      have h1 : fderiv ℝ g (s, x₀) (1, 0) = 0 := by
        rw [← h.deriv, show (fun s' => g (s', x₀)) = fun _ => (0 : ℝ) from funext hs,
          deriv_const]
      simp [Y, f, h1]
    have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => ((s, x₀) : ℝ × E)) (V (s, x₀)) s := fun s => by
      have h := (hasDerivAt_id s).prodMk (hasDerivAt_const s x₀)
      simpa [V, hY0] using h
    have h : (fun s : ℝ => ((s, x₀) : ℝ × E)) = fun s => Φ s (0, x) :=
      LipschitzFlow.IsSol.eq_of_eq (v := fun _ => V) (fun _ => hVK) (fun s => hd s)
        (g := fun s => Φ s (0, x)) (fun s => hΦ s (0, x)) (s := a) (hpair a x).symm
    simp only [u, ← congrFun h r]
    exact hs r
  have hloc : ∀ a ∈ Icc (0 : ℝ) 1, u a = 0 → ∀ᶠ r in 𝓝 a, u r = 0 := fun a ha ha0 => by
    have hz : G a (Φ a (0, x)).2 = 0 := by
      have := ha0
      simp only [u] at this
      rwa [hpair] at this
    rcases hfix a ha _ hz with hin | hs
    · have : Φ a (0, x) ∈ W := hZW ⟨by rw [hpair]; exact ⟨ha, hin⟩, ha0⟩
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
        (hc.continuousAt.eventually (hW.mem_nhds this))
      filter_upwards [Metric.ball_mem_nhds a hε] with r hr
      rw [← ha0]
      exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball a ε).isPreconnected
        (fun q hq => (hu q (hball q hq)).differentiableAt.differentiableWithinAt)
        (fun q hq => (hu q (hball q hq)).deriv) hr (Metric.mem_ball_self hε)
    · exact Eventually.of_forall (hrest a hs)
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  let T : Set (Icc (0 : ℝ) 1) := {a | u a = 0}
  have hT : IsClopen T := ⟨isClosed_eq
    ((hG.continuous.comp hc).comp continuous_subtype_val) continuous_const,
    isOpen_iff_mem_nhds.2 fun a ha => continuous_subtype_val.continuousAt (hloc a a.2 ha)⟩
  have hall : ∀ a b : Icc (0 : ℝ) 1, u a = 0 → u b = 0 := fun a b ha => by
    have hb : b ∈ T := by rw [hT.eq_univ ⟨a, ha⟩]; exact mem_univ b
    exact hb
  have e0 : u 0 = G 0 x := by simp [u, g, h0]
  have et : u t = G t (Φ t (0, x)).2 := by simp only [u, g]; rw [hfst, zero_add]
  rw [← e0, ← et]
  exact ⟨hall ⟨t, ht⟩ ⟨0, left_mem_Icc.2 zero_le_one⟩,
    hall ⟨0, left_mem_Icc.2 zero_le_one⟩ ⟨t, ht⟩⟩

end Manifold
