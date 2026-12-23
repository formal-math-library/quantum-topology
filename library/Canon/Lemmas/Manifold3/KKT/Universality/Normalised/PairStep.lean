/-
A split propagator made constant at the pairs of points of two different solid tori of a tube.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.CutStep
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.ShapePairs
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.TubeBump
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.TubeCutoff

/-!
# The step on pairs of solid tori

Let the solid tori of a tube be far from infinity.  A split propagator changes, by cut-off exact
forms supported at the pairs of points of two different solid tori of radius `2a`, into one which
at the pairs of radius `a` is `k (dθ / 2π) ∧ (dθ' / 2π)`, with `k` its double integral along the
two cores.  One round of steps makes it so up to the slice at a base point, a second round in the
other order removes the slice.  Pairs at which it has this form already are left as they are.

## Main results

* `Manifold.SplitPropagator.exists_pairRound`: one round.
* `Manifold.SplitPropagator.exists_pairShaped`: the pair step.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.SplitPropagator

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The model of pairs of points. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

/-- The model of covered pairs. -/
private abbrev J₀ : ModelWithCorners ℝ ((E₃ × ℂ) × ℝ) (ModelProd (ModelProd E₃ ℂ) ℝ) :=
  ((𝓡 3).prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L} {o : Orientation (𝓡 3) M} {e : E₃ → M}
  {r : ℝ} {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {S β : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ} {G : M × M → E₃} {N : Set (M × M)}

/-- The derivative of the form of the step has no slice at the base point of the core. -/
theorem extDeriv_tubeStepForm_apply_slice {i : Fin n} {ρ : ℝ} {Y : Set M} {g : M → ℝ}
    (h : SplitPropagator o e r τ S β G N)
    (hfar : ∀ (θ : ℝ) (w : ℂ), ‖w‖ < 1 → T i (θ, w) ∉ e '' closedBall 0 (r / 2))
    (hρ0 : 0 < ρ) (hρ : ρ < 1) (hY : IsOpen Y) (hYT : Y ⊆ (T i '' (univ ×ˢ closedBall 0 ρ))ᶜ)
    (hg : ∀ y ∈ Y, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ g y) {y : M} (hy : y ∈ Y) (hye : y ≠ e 0)
    (u v : E₃) :
    extDeriv I₂ (tubeStepForm T i e S β ρ Y g) (T i (0, 0), y) ![(0, u), (0, v)] = 0 := by
  set p : (M × ℂ) × ℝ := ((y, 0), 0) with hpdef
  have hp : p ∈ (Y ×ˢ ball (0 : ℂ) ρ) ×ˢ (univ : Set ℝ) :=
    ⟨⟨hy, mem_ball_self hρ0⟩, mem_univ _⟩
  set a : Fin 2 → (E₃ × ℂ) × ℝ := ![((u, 0), 0), ((v, 0), 0)] with ha
  have e1 : (fun l => mfderiv J₀ I₂ (T.pairMap i) p (a l)) = ![(0, u), (0, v)] :=
    funext fun l => by
      refine (T.mfderiv_pairMap_apply i p (a l)).trans ?_
      fin_cases l <;> exact Prod.ext (map_zero (T.deriv i (0, 0))) rfl
  have e2 := (pullback_apply _ _ p a).symm.trans
    (congrArg (fun A : TangentSpace J₀ p [⋀^Fin 2]→L[ℝ] ℝ => A a)
      (pullback_extDeriv_tubeStepForm h hfar hρ0 hρ hY hYT hg hp))
  rw [e1] at e2
  refine e2.trans ((ContinuousAlternatingMap.sub_apply _ _ a).trans (sub_eq_zero.2 ?_))
  refine (tubeDifference_apply hye 0 0 _ _).trans (Eq.trans ?_ ((tubeWedge_apply _ p a).trans
    ((angleWedge_apply _ _ _).trans (Finset.sum_eq_zero fun l _ => ?_))).symm)
  · refine sub_eq_zero.2 (congrArg _ (funext fun l => ?_))
    fin_cases l <;> exact Prod.ext (map_zero (T.deriv i (0, 0))) rfl
  · refine smul_eq_zero_of_right _ (mul_eq_zero_of_left ?_ _)
    fin_cases l <;> exact zero_div _

/-- The periods of the core forms of two components agree. -/
theorem loopIntegral_coreForm_eq_swap (h : SplitPropagator o e r τ S β G N)
    (hfar : ∀ (i : Fin n) (θ : ℝ) (w : ℂ), ‖w‖ < 1 → T i (θ, w) ∉ e '' closedBall 0 (r / 2))
    {i j : Fin n} (hij : i ≠ j) :
    loopIntegral (L j) (coreForm (S + β) (L i)) = loopIntegral (L i) (coreForm (S + β) (L j)) :=
  have hne : ∀ m t, L m t ≠ e 0 := fun m t =>
    (T.core m t).symm ▸ apply_ne_infinity h (hfar m) t (by simp)
  h.isPropagator.loopIntegral_coreForm_comm (L.contMDiff i) (L.periodic i) (hne i)
    (L.contMDiff j) (L.periodic j)
    (fun θ s he => hij (T.injective ((T.core i θ).trans (he.trans (T.core j s).symm))).1) (hne j)

variable (h : SplitPropagator o e r τ S β G N)
  (hfar : ∀ (i : Fin n) (θ : ℝ) (w : ℂ), ‖w‖ < 1 → T i (θ, w) ∉ e '' closedBall 0 (r / 2))
  {a : ℝ} (ha : 0 < a) (ha1 : 2 * a < 1)
include h hfar ha ha1

/-- **One round** of steps over ordered pairs of different solid tori, no pair in both orders. -/
theorem exists_pairRound (P : Finset (Fin n × Fin n))
    (hP : ∀ c ∈ P, c.1 ≠ c.2 ∧ c.swap ∉ P) :
    ∃ β', SplitPropagator o e r τ S β' G N ∧
      (∀ p : M × M, (∀ c ∈ P,
          p ∉ (T c.1 '' (univ ×ˢ closedBall (0 : ℂ) (2 * a))) ×ˢ
              (T c.2 '' (univ ×ˢ closedBall (0 : ℂ) (2 * a))) ∧
            p ∉ (T c.2 '' (univ ×ˢ closedBall (0 : ℂ) (2 * a))) ×ˢ
              (T c.1 '' (univ ×ˢ closedBall (0 : ℂ) (2 * a)))) → β' p = β p) ∧
      ∀ c ∈ P, ∃ ψ, T.IsTubeShaped c.1 a (T c.2 '' (univ ×ˢ ball (0 : ℂ) a)) (S + β') ψ ∧
        (∀ q : ℝ × ℂ, ‖q.2‖ < a → ∀ u : ℝ × ℂ, ψ (T c.2 q) ![T.deriv c.2 q u] =
          loopIntegral (L c.2) (coreForm (S + β) (L c.1)) / (2 * Real.pi) * u.1) ∧
        ∀ y ∈ T c.2 '' (univ ×ˢ ball (0 : ℂ) a), ∀ u v : E₃,
          (S + β') (T c.1 (0, 0), y) ![(0, u), (0, v)] =
            (S + β) (T c.1 (0, 0), y) ![(0, u), (0, v)] := by
  classical
  set ρ : ℝ := (1 + 2 * a) / 2 with hρdef
  have hρ0 : 0 < ρ := by rw [hρdef]; linarith
  have hρ1 : ρ < 1 := by rw [hρdef]; linarith
  have h2a : 2 * a < ρ := by rw [hρdef]; linarith
  set Y : Fin n → Set M := fun j => T j '' (univ ×ˢ ball (0 : ℂ) 1) with hYdef
  have hY : ∀ j, IsOpen (Y j) := fun j => T.isOpenMap j _ (isOpen_univ.prod isOpen_ball)
  have hYT : ∀ {i j}, i ≠ j → Y j ⊆ (T i '' (univ ×ˢ closedBall 0 ρ))ᶜ := by
    rintro i j hij _ ⟨p, -, rfl⟩ ⟨q, -, he⟩
    exact hij (T.injective he).1
  have hYe : ∀ j, e 0 ∉ Y j := by
    rintro j ⟨p, hp, he⟩
    exact apply_ne_infinity h (hfar j) p.1 (mem_ball_zero_iff.1 hp.2) he
  set C : Fin n → Set M := fun i => T i '' (univ ×ˢ closedBall (0 : ℂ) (2 * a)) with hCdef
  have hCY : ∀ j, C j ⊆ Y j := fun j =>
    image_mono (prod_mono le_rfl (closedBall_subset_ball ha1))
  have hCρ : ∀ i, C i ⊆ T i '' (univ ×ˢ ball (0 : ℂ) ρ) := fun i =>
    image_mono (prod_mono le_rfl (closedBall_subset_ball h2a))
  have hdisj : ∀ {i j x}, x ∈ C i → x ∈ C j → i = j := by
    rintro i j _ ⟨p, -, rfl⟩ ⟨q, -, he⟩
    exact (T.injective he).1.symm
  choose χ hχ hχC hχ1 using fun i : Fin n => T.exists_bump i ha (show a < 2 * a by linarith)
  have hχ0 : ∀ {i x}, x ∉ C i → χ i x = 0 := fun hx =>
    image_eq_zero_of_notMem_tsupport fun h' => hx (hχC _ h')
  have hg : ∀ c : ↥P, ∃ g : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g ∧
      ∀ q : ℝ × ℂ, ‖q.2‖ < a → ∀ u : ℝ × ℂ,
        coreIntegral T c.1.1 e S β (T c.1.2 q) ![T.deriv c.1.2 q u] =
          loopIntegral (L c.1.2) (coreForm (S + β) (L c.1.1)) / (2 * Real.pi) * u.1 +
            extDeriv (𝓡 3) (zeroForm (𝓡 3) g) (T c.1.2 q) ![T.deriv c.1.2 q u] := by
    rintro ⟨⟨i, j⟩, hc⟩
    have hij : i ≠ j := (hP _ hc).1
    have hloop : loopIntegral (fun t : ℝ => T j (t, (0 : ℂ))) (coreIntegral T i e S β) =
        loopIntegral (L j) (coreForm (S + β) (L i)) := by
      rw [show (fun t : ℝ => T j (t, (0 : ℂ))) = L j from funext fun t => T.core j t]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [coreIntegral_eq_coreForm ((T.core j t).symm ▸ apply_ne_infinity h (hfar j) t (by simp))]
    obtain ⟨f, hf, -, hfd⟩ := T.exists_cutoff_whole j (U := (range (L i))ᶜ)
      (fun t w _ => fun ⟨s, hs⟩ => hij (T.injective ((T.core i s).trans hs)).1)
      (isSmoothFormOn_coreIntegral h (hfar i)) (fun x hx => extDeriv_coreIntegral h (hfar i) hx)
      ha ha1 (w₀ := 0) (by simp) hloop
    refine ⟨f, hf, fun q hq u => ?_⟩
    refine Eq.trans ?_ (congrArg (fun x : ℝ => _ + x)
      (extDeriv_zeroForm_apply hf.contMDiffAt (T.deriv j q u)).symm)
    rw [T.deriv_eq_tubeDeriv, tubeDeriv]
    exact hfd q.1 q.2 hq u
  choose g hgs hgd using hg
  set F : ↥P → (p : M × M) → TangentSpace I₂ p [⋀^Fin 1]→L[ℝ] ℝ := fun c =>
    cutForm (χ c.1.1) (χ c.1.2) (tubeStepForm T c.1.1 e S β ρ (Y c.1.2) (g c)) with hFdef
  have hF0 : ∀ (c : ↥P) (p : M × M), p ∉ C c.1.1 ×ˢ C c.1.2 → F c p = 0 := fun c p hp => by
    rcases not_and_or.1 hp with h' | h' <;> simp only [hFdef, cutForm, hχ0 h', zero_mul, mul_zero,
      zero_smul]
  have hcl : ∀ i, IsClosed (C i) := fun i => T.isClosed_image_closedBall i _
  have hFs : ∀ c, IsSmoothForm I₂ (F c) := fun c => isSmoothForm_cutForm
    (isSmoothFormOn_tubeStepForm h (hfar _) hρ0 hρ1 (hY _) (hYT (hP _ c.2).1)
      fun y _ => (hgs c) y)
    (hχ _) (hχ _) ((hχC _).trans (hCρ _)) ((hχC _).trans (hCY _))
  have hsplit := h.sub_antisymmForm (F := F) hFs
    (fun c x => hF0 c _ fun hx => (hP _ c.2).1 (hdisj hx.1 hx.2))
    (fun c y => hF0 c _ fun hx => hYe _ (hCY _ hx.1))
    (fun c x u => by
      rw [hF0 c _ fun hx => hYe _ (hCY _ hx.2)]
      rfl)
  refine ⟨_, hsplit, fun p hp => ?_, fun c hc => ?_⟩
  · have hev : ∀ᶠ q in 𝓝 p, (∑ c, antisymmForm (F c)) q = 0 := by
      refine antisymmForm_sum_eventually_zero fun c => ?_
      filter_upwards [((hcl c.1.1).prod (hcl c.1.2)).isOpen_compl.mem_nhds (hp _ c.2).1,
        ((hcl c.1.2).prod (hcl c.1.1)).isOpen_compl.mem_nhds (hp _ c.2).2] with q h1 h2
      exact ⟨hF0 c q h1, hF0 c (q.2, q.1) fun hq => h2 ⟨hq.2, hq.1⟩⟩
    obtain ⟨W, hW, hWo, hpW⟩ := eventually_nhds_iff.1 hev
    rw [Pi.sub_apply, extDeriv_congr_of_eqOn hWo (η' := 0) hW hpW,
      show extDeriv I₂ (0 : (q : M × M) → TangentSpace I₂ q [⋀^Fin 1]→L[ℝ] ℝ) p = 0 from ?_,
      sub_zero]
    rw [← zero_smul ℝ (0 : (q : M × M) → TangentSpace I₂ q [⋀^Fin 1]→L[ℝ] ℝ),
      Manifold.extDeriv_smul, zero_smul]
    rfl
  · obtain ⟨i, j⟩ := c
    obtain ⟨hij, hji⟩ := hP _ hc
    set A := T i '' (univ ×ˢ ball (0 : ℂ) a) with hAdef
    set B := T j '' (univ ×ˢ ball (0 : ℂ) a) with hBdef
    have hA : IsOpen A := T.isOpenMap i _ (isOpen_univ.prod isOpen_ball)
    have hB : IsOpen B := T.isOpenMap j _ (isOpen_univ.prod isOpen_ball)
    have hAC : A ⊆ C i := image_mono (prod_mono le_rfl ((ball_subset_ball (by linarith)).trans
      ball_subset_closedBall))
    have hBC : B ⊆ C j := image_mono (prod_mono le_rfl ((ball_subset_ball (by linarith)).trans
      ball_subset_closedBall))
    have hBe : e 0 ∉ B := fun he => hYe j (hCY j (hBC he))
    set c₀ : ↥P := ⟨(i, j), hc⟩
    have heq : ∀ q ∈ A ×ˢ B, (∑ c, antisymmForm (F c)) q =
        tubeStepForm T i e S β ρ (Y j) (g c₀) q := fun q hq => by
      refine ContinuousAlternatingMap.ext fun v => (sum_antisymmForm_apply F q v).trans ?_
      have hx : ∀ {m}, q.1 ∈ C m → m = i := fun hm => hdisj hm (hAC hq.1)
      have hy : ∀ {m}, q.2 ∈ C m → m = j := fun hm => hdisj hm (hBC hq.2)
      rw [Finset.sum_eq_single c₀ (fun c _ hc' => ?_) fun hn => absurd (Finset.mem_univ _) hn]
      · rw [hF0 c₀ (q.2, q.1) fun hs => hij (hx hs.2).symm]
        refine (sub_zero _).trans ?_
        obtain ⟨⟨⟨θ, w⟩, ⟨-, hw⟩, hw'⟩, ⟨⟨φ, z⟩, ⟨-, hz⟩, hz'⟩⟩ := hq
        show ((χ i q.1 * χ j q.2) • tubeStepForm T i e S β ρ (Y j) (g c₀) q) v = _
        rw [← hw', ← hz', hχ1 i θ w (mem_ball_zero_iff.1 hw).le,
          hχ1 j φ z (mem_ball_zero_iff.1 hz).le, mul_one, one_smul]
      · rw [hF0 c q fun hs => hc' (Subtype.ext (Prod.ext (hx hs.1) (hy hs.2))),
          hF0 c (q.2, q.1) fun hs => hji ?_]
        · exact sub_zero 0
        · have : (i, j).swap = c.1 := Prod.ext (hy hs.1).symm (hx hs.2).symm
          exact this ▸ c.2
    have hz0 : pullback I₂ (𝓡 3) (Prod.snd : M × M → M)
        (0 : (y : M) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ) = 0 := pullback_zero _
    have hshape := isTubeShaped_sub_extDeriv (b := a) (A := A) (B := B) (ν := 0)
      (Ξ := ∑ c, antisymmForm (F c)) h (hfar i) hρ0
      hρ1 (hY j) (hYT hij) (fun y _ => (hgs c₀) y) ha (by linarith) hA subset_rfl hB
      (hBC.trans (hCY j)) hBe isSmoothFormOn_zero
      fun q hq => by rw [heq q hq, hz0, Pi.zero_apply, add_zero]
    refine ⟨_, hshape, fun q hq u => ?_, fun y hy u v => ?_⟩
    · rw [Pi.sub_apply, ContinuousAlternatingMap.sub_apply, hgd c₀ q hq u, add_sub_cancel_right]
    · have hp : ((T i (0, 0), y) : M × M) ∈ A ×ˢ B :=
        ⟨⟨(0, 0), ⟨mem_univ _, mem_ball_self ha⟩, rfl⟩, hy⟩
      rw [show (S + (β - extDeriv I₂ (∑ c, antisymmForm (F c)))) (T i (0, 0), y) =
        (S + β) (T i (0, 0), y) - extDeriv I₂ (∑ c, antisymmForm (F c)) (T i (0, 0), y) from
          (add_sub_assoc _ _ _).symm, extDeriv_congr_of_eqOn (hA.prod hB) heq hp]
      refine (ContinuousAlternatingMap.sub_apply _ _ _).trans ?_
      rw [extDeriv_tubeStepForm_apply_slice h (hfar i) hρ0 hρ1 (hY j) (hYT hij)
        (fun y _ => (hgs c₀) y) (hCY j (hBC hy)) (fun he => hBe (he ▸ hy)) u v]
      exact sub_zero _

/-- **The pair step**: the propagator changed only at the pairs of points of two solid tori along
which it is not shaped yet is shaped along every two different solid tori. -/
theorem exists_pairShaped :
    ∃ (β' : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ) (k : Fin n → Fin n → ℝ),
      SplitPropagator o e r τ S β' G N ∧
      (∀ i j, i ≠ j → T.IsPairShaped i j a (S + β') (k i j)) ∧
      (∀ i j, i ≠ j → k i j = loopIntegral (L j) (coreForm (S + β) (L i))) ∧
      ∀ p : M × M, (∀ i j, i ≠ j → ¬ T.IsPairShaped i j a (S + β) (k i j) →
        p ∉ (T i '' (univ ×ˢ closedBall (0 : ℂ) (2 * a))) ×ˢ
          (T j '' (univ ×ˢ closedBall (0 : ℂ) (2 * a)))) → β' p = β p := by
  classical
  set k : Fin n → Fin n → ℝ := fun i j => loopIntegral (L j) (coreForm (S + β) (L i)) with hk
  have hkcomm : ∀ {i j}, i ≠ j → k i j = k j i := fun hij =>
    loopIntegral_coreForm_eq_swap h hfar hij
  set P : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun c => c.1 < c.2 ∧ ¬ T.IsPairShaped c.1 c.2 a (S + β) (k c.1 c.2)
    with hPdef
  have hP : ∀ c ∈ P, c.1 ≠ c.2 ∧ c.swap ∉ P := fun c hc =>
    ⟨(Finset.mem_filter.1 hc).2.1.ne, fun hs =>
      lt_asymm (Finset.mem_filter.1 hc).2.1 (Finset.mem_filter.1 hs).2.1⟩
  obtain ⟨β₁, h₁, hloc₁, hsh₁⟩ := exists_pairRound h hfar ha ha1 P hP
  obtain ⟨β₂, h₂, hloc₂, hsh₂⟩ := exists_pairRound h₁ hfar ha ha1 (P.image Prod.swap)
    fun c hc => by
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
      refine ⟨(hP d hd).1.symm, fun hs => (hP d hd).2 ?_⟩
      obtain ⟨d', hd', he⟩ := Finset.mem_image.1 hs
      rwa [← Prod.swap_injective he]
  have hanti : ∀ {β'}, SplitPropagator o e r τ S β' G N →
      pullback I₂ I₂ Prod.swap (S + β') = -(S + β') := fun h' => by
    rw [pullback_add, h'.swap_singular, h'.swap_smooth, neg_add]
  have hloc : ∀ p : M × M, (∀ c ∈ P,
      p ∉ (T c.1 '' (univ ×ˢ closedBall (0 : ℂ) (2 * a))) ×ˢ
          (T c.2 '' (univ ×ˢ closedBall (0 : ℂ) (2 * a))) ∧
        p ∉ (T c.2 '' (univ ×ˢ closedBall (0 : ℂ) (2 * a))) ×ˢ
          (T c.1 '' (univ ×ˢ closedBall (0 : ℂ) (2 * a)))) → β₂ p = β p := fun p hp =>
    (hloc₂ p fun c hc => by
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
      exact (hp d hd).symm).trans (hloc₁ p hp)
  have hlt : ∀ i j, i < j → T.IsPairShaped i j a (S + β₂) (k i j) := by
    intro i j hij
    by_cases hc : (i, j) ∈ P
    · obtain ⟨ψ, hψs, hψv, -⟩ := hsh₁ _ hc
      obtain ⟨φ, hφs, hφv, hφ0⟩ := hsh₂ (j, i) (Finset.mem_image.2 ⟨_, hc, rfl⟩)
      have hk' : loopIntegral (L i) (coreForm (S + β₁) (L j)) = k i j := by
        rw [← loopIntegral_coreForm_eq_swap h₁ hfar hij.ne]
        refine (intervalIntegral.integral_congr (g := fun _ => k i j / (2 * Real.pi))
          fun t _ => ?_).trans ?_
        · have hy : L j t ∈ T j '' (univ ×ˢ ball (0 : ℂ) a) :=
            ⟨(t, 0), ⟨mem_univ _, mem_ball_self ha⟩, T.core j t⟩
          have hye : L j t ≠ e 0 := (T.core j t).symm ▸ apply_ne_infinity h (hfar j) t (by simp)
          have hyL : L j t ∈ (range (L i))ᶜ := fun ⟨s, hs⟩ =>
            hij.ne (T.injective ((T.core i s).trans (hs.trans (T.core j t).symm))).1
          show coreForm (S + β₁) (L i) (L j t) _ = _
          rw [← coreIntegral_eq_coreForm (T := T) hye,
            coreIntegral_eq_of_isTubeShaped h₁ (hfar i) hψs ha hy hyL hye, T.mfderiv_core]
          have hv := hψv (t, 0) (show ‖(0 : ℂ)‖ < a by simpa using ha) (1, 0)
          rw [T.core] at hv
          exact hv.trans (mul_one _)
        · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
            mul_div_cancel₀ _ (by positivity)]
      refine Knot.Tube.IsPairShaped.swap (hanti h₂) fun p q hp hq u v => ?_
      have hy : T i q ∈ T i '' (univ ×ˢ ball (0 : ℂ) a) :=
        ⟨q, ⟨mem_univ _, mem_ball_zero_iff.2 hq⟩, rfl⟩
      refine (hφs p.1 p.2 hp _ hy (u.1, T.deriv i q u.2) (v.1, T.deriv i q v.2)).trans ?_
      rw [hφv q hq, hφv q hq, hφ0 _ hy, hk']
      have hz : (S + β₁) (T j (0, 0), T i q) ![(0, T.deriv i q u.2), (0, T.deriv i q v.2)] = 0 := by
        have e2 := hψs q.1 q.2 hq (T j (0, 0)) ⟨(0, 0), ⟨mem_univ _, mem_ball_self ha⟩, rfl⟩
          (u.2, 0) (v.2, 0)
        have e3 := congrArg (fun Z => Z (T j (0, 0), T i q)
          ![((0 : E₃), T.deriv i q u.2), (0, T.deriv i q v.2)]) (hanti h₁)
        rw [show (S + β₁) (T i (0, 0), T j (0, 0)) ![((0 : E₃), (0 : E₃)), (0, 0)] = 0 from
          ContinuousMultilinearMap.map_coord_zero _ 0 rfl,
          show ψ (T j (0, 0)) ![(0 : E₃)] = 0 from
            ContinuousMultilinearMap.map_coord_zero _ 0 rfl] at e2
        refine neg_eq_zero.1 (e3.symm.trans ((pullback_swap_apply _ _ _).trans
          ((congrArg ((S + β₁) (T i q, T j (0, 0))) (funext fun l => ?_)).trans
            (e2.trans (by ring)))))
        fin_cases l <;> rfl
      rw [hz]
      field_simp
      ring
    · have hsh : T.IsPairShaped i j a (S + β) (k i j) := by
        by_contra hn
        exact hc (Finset.mem_filter.2 ⟨Finset.mem_univ _, hij, hn⟩)
      intro p q hp hq u v
      rw [Pi.add_apply, hloc (T i p, T j q) fun c hcP => ⟨?_, ?_⟩, ← Pi.add_apply]
      · exact hsh p q hp hq u v
      · rintro ⟨⟨p', -, e1⟩, ⟨q', -, e2⟩⟩
        have hcij : c = (i, j) := Prod.ext (T.injective e1).1 (T.injective e2).1
        exact hc (hcij ▸ hcP)
      · rintro ⟨⟨p', -, e1⟩, ⟨q', -, e2⟩⟩
        have h1 := (T.injective e1).1
        have h2 := (T.injective e2).1
        exact lt_asymm hij (h1 ▸ h2 ▸ (Finset.mem_filter.1 hcP).2.1)
  refine ⟨β₂, k, h₂, fun i j hij => ?_, fun i j _ => rfl, fun p hp => hloc p fun c hc => ?_⟩
  · rcases lt_or_gt_of_ne hij with hlt' | hlt'
    · exact hlt i j hlt'
    · rw [hkcomm hij]
      exact (hlt j i hlt').swap (hanti h₂)
  · obtain ⟨hlt', hn⟩ := (Finset.mem_filter.1 hc).2
    refine ⟨hp _ _ hlt'.ne hn, hp _ _ hlt'.ne' fun hs => hn ?_⟩
    rw [hkcomm hlt'.ne]
    exact hs.swap (hanti h)

end Manifold.SplitPropagator

end
