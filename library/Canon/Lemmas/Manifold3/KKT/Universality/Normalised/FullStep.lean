/-
A split propagator shaped along all solid tori of a link.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.CutStep
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.ShapeTransfer
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.TubeBump

/-!
# Shapes along all solid tori

From a split propagator shaped along every two solid tori of a tube, and for each component a
function off it which vanishes at infinity and is constant on each other solid torus, one step
gives a propagator shaped along every solid torus over the rest of the manifold, with the
integral along the core changed by the differential of the function.  Near pairs at which the
propagator was shaped and the function is zero it is unchanged.

## Main results

* `Knot.Tube.exists_bump_nhds`: a cut-off on one solid torus.
* `Manifold.SplitPropagator.exists_tubeShaped`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Knot.Tube

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}

omit [IsManifold (𝓡 3) ∞ M] in
/-- **A cut-off on a solid torus**: one near the closed solid torus of a radius, supported in the
open one of a larger radius. -/
theorem exists_bump_nhds (T : Tube L) (i : Fin n) {ρ₁ ρ₂ : ℝ} (h₀ : 0 ≤ ρ₁) (h : ρ₁ < ρ₂) :
    ∃ χ : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ χ ∧ tsupport χ ⊆ T i '' (univ ×ˢ ball (0 : ℂ) ρ₂) ∧
      ∀ x ∈ T i '' (univ ×ˢ closedBall (0 : ℂ) ρ₁), ∀ᶠ y in 𝓝 x, χ y = 1 := by
  obtain ⟨m, hm₁, hm₂⟩ := exists_between h
  obtain ⟨c, hc₁, hc₂⟩ := exists_between hm₁
  obtain ⟨χ, hχ, hsupp, hone⟩ := T.exists_bump i (h₀.trans_lt hc₁) hc₂
  refine ⟨χ, hχ, hsupp.trans (image_mono (Set.prod_mono Subset.rfl (closedBall_subset_ball hm₂))),
    ?_⟩
  rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
  filter_upwards [(T.isOpenMap i _ (isOpen_univ.prod (isOpen_ball (x := (0 : ℂ)) (ε := c)))).mem_nhds
    ⟨q, ⟨mem_univ _, closedBall_subset_ball hc₁ hq⟩, rfl⟩] with y hy
  obtain ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := hy
  exact hone t w (mem_ball_zero_iff.1 hw).le

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- Points of different solid tori are different. -/
theorem notMem_image_of_ne (T : Tube L) {i j : Fin n} (hij : i ≠ j) (q : ℝ × ℂ) (A : Set (ℝ × ℂ)) :
    T j q ∉ T i '' A := fun ⟨_, _, he⟩ => hij (T.injective he).1

end Knot.Tube

namespace Manifold.SplitPropagator

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The model of pairs of points. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L}
  {o : Orientation (𝓡 3) M} {e : E₃ → M} {r : ℝ}
  {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {S β : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ} {G : M × M → E₃} {N : Set (M × M)}
  {a : ℝ} {k : Fin n → Fin n → ℝ}

/-- Over a second solid torus along which the propagator is shaped, and on which the function is
constant, the form of the step depends only on the first tangent vector. -/
theorem tubeStepForm_apply_pairShaped {i d : Fin n} {ρ : ℝ} {g : M → ℝ}
    (h : SplitPropagator o e r τ S β G N)
    (hfar : ∀ (θ : ℝ) (w : ℂ), ‖w‖ < 1 → T d (θ, w) ∉ e '' closedBall 0 (r / 2))
    (hfar' : ∀ q : ℝ × ℂ, ‖q.2‖ < a → T i q ≠ e 0) (hdi : d ≠ i) (ha : 0 < a) (hρ0 : 0 < ρ)
    (hρa : ρ < a) (hρ1 : ρ < 1) {c : ℝ} (hs : T.IsPairShaped d i a (S + β) c)
    (hconst : ∀ q : ℝ × ℂ, ‖q.2‖ < a → g (T i q) = g (T i (0, 0))) {q : ℝ × ℂ} (hq : ‖q.2‖ < a)
    (θ : ℝ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) ρ) (u : ℝ × ℂ) (v : E₃) :
    tubeStepForm T d e S β ρ (T d '' (univ ×ˢ closedBall (0 : ℂ) ρ))ᶜ g (T d (θ, w), T i q)
        ![(T.deriv d (θ, w) u, v)] = -(u.1 / (2 * Real.pi) * g (T i (0, 0))) := by
  have hfar'' : ∀ q : ℝ × ℂ, ‖q.2‖ < a → T i q ∈ (range (L d))ᶜ ∧ T i q ≠ e 0 := fun q hq =>
    ⟨fun ⟨t, ht⟩ => hdi (T.injective ((T.core d t).trans ht)).1, hfar' q hq⟩
  rw [tubeStepForm_apply_shaped h hfar hρ0 hρ1 (T.isClosed_image_closedBall d ρ).isOpen_compl
    Subset.rfl (y := T i q) (T.notMem_image_of_ne hdi q _) (fun w' hw' θ' =>
      tubeDifference_eq_of_isTubeShaped h hfar (isTubeShaped_of_isPairShaped h hfar hs ha hfar'')
        ⟨q, ⟨mem_univ _, mem_ball_zero_iff.2 hq⟩, rfl⟩ (hfar'' q hq).1 (hfar'' q hq).2
        ((mem_ball_zero_iff.1 hw').trans hρa) θ') θ hw u v, hconst q hq]

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- A sum of forms made antisymmetric of which, at a pair, only one is not zero and all others at
the exchanged pair depend only on the second point. -/
theorem sum_antisymmForm_eq_add_snd {F : Fin n → (p : M × M) → TangentSpace I₂ p [⋀^Fin 1]→L[ℝ] ℝ}
    {i : Fin n} {x x₀ y : M} (h0 : F i (y, x) = 0) (hl : ∀ d, d ≠ i → F d (x, y) = 0)
    (hmove : ∀ d, d ≠ i → ∀ z v : E₃, F d (y, x) ![(z, v)] = F d (y, x₀) ![(z, 0)]) :
    (∑ d, antisymmForm (F d)) (x, y) = F i (x, y) + pullback I₂ (𝓡 3) Prod.snd
      (∑ d ∈ Finset.univ.erase i, (-1 : ℝ) • pullback (𝓡 3) I₂ (fun z => (z, x₀)) (F d)) (x, y) := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  obtain ⟨v, rfl⟩ : ∃ u : E₃ × E₃, v = ![u] :=
    ⟨v 0, funext fun l => by fin_cases l; rfl⟩
  refine (sum_antisymmForm_apply F (x, y) ![v]).trans ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  refine (congrArg₂ (fun r r' : ℝ => r + r') ?_ ?_).trans
    (ContinuousAlternatingMap.add_apply _ _ _).symm
  · rw [h0]
    exact sub_zero _
  · refine Eq.trans ?_ (pullback_apply (Prod.snd : M × M → M) _ (x, y) _).symm
    set f : Fin n → (z : M) → TangentSpace (𝓡 3) z [⋀^Fin 1]→L[ℝ] ℝ :=
      fun d => (-1 : ℝ) • pullback (𝓡 3) I₂ (fun z => (z, x₀)) (F d) with hf
    rw [show (∑ d ∈ Finset.univ.erase i, f d) (x, y).2 = ∑ d ∈ Finset.univ.erase i, f d y from
      Finset.sum_apply y _ f]
    refine Eq.trans ?_ (ContinuousAlternatingMap.sum_apply (fun d => f d y) _).symm
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [hl d (Finset.mem_erase.1 hd).1, mfderiv_snd]
    refine (zero_sub _).trans (Eq.trans ?_ (neg_one_mul _).symm)
    refine congrArg (fun r : ℝ => -r) (Eq.trans ?_ (pullback_apply _ _ _ _).symm)
    refine (congrArg (F d (y, x)) (show _ = ![(v.2, v.1)] from
      funext fun l => by fin_cases l; rfl)).trans ?_
    refine (hmove d (Finset.mem_erase.1 hd).1 v.2 v.1).trans
      (congrArg (F d (y, x₀)) (funext fun l => ?_))
    rw [mfderiv_prod_left]
    fin_cases l
    rfl

/-- Over points at which the propagator is shaped and the function vanishes, so does the form of
the step. -/
theorem tubeStepForm_eq_zero {i : Fin n} {ρ : ℝ} {g : M → ℝ} {B : Set M}
    {φ : (y : M) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} (h : SplitPropagator o e r τ S β G N)
    (hfar : ∀ (θ : ℝ) (w : ℂ), ‖w‖ < 1 → T i (θ, w) ∉ e '' closedBall 0 (r / 2))
    (hρ0 : 0 < ρ) (hρa : ρ < a) (hρ1 : ρ < 1) (hs : T.IsTubeShaped i a B (S + β) φ) {x y : M}
    (hx : x ∈ T i '' (univ ×ˢ ball (0 : ℂ) ρ)) (hy : y ∈ B) (hye : y ≠ e 0)
    (hyY : y ∈ (T i '' (univ ×ˢ closedBall (0 : ℂ) ρ))ᶜ) (hg : g y = 0) :
    tubeStepForm T i e S β ρ (T i '' (univ ×ˢ closedBall (0 : ℂ) ρ))ᶜ g (x, y) = 0 := by
  obtain ⟨⟨θ, w⟩, ⟨-, hw⟩, rfl⟩ := hx
  refine ContinuousAlternatingMap.ext fun v => ?_
  obtain ⟨v, rfl⟩ : ∃ u : E₃ × E₃, v = ![u] :=
    ⟨v 0, funext fun l => by fin_cases l; rfl⟩
  let A : ℝ × ℂ →L[ℝ] E₃ := T.deriv i (θ, w)
  obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := A.toLinearMap) (by simp [Complex.finrank_real_complex])).1
    (T.mfderiv_injective i (θ, w)) v.1
  rw [show v = (T.deriv i (θ, w) u, v.2) from Prod.ext hu.symm rfl]
  refine (tubeStepForm_apply_shaped h hfar hρ0 hρ1 (T.isClosed_image_closedBall i ρ).isOpen_compl
    Subset.rfl hyY (fun w' hw' θ' => tubeDifference_eq_of_isTubeShaped h hfar hs hy
      (subset_compl_range hρ0 Subset.rfl hyY) hye ((mem_ball_zero_iff.1 hw').trans hρa) θ')
    θ hw u v.2).trans ?_
  rw [hg, mul_zero, neg_zero]
  rfl

/-- **The step along all solid tori.** -/
theorem exists_tubeShaped (h : SplitPropagator o e r τ S β G N)
    (hfar : ∀ i (θ : ℝ) (w : ℂ), ‖w‖ < 1 → T i (θ, w) ∉ e '' closedBall 0 (r / 2))
    (ha : 0 < a) (ha1 : a < 1)
    (hk : ∀ i j, i ≠ j → T.IsPairShaped i j a (S + β) (k i j))
    (g : Fin n → M → ℝ) (hg : ∀ i, ∀ y ∈ (range (L i))ᶜ, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ (g i) y)
    (hge : ∀ i, g i (e 0) = 0)
    (hconst : ∀ i j, i ≠ j → ∀ q : ℝ × ℂ, ‖q.2‖ < a → g i (T j q) = g i (T j (0, 0))) :
    ∃ β', SplitPropagator o e r τ S β' G N ∧
      (∀ i, T.IsTubeShaped i (a / 2) ((T i '' (univ ×ˢ closedBall (0 : ℂ) a))ᶜ \ {e 0}) (S + β')
        (coreIntegral T i e S β - extDeriv (𝓡 3) (zeroForm (𝓡 3) (g i)))) ∧
      (∀ i j, i ≠ j → T.IsPairShaped i j (a / 2) (S + β') (k i j)) ∧
      ∀ p : M × M,
        (∀ i, ∀ q ∈ ({p, p.swap} : Set (M × M)), q.1 ∉ T i '' (univ ×ˢ closedBall (0 : ℂ) a) ∨
          ∃ (B : Set M) (φ : (y : M) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ), IsOpen B ∧
            q.2 ∈ B ∧ B ⊆ (T i '' (univ ×ˢ closedBall (0 : ℂ) a))ᶜ ∧ e 0 ∉ B ∧
            T.IsTubeShaped i a B (S + β) φ ∧ ∀ y ∈ B, g i y = 0) →
        β' p = β p := by
  classical
  set ρ := 3 * a / 4 with hρdef
  have hρ0 : 0 < ρ := by rw [hρdef]; positivity
  have hρa : ρ < a := by rw [hρdef]; linarith
  have hbρ : a / 2 < ρ := by rw [hρdef]; linarith
  have hρ1 : ρ < 1 := hρa.trans ha1
  have he0 : ∀ i q, ‖(q : ℝ × ℂ).2‖ < 1 → T i q ≠ e 0 := fun i q hq he => hfar i q.1 q.2 hq
    ⟨0, mem_closedBall_self (by linarith [h.standard.2.1]), he.symm⟩
  choose χ hχs hχt hχ1 using fun i => T.exists_bump_nhds i (half_pos ha).le hbρ
  choose f hfs hft hf1 using fun i => T.exists_bump_nhds i hρ0.le hρa
  set κ : Fin n → M → ℝ := fun i y => 1 - f i y with hκdef
  set Y : Fin n → Set M := fun i => (T i '' (univ ×ˢ closedBall (0 : ℂ) ρ))ᶜ with hYdef
  have hY : ∀ i, IsOpen (Y i) := fun i => (T.isClosed_image_closedBall i ρ).isOpen_compl
  have hκs : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (κ i) := fun i => contMDiff_const.sub (hfs i)
  have hκt : ∀ i, tsupport (κ i) ⊆ Y i := fun i y hy hmem => by
    refine notMem_tsupport_iff_eventuallyEq.2 ?_ hy
    filter_upwards [hf1 i y hmem] with z hz
    simp [κ, hz]
  have hκ1 : ∀ i, ∀ x ∉ T i '' (univ ×ˢ ball (0 : ℂ) a), κ i x = 1 := fun i x hx => by
    simp [κ, image_eq_zero_of_notMem_tsupport fun hc => hx (hft i hc)]
  have hκ0 : ∀ i, ∀ x ∈ T i '' (univ ×ˢ closedBall (0 : ℂ) ρ), κ i x = 0 := fun i x hx => by
    simp [κ, (hf1 i x hx).self_of_nhds]
  have hχ0 : ∀ i, ∀ x ∉ T i '' (univ ×ˢ ball (0 : ℂ) ρ), χ i x = 0 := fun i x hx =>
    image_eq_zero_of_notMem_tsupport fun hc => hx (hχt i hc)
  have hYsub : ∀ i, ∀ y ∈ Y i, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ (g i) y := fun i y hy =>
    hg i y (subset_compl_range hρ0 (Subset.refl (Y i)) hy)
  set ξ : Fin n → (p : M × M) → TangentSpace I₂ p [⋀^Fin 1]→L[ℝ] ℝ :=
    fun i => tubeStepForm T i e S β ρ (Y i) (g i) with hξdef
  set F : Fin n → (p : M × M) → TangentSpace I₂ p [⋀^Fin 1]→L[ℝ] ℝ :=
    fun i => cutForm (χ i) (κ i) (ξ i) with hFdef
  have hF : ∀ i, IsSmoothForm I₂ (F i) := fun i => isSmoothForm_cutForm
    (isSmoothFormOn_tubeStepForm h (hfar i) hρ0 hρ1 (hY i) Subset.rfl (hYsub i))
    (hχs i) (hκs i) (hχt i) (hκt i)
  have hF0 : ∀ i (q : M × M), χ i q.1 = 0 ∨ κ i q.2 = 0 → F i q = 0 := fun i q hq => by
    show (χ i q.1 * κ i q.2) • ξ i q = 0
    rw [mul_eq_zero.2 hq, zero_smul]
  have hFd : ∀ i x, F i (x, x) = 0 := fun i x => hF0 i _ <| by
    by_cases hx : x ∈ T i '' (univ ×ˢ closedBall (0 : ℂ) ρ)
    · exact Or.inr (hκ0 i x hx)
    · exact Or.inl (hχ0 i x fun hc => hx (image_mono (Set.prod_mono Subset.rfl ball_subset_closedBall) hc))
  have hFl : ∀ i y, F i (e 0, y) = 0 := fun i y => hF0 i _ <| Or.inl <| hχ0 i _ <| by
    rintro ⟨q, hq, he⟩
    exact he0 i q ((mem_ball_zero_iff.1 hq.2).trans hρ1) he
  have hFr : ∀ i x (u : E₃), F i (x, e 0) ![(u, 0)] = 0 := fun i x u => by
    show (χ i x * κ i (e 0)) • ξ i (x, e 0) ![(u, 0)] = 0
    by_cases hx : x ∈ T i '' (univ ×ˢ ball (0 : ℂ) ρ)
    · rw [hξdef, tubeStepForm_apply_infinity h (hfar i) hρ0 hρ1 (hY i) Subset.rfl (fun ⟨q, hq, he⟩ =>
        he0 i q ((mem_closedBall_zero_iff.1 hq.2).trans_lt hρ1) he) (hge i) hx u, smul_zero]
    · rw [hχ0 i x hx, zero_mul, zero_smul]
  set Ξ := ∑ i, antisymmForm (F i) with hΞdef
  set β' := β - extDeriv I₂ Ξ with hβ'def
  have h' : SplitPropagator o e r τ S β' G N := h.sub_antisymmForm hF hFd hFl hFr
  -- the forms of the other components at pairs near one solid torus
  have hmove : ∀ i d : Fin n, d ≠ i → ∀ x ∈ T i '' (univ ×ˢ ball (0 : ℂ) (a / 2)), ∀ (y : M)
      (z v : E₃), F d (y, x) ![(z, v)] = F d (y, T i (0, 0)) ![(z, 0)] := by
    rintro i d hdi _ ⟨q, ⟨-, hq⟩, rfl⟩ y z v
    show (χ d y * κ d (T i q)) • ξ d (y, T i q) ![(z, v)] =
      (χ d y * κ d (T i (0, 0))) • ξ d (y, T i (0, 0)) ![(z, 0)]
    by_cases hy : y ∈ T d '' (univ ×ˢ ball (0 : ℂ) ρ)
    swap
    · rw [hχ0 d y hy, zero_mul, zero_smul, zero_mul, zero_smul]
    obtain ⟨⟨θ, w⟩, ⟨-, hw⟩, rfl⟩ := hy
    let A : ℝ × ℂ →L[ℝ] E₃ := T.deriv d (θ, w)
    obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A.toLinearMap)
      (by simp [Complex.finrank_real_complex])).1 (T.mfderiv_injective d (θ, w)) z
    have hval : ∀ q : ℝ × ℂ, ‖q.2‖ < a → ∀ v : E₃, ξ d (T d (θ, w), T i q) ![(z, v)] =
        -(u.1 / (2 * Real.pi) * g d (T i (0, 0))) := fun q hq v => by
      rw [← show T.deriv d (θ, w) u = z from hu]
      exact tubeStepForm_apply_pairShaped h (hfar d) (fun q hq => he0 i q (hq.trans ha1)) hdi ha
        hρ0 hρa hρ1 (hk d i hdi) (hconst d i hdi) hq θ hw u v
    rw [hκ1 d _ (T.notMem_image_of_ne hdi q _), hκ1 d _ (T.notMem_image_of_ne hdi (0, 0) _),
      hval q ((mem_ball_zero_iff.1 hq).trans (by linarith)) v, hval (0, 0) (by simp [ha]) 0]
  have hshape : ∀ i, T.IsTubeShaped i (a / 2) ((T i '' (univ ×ˢ closedBall (0 : ℂ) a))ᶜ \ {e 0})
      (S + β') (coreIntegral T i e S β - extDeriv (𝓡 3) (zeroForm (𝓡 3) (g i))) := by
    intro i
    set B := (T i '' (univ ×ˢ closedBall (0 : ℂ) a))ᶜ \ {e 0} with hBdef
    have hB : IsOpen B := (T.isClosed_image_closedBall i a).isOpen_compl.sdiff isClosed_singleton
    have hBY : B ⊆ Y i := fun y hy hc =>
      hy.1 (image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall hρa.le)) hc)
    have hνs : IsSmoothFormOn (𝓡 3) B (∑ d ∈ Finset.univ.erase i,
        (-1 : ℝ) • pullback (𝓡 3) I₂ (fun z => (z, T i (0, 0))) (F d)) :=
      isSmoothFormOn_sum _ fun d _ => (((hF d).isSmoothFormOn univ).pullback hB
        (fun y _ => (contMDiff_id.prodMk contMDiff_const).contMDiffAt) fun _ _ => mem_univ _).smul _
    refine isTubeShaped_sub_extDeriv h (hfar i) hρ0 hρ1 (hY i) Subset.rfl (hYsub i) (half_pos ha)
      hbρ.le (T.isOpenMap i _ (isOpen_univ.prod isOpen_ball)) Subset.rfl hB hBY
      (fun hc => hc.2 rfl) hνs ?_
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hx' : x ∈ T i '' (univ ×ˢ closedBall (0 : ℂ) (a / 2)) :=
      image_mono (Set.prod_mono Subset.rfl ball_subset_closedBall) hx
    rw [hΞdef, sum_antisymmForm_eq_add_snd (i := i) (x₀ := T i (0, 0))
      (hF0 i _ (Or.inr (hκ0 i x (image_mono
        (Set.prod_mono Subset.rfl (closedBall_subset_closedBall hbρ.le)) hx'))))
      (fun d hdi => hF0 d _ (Or.inl (hχ0 d x (by
        obtain ⟨q, -, rfl⟩ := hx
        exact T.notMem_image_of_ne hdi q _))))
      (fun d hdi z v => hmove i d hdi x hx y z v)]
    refine congrArg (fun Z => Z + _) ?_
    show (χ i x * κ i y) • ξ i (x, y) = _
    rw [(hχ1 i x hx').self_of_nhds,
      hκ1 i y fun hc => hy.1 (image_mono (Set.prod_mono Subset.rfl ball_subset_closedBall) hc),
      one_mul, one_smul]
  refine ⟨β', h', hshape, fun i j hij => ?_, fun p hp => ?_⟩
  · have hs' : pullback I₂ I₂ Prod.swap (S + β') = -(S + β') := by
      rw [pullback_add, h'.swap_singular, h'.swap_smooth, neg_add]
    refine Knot.Tube.IsPairShaped.of_isTubeShaped hs' (hshape i) (hshape j) ?_ ?_ fun q hq u => ?_
    · rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
      exact ⟨T.notMem_image_of_ne hij q _,
        he0 j q ((mem_ball_zero_iff.1 hq).trans (by linarith))⟩
    · rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
      exact ⟨T.notMem_image_of_ne hij.symm q _,
        he0 i q ((mem_ball_zero_iff.1 hq).trans (by linarith))⟩
    · have hqa : ‖q.2‖ < a := hq.trans (by linarith)
      have hyL : T j q ∈ (range (L i))ᶜ := fun ⟨t, ht⟩ => hij (T.injective ((T.core i t).trans ht)).1
      rw [Pi.sub_apply, ContinuousAlternatingMap.sub_apply, coreIntegral_apply_of_isPairShaped h
        (hfar i) (hk i j hij) ha hqa hyL (he0 j q (hqa.trans ha1)) u]
      refine sub_eq_self.2 ?_
      refine (extDeriv_zeroForm_apply (hg i _ hyL) _).trans ?_
      have hc : g i =ᶠ[𝓝 (T j q)] fun _ => g i (T j (0, 0)) := by
        filter_upwards [(T.isOpenMap j _ (isOpen_univ.prod isOpen_ball)).mem_nhds
          ⟨q, ⟨mem_univ _, mem_ball_zero_iff.2 hqa⟩, rfl⟩] with z hz
        obtain ⟨q', ⟨-, hq'⟩, rfl⟩ := hz
        exact hconst i j hij q' (mem_ball_zero_iff.1 hq')
      rw [hc.mfderiv_eq, mfderiv_const]
      rfl
  · -- unchanged pairs
    have hz : ∀ i, ∀ q₀ ∈ ({p, p.swap} : Set (M × M)), ∀ᶠ q in 𝓝 q₀, F i q = 0 := by
      intro i q₀ hq₀
      rcases hp i q₀ hq₀ with hc | ⟨B, φ, hB, hqB, hBa, heB, hs, hg0⟩
      · filter_upwards [(continuous_fst.tendsto q₀).eventually
          ((T.isClosed_image_closedBall i a).isOpen_compl.mem_nhds hc)] with q hq
        exact hF0 i q (Or.inl (hχ0 i _ fun hc' =>
          hq (image_mono (Set.prod_mono Subset.rfl (ball_subset_closedBall.trans (closedBall_subset_closedBall hρa.le))) hc')))
      · filter_upwards [(continuous_snd.tendsto q₀).eventually (hB.mem_nhds hqB)] with q hq
        by_cases hx : q.1 ∈ T i '' (univ ×ˢ ball (0 : ℂ) ρ)
        swap
        · exact hF0 i q (Or.inl (hχ0 i _ hx))
        show (χ i q.1 * κ i q.2) • ξ i (q.1, q.2) = 0
        rw [show ξ i (q.1, q.2) = 0 from tubeStepForm_eq_zero h (hfar i) hρ0 hρa hρ1 hs hx hq
          (fun he => heB (he ▸ hq)) (fun hc => hBa hq (image_mono (Set.prod_mono Subset.rfl
            (closedBall_subset_closedBall hρa.le)) hc)) (hg0 _ hq), smul_zero]
    have hev : ∀ᶠ q in 𝓝 p, Ξ q = 0 := antisymmForm_sum_eventually_zero fun i => by
      filter_upwards [hz i p (Or.inl rfl),
        (continuous_swap.tendsto p).eventually (hz i p.swap (Or.inr rfl))] with q h1 h2
      exact ⟨h1, h2⟩
    obtain ⟨W, hW, hWo, hpW⟩ := eventually_nhds_iff.1 hev
    rw [hβ'def, Pi.sub_apply, extDeriv_congr_of_eqOn (η' := 0) hWo hW hpW]
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [show extDeriv I₂ (0 : (q : M × M) → TangentSpace I₂ q [⋀^Fin 1]→L[ℝ] ℝ) p = 0 by
      rw [← zero_smul ℝ (0 : (q : M × M) → TangentSpace I₂ q [⋀^Fin 1]→L[ℝ] ℝ),
        Manifold.extDeriv_smul, zero_smul]
      rfl, sub_zero]

end Manifold.SplitPropagator

end
