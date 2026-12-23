/-
The normalised propagator of a link with prescribed forms along some of its components.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.FullStep
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.PairStep
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.Potentials
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.TubeComplement

/-!
# The normalised propagator

Let a tube of a link be far from infinity and let closed one-forms with constant values on the
solid tori be prescribed along some components.  A split propagator changes by exact forms into
one which along every solid torus is the angle of the core wedge a closed one-form plus a form of
the second point, the one-form being the prescribed one where there is one, and which is constant
at the pairs of points of two solid tori.  It is unchanged at pairs of points of two members that
had the shapes already, the potentials along the prescribed components being zero on the other
member.

## Main results

* `Manifold.SplitPropagator.exists_normalised`.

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

variable {M : Type} [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M]

/-- The differential of the form of a function which is constant near a point is zero there. -/
theorem extDeriv_zeroForm_eq_zero_of_eventually {g : M → ℝ} {y : M} {b : ℝ}
    (hg : ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ g y) (hc : ∀ᶠ z in 𝓝 y, g z = b) :
    extDeriv (𝓡 3) (zeroForm (𝓡 3) g) y = 0 := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [show v = ![v 0] from funext fun i => by fin_cases i; rfl]
  refine (extDeriv_zeroForm_apply hg _).trans ?_
  rw [(show g =ᶠ[𝓝 y] fun _ => b from hc).mfderiv_eq, mfderiv_const]
  rfl

variable [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M]
  [Finite (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M))]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L} {o : Orientation (𝓡 3) M} {e : E₃ → M}
  {r : ℝ} {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {S β : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ} {G : M × M → E₃} {N : Set (M × M)}
  {a : ℝ} {J : Set (Fin n)} {l : Fin n → Fin n → ℝ}
  {φ : Fin n → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {ι : Type} {m : Fin n → ι} {O : ι → Set M}

/-- **The normalised propagator** of a link with prescribed forms along some components. -/
theorem exists_normalised (h : SplitPropagator o e r τ S β G N)
    (hfar : ∀ i (θ : ℝ) (w : ℂ), ‖w‖ < 1 → T i (θ, w) ∉ e '' closedBall 0 (r / 2))
    (hclosed : e 0 ∉ T.closedTube)
    (hT : ∀ i, (Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).Preserves o (T i))
    (ha : 0 < a) (ha1 : 2 * a < 1)
    (hφ : ∀ i ∈ J, IsSmoothFormOn (𝓡 3) (range (L i))ᶜ (φ i))
    (hdφ : ∀ i ∈ J, ∀ x ∈ (range (L i))ᶜ, extDeriv (𝓡 3) (φ i) x = 0)
    (hφv : ∀ i ∈ J, ∀ j, HasTubeValues (T j) a (φ i) (if j = i then 1 else 0) (l i j))
    (hO : ∀ i, IsOpen (O i)) (hdisj : Pairwise fun i j => Disjoint (O i) (O j))
    (hTO : ∀ c, T c '' (univ ×ˢ closedBall (0 : ℂ) 1) ⊆ O (m c)) (heO : ∀ i, e 0 ∉ O i) :
    ∃ (β' : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ)
      (ψ : Fin n → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (k : Fin n → Fin n → ℝ),
      SplitPropagator o e r τ S β' G N ∧
      (∀ i, IsSmoothFormOn (𝓡 3) (range (L i))ᶜ (ψ i)) ∧
      (∀ i, ∀ x ∈ (range (L i))ᶜ, extDeriv (𝓡 3) (ψ i) x = 0) ∧
      (∀ i ∈ J, ∀ x ∈ (range (L i))ᶜ, ψ i x = φ i x) ∧
      (∀ i j, k i j = k j i) ∧ (∀ i ∈ J, ∀ j, k i j = l i j) ∧
      (∀ i j, HasTubeValues (T j) (a / 2) (ψ i) (if j = i then 1 else 0) (k i j)) ∧
      (∀ i, T.IsTubeShaped i (a / 2) ((T i '' (univ ×ˢ closedBall (0 : ℂ) a))ᶜ \ {e 0}) (S + β')
        (ψ i)) ∧
      (∀ i j, i ≠ j → T.IsPairShaped i j (a / 2) (S + β') (k i j)) ∧
      ∀ i j, i ≠ j →
        (∀ c, m c = i → ∃ χ, T.IsTubeShaped c a (O j) (S + β) χ) →
        (∀ c, m c = j → ∃ χ, T.IsTubeShaped c a (O i) (S + β) χ) →
        (∀ c ∈ J, ∀ i' j', (i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i) → m c = i' →
          ∀ g : M → ℝ, g (e 0) = 0 → (∀ y ∈ (range (L c))ᶜ, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ g y) →
            (∀ y ∈ (range (L c))ᶜ, y ≠ e 0 → extDeriv (𝓡 3) (zeroForm (𝓡 3) g) y =
              coreForm (S + β) (L c) y - φ c y) → ∀ y ∈ O j', g y = 0) →
        ∀ p ∈ O i ×ˢ O j, β' p = β p := by
  classical
  have ha' : a < 1 := by linarith
  obtain ⟨β₂, k₀, h₂, hk₂, hk₀, hloc₂⟩ := exists_pairShaped h hfar ha ha1
  have hTat : ∀ i, (Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt o (T i) (Real.pi, 0) := fun i => hT i _
  have hU : ∀ i, IsOpen (range (L i))ᶜ := fun i =>
    (isClosed_range_of_periodic (L.contMDiff i).continuous (L.periodic i)).isOpen_compl
  have hoff : ∀ {i j}, i ≠ j → ∀ q : ℝ × ℂ, T j q ∈ (range (L i))ᶜ := fun hij q ⟨t, ht⟩ =>
    hij (T.injective ((T.core _ t).trans ht)).1
  have hpun : ∀ i t (w : ℂ), w ≠ 0 → T i (t, w) ∈ (range (L i))ᶜ := fun i t w hw ⟨s, hs⟩ =>
    hw (T.disc_eq_of_apply_eq ((T.core i s).trans hs)).symm
  set ψ₂ : Fin n → (y : M) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ :=
    fun i => coreIntegral T i e S β₂ with hψ₂def
  have hψ₂v : ∀ {i j}, i ≠ j → ∀ q : ℝ × ℂ, ‖q.2‖ < a → ∀ u : ℝ × ℂ,
      ψ₂ i (T j q) ![T.deriv j q u] = k₀ i j / (2 * Real.pi) * u.1 := fun hij q hq u =>
    coreIntegral_apply_of_isPairShaped h₂ (hfar _) (hk₂ _ _ hij) ha hq (hoff hij q)
      (apply_ne_infinity h (hfar _) q.1 (hq.trans ha')) u
  -- the potentials
  have hex : ∀ i, ∃ (g : M → ℝ) (lam : ℝ), g (e 0) = 0 ∧
      (∀ y ∈ (range (L i))ᶜ, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ g y) ∧
      (i ∈ J → lam = l i i ∧
        ∀ y ∈ (range (L i))ᶜ, extDeriv (𝓡 3) (zeroForm (𝓡 3) g) y = ψ₂ i y - φ i y) ∧
      (i ∉ J → ∀ y ∉ T i '' (univ ×ˢ closedBall (0 : ℂ) (2 * a)), g y = 0) ∧
      HasTubeValues (T i) a (ψ₂ i - extDeriv (𝓡 3) (zeroForm (𝓡 3) g)) 1 lam ∧
      ∀ j, i ≠ j → (i ∈ J → k₀ i j = l i j) ∧
        ∀ q : ℝ × ℂ, ‖q.2‖ < a → g (T j q) = g (T j (0, 0)) := by
    intro i
    by_cases hi : i ∈ J
    · have hφi := hφv i hi i
      rw [if_pos rfl] at hφi
      obtain ⟨g, hge, hgs, hgd⟩ := exists_corePotential h₂ (hfar i) (hTat i) hclosed (hφ i hi)
        (hdφ i hi) ha ha' hφi
      refine ⟨g, l i i, hge, hgs, fun _ => ⟨rfl, hgd⟩, fun hn => absurd hi hn,
        fun t w hw0 hw u => ?_, fun j hij => ?_⟩
      · rw [Pi.sub_apply, hgd _ (hpun i t w hw0), show
          coreIntegral T i e S β₂ (T i (t, w)) = ψ₂ i (T i (t, w)) from rfl, sub_sub_cancel]
        exact hφi t w hw0 hw u
      · -- the differential on the other solid torus
        have hd : ∀ q : ℝ × ℂ, ‖q.2‖ < a → q.2 ≠ 0 → ∀ u : ℝ × ℂ,
            extDeriv (𝓡 3) (zeroForm (𝓡 3) g) (T j q) ![T.deriv j q u] =
              (k₀ i j - l i j) / (2 * Real.pi) * u.1 := fun q hq hq0 u => by
          have h1 := hφv i hi j q.1 q.2 hq0 hq u
          rw [if_neg hij.symm, zero_div, zero_mul, zero_add, ← T.deriv_eq_tubeDeriv] at h1
          rw [hgd _ (hoff hij q), ContinuousAlternatingMap.sub_apply]
          refine (congrArg₂ (fun x z : ℝ => x - z) (hψ₂v hij q hq u) h1).trans ?_
          ring
        have hall : ∀ q : ℝ × ℂ, ‖q.2‖ < a → ∀ u : ℝ × ℂ,
            extDeriv (𝓡 3) (zeroForm (𝓡 3) g) (T j q) ![T.deriv j q u] =
              (k₀ i j - l i j) / (2 * Real.pi) * u.1 := by
          -- on the core by continuity
          intro q hq u
          by_cases hq0 : q.2 = 0
          swap
          · exact hd q hq hq0 u
          have hcont : Continuous fun s : ℝ × ℂ =>
              pullback 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T j) (extDeriv (𝓡 3) (zeroForm (𝓡 3) g)) s ![u] := by
            have h1 : Continuous fun s : ℝ × ℂ => (show (ℝ × ℂ) [⋀^Fin 1]→L[ℝ] ℝ from
                pullback 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T j) (extDeriv (𝓡 3) (zeroForm (𝓡 3) g)) s) :=
              continuous_iff_continuousAt.2 fun s => (isSmoothFormOn_self_iff.1
                (((isSmoothFormOn_zeroForm hgs).extDeriv (hU i)).pullback isOpen_univ
                  (fun x _ => T.contMDiff_self j x) fun x _ => hoff hij x)
                s (mem_univ s)).continuousAt
            exact (ContinuousAlternatingMap.apply ℝ (ℝ × ℂ) ℝ ![u]).continuous.comp h1
          have hval : ∀ s : ℝ × ℂ,
              pullback 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T j) (extDeriv (𝓡 3) (zeroForm (𝓡 3) g)) s ![u] =
                extDeriv (𝓡 3) (zeroForm (𝓡 3) g) (T j s) ![T.deriv j s u] := fun s => by
            refine (pullback_apply _ _ s _).trans
              (congrArg (extDeriv (𝓡 3) (zeroForm (𝓡 3) g) (T j s)) (funext fun l => ?_))
            fin_cases l
            rw [T.deriv_eq_tubeDeriv]
            rfl
          rw [← hval]
          have ht : Tendsto (fun ε : ℝ => (q.1, (ε : ℂ))) (𝓝[>] 0) (𝓝 q) := by
            refine (Continuous.tendsto' (by fun_prop) 0 q ?_).mono_left nhdsWithin_le_nhds
            exact Prod.ext rfl (by simp [hq0])
          refine tendsto_nhds_unique ((hcont.tendsto q).comp ht) (tendsto_const_nhds.congr' ?_)
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ha)] with ε hε hεa
          refine ((hd (q.1, (ε : ℂ)) ?_ ?_ u).symm.trans (hval _).symm)
          · show ‖(ε : ℂ)‖ < a
            rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hε)]
            exact hεa
          · exact Complex.ofReal_ne_zero.2 (ne_of_gt hε)
        obtain ⟨hc, hconst⟩ :=
          T.eq_zero_of_extDeriv_eq_angle j ha (fun q _ => hgs _ (hoff hij q)) hall
        exact ⟨fun _ => sub_eq_zero.1 hc, hconst⟩
    · obtain ⟨f, hfs, hf0, hfd⟩ := T.exists_cutoff_punctured i (U := (range (L i))ᶜ)
        (fun t w hw _ => hpun i t w hw) (isSmoothFormOn_coreIntegral h₂ (hfar i))
        (fun x hx => extDeriv_coreIntegral h₂ (hfar i) hx) ha ha1 ha ha' (m := 1)
        (loopIntegral_meridian_coreIntegral h₂ (hfar i) (hTat i) ha ha')
        (w₀ := (a : ℂ)) (Complex.ofReal_ne_zero.2 ha.ne')
        (by rwa [Complex.norm_real, Real.norm_of_nonneg ha.le]) rfl
      refine ⟨f, loopIntegral (fun t : ℝ => T i (t, (a : ℂ))) (ψ₂ i), hf0 _ fun hm => hclosed (mem_iUnion.2 ⟨i, image_mono (Set.prod_mono Subset.rfl
          (closedBall_subset_closedBall ha1.le)) hm⟩), fun y hy => hfs y hy, fun hi' => absurd hi' hi,
        fun _ => hf0, fun t w hw0 hw u => ?_, fun j hij => ⟨fun hi' => absurd hi' hi, fun q _ => ?_⟩⟩
      · rw [Pi.sub_apply, ContinuousAlternatingMap.sub_apply]
        refine sub_eq_iff_eq_add.2 ((hfd t w hw0 hw u).trans ?_)
        refine congrArg₂ (fun x z : ℝ => x + z) rfl ?_
        exact (extDeriv_zeroForm_apply (hfs _ (hpun i t w hw0)) _).symm
      · rw [hf0 _ (T.notMem_image_of_ne hij q _), hf0 _ (T.notMem_image_of_ne hij (0, 0) _)]
  choose g lam hge hgs hgJ hgN hgv hgk using hex
  obtain ⟨β₃, h₃, hsh₃, hpair₃, hloc₃⟩ := exists_tubeShaped h₂ hfar ha ha' hk₂ g hgs hge
    fun i j hij => (hgk i j hij).2
  set k : Fin n → Fin n → ℝ := fun i j => if i = j then lam i else k₀ i j with hk
  have hψs : ∀ i, IsSmoothFormOn (𝓡 3) (range (L i))ᶜ (extDeriv (𝓡 3) (zeroForm (𝓡 3) (g i))) :=
    fun i => (isSmoothFormOn_zeroForm (hgs i)).extDeriv (hU i)
  refine ⟨β₃, fun i => ψ₂ i - extDeriv (𝓡 3) (zeroForm (𝓡 3) (g i)), k, h₃,
    fun i => (isSmoothFormOn_coreIntegral h₂ (hfar i)).sub (hψs i), fun i x hx => ?_,
    fun i hi x hx => ?_, fun i j => ?_, fun i hi j => ?_, fun i j => ?_, hsh₃,
    fun i j hij => ?_, ?_⟩
  · rw [(isSmoothFormOn_coreIntegral h₂ (hfar i)).extDeriv_sub (hψs i) hx,
      extDeriv_coreIntegral h₂ (hfar i) hx,
      extDeriv_extDeriv_apply (hU i) (isSmoothFormOn_zeroForm (hgs i)) hx, sub_zero]
  · show ψ₂ i x - extDeriv (𝓡 3) (zeroForm (𝓡 3) (g i)) x = _
    rw [(hgJ i hi).2 x hx, sub_sub_cancel]
  · by_cases hij : i = j
    · rw [hij]
    · simp only [hk, if_neg hij, if_neg (Ne.symm hij)]
      rw [hk₀ i j hij, hk₀ j i (Ne.symm hij), loopIntegral_coreForm_eq_swap h hfar hij]
  · by_cases hij : i = j
    · subst hij
      simp only [hk, if_true]
      exact (hgJ i hi).1
    · simp only [hk, if_neg hij]
      exact (hgk i j hij).1 hi
  · by_cases hij : i = j
    · subst hij
      simp only [hk, if_true]
      exact fun t w hw0 hw u => hgv i t w hw0 (hw.trans (by linarith)) u
    · simp only [hk, if_neg hij, if_neg (Ne.symm hij)]
      intro t w _ hw u
      have hwa : ‖w‖ < a := hw.trans (by linarith)
      have hev : ∀ᶠ z in 𝓝 (T j (t, w)), g i z = g i (T j (0, 0)) := by
        filter_upwards [(T.isOpenMap j _ (isOpen_univ.prod isOpen_ball)).mem_nhds
          ⟨(t, w), ⟨mem_univ _, mem_ball_zero_iff.2 hwa⟩, rfl⟩] with z hz
        obtain ⟨q, ⟨-, hq⟩, rfl⟩ := hz
        exact (hgk i j hij).2 q (mem_ball_zero_iff.1 hq)
      rw [Pi.sub_apply,
        extDeriv_zeroForm_eq_zero_of_eventually (hgs i _ (hoff hij _)) hev, sub_zero,
        zero_div, zero_mul, zero_add, ← T.deriv_eq_tubeDeriv]
      exact hψ₂v hij (t, w) hwa u
  · simp only [hk, if_neg hij]
    exact hpair₃ i j hij
  -- locality
  intro i j hij hi hj hg0 p hp
  have hin : ∀ {b : ℝ} {c : Fin n} {x : M} {i'}, b ≤ 1 →
      x ∈ T c '' (univ ×ˢ closedBall (0 : ℂ) b) → x ∈ O i' → m c = i' := fun hb hx hx' => by
    by_contra hne
    exact Set.disjoint_left.1 (hdisj hne)
      (hTO _ (image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall hb)) hx)) hx'
  have hanti : pullback I₂ I₂ Prod.swap (S + β) = -(S + β) := by
    rw [pullback_add, h.swap_singular, h.swap_smooth, neg_add]
  have hsym : ∀ {i' j'}, (i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i) →
      (∀ c, m c = i' → ∃ χ, T.IsTubeShaped c a (O j') (S + β) χ) ∧
      (∀ c, m c = j' → ∃ χ, T.IsTubeShaped c a (O i') (S + β) χ) ∧ i' ≠ j' := by
    rintro i' j' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨hi, hj, hij⟩
    · exact ⟨hj, hi, hij.symm⟩
  have hsame : ∀ {i' j'}, (i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i) →
      ∀ x ∈ O i', ∀ y ∈ O j', β₂ (x, y) = β (x, y) := by
    intro i' j' hI x hx y hy
    obtain ⟨hi', hj', hne⟩ := hsym hI
    refine hloc₂ (x, y) fun c d hcd hn hmem => hn ?_
    have hc : m c = i' := hin ha1.le hmem.1 hx
    have hd : m d = j' := hin ha1.le hmem.2 hy
    obtain ⟨χ, hχ⟩ := hi' c hc
    obtain ⟨χ', hχ'⟩ := hj' d hd
    have hsub : ∀ c, T c '' (univ ×ˢ ball (0 : ℂ) a) ⊆ O (m c) := fun c =>
      (image_mono (Set.prod_mono Subset.rfl
        ((ball_subset_ball ha'.le).trans ball_subset_closedBall))).trans (hTO c)
    obtain ⟨k', hk'⟩ := Knot.Tube.exists_isPairShaped hanti ha hχ hχ' (hd ▸ hsub d) (hc ▸ hsub c)
    have hkk : k₀ c d = k' := (hk₀ c d hcd).trans
      (loopIntegral_coreForm_of_isPairShaped h hfar hcd ha hk')
    exact hkk ▸ hk'
  have hzero : ∀ {i' j'}, (i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i) →
      ∀ c, m c = i' → ∀ y ∈ O j', g c y = 0 := by
    intro i' j' hI c hc
    have hne := (hsym hI).2.2
    by_cases hcJ : c ∈ J
    swap
    · exact fun y hy => hgN c hcJ y fun hm => hne (hc.symm.trans (hin ha1.le hm hy))
    have hφc := hφv c hcJ c
    rw [if_pos rfl] at hφc
    obtain ⟨g₀, hg₀e, hg₀s, hg₀d⟩ := exists_corePotential h (hfar c) (hTat c) hclosed (hφ c hcJ)
      (hdφ c hcJ) ha ha' hφc
    have hg₀0 := hg0 c hcJ i' j' hI hc g₀ hg₀e hg₀s fun y hy hye => by
      rw [hg₀d y hy, coreIntegral_eq_coreForm hye]
    have hcore : ∀ t, L c t ∈ T c '' (univ ×ˢ closedBall (0 : ℂ) (2 * a)) := fun t =>
      ⟨(t, 0), ⟨mem_univ _, mem_closedBall_self (by linarith)⟩, T.core c t⟩
    have hcoreO : ∀ t, L c t ∈ O i' := fun t => hc ▸ hTO c
      (image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall ha1.le)) (hcore t))
    have hD := T.eqOn_zero_of_mfderiv_eq_zero (r := 2 * a) (by linarith) ha1 hclosed (O := O j')
      (D := fun y => g c y - g₀ y) (fun d ⟨z, hz, hzO⟩ => hin ha1.le hz hzO ▸ hTO d)
      (fun y hy => ?_) (by simp [hge, hg₀e])
    · intro y hy
      have h1 : g c y - g₀ y = 0 := hD hy
      rw [hg₀0 y hy, sub_zero] at h1
      exact h1
    have hy' : y ∈ (range (L c))ᶜ ∧ ∀ t, β₂ (L c t, y) = β (L c t, y) := by
      rcases hy with hy | hy
      · refine ⟨fun ⟨t, ht⟩ => hy (mem_iUnion.2 ⟨c, ht ▸ hcore t⟩), fun t => ?_⟩
        exact hloc₂ _ fun c' d _ _ hm => hy (mem_iUnion.2 ⟨d, hm.2⟩)
      · exact ⟨fun ⟨t, ht⟩ => Set.disjoint_left.1 (hdisj hne) (hcoreO t) (ht ▸ hy),
          fun t => hsame hI _ (hcoreO t) y hy⟩
    have hd1 : extDeriv (𝓡 3) (zeroForm (𝓡 3) (g c)) y =
        extDeriv (𝓡 3) (zeroForm (𝓡 3) g₀) y := by
      rw [(hgJ c hcJ).2 y hy'.1, hg₀d y hy'.1]
      exact congrArg (fun A => A - φ c y) (coreIntegral_congr hy'.2)
    have hm1 := (hgs c y hy'.1).mdifferentiableAt (by simp)
    have hm2 := (hg₀s y hy'.1).mdifferentiableAt (by simp)
    refine ⟨hm1.sub hm2, ?_⟩
    rw [show (fun y => g c y - g₀ y) = g c - g₀ from rfl, mfderiv_sub hm1 hm2]
    refine ContinuousLinearMap.ext fun u => sub_eq_zero.2 ?_
    exact (extDeriv_zeroForm_apply (hgs c y hy'.1) u).symm.trans
      ((congrArg (fun A : TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ => A ![u]) hd1).trans
        (extDeriv_zeroForm_apply (hg₀s y hy'.1) u))
  refine (hloc₃ p fun c q hq => ?_).trans (hsame (Or.inl ⟨rfl, rfl⟩) p.1 hp.1 p.2 hp.2)
  by_cases hqc : q.1 ∈ T c '' (univ ×ˢ closedBall (0 : ℂ) a)
  swap
  · exact Or.inl hqc
  obtain ⟨i', j', hI, hq1, hq2⟩ : ∃ i' j', ((i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i)) ∧
      q.1 ∈ O i' ∧ q.2 ∈ O j' := by
    rcases hq with rfl | rfl
    · exact ⟨i, j, Or.inl ⟨rfl, rfl⟩, hp.1, hp.2⟩
    · exact ⟨j, i, Or.inr ⟨rfl, rfl⟩, hp.2, hp.1⟩
  have hc : m c = i' := hin ha'.le hqc hq1
  have hne := (hsym hI).2.2
  obtain ⟨χ, hχ⟩ := (hsym hI).1 c hc
  refine Or.inr ⟨O j', χ, hO j', hq2, fun y hy hm => hne (hc.symm.trans (hin ha'.le hm hy)),
    heO j', fun θ w hw y hy u v => ?_, hzero hI c hc⟩
  have hmem : ∀ θ (w : ℂ), ‖w‖ < a → T c (θ, w) ∈ O i' := fun θ w hw => hc ▸ hTO c
    ⟨(θ, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 (hw.trans ha').le⟩, rfl⟩
  rw [Pi.add_apply S β₂, Pi.add_apply S β₂, hsame hI _ (hmem θ w hw) y hy,
    hsame hI _ (hmem 0 0 (by simpa using ha)) y hy]
  exact hχ θ w hw y hy u v

end Manifold.SplitPropagator

end
