/-
First order operators whose coefficients depend continuously on a parameter, in the norms of jets.
-/
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FrameJet

/-!
# Families of first order operators

A field of linear maps whose derivatives along the frame are continuous in a parameter and a point
and which vanishes at one value of the parameter is small in every jet norm near that value.  So a
first order operator with such coefficients is small, near that value, from each order of jets to
the one below.

## Main results

* `FarTopology.InstantonClosed.Cylinder.eventually_jetNorm_clm_le`: multiplication.
* `FarTopology.InstantonClosed.Cylinder.eventually_jetNorm_firstOrder_le`: first order operators.
-/

open Set Module MeasureTheory Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {T : Type*} [TopologicalSpace T] {t₀ : T}
  (he : IsLocalFrameOn I E ∞ e univ)

include he

/-- A field of linear maps of size at most `δ` is bounded by `δ` in square mean. -/
theorem meanNorm_clm_le_mul {Z : M → F →L[ℝ] G} {δ : ℝ} (hδ : 0 ≤ δ) (hZ : ∀ x, ‖Z x‖ ≤ δ)
    {u : M → F} (hu : Continuous u) : meanNorm e (fun x => Z x (u x)) ≤ δ * meanNorm e u := by
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := Manifold.frameVolume e)
    (f := fun x => Z x (u x)) (g := u) (c := δ)
    (ae_of_all _ fun x => ((Z x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hZ x) (norm_nonneg _))) 2
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (memLp_two_of_continuous he hu).eLpNorm_ne_top) h).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ]
  rfl

/-- **A moving field that vanishes at `t₀` is small in every order near it.** -/
theorem eventually_jetNorm_clm_le {m : ℕ} {Z : T → M → F →L[ℝ] G}
    (hZs : ∀ t, ContMDiff I 𝓘(ℝ, F →L[ℝ] G) ∞ (Z t))
    (hZ : ∀ w : List ι, w.length ≤ m → Continuous fun p : T × M =>
      (w.foldr (Manifold.frameDeriv e) (Z p.1)) p.2)
    (hZ₀ : ∀ x, Z t₀ x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 t₀, ∀ u : M → F, ContMDiff I 𝓘(ℝ, F) ∞ u →
      jetNorm e m (fun x => Z t x (u x)) ≤ ε * jetNorm e m u := by
  induction m generalizing Z ε with
  | zero =>
    have h : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ (univ : Set M), ‖Z t x‖ ≤ ε := by
      refine isCompact_univ.eventually_forall_of_forall_eventually
        (P := fun t x => ‖Z t x‖ ≤ ε) fun x _ => ?_
      refine ((hZ [] le_rfl).norm.tendsto (t₀, x)).eventually (eventually_le_nhds ?_)
      simpa [hZ₀ x] using hε
    exact h.mono fun t ht u hu =>
      meanNorm_clm_le_mul he hε.le (fun x => ht x (mem_univ x)) hu.continuous
  | succ m ih =>
    set δ := ε / (2 * (Fintype.card ι + 1)) with hδ
    have hδ0 : 0 < δ := by positivity
    have h0 := ih hZs (fun w hw => hZ w (Nat.le_succ_of_le hw)) hZ₀ hδ0
    have hd := fun j => ih (Z := fun t => Manifold.frameDeriv e j (Z t))
      (fun t => contMDiff_frameDeriv' he j (hZs t))
      (fun w hw => by
        simpa [List.foldr_append] using hZ (w ++ [j]) (by simpa using hw))
      (fun x => by
        rw [show Z t₀ = fun _ => 0 from funext hZ₀]
        exact Manifold.frameDeriv_fun_const e j _ x) hδ0
    filter_upwards [h0, eventually_all.2 hd] with t ht htj u hu
    set b := jetNorm e (m + 1) u
    have hlow : meanNorm e (fun x => Z t x (u x)) ≤ δ * b :=
      ((meanNorm_le_jetNorm m _).trans (ht u hu)).trans
        (mul_le_mul_of_nonneg_left (jetNorm_mono m.le_succ u) hδ0.le)
    have hj : ∀ j, jetNorm e m (Manifold.frameDeriv e j fun x => Z t x (u x)) ≤ 2 * δ * b :=
      fun j => by
      have hrule : Manifold.frameDeriv e j (fun x => Z t x (u x)) =
          (fun x => Manifold.frameDeriv e j (Z t) x (u x)) +
            fun x => Z t x (Manifold.frameDeriv e j u x) := funext fun x =>
        Manifold.frameDeriv_fun_bilin e j (ContinuousLinearMap.id ℝ (F →L[ℝ] G))
          ((hZs t).mdifferentiableAt (by simp)) (hu.mdifferentiableAt (by simp))
      rw [hrule]
      refine (jetNorm_add_le he m
        (Manifold.contMDiff_bilin (ContinuousLinearMap.id ℝ (F →L[ℝ] G))
          (contMDiff_frameDeriv' he j (hZs t)) hu)
        (Manifold.contMDiff_bilin (ContinuousLinearMap.id ℝ (F →L[ℝ] G)) (hZs t)
          (contMDiff_frameDeriv' he j hu))).trans ?_
      refine (add_le_add
        ((htj j u hu).trans (mul_le_mul_of_nonneg_left (jetNorm_mono m.le_succ u) hδ0.le))
        ((ht _ (contMDiff_frameDeriv' he j hu)).trans
          (mul_le_mul_of_nonneg_left (jetNorm_frameDeriv_le m u j) hδ0.le))).trans_eq ?_
      ring
    refine (add_le_add hlow (Finset.sum_le_sum fun j _ => hj j)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (jetNorm_nonneg _ _)
    have h1 : δ * (2 * (Fintype.card ι + 1)) = ε := by
      rw [hδ]
      field_simp
    nlinarith

/-- **A first order operator with coefficients that vanish at `t₀` is small near it from each order
to the one below.** -/
theorem eventually_jetNorm_firstOrder_le {n : ℕ} {Z : ι → T → M → F →L[ℝ] G}
    (hZs : ∀ i t, ContMDiff I 𝓘(ℝ, F →L[ℝ] G) ∞ (Z i t))
    (hZ : ∀ (i : ι) (w : List ι), w.length ≤ n → Continuous fun p : T × M =>
      (w.foldr (Manifold.frameDeriv e) (Z i p.1)) p.2)
    (hZ₀ : ∀ i x, Z i t₀ x = 0) {W : T → M → F →L[ℝ] G}
    (hWs : ∀ t, ContMDiff I 𝓘(ℝ, F →L[ℝ] G) ∞ (W t))
    (hW : ∀ w : List ι, w.length ≤ n → Continuous fun p : T × M =>
      (w.foldr (Manifold.frameDeriv e) (W p.1)) p.2)
    (hW₀ : ∀ x, W t₀ x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 t₀, ∀ u : M → F, ContMDiff I 𝓘(ℝ, F) ∞ u →
      jetNorm e n (fun x => (∑ i, Z i t x (Manifold.frameDeriv e i u x)) + W t x (u x)) ≤
        ε * jetNorm e (n + 1) u := by
  set δ := ε / (Fintype.card ι + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  filter_upwards [eventually_all.2 fun i =>
      eventually_jetNorm_clm_le he (hZs i) (hZ i) (hZ₀ i) hδ0,
    eventually_jetNorm_clm_le he hWs hW hW₀ hδ0] with t ht htW u hu
  have hs : ∀ i, ContMDiff I 𝓘(ℝ, G) ∞ fun x => Z i t x (Manifold.frameDeriv e i u x) := fun i =>
    Manifold.contMDiff_bilin (ContinuousLinearMap.id ℝ (F →L[ℝ] G)) (hZs i t)
      (contMDiff_frameDeriv' he i hu)
  rw [show (fun x => (∑ i, Z i t x (Manifold.frameDeriv e i u x)) + W t x (u x)) =
      (∑ i, fun x => Z i t x (Manifold.frameDeriv e i u x)) + fun x => W t x (u x) by
    funext x; simp]
  refine (jetNorm_add_le he n
    (by simpa [Finset.sum_fn] using contMDiff_finsetSum (t := Finset.univ) fun i _ => hs i)
    (Manifold.contMDiff_bilin (ContinuousLinearMap.id ℝ (F →L[ℝ] G)) (hWs t) hu)).trans
    ((add_le_add ((jetNorm_sum_le he n _ hs).trans (Finset.sum_le_sum fun i _ =>
        (ht i _ (contMDiff_frameDeriv' he i hu)).trans
          (mul_le_mul_of_nonneg_left (jetNorm_frameDeriv_le n u i) hδ0.le)))
      ((htW u hu).trans (mul_le_mul_of_nonneg_left (jetNorm_mono n.le_succ u) hδ0.le))).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (jetNorm_nonneg _ _)
  rw [hδ, mul_div, ← add_div, div_le_iff₀ (by positivity)]
  nlinarith

end FarTopology.InstantonClosed.Cylinder
