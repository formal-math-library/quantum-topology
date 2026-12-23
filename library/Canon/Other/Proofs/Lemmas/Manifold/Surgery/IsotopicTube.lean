import Canon.Other.Proofs.Lemmas.Knot.FramingNumber
import Canon.Other.Proofs.Manifold.Surgery.Gluing

/-!
# Tubes carried back along an isotopy

An ambient isotopy from one link to another carries tubes of the second back to tubes of the first
with the same framings.
-/

noncomputable section

open scoped ContDiff Topology
open Function

namespace Canon

/-- An ambient isotopy and a change of parameter applied to two disjoint smooth loops keep their
Gauss integral. -/
theorem gaussLinkingIntegral_isotopy_comp (ψ : AmbientIsotopy) (g : CircleReparam)
    {γ δ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ) (hδ : ContDiff ℝ ∞ δ)
    (h : AreDisjointLoops γ δ) :
    gaussLinkingIntegral (fun t => ψ.toFun 1 (γ (g.toFun t)))
      (fun t => ψ.toFun 1 (δ (g.toFun t))) = gaussLinkingIntegral γ δ := by
  have hc : ∀ {f : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ ∞ (uncurry f) →
      Continuous (fun p : ℝ × ℝ => f p.1 p.2) ∧ Continuous fun p : ℝ × ℝ => deriv (f p.1) p.2 :=
    fun hf => ⟨hf.continuous, (contDiff_deriv_snd hf).continuous⟩
  have hA : ∀ {φ : ℝ → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ ∞ φ →
      ContDiff ℝ ∞ (uncurry fun u t => ψ.toFun u (φ ((g.path u).toFun t))) := fun hφ =>
    ψ.smooth.comp (contDiff_fst.prodMk (hφ.comp g.contDiff_path))
  have hd : ∀ u, AreDisjointLoops (fun t => ψ.toFun u (γ ((g.path u).toFun t)))
      fun t => ψ.toFun u (δ ((g.path u).toFun t)) := fun u =>
    ⟨((hA hγ).comp (contDiff_const.prodMk contDiff_id)).of_le (by simp),
      ((hA hδ).comp (contDiff_const.prodMk contDiff_id)).of_le (by simp),
      (periodic_comp_circleReparam h.periodic_left _).comp _,
      (periodic_comp_circleReparam h.periodic_right _).comp _,
      fun s t e => h.apply_ne _ _ (by simpa [ψ.left_inv] using congrArg (ψ.invFun u) e)⟩
  have key := gaussLinkingIntegral_eq_of_homotopy (hc (hA hγ)).1 (hc (hA hγ)).2 (hc (hA hδ)).1
    (hc (hA hδ)).2 hd 1 0
  simpa [CircleReparam.path, ψ.map_zero] using key

namespace Link

variable {L L' : Link} {e : Fin L.numComponents ≃ Fin L'.numComponents} {ψ : AmbientIsotopy}
  {g : Fin L.numComponents → CircleReparam}
  {τ : Fin L'.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}

/-- Tubes of `L'` carried back along the data of an isotopy from `L`. -/
def pulledTube (e : Fin L.numComponents ≃ Fin L'.numComponents) (ψ : AmbientIsotopy)
    (g : Fin L.numComponents → CircleReparam)
    (τ : Fin L'.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) (i : Fin L.numComponents)
    (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  ψ.invFun 1 (τ (e i) ((g i).toFun p.1, p.2))

/-- The pulled back tubes are tubes. -/
theorem IsOpenTubeFamily.pulledTube (h : L'.IsOpenTubeFamily τ)
    (H : ∀ i t, ψ.toFun 1 (L.curve i t) = L'.curve (e i) ((g i).toFun t)) :
    L.IsOpenTubeFamily (pulledTube e ψ g τ) := by
  have hψ : ContDiff ℝ ∞ (ψ.invFun 1) := ψ.smooth_inv.comp (contDiff_prodMk_right 1)
  have hψ' : ContDiff ℝ ∞ (ψ.toFun 1) := ψ.smooth.comp (contDiff_prodMk_right 1)
  have hρ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℂ => ((g i).toFun p.1, p.2) := fun i =>
    ((g i).smooth.comp contDiff_fst).prodMk contDiff_snd
  refine
    { smooth := fun i => hψ.comp ((h.smooth (e i)).comp (hρ i))
      periodic := fun i t z => ?_
      deriv_bijective := fun i p => ?_
      eq_imp := fun i j p q hpq => ?_
      core := fun i t => ?_ }
  · simp only [Link.pulledTube, (g i).map_add_one, h.periodic]
  · have h1 := (hψ.differentiable (by simp) (τ (e i) ((g i).toFun p.1, p.2))).hasFDerivAt
    have h2 := ((h.smooth (e i)).differentiable (by simp) ((g i).toFun p.1, p.2)).hasFDerivAt
    have h3 : HasFDerivAt (fun p : ℝ × ℂ => ((g i).toFun p.1, p.2))
        ((deriv (g i).toFun p.1 • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
          (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
      ((((g i).differentiable p.1).hasDerivAt.comp_hasFDerivAt p hasFDerivAt_fst)).prodMk
        hasFDerivAt_snd
    unfold Link.pulledTube
    rw [show (fun p : ℝ × ℂ => ψ.invFun 1 (τ (e i) ((g i).toFun p.1, p.2))) =
      ψ.invFun 1 ∘ τ (e i) ∘ fun p => ((g i).toFun p.1, p.2) from rfl,
      (h1.comp p (h2.comp p h3)).fderiv]
    simp only [ContinuousLinearMap.coe_comp]
    refine Bijective.comp ?_ (Bijective.comp (h.deriv_bijective _ _) ?_)
    · have hid : (fderiv ℝ (ψ.toFun 1) (ψ.invFun 1 (τ (e i) ((g i).toFun p.1, p.2)))).comp
          (fderiv ℝ (ψ.invFun 1) (τ (e i) ((g i).toFun p.1, p.2))) =
            ContinuousLinearMap.id ℝ _ := by
        have h4 := (hψ'.differentiable (by simp) _).hasFDerivAt.comp _ h1
        rw [show ψ.toFun 1 ∘ ψ.invFun 1 = id from funext (ψ.right_inv 1)] at h4
        exact h4.unique (hasFDerivAt_id _)
      have hinj := LeftInverse.injective (g := fderiv ℝ (ψ.toFun 1) _)
        (f := fderiv ℝ (ψ.invFun 1) (τ (e i) ((g i).toFun p.1, p.2)))
        fun v => DFunLike.congr_fun hid v
      exact ⟨hinj, LinearMap.surjective_of_injective
        (f := (fderiv ℝ (ψ.invFun 1) (τ (e i) ((g i).toFun p.1, p.2))).toLinearMap) hinj⟩
    · have hne := ((g i).deriv_pos p.1).ne'
      refine ⟨fun v w hvw => ?_, fun w => ⟨(w.1 / deriv (g i).toFun p.1, w.2), ?_⟩⟩
      · simpa [Prod.ext_iff, hne] using hvw
      · simp [mul_div_cancel₀ _ hne]
  · have hτ := congrArg (ψ.toFun 1) hpq
    simp only [Link.pulledTube, ψ.right_inv] at hτ
    obtain ⟨he, hz, k, hk⟩ := h.eq_imp _ _ _ _ hτ
    obtain rfl := e.injective he
    exact ⟨rfl, hz, k, (g i).strictMono.injective (by rw [(g i).map_add_int]; exact hk)⟩
  · simp [Link.pulledTube, h.core, ← H, ψ.left_inv]

/-- The pulled back tubes have the same framings. -/
theorem HasTubeFramings.pulledTube {f : Fin L'.numComponents → ℤ}
    (hf : L'.HasTubeFramings τ f)
    (H : ∀ i t, ψ.toFun 1 (L.curve i t) = L'.curve (e i) ((g i).toFun t)) :
    L.HasTubeFramings (pulledTube e ψ g τ) (f ∘ e) := ⟨hf.1.pulledTube H, fun i => by
  obtain ⟨hd, hlk⟩ := hf.2 (e i)
  have h := hf.1
  have hδ : ContDiff ℝ ∞ fun t => τ (e i) (t, 1) :=
    (h.smooth _).comp (contDiff_id.prodMk contDiff_const)
  have hcur : L.curve i = fun t => ψ.symm.toFun 1 (L'.curve (e i) ((g i).toFun t)) :=
    funext fun t => (congrArg (ψ.invFun 1) (H i t) ▸ ψ.left_inv 1 _).symm
  have hG := gaussLinkingIntegral_isotopy_comp ψ.symm (g i) (L'.smooth (e i)) hδ hd
  rw [← hcur] at hG
  have hdis : AreDisjointLoops (L.curve i) fun t => Link.pulledTube e ψ g τ i (t, 1) :=
    ⟨(L.smooth i).of_le (by simp),
      (((h.pulledTube H).smooth i).comp (contDiff_id.prodMk contDiff_const)).of_le (by simp),
      L.periodic i, fun t => (h.pulledTube H).periodic i t 1, fun s t he => by
        rw [← (h.pulledTube H).core i s] at he
        exact zero_ne_one ((h.pulledTube H).eq_imp _ _ _ _ he).2.1⟩
  exact ⟨hdis, (congrArg round hG).trans hlk⟩⟩

end Link

end Canon
