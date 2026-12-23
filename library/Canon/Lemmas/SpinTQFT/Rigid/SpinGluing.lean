/-
Gluings of spin bordisms exist.
-/
import Canon.Bordism.SpinBordism
import Canon.Lemmas.Bordism.GluingExists
import Canon.Lemmas.SpinTQFT.Rigid.BordismGluing

/-!
# Gluings of spin bordisms

A map that agrees with the collars near an end carries the adapted frames of that end to adapted
frames, so restrictions to ends pass along pull-backs that fix these frames.  So any two spin
bordisms with one middle surface have a gluing, whose restrictions are those of the outer ends.

## Main results

* `BordismB.IsEndFrame.push`, `BordismB.IsSpinRestriction.of_isPullback`
* `BordismB.SpinBordism.exists_isGluing_of`, `BordismB.ExtendedSpinBordism.exists_isGluing`
-/

open scoped Manifold ContDiff Topology
open Module Set Function Filter Manifold.OrientedFrameBundle

noncomputable section

namespace BordismB

variable {m : ℕ} {A B C D P : ClosedOrientedManifold m} {W : BordismB A B} {Z : BordismB C D}
  {c : EuclideanHalfSpace 1 × P.carrier → W.carrier}
  {c' : EuclideanHalfSpace 1 × P.carrier → Z.carrier} {f : W.carrier → Z.carrier}

/-- A map agreeing with the collar near the end carries adapted frames to adapted frames. -/
theorem IsEndFrame.push (hf : W.orientation.Preserves Z.orientation f)
    (hc : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) 1 f)
    (hcd : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c)
    (he : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × P.carrier,
      p.1.1 0 < ε → f (c p) = c' p)
    {s : ℝ} {p : Manifold.OrientedFrameBundle P.orientation}
    {a : Manifold.OrientedFrameBundle W.orientation} (h : W.IsEndFrame c s p a) :
    Z.IsEndFrame c' s p (Manifold.OrientedFrameBundle.push hf hc a) := by
  obtain ⟨ε, hε, he⟩ := he
  have h0 : (Manifold.halfLineMk 0).1 0 < ε := by simpa [Manifold.halfLineMk] using hε
  have hline : MDifferentiable (𝓡∂ 1) (𝓡∂ (m + 1)) fun t => c (t, p.1.1) :=
    (hcd.mdifferentiable (by simp)).comp (mdifferentiable_id.prodMk mdifferentiable_const)
  have hslice : MDifferentiable (𝓡 m) (𝓡∂ (m + 1)) fun x => c (Manifold.halfLineMk 0, x) :=
    (hcd.mdifferentiable (by simp)).comp (mdifferentiable_const.prodMk mdifferentiable_id)
  have hnear : (f ∘ fun t => c (t, p.1.1)) =ᶠ[𝓝 (Manifold.halfLineMk 0)] fun t => c' (t, p.1.1) := by
    filter_upwards [(Manifold.continuous_halfLineCoord.continuousAt.eventually_lt
      continuousAt_const (by simpa using hε) :
        ∀ᶠ t in 𝓝 (Manifold.halfLineMk 0), Manifold.halfLineCoord t < ε)] with t ht
    exact he (t, p.1.1) ht
  obtain ⟨g0, g1, g2⟩ := h
  refine ⟨(congrArg f g0).trans (he _ h0), ?_, fun i => ?_⟩
  · exact (congrArg (tangentMap (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) f) g1).trans
      ((tangentMap_comp_at _ (hc.mdifferentiable one_ne_zero _) (hline _)).symm.trans
        (Bundle.TotalSpace.ext hnear.self_of_nhds
          (heq_of_eq (DFunLike.congr_fun hnear.mfderiv_eq _))))
  · exact (congrArg (tangentMap (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) f) (g2 i)).trans
      ((tangentMap_comp_at _ (hc.mdifferentiable one_ne_zero _) (hslice _)).symm.trans
        (congrArg (fun g => tangentMap (𝓡 m) (𝓡∂ (m + 1)) g _) (funext fun x => he (_, x) h0)))

/-- A restriction to an end passes along a pull-back that fixes the adapted frames of the end. -/
theorem IsSpinRestriction.of_isPullback (hf : W.orientation.Preserves Z.orientation f)
    (hc : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) 1 f)
    (hcd : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c)
    (he : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × P.carrier,
      p.1.1 0 < ε → f (c p) = c' p)
    {s : ℝ} {q : Manifold.RigidSpinStructure W.orientation}
    {q' : Manifold.RigidSpinStructure Z.orientation}
    {σ : Manifold.RigidSpinStructure P.orientation}
    {S : Set (Manifold.OrientedFrameBundle W.orientation)}
    (hq : q.IsPullback f q' S) (hS : ∀ p a, W.IsEndFrame c s p a → a ∈ S)
    (h : W.IsSpinRestriction c s q σ) : Z.IsSpinRestriction c' s q' σ := by
  obtain ⟨k, hk, e⟩ := (Manifold.RigidSpinStructure.isPullback_iff hf hc).1 hq
  intro p₁ p₂ γ
  obtain ⟨a, b, γ', hγ', hv⟩ := h p₁ p₂ γ
  refine ⟨_, _, γ'.map (Manifold.OrientedFrameBundle.push hf hc).continuous,
    fun t => (hγ' t).push hf hc hcd he, ?_⟩
  rw [← hv, ← q.transport_toFun γ', e, PathTransport.gauge_toFun,
    hk a (hS p₁ a (by simpa using hγ' 0)), hk b (hS p₂ b (by simpa using hγ' 1))]
  simp only [inv_one, one_mul, mul_one]
  rfl

/-- A gluing of the bordisms underneath carries a spin structure making it one of spin bordisms. -/
theorem SpinBordism.exists_isGluing_of {S T U : SpinSurface} (W₁ : SpinBordism S T)
    (W₂ : SpinBordism T U) (X : BordismB S.surface U.surface)
    {j₁ : W₁.toBordismB.carrier → X.carrier} {j₂ : W₂.toBordismB.carrier → X.carrier}
    (h : BordismB.IsGluing W₁.toBordismB W₂.toBordismB X j₁ j₂) :
    ∃ (q : Manifold.RigidSpinStructure X.orientation) (h₀ : _) (h₁ : _),
      W₁.IsGluing W₂ ⟨X, q, h₀, h₁⟩ j₁ j₂ := by
  obtain ⟨q, hq₁, hq₂⟩ := h.exists_spin two_pos W₁.spin W₂.spin T.spin W₁.restricts_out
    W₂.restricts_in
  refine ⟨q, ?_, ?_, h, hq₁, hq₂⟩
  · exact W₁.restricts_in.of_isPullback h.preserves_left (h.contMDiff_left.of_le (by simp))
      W₁.toBordismB.isLocalDiffeomorph_inCollar.contMDiff h.exists_inCollar
      hq₁ fun p _ hp => Or.inl ⟨p, hp⟩
  · exact W₂.restricts_out.of_isPullback h.preserves_right (h.contMDiff_right.of_le (by simp))
      W₂.toBordismB.isLocalDiffeomorph_outCollar.contMDiff h.exists_outCollar
      hq₂ fun p _ hp => Or.inr ⟨p, hp⟩

namespace ExtendedSpinBordism

variable {S T U : ExtendedSpinSurface}

/-- A plain gluing of two spin bordisms carries a spin structure making it one of spin
bordisms, for the weight with the Maslov correction. -/
theorem exists_isGluing_of (W₁ : ExtendedSpinBordism S T) (W₂ : ExtendedSpinBordism T U)
    (X : BordismB S.toExtendedSurface.surface U.toExtendedSurface.surface)
    {j₁ : W₁.toExtendedBordismB.toBordismB.carrier → X.carrier}
    {j₂ : W₂.toExtendedBordismB.toBordismB.carrier → X.carrier}
    (h : BordismB.IsGluing W₁.toExtendedBordismB.toBordismB W₂.toExtendedBordismB.toBordismB X
      j₁ j₂) :
    ∃ (n : ℤ) (q : Manifold.RigidSpinStructure X.orientation) (h₀ : _) (h₁ : _),
      IsGluing W₁ W₂ ⟨⟨X, n⟩, q, h₀, h₁⟩ j₁ j₂ := by
  obtain ⟨β, hβ, -⟩ := T.toExtendedSurface.isLagrangian
  obtain ⟨q, h₀, h₁, hq⟩ := W₁.toSpinBordism.exists_isGluing_of W₂.toSpinBordism X h
  exact ⟨_, q, h₀, h₁, ⟨h, β, hβ, rfl⟩, hq.2⟩

/-- **Spin bordisms with one middle surface have a gluing.** -/
theorem exists_isGluing (W₁ : ExtendedSpinBordism S T) (W₂ : ExtendedSpinBordism T U) :
    ∃ (X : ExtendedSpinBordism S U)
      (j₁ : W₁.toExtendedBordismB.toBordismB.carrier → X.toExtendedBordismB.toBordismB.carrier)
      (j₂ : W₂.toExtendedBordismB.toBordismB.carrier → X.toExtendedBordismB.toBordismB.carrier),
      IsGluing W₁ W₂ X j₁ j₂ := by
  obtain ⟨X, j₁, j₂, h⟩ :=
    BordismB.exists_isGluing W₁.toExtendedBordismB.toBordismB W₂.toExtendedBordismB.toBordismB
  obtain ⟨n, q, h₀, h₁, hX⟩ := exists_isGluing_of W₁ W₂ X h
  exact ⟨⟨⟨X, n⟩, q, h₀, h₁⟩, j₁, j₂, hX⟩

end ExtendedSpinBordism

end BordismB

end
