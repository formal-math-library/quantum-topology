/-
Small changes of the analytic choices are steps.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.SmallChanges.Proofs.CurveSteps
import Canon.Lemmas.RefinedNotions.SignedNaturality.SmallChanges.Proofs.ReadChanges
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.Perturbation

/-!
# Small changes are steps

Small changes of the analytic choices of a diagram, read on the surface of a pointed diagram, are a
continuous curve of paths over marked surfaces without low discs.  So the two ends are joined.

## Main results

* `RefinedNotions.SignedNaturality.isJoined_of_areJoinedBySmallChanges`: the ends are joined.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.SymFamily FurtherProofs.FloerNaturality
open StatementNotions
open FloerAnalysis.Degeneration (Cls)
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {X : BasedThreeManifold} {s : X.SpinClass} {Q : PointedDiagram}
  {B B' : AnalyticDiagram X.orientation} {K : B.StructurePath} {K' : B'.StructurePath}

/-- **Small changes are steps.** -/
theorem isJoined_of_areJoinedBySmallChanges (h : AreJoinedBySmallChanges .hat s K K')
    {Φ : Q.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ B.Surface}
    {Φ' : Q.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ B'.Surface} (H : IsDiagramMarking Q B Φ)
    (H' : IsDiagramMarking Q B' Φ') (hi : B'.inclusion ∘ Φ' = B.inclusion ∘ Φ)
    {S : Set Q.Generator} {m : Fin Q.k} (hR : ReadsGenerators B s Φ S) (hk : Q.k = 1)
    (hS : ∀ x ∈ S, ∀ y : Q.Generator, Nonempty (Cls Q.lower Q.upper x y) → y ∈ S)
    (hanti : FlavourLevels.HasDomainAntichain Q S) {A A' : AnalyticData Q}
    (hA : (markedData H.surface A).IsPath (H.path K))
    (hA' : (markedData H'.surface A').IsPath (H'.path K')) :
    ∃ (h₀ : HasNoLowHatDiscs S m H.surface (H.path K))
      (h₁ : HasNoLowHatDiscs S m H'.surface (H'.path K')),
      HatDatum.IsJoined ⟨H.surface, A, H.path K, hA, h₀⟩ ⟨H'.surface, A', H'.path K', hA', h₁⟩ := by
  obtain ⟨E, L, g, F, V, hV, hdiag, h0, h1, hall, hs, hsK⟩ := h
  obtain ⟨M, hM, hM'⟩ := exists_tupleMap Φ H.points_eq
  choose κ hκ G using fun t : ℝ => exists_isDiagramMarking (hall _ (smoothTransition_mem t)).1 H
  have hF : ∀ t x, Carries (Φ.trans (κ t)) x (F (Real.smoothTransition t) (M x)) := fun t x => by
    have := (hM x).trans ((hall _ (smoothTransition_mem t)).2.2.1 (M x))
    rwa [← hκ] at this
  have hG : ∀ t, ReadsGenerators (E (Real.smoothTransition t)) s (Φ.trans (κ t)) S := fun t => by
    have := readsGenerators_of_isImageDiagram (hall _ (smoothTransition_mem t)).1 hR
    rwa [← hκ] at this
  have hL : ∀ t, IsNearlySymmetricPathFor SymmetricProductSpace.mk
      (E (Real.smoothTransition t)).nearDiagonal (E (Real.smoothTransition t)).metric
      (L (Real.smoothTransition t)) := fun t =>
    isNearlySymmetricPathFor_of_isImageDiagram (hall _ (smoothTransition_mem t)).1
      (hall _ (smoothTransition_mem t)).2.2.1 (hall _ (smoothTransition_mem t)).2.2.2.2.2.1
      (hsK.comp_param (φ := fun r : ℝ => (Real.smoothTransition t, r))
        (contDiff_const.prodMk contDiff_id) fun r hr => ⟨smoothTransition_mem t, hr⟩)
  choose A₀ hA₀ using fun t => (G t).exists_data
  have hlow : ∀ t, HasNoLowHatDiscs S m (G t).surface ((G t).path (L (Real.smoothTransition t))) :=
    fun t => hasNoLowHatDiscs_path (G t) (hG t) (hall _ (smoothTransition_mem t)).2.2.2.2.2.2
  have hVP : ∀ t, ∀ r ∈ Icc (0 : ℝ) 1, ∀ x ∈ symmetricHomeomorph (G t).surface.map '' (M ⁻¹' V),
      ∀ v : Fin Q.d → ℂ, (G t).path (L (Real.smoothTransition t)) r x v = Complex.I • v := by
    rintro t r hr _ ⟨x, hx, rfl⟩
    exact path_apply_eq_smul (G t) (hF t) ((hL t).2.1 r hr _
      ((hall _ (smoothTransition_mem t)).2.2.2.2.1 hx))
  have hcurve : ∀ t₀, IsContinuousCurve (M ⁻¹' V) (fun t => (G (t₀ + t)).surface)
      fun t => (G (t₀ + t)).path (L (Real.smoothTransition (t₀ + t))) := fun t₀ => by
    have hm : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition (t₀ + t) :=
      Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id)
    refine isContinuousCurve_of_dependsSmoothly (hV.preimage M.continuous)
      (fun x hx => hdiag ((hM' x).1 hx)) ?_ (fun t => hVP (t₀ + t)) ?_
    · refine isSurfaceFamily_of_dependsSmoothly
        (fun t _ p => (G (t₀ + t)).surface.isOrientationPreservingOn p (mem_univ p)) ?_
      refine DependsSmoothly.congr ((hs.comp (E₁ := ℂ) (m := Φ) (A₁ := univ) (mapsTo_univ _ _)
        (fun z _ => Φ.isLocalDiffeomorph z) fun t ht z _ =>
          ((hall t ht).2.1 z).mdifferentiableAt (by simp)).comp_param hm fun t _ =>
            smoothTransition_mem _) (fun t _ z _ => .of_eq ?_) fun _ _ _ _ _ => rfl
      exact congrArg (· ∘ Φ) (hκ (t₀ + t))
    · obtain ⟨N, hN, hNs⟩ := (hsK.comp (E₁ := Fin Q.d → ℂ) (m := M)
        (A₁ := (repeatedTuples Q.Surface Q.d)ᶜ) (fun x hx => ((hM' x).2 hx).1)
        (fun x hx => ((hM' x).2 hx).2) fun p hp z hz =>
          ((hall p.1 hp.1).2.2.2.1 ⟨z, hz⟩).mdifferentiableAt (by simp)).comp_param
          (φ := fun p : ℝ × ℝ => (Real.smoothTransition (t₀ + p.1), p.2))
          (T' := univ ×ˢ Icc (0 : ℝ) 1) ((hm.comp contDiff_fst).prodMk contDiff_snd)
          fun p hp => ⟨smoothTransition_mem _, hp.2⟩
      exact ⟨N, fun p hp z hz v => mfderiv_map_path (G _) (hF _) (hN p hp z hz v), hNs⟩
  have key := isJoined_of_isContinuousCurve hk hS hanti (hV.preimage M.continuous)
    (fun x hx => hdiag ((hM' x).1 hx)) hcurve (fun t => hA₀ t _ (hL t)) hVP hlow 0 1
  have hend : ∀ t r, Real.smoothTransition t = r →
      ∀ C : (C : AnalyticDiagram X.orientation) × C.StructurePath, ⟨E r, L r⟩ = C →
        ∀ {Ψ : Q.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ C.1.Surface} (HΨ : IsDiagramMarking Q C.1 Ψ),
          C.1.inclusion ∘ Ψ = B.inclusion ∘ Φ → ∀ {A₁ : AnalyticData Q}
          (hA₁ : (markedData HΨ.surface A₁).IsPath (HΨ.path C.2)),
            ∃ h₁ : HasNoLowHatDiscs S m HΨ.surface (HΨ.path C.2), HatDatum.IsJoined
              ⟨(G t).surface, A₀ t, _, hA₀ t _ (hL t), hlow t⟩ ⟨HΨ.surface, A₁, _, hA₁, h₁⟩ := by
    rintro t _ rfl _ rfl Ψ HΨ hΨ A₁ hA₁
    obtain rfl : Ψ = Φ.trans (κ t) := Diffeomorph.ext fun p =>
      (E _).isDiagram.complexStructure.isEmbedding.injective ((congrFun hΨ p).trans
        ((congrFun (hall _ (smoothTransition_mem t)).1.2.2.2.1 (Φ p)).symm.trans
          (congrArg _ (congrFun (hκ t) (Φ p)).symm)))
    exact ⟨hlow t, .single (.data _ _ _ _ _ _ _)⟩
  obtain ⟨h₀, k₀⟩ := hend 0 0 (Real.smoothTransition.zero_of_nonpos le_rfl) _ h0 H rfl hA
  obtain ⟨h₁, k₁⟩ := hend 1 1 (Real.smoothTransition.one_of_one_le le_rfl) _ h1 H' hi hA'
  exact ⟨h₀, h₁, k₀.symm.trans (key.trans k₁)⟩

end RefinedNotions.SignedNaturality
