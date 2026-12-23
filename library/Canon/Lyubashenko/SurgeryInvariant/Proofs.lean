import Canon.Lyubashenko.Proofs.FixedIntegral
import Canon.Lyubashenko.Proofs.IntegralInvariant
import Canon.Lyubashenko.Proofs.ModularTwistValues
import Canon.Lyubashenko.SurgeryInvariant.Statements

/-!
# Lyubashenko's surgery invariant: proof

Both families of categories have an integral of the coend that the antipode fixes, with nonzero
twist values: for the 3-modular ones these are `λ` and `λ⁻¹`.
-/

open scoped Manifold ContDiff
open Metric CategoryTheory MonoidalCategory

universe v v₁ u₁

namespace Lyubashenko

variable {n : ℕ}

/-- A framed link and any reorientation of it present the same values. -/
theorem isSphereLinkValue_reorient_iff {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C]
    [MonoidalCategory C] [RigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
    [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) {F : C}
    {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} (hF : TensorCat.IsDualCoend (𝟭 C) F i) (Λ : 𝟙_ C ⟶ F)
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (flips : Fin n → Bool) (t : k) :
    IsSphereLinkValue k hθ hF Λ ⟨L.toLink.reorient flips, L.framing⟩ t ↔
      IsSphereLinkValue k hθ hF Λ L t := by
  refine ⟨fun ⟨K, ⟨K', f, h1, h2, h3, h4⟩, hf⟩ => ?_, fun ⟨K, ⟨K', f, h1, h2, h3, h4⟩, hf⟩ => ?_⟩
  · exact ⟨K, ⟨K', f, h1, h2, h3, h4.trans ⟨Equiv.refl _, flips,
      (Knot.Link.reorient_reorient_self L.toLink flips).symm ▸ Knot.Link.IsotopicB.refl _,
      fun _ => rfl⟩⟩, hf⟩
  · exact ⟨K, ⟨K', f, h1, h2, h3, h4.trans ⟨Equiv.refl _, flips, Knot.Link.IsotopicB.refl _,
      fun _ => rfl⟩⟩, hf⟩

/-- A nonzero multiple of an identity is an isomorphism. -/
theorem isIso_smul_id {k : Type*} [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    {X : C} {c : k} (hc : c ≠ 0) : IsIso (c • 𝟙 X) :=
  ⟨c⁻¹ • 𝟙 X, by simp [smul_smul, hc], by simp [smul_smul, hc]⟩

/-- Lyubashenko's surgery invariant.

Route: the coend of a finite category is a Hopf algebra
(`TensorCat.IsDualCoendAntipode.exists_hopfObj`); where its pairing is nondegenerate, it has a
two-sided integral, unique up to a scalar, whose twist values are not zero
(`Lyubashenko.exists_coendIntegral`); the antipode fixes it
(`TensorCat.IsDualCoendAntipode.integral_comp_of_isIso`). For a 3-modular category these values are
`λ` and `λ⁻¹`, by the source's equations (2.1.1) and (2.1.2)
(`TensorCat.IsModularIntegral.comp_twist`). Then events of a sliced diagram contract through the
coend to an isotopy invariant of the framed link (`Lyubashenko.Contraction.linkNumber_eq_linkVal`,
`Lyubashenko.Contraction.linkVal_congr`), since the moves that join the framed diagrams of one link
(`Canon.SlicedTangle.IsNumberedDiagram.equivalent`) keep the contraction; the integral absorbs
parallel strands, the source's (7.2.1) (`Lyubashenko.Contraction.isAbsorbing_integral`), so band
slides keep it, and they keep the signature (`Canon.SpatialFramedLink.IsBandSlide.sigma_eq`);
juxtaposition with the kinked circles gives the blow-up
(`Lyubashenko.Contraction.normLinkVal_eq_of_isKirbyEquivalent`); then Kirby's theorem
(`Lyubashenko.isKirbyEquivalent_of_homeomorphPreserves`) and that of Lickorish and Wallace
(`Canon.lickorish_wallace_proved`, through `Lyubashenko.exists_sphereLink_isSurgery`) give the
invariant (`Lyubashenko.exists_integralInvariant`). Departure: blow-ups and band slides, as in the
second proof of the source, take the place of the Kirby–Fenn–Rourke moves of the first. -/
theorem surgery_invariant_proved {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) :
    (∀ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      ∃ M : BordismB.ClosedOrientedManifold 3,
        ConnectedSpace M.carrier ∧ Kirby.IsSurgery L M.carrier M.orientation) ∧
    (∀ M : BordismB.ClosedOrientedManifold 3, ConnectedSpace M.carrier →
      ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
        Kirby.IsSurgery L M.carrier M.orientation) ∧
    (∀ {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [Abelian D] (ι : C ⥤ D) [ι.Monoidal]
      (F : C) (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) (w : ι.obj F ⊗ ι.obj F ⟶ 𝟙_ D) (f : D)
      (π : ι.obj F ⟶ f) (μ : 𝟙_ D ⟶ f) (l : kˣ) (hF : TensorCat.IsDualCoend (𝟭 C) F i)
      (m : F ⊗ F ⟶ F) (ε : F ⟶ 𝟙_ C) (σ : 𝟙_ C ⟶ F),
      TensorCat.IsThreeModular k ι θ (ι.obj F) (fun X => ι.map (i X)) w π μ l →
      TensorCat.IsDualCoendMul (𝟭 C) hF m → TensorCat.IsCoendCounit (𝟭 C) F i ε →
      TensorCat.IsTwoSidedIntegral m ε σ → Functor.LaxMonoidal.ε ι ≫ ι.map σ ≫ π = μ →
      ∃ Z : BordismB.ClosedOrientedManifold 3 → k,
        (∀ (M M' : BordismB.ClosedOrientedManifold 3) (h : M.carrier ≃ₜ M'.carrier),
          M.orientation.HomeomorphPreserves M'.orientation h → Z M = Z M') ∧
        ∀ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
          ∃ τ : k, (∀ t : k, IsSphereLinkValue k hθ hF σ L t ↔ t = τ) ∧
            ∀ M : BordismB.ClosedOrientedManifold 3, Kirby.IsSurgery L M.carrier M.orientation →
              Z M = (l : k) ^ (-L.surgerySignature) * τ) ∧
    (IsAlgClosed k → TensorCat.IsFiniteTensorCategory k C → Simple (𝟙_ C) →
      (∃ (F : C) (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) (w : F ⊗ F ⟶ 𝟙_ C),
        TensorCat.IsLeftCoendPairing F i w) ∧
      ∀ (F : C) (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) (w : F ⊗ F ⟶ 𝟙_ C)
        (hF : TensorCat.IsDualCoend (𝟭 C) F i),
        TensorCat.IsLeftCoendPairing F i w →
        ∃ (m : F ⊗ F ⟶ F) (hm : TensorCat.IsDualCoendMul (𝟭 C) hF m) (ε : F ⟶ 𝟙_ C)
          (γ θF θF' : F ⟶ F),
          TensorCat.IsCoendCounit (𝟭 C) F i ε ∧ TensorCat.IsCoendAntipode (𝟭 C) hm γ ∧
          (∃ _ : HopfObj F, MonObj.mul = m ∧ ComonObj.counit = ε ∧ HopfObj.antipode = γ ∧
            TensorCat.IsCoendComul (𝟭 C) F i ComonObj.comul) ∧
          TensorCat.IsCoendTwist θ hF θF ∧ TensorCat.IsCoendTwist θ.symm hF θF' ∧
          (TensorCat.IsNondegeneratePairing w →
            (∃ Λ : 𝟙_ C ⟶ F, Λ ≠ 0 ∧ TensorCat.IsTwoSidedIntegral m ε Λ) ∧
            (∀ Λ Λ' : 𝟙_ C ⟶ F, Λ ≠ 0 → TensorCat.IsTwoSidedIntegral m ε Λ →
              TensorCat.IsTwoSidedIntegral m ε Λ' → ∃ c : k, Λ' = c • Λ) ∧
            ∀ Λ : 𝟙_ C ⟶ F, Λ ≠ 0 → TensorCat.IsTwoSidedIntegral m ε Λ →
              ∃ dp dm : k, Λ ≫ θF ≫ ε = dp • 𝟙 (𝟙_ C) ∧ Λ ≫ θF' ≫ ε = dm • 𝟙 (𝟙_ C) ∧
                IsSphereLinkValue k hθ hF Λ ⟨Knot.unknot.toSphere, fun _ : Fin 1 => 1⟩ dp ∧
                IsSphereLinkValue k hθ hF Λ ⟨Knot.unknot.toSphere, fun _ : Fin 1 => -1⟩ dm ∧
                dp ≠ 0 ∧ dm ≠ 0 ∧ (∃ c : k, c ≠ 0 ∧ c * dp * (c * dm) = 1) ∧
                ∃ Z : BordismB.ClosedOrientedManifold 3 → k,
                  (∀ (M M' : BordismB.ClosedOrientedManifold 3) (h : M.carrier ≃ₜ M'.carrier),
                    M.orientation.HomeomorphPreserves M'.orientation h → Z M = Z M') ∧
                  ∀ (n : ℕ)
                    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
                    ∃ τ : k, (∀ t : k, IsSphereLinkValue k hθ hF Λ L t ↔ t = τ) ∧
                      (∀ (flips : Fin n → Bool) (t : k),
                        IsSphereLinkValue k hθ hF Λ ⟨L.toLink.reorient flips, L.framing⟩ t ↔
                          t = τ) ∧
                      ∀ M : BordismB.ClosedOrientedManifold 3,
                        Kirby.IsSurgery L M.carrier M.orientation →
                        Z M = (dp ^ ((L.toLink.linkingMatrix L.framing).map
                            (Int.cast : ℤ → ℝ)).posInertia)⁻¹ *
                          (dm ^ ((L.toLink.linkingMatrix L.framing).map
                            (Int.cast : ℤ → ℝ)).negInertia)⁻¹ * τ ∧
                        (dp * dm = 1 → Z M = dp ^ (-L.surgerySignature) * τ))) := by
  refine ⟨fun n L => exists_connected_isSurgery L, fun M hM => exists_sphereLink_isSurgery M,
    ?_, ?_⟩
  · intro D _ _ _ ι _ F i w f π μ l hF m ε σ h3 hm hε hσ hμ
    obtain ⟨γ, hγ⟩ := hF.exists_isDualCoendAntipode
    obtain ⟨N, hN, hN'⟩ := hF.exists_twistAuto θ
    obtain ⟨hp, hq⟩ := h3.1.comp_twist hF hε hμ hN hN'
    have := isIso_smul_id (X := 𝟙_ C) l.ne_zero
    have : IsIso (σ ≫ N.hom ≫ ε) := by rwa [hp]
    obtain ⟨-, -, Z, hZ, hL⟩ := exists_integralInvariant h3.1.1.1.2.2.2.1 hθ hF hm hε hγ hN hN' hσ
      (hγ.integral_comp_of_isIso hm hε hσ (N.hom ≫ ε)) hp hq l.ne_zero (l⁻¹).ne_zero
    refine ⟨Z, hZ, fun n L => ?_⟩
    obtain ⟨τ, hτ, hM⟩ := hL n L
    exact ⟨τ, hτ, fun M hS => (hM M hS).trans
      (congrArg (· * τ) (inertia_normalisation_eq_signature l.mul_inv L))⟩
  · intro _ hC h1
    refine ⟨exists_isLeftCoendPairing hC h1, fun F i w hF hw => ?_⟩
    obtain ⟨m, hm⟩ := hF.exists_isDualCoendMul
    obtain ⟨ε, hε⟩ := hF.exists_isCoendCounit
    obtain ⟨γ, hγ⟩ := hF.exists_isDualCoendAntipode
    obtain ⟨N, hN, hN'⟩ := hF.exists_twistAuto θ
    obtain ⟨Δ, hΔ⟩ := hF.exists_coendComul
    have hΔ' : TensorCat.IsCoendComul (𝟭 C) F i Δ := ⟨hF, fun X => by simpa using hΔ X⟩
    obtain ⟨H, h₁, h₂, h₃, h₄⟩ := hγ.exists_hopfObj hm hε hΔ'
    refine ⟨m, hm, ε, γ, N.hom, N.inv, hε, hγ.isCoendAntipode hm,
      ⟨H, h₁, h₂, h₄, h₃ ▸ hΔ'⟩, hN, hN',
      fun hnd => ?_⟩
    obtain ⟨hex, huniq, hval⟩ := exists_coendIntegral hC h1 hθ hF hw hnd hm hε hN hN'
    refine ⟨hex, huniq, fun Λ hΛ0 hΛ => ?_⟩
    obtain ⟨dp, dm, hdp, hdm, hp0, hm0, hresc⟩ := hval Λ hΛ0 hΛ
    have := isIso_smul_id (X := 𝟙_ C) hp0
    have : IsIso (Λ ≫ N.hom ≫ ε) := by rwa [hdp]
    obtain ⟨hup, hum, Z, hZ, hL⟩ := exists_integralInvariant (isTensor hC h1).unit_end hθ hF hm hε
      hγ hN hN' hΛ (hγ.integral_comp_of_isIso hm hε hΛ (N.hom ≫ ε)) hdp hdm hp0 hm0
    refine ⟨dp, dm, hdp, hdm, hup, hum, hp0, hm0, hresc, Z, hZ, fun n L => ?_⟩
    obtain ⟨τ, hτ, hM⟩ := hL n L
    exact ⟨τ, hτ, fun flips t => (isSphereLinkValue_reorient_iff hθ hF Λ L flips t).trans (hτ t),
      fun M hS => ⟨hM M hS, fun h => (hM M hS).trans
        (congrArg (· * τ) (inertia_normalisation_eq_signature h L))⟩⟩

end Lyubashenko
