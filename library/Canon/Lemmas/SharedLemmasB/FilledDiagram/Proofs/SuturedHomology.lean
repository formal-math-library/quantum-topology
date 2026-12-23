/-
Sutured Floer homology of a closed three-manifold without a ball.
-/
import Canon.FloerAnalysis.HatSquaresToZero.Proofs
import Canon.Lemmas.SharedLemmasB.FilledDiagram.Witnesses.HatHomology
import Canon.Lemmas.FloerApplications.Signs.Balanced.Proofs.BasedBalance
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.FloerInputs
import Canon.Lemmas.FloerAnalysis.Flavours.PlusChain
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.TotalHat

/-!
# Sutured Floer homology of a closed manifold without a ball

An admissible diagram of a closed three-manifold has finitely many discs for a generic path, so for
a balanced diagram inside it, away from the basepoint and with a connected rest, the hat groups of
the closed manifold are the sutured Floer homology of the balanced diagram.

## Main results

* `SharedLemmasB.IsFilledBy.isSFH`: over the integers.
* `SharedLemmasB.IsFilledBy.isTotalHatHomology_iff`: over the field with two elements.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace SharedLemmasB

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o' : Manifold.Orientation (𝓡 3) Y} {H : AnalyticDiagram o'}

/-- **An admissible diagram has finitely many counted discs** for a generic path, also together with
another generic property. -/
theorem holdsForGenericPath_and_hasFiniteHatOrbits (hH : H.IsAdmissible)
    {Q : H.StructurePath → Prop} (hQ : H.HoldsForGenericPath Q) :
    H.HoldsForGenericPath fun J' => Q J' ∧ HasFiniteHatOrbits H J' := by
  rcases Nat.eq_zero_or_pos (H.genus + 1 - 1) with hd | hd
  · have key : ∀ {n : ℕ}, n = 0 → ∀ {a b : Fin n → Set H.Surface}
        {x y : SymmetricProductSpace H.Surface n} (φ : WhitneyClass (torus a) (torus b) x y),
        ¬ HasClassMaslovIndex SymmetricProductSpace.mk a b φ 1 := by
      rintro n rfl a b x y φ hφ
      simpa using (PointModel.hasClassMaslovIndex_iff SymmetricProductSpace.mk a b φ 1).1 hφ
    obtain ⟨U, hU, hU0, S, hS, hSd, h⟩ := hQ
    refine ⟨U, hU, hU0, S, hS, hSd, fun J hJ => ⟨h J hJ, fun x y => ?_⟩⟩
    have : IsEmpty (FilledDiscs.Orbits J.1 (IsFilling.IsHatClass H.lower H.upper H.basepoint
      (x := x.1) (y := y.1))) := ⟨fun t => key hd t.1.1 ((t.1.2.1 1).2 rfl)⟩
    infer_instance
  · refine AnalyticBridge.holdsForGenericPath_and_data hd hQ ?_
    obtain ⟨S, hS, hSd, h⟩ := hatDifferential_finite_comp_self_eq_zero_and_filtered_proved
      (AnalyticBridge.pointed H hd) (FlavourLevels.isAdmissible_pointed H hd hH)
      (AnalyticBridge.data H hd)
    refine ⟨S, hS, hSd, fun J hJ x y => ?_⟩
    obtain ⟨h1, h2, -⟩ := h J hJ
    exact FarFloer.Signs.finite_sigma_of_classes
      (((h1 x).preimage (sigma_mk_injective (i := y)).injOn).subset fun φ hφ =>
        ⟨fun _ => hφ.1.2, (hφ.1.1 1).2 rfl, hφ.2⟩)
      fun φ hφ => h2 x y φ (fun _ => hφ.2) ((hφ.1 1).2 rfl)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : Sutured.SuturedManifold o} {D : Sutured.BalancedDiagram γ} [Nonempty D.Surface]
  {T : Sutured.SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}
  {e : OpenPartialHomeomorph D.Surface H.Surface} {G : D.SymProduct → H.SymProduct}

namespace IsFilledBy

variable (h : IsFilledBy T H e G) (hcon : IsPreconnected e.targetᶜ) (hH : H.IsAdmissible)

include h hcon hH

/-- **The hat group over `ℤ` of the closed manifold is a sutured Floer homology** of the manifold of
the balanced diagram. -/
theorem isSFH (hD : D.IsAdmissible) (or : H.Orientations) {A : Type*} [AddCommGroup A]
    (hA : H.HoldsForGenericPath fun J => Nonempty (H.integralHomology or J .hat univ ≃+ A)) :
    γ.IsSFH A := by
  obtain ⟨F', hF'⟩ := id H.exists_isNearlySymmetric
  obtain ⟨res, hres, -⟩ := h.exists_restriction_integralHomology hcon
  refine ⟨D, hD, .inr ⟨inferInstance, T, res or, ?_⟩⟩
  refine (h.holdsForGenericPath_closed_iff.1
    (holdsForGenericPath_and_hasFiniteHatOrbits hH hA)).mono fun J hJ => ?_
  obtain ⟨J', hJ', hc, -⟩ := h.exists_carriesPath hF'.1.2.2.1 J.2.1.1
  obtain ⟨⟨E⟩, hfin⟩ := hJ J' hJ' hc
  obtain ⟨E'⟩ := hres or J J' hJ' hc hfin univ univ fun _ _ _ => iff_of_true trivial trivial
  exact ⟨E'.trans E⟩

/-- **The total hat group of the closed manifold** over the field with two elements is the homology
of the balanced diagram. -/
theorem isTotalHatHomology_iff [CompactSpace Y] [ConnectedSpace Y] (V : ModuleCat.{0} (ZMod 2)) :
    IsTotalHatHomology o' V ↔
      T.HoldsForGenericPath fun J => Nonempty (D.homologyModTwo T J ≃ₗ[ZMod 2] V) := by
  obtain ⟨F', hF'⟩ := id H.exists_isNearlySymmetric
  constructor <;> intro hV
  · obtain ⟨W, hW, -, hu⟩ := FlavourLevels.exists_isTotalHatHomology BDC.moveInputs o'
    obtain ⟨E⟩ := hu V hV
    refine (h.holdsForGenericPath_closed_iff.1 (holdsForGenericPath_and_hasFiniteHatOrbits hH
      (FlavourLevels.holdsForGenericPath_totalHat BDC.moveInputs hW H hH))).mono fun J hJ => ?_
    obtain ⟨J', hJ', hc, -⟩ := h.exists_carriesPath hF'.1.2.2.1 J.2.1.1
    obtain ⟨⟨E₁⟩, hfin⟩ := hJ J' hJ' hc
    obtain ⟨E₂⟩ := h.nonempty_homologyModTwo_equiv hcon J hJ' hc hfin
    exact ⟨(E₂.trans E₁).trans E.symm⟩
  · obtain ⟨U, hU, hU0, S, hS, hSd, hP⟩ :=
      holdsForGenericPath_and_hasFiniteHatOrbits hH (h.holdsForGenericPath_iff.1 hV)
    refine ⟨H, hH, U, hU, hU0, S, hS, hSd, fun J' hJ' => ?_⟩
    obtain ⟨⟨J, hc, ⟨E⟩⟩, hfin⟩ := hP J' hJ'
    obtain ⟨E'⟩ := h.nonempty_homologyModTwo_equiv hcon J J'.2.1 hc hfin
    exact ⟨E'.symm.trans E⟩

end IsFilledBy

end SharedLemmasB
