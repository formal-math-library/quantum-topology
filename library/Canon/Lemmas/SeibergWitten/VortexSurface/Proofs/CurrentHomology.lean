/-
The homology of the currents over a ring.
-/
import Canon.Lemmas.EmbeddedContact.Regular.ActionDecrease
import Canon.Lemmas.MonopoleFloer.Levels.ModTwo
import Canon.Lemmas.FurtherProofs.SurgeryFrame.Proofs.OrientedFrame
import Canon.Lemmas.SeibergWitten.VortexSurface.FromHomology
import Canon.Lemmas.SeibergWitten.VortexSurface.ThinChange
import Canon.Lemmas.SeibergWitten.VortexSurface.Proofs.Counterpart
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The homology of the currents

The “from” cohomology is that of the complexes of the contact form for large perturbations. For each
level the contact form is changed in tubes so thin that the levels below it hardly change; then the
currents of index one give the complex below this level, over any ring over which they count the
flow lines.

## Main result

* `SeibergWitten.VortexSurface.exists_matrixHomology_equiv`
-/

open EmbeddedContact FarFloer.Taubes Filter MonopoleFloer MonopoleFloer.LevelComplex
open FurtherProofs.MonopoleKnot Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : Y) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)}
  {s₀ t : Manifold.VectorFieldClass (𝓡 3) Y}

/-- **The homology of the currents** over a ring over which they count the flow lines. -/
theorem exists_matrixHomology_equiv {A : Type} [CommRing A] [Nontrivial A]
    [Fact (∀ u : Aˣ, u * u = 1)] {d : FarFloer.Taubes.OrientationData α J}
    (hR : HasLineCounts o d Γ A) (hR' : SliceDatum.HasOppositeCounts A)
    (hα : Manifold3.IsContactForm o α) (hn : Manifold3.IsNondegenerateReeb α)
    (hJ : IsRegularStructure α J) (hs₀ : Manifold3.IsContactSpinClass o α s₀)
    (ht : SmoothEulerStructure.IsTranslate Γ s₀ t) {W : ModuleCat.{0} ℤ}
    (hW : IsHatCohomology o t W) :
    ∃ (N : ℕ) (K : LevelComplex N ℤ), Nonempty (K.totalHomology ≃ₗ[ℤ] W) ∧
      matrixEndomorphism (fun p m => (integralCount d Γ p m : A)) ∘ₗ
        matrixEndomorphism (fun p m => (integralCount d Γ p m : A)) = 0 ∧
      Nonempty (matrixHomology (fun p m => (integralCount d Γ p m : A)) ≃ₗ[A]
        (K.map (Int.castRingHom A)).totalHomology) := by
  obtain ⟨f⟩ := FurtherProofs.SurgeryFrame.nonempty_orientedFrame o
  obtain ⟨P, v, hP, hPJ, hPt, c, hc⟩ := exists_isReebPath f hα hJ.isCompatibleStructure t
  obtain ⟨N, hN, hNP, hN0, hK⟩ := hP.exists_isClose hPt hW
  obtain ⟨K₀, ⟨e₀⟩, hK₀, hPne, hclose⟩ := hK c
  obtain ⟨s, hs⟩ := exists_sign (R := ℤ) hN
  have hfin (b : ℝ) : {m : Generator α Γ | action α m.1 ≤ b}.Finite :=
    ((EmbeddedContact.finite_setOf_action_le hα hn b).preimage
      (f := fun m : Generator α Γ => m.1) Subtype.val_injective.injOn).subset
        fun m hm => ⟨m.2.1.1, hm⟩
  have key (j : ℕ) : ∃ (D : ℝ → ℝ → Set (LevelComplex N ℤ)) (L : ℝ),
      j ≤ L ∧ (∀ r, Monotone (D r)) ∧
      (∀ S : Set ℤ, S.Finite → ∀ᶠ r in atTop, ∃ δ > 0, ∀ K ∈ reebComplexes P N c r δ,
        ∀ K' ∈ D r δ, IsClose S j (1 / (j + 1)) K K') ∧
      ∃ d' : Generator α Γ → ZMod N, ∀ S : Set ℤ, S.Finite → ∀ η > 0,
        ∀ᶠ r in atTop, ∀ δ > 0, ∃ K ∈ D r δ, ∃ w ε,
          IsCounterpart (fun m => action α m.1) (fun p m => (integralCount d Γ p m : A)) d' S L η
            ((K.twist (periodic_two hs)).map (Int.castRingHom A)).withoutAction w ε := by
    by_contra hG
    obtain ⟨b, hjb, hb⟩ : ∃ b : ℝ, j ≤ b ∧ (Generator α Γ →
        ∃ m : Generator α Γ, action α m.1 ≤ b) := by
      cases isEmpty_or_nonempty (Generator α Γ) with
      | inl _ => exact ⟨j, le_rfl, isEmptyElim⟩
      | inr h => exact ⟨max j (action α h.some.1), le_max_left _ _,
          fun _ => ⟨h.some, le_max_right _ _⟩⟩
    obtain ⟨L, hL, hL'⟩ := (Ioo_infinite (lt_add_one b)).exists_notMem_finset
      ((hfin (b + 1)).image fun m => action α m.1).toFinset
    obtain ⟨n, T, ρ, Ψ, H, k, g, C, hT, hΨ, hd, hk, hg, hkΨ, h⟩ := exists_isCounterpart hR hR' hα
      hn hJ hs₀ ht hP hPJ hPt hNP hs (L := L)
      (fun m hm => hL' ((Set.Finite.mem_toFinset _).2 ⟨m, hm.le.trans hL.2.le, hm⟩))
      fun m => (hb m).imp fun _ h => h.trans hL.1.le
    obtain ⟨δ, h', P', α', v', c', hP', hc', hth, h⟩ := ((hP.eventually_isClose hc hNP hN0 hT hΨ hd
      hk hg hkΨ C j (by positivity : (0 : ℝ) < 1 / (j + 1))).and h).exists
    exact hG ⟨reebComplexes P' N c', L, hjb.trans hL.1.le,
      fun r => P'.opposite.monotone_complexes _ _ _ _ _ _, h' P' α' v' c' hP' hc' hth, h⟩
  choose D L hL hmono hcl hd using key
  obtain ⟨h, e⟩ := nonempty_matrixHomology_equiv_of_isClose (Int.castRingHom A) hfin
    (fun p m h => hJ.lt_of_integralCount_ne_zero hα hn f.isFrame fun h0 => h (by
      rw [h0, Int.cast_zero]))
    (periodic_two hs) hK₀ hPne (fun r => P.opposite.monotone_complexes _ _ _ _ _ _) hclose hmono
    hcl hL hd
  obtain ⟨e₁⟩ := K₀.nonempty_totalHomology_twist_equiv (periodic_two hs)
  exact ⟨N, K₀.twist (periodic_two hs), ⟨e₁.trans e₀⟩, h, e⟩

end SeibergWitten.VortexSurface
