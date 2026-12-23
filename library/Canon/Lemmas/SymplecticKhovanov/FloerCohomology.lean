/-
Floer cohomology of closed Lagrangian submanifolds with trivial first homology.
-/
import Canon.Lemmas.FurtherNotions.KahlerFloer.ConnectedGrading
import Canon.Lemmas.FurtherProofs.SeidelSmith.FloerDataExists
import Canon.Lemmas.FurtherProofs.SeidelSmith.RegularPathExists
import Canon.Lemmas.Symplectic.FiniteHomology
import Canon.Lemmas.SymplecticKhovanov.IsotopicImage

/-!
# Floer cohomology in the fibres of the adjoint quotient

Seidel and Smith take closed connected Lagrangian submanifolds with trivial first homology.  In a
fibre of the adjoint quotient these have gradings and data for Floer cohomology, and the cohomology
does not depend on the choices, except for a shift of the degrees.

## Main results

* `EmbeddedKahler.FloerData.exists_of_finite_homology`
* `EmbeddedKahler.FloerData.exists_cohomology_equiv`
-/

open AlgebraicTopology EmbeddedKahler FurtherTheory.SymplecticKhovanov Function Set
open KhovanovStudies.SymplecticKhovanov SeidelSmith SeidelSmith.Transport SymplecticKhovanov
open scoped ContDiff

namespace EmbeddedKahler

variable {n : ℕ} {μ : Fin (2 * n) → ℂ} {L L₀ L₁ : Set (Slice n)} {θ θ' θ₀ θ₁ θ₀' θ₁' : Slice n → ℝ}

/-- Two gradings of a connected Lagrangian submanifold are the same up to an integer. -/
theorem IsGradedLagrangian.exists_areJoined (hn : 1 ≤ n) (hμ : Injective μ)
    (h : IsGradedLagrangian (fibre n μ) (fibreVolume n) L θ) (hc : IsCompact L)
    (hL : IsPreconnected L) (h' : IsGrading (fibreVolume n) L θ') : ∃ m : ℤ,
      AreJoined (fibreVolume n) (fun _ => fibre n μ) L θ L fun y => θ' y + m := by
  obtain ⟨k, hk, hkL⟩ := exists_contDiff_primitive h hc.isClosed
  obtain ⟨f, hf, hfL⟩ :=
    (isRegularFibre_fibre hn hμ).exists_isExactPath hc h.2.1 hk hkL
      (.refl (isRegularFibre_fibre hn hμ).isSymplecticSubmanifold h.1)
  simp only [← level_fibreEquation hn] at hf ⊢
  have h₁ := hf.exists_areJoined (isTameFamily_fibreEquation hn) (isVolumeFamily_fibreEquation hn)
    (fun _ _ => hμ) hL h.2.2.2.2 (by rwa [hfL])
  rwa [hfL] at h₁

namespace FloerData

/-- An integer that is added to the second grading moves the cohomology. -/
theorem cohomology_shiftSecond (D : FloerData (fibre n μ) (fibreVolume n) L₀ θ₀ L₁ θ₁) (m k : ℤ) :
    Nonempty ((shiftSecond D m).cohomology (k + m) ≃ₗ[ZMod 2] D.cohomology k) :=
  nonempty_gradedCohomology_shift (D := D.differential)
    (C := fun i => Finsupp.supported _ _ {x | (shiftSecond D m).HasDegree x i})
    (fun i => congrArg (Finsupp.supported _ _)
      (Set.ext fun x => (hasDegree_shiftSecond D m x i).symm)) k

/-- **All data for two connected Lagrangian submanifolds give one cohomology**, up to a shift of the
degrees. -/
theorem exists_cohomology_equiv (hn : 1 ≤ n) (hμ : Injective μ) (h₀ : IsPreconnected L₀)
    (h₁ : IsPreconnected L₁) (D : FloerData (fibre n μ) (fibreVolume n) L₀ θ₀ L₁ θ₁)
    (D' : FloerData (fibre n μ) (fibreVolume n) L₀ θ₀' L₁ θ₁') :
    ∃ m : ℤ, ∀ k, Nonempty (D.cohomology (k + m) ≃ₗ[ZMod 2] D'.cohomology k) := by
  obtain ⟨a, ha⟩ := D.isGradedLagrangian_fst.exists_areJoined hn hμ D.isCompact_fst h₀
    D'.isGradedLagrangian_fst.2.2.2.2
  obtain ⟨b, hb⟩ := D.isGradedLagrangian_snd.exists_areJoined hn hμ D.isCompact_snd h₁
    (shiftFloer D' a).isGradedLagrangian_snd.2.2.2.2
  simp only [← level_fibreEquation hn] at ha hb
  refine ⟨b, fun k => ?_⟩
  obtain ⟨e⟩ := nonempty_cohomology_equiv_of_areJoined (isTameFamily_fibreEquation hn)
    (isVolumeFamily_fibreEquation hn) (finrank_slice_eq_add n) (b := fun _ => μ) contDiff_const
    (fun _ _ => hμ) ha hb (level_fibreEquation hn μ) (level_fibreEquation hn μ) D
    (shiftSecond (shiftFloer D' a) b) (k + b)
  obtain ⟨e₁⟩ := cohomology_shiftSecond (shiftFloer D' a) b k
  obtain ⟨e₂⟩ := cohomology_shiftFloer D' a k
  exact ⟨(e.trans e₁).trans e₂⟩

/-- **The Floer cohomology of Seidel and Smith.**  Two closed connected Lagrangian submanifolds with
finite first homology have gradings and data for Floer cohomology, and all of these give one
cohomology, up to a shift of the degrees. -/
theorem exists_of_finite_homology (hn : 1 ≤ n) (hμ : Injective μ) {L : Fin 2 → Set (Slice n)}
    (hs : ∀ i, L i ⊆ fibre n μ) (hL : ∀ i, HigherBord.IsSubmanifold (2 * n) (L i))
    (h : ∀ i, ∀ y ∈ L i, ∀ v ∈ tangent (L i) y, ∀ w ∈ tangent (L i) y, symplecticForm v w = 0)
    (hc : ∀ i, IsCompact (L i)) (hL' : ∀ i, IsConnected (L i))
    [∀ i, Finite (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (L i)))] :
    (∃ θ₀ θ₁, Nonempty (FloerData (fibre n μ) (fibreVolume n) (L 0) θ₀ (L 1) θ₁)) ∧
      ∀ (θ₀ θ₁ θ₀' θ₁' : Slice n → ℝ)
        (D : FloerData (fibre n μ) (fibreVolume n) (L 0) θ₀ (L 1) θ₁)
        (D' : FloerData (fibre n μ) (fibreVolume n) (L 0) θ₀' (L 1) θ₁'),
        ∃ m : ℤ, ∀ k, Nonempty (D.cohomology (k + m) ≃ₗ[ZMod 2] D'.cohomology k) := by
  obtain ⟨M, _, _, -, _, ι, hι, hr⟩ := exists_isKahlerEmbedding_fibre hn hμ
  have hη := isVolumeFormOn_fibre hn hμ
  have key (i : Fin 2) : ∃ θ, IsGradedLagrangian (fibre n μ) (fibreVolume n) (L i) θ := by
    have := (hL i).locallyPathConnectedSpace
    have := isConnected_iff_connectedSpace.1 (hL' i)
    have : PathConnectedSpace (L i) := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    obtain ⟨f, hf, hfL⟩ := exists_primitive_of_finite_homology (hL i) (hc i) (hL' i) (h i)
    obtain ⟨θ, hθ⟩ := FurtherNotions.KahlerFloer.exists_isGrading_of_finite_homology hι (hr ▸ hη)
      (hr ▸ hs i) (hL i) (h i)
    exact ⟨θ, hs i, hL i, h i, ⟨univ, f, isOpen_univ, subset_univ _, hf.contDiffOn, hfL⟩, hθ⟩
  choose θ hθ using key
  refine ⟨⟨θ 0, θ 1, nonempty_floerData (isRegularFibre_fibre hn hμ) (finrank_slice_eq_add n) hι hr
    hη (hθ 0) (hθ 1) (hc 0) (hc 1) fun K φ hK hcK ht => ?_⟩, fun _ _ _ _ D D' =>
      D.exists_cohomology_equiv hn hμ (hL' 0).isPreconnected (hL' 1).isPreconnected D'⟩
  have h₀ := hθ 0
  rw [← hr] at h₀ hK
  exact exists_isRegularPath hι h₀ hK (hc 0) hcK ht

end FloerData

end EmbeddedKahler
