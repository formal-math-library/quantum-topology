import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.BandExtension
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Doubling
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.EqualCountExtension
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.EqualGenus
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.MappingClass
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandNormalForm
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Equivalence
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Height
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.GluedTwist
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.OffPoints
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Relation

/-!
# Every surgery property passes to the double of the lower part

The saddles of index one of a flow with one source and one sink give a cut system of the middle
surface. Twists carry the image of this system under a regluing map back to it, and then an
isotopy makes the map linear in bands about the curves, so that it extends over the lower part.
Hence surgery on the manifold and surgery on the double of its lower part give the same manifolds.

## Main results

* `HeegaardFlow.MiddleSurface.isSurgeryGood_double_iff`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.HeegaardFlow.MiddleSurface

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M} (m : H.MiddleSurface)

/-- A gluing map of a closed manifold made of two copies of the lower part, one reversed,
preserves the orientation of the surface. -/
theorem isOrientationPreserving_of_isGluedAlong {N : ClosedOrientedManifold 3}
    {ψ : m.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ m.surface.carrier}
    (h : IsGluedAlong N (M.orientation.restrict H.lowPart) (-M.orientation.restrict H.lowPart)
      m.collarLow m.collarLow ψ) :
    IsOrientationPreserving m.surface.orientation m.surface.orientation ψ := by
  intro p
  have := m.connectedSpace
  have hb : ∀ y, Bijective (differential (𝓡 2) (𝓡 2) ψ y) := fun y =>
    bijective_differential (ψ.isLocalDiffeomorph y) (by simp)
  refine ((preservesOrientationAt_or_neg (o := m.surface.orientation)
    (o' := m.surface.orientation) (hb p))).resolve_right fun hp => ?_
  have hneg : IsOrientationPreserving m.surface.orientation (-m.surface.orientation) ψ :=
    fun y => PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun z _ => (ψ.contMDiff.of_le (by simp)).contMDiffAt) (fun z _ => hb z) (mem_univ p) hp
      (mem_univ y)
  set C := m.isCollar_collarLow
  set z : m.surface.carrier × ℝ := (p, 0)
  have hd := m.isLocalDiffeomorph_collarLow.mdifferentiable (n := ∞) (by simp)
  have hsrc : m.collarLow z ∈ (collarMap C C ψ).source := by
    rw [collarMap_source]; exact mem_range_self _
  have hΦ := h.collarMap_preservesOrientationAt C C hsrc
  -- the two ways round the square
  have h₁ : PreservesOrientationAt (m.surface.orientation.prod ManifoldOrientation.real)
      (-M.orientation.restrict H.lowPart) (collarMap C C ψ ∘ m.collarLow) z := by
    refine PreservesOrientationAt.comp (o' := M.orientation.restrict H.lowPart) ?_
      (m.preservesOrientationAt_collarLow z)
      ((collarMap C C ψ).mdifferentiableAt (by simp) hsrc) (hd _)
    exact preservesOrientationAt_neg_left_iff.1 hΦ
  have h₂ : PreservesOrientationAt (m.surface.orientation.prod ManifoldOrientation.real)
      (M.orientation.restrict H.lowPart) (m.collarLow ∘ collarTurn ψ) z := by
    refine PreservesOrientationAt.comp (m.preservesOrientationAt_collarLow _) ?_ (hd _)
      ((collarTurn ψ).mdifferentiable (by simp) _)
    have ht := preservesOrientationAt_collarTurn hneg z
    rwa [show (-m.surface.orientation).prod ManifoldOrientation.real =
      -(m.surface.orientation.prod ManifoldOrientation.real) from
      ManifoldOrientation.ext (funext fun y => prodOrientation_neg_left _ _), neg_neg] at ht
  rw [show collarMap C C ψ ∘ m.collarLow = m.collarLow ∘ collarTurn ψ from
    funext fun w => collarMap_apply _ _ ψ w.1 w.2] at h₁
  exact h₂.not_neg h₁

/-- A manifold glued from two copies of the lower part is, up to surgery and finitely many points,
the double. -/
theorem isSurgeryGood_double_of_isGluedAlong {N : ClosedOrientedManifold 3}
    (hT : ∀ (n : ℕ) (x y : Fin n → SimpleClosedCurve (𝓡 2) m.surface.carrier),
      IsCutSystem x → IsCutSystem y → ∃ T : m.surface.carrier → m.surface.carrier,
        IsTwistGenerated (𝓡 2) T ∧ ∀ i, T '' (y i).range = (x i).range)
    {φ : m.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ m.surface.carrier}
    (hN : IsGluedAlong N (M.orientation.restrict H.lowPart) (-M.orientation.restrict H.lowPart)
      m.collarLow m.collarLow φ) :
    IsSurgeryGood N ↔ IsSurgeryGood m.double := by
  have := m.connectedSpace
  obtain ⟨B⟩ := m.nonempty_saddleBands
  set en : Fin (H.zeros 1).card → H.zeros 1 := ⇑(H.zeros 1).equivFin.symm
  set x : Fin (H.zeros 1).card → SimpleClosedCurve (𝓡 2) m.surface.carrier :=
    fun i => B.core (en i)
  have hx : IsCutSystem x := B.isCutSystem_core en (H.zeros 1).equivFin.symm.injective
  have hφe : ∀ q, IsAnnularBand (𝓡 2) (φ ∘ B.band q) := fun q =>
    (B.isAnnularBand q).comp_diffeomorphism (φ := φ.toHomeomorph) ⟨φ.contMDiff, φ.symm.contMDiff⟩
  set y : Fin (H.zeros 1).card → SimpleClosedCurve (𝓡 2) m.surface.carrier :=
    fun i => (hφe (en i)).parallel 0
  have hyr : ∀ i, (y i).range = φ '' (x i).range := fun i => by
    change range (fun t => φ (B.band (en i) (t, 0))) = φ '' range (fun t => B.band (en i) (t, 0))
    exact (range_comp φ _)
  have hy : IsCutSystem y := by
    refine ⟨fun i j hij => ?_, ?_⟩
    · change Disjoint (y i).range (y j).range
      rw [hyr, hyr]
      exact disjoint_image_of_injective φ.injective (hx.1 hij)
    · have e : (⋃ i, (y i).range)ᶜ = φ '' (⋃ i, (x i).range)ᶜ := by
        simp only [hyr, ← image_iUnion]
        exact (image_compl_eq φ.bijective).symm
      rw [e]
      exact hx.2.image φ φ.continuous.continuousOn
  obtain ⟨T, hTg, hTy⟩ := hT _ x y hx hy
  obtain ⟨S, hS, hl, hr⟩ := hTg.exists_inverse
  set T' : m.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ m.surface.carrier :=
    ⟨⟨T, S, hl, hr⟩, hTg.contMDiff, hS.contMDiff⟩
  have hcore : ∀ q, range (fun t : ℝ => T (φ (B.band q (t, 0)))) =
      range fun t : ℝ => B.band q (t, 0) := fun q => by
    have h := hTy ((H.zeros 1).equivFin q)
    rw [hyr, ← image_comp, show x ((H.zeros 1).equivFin q) = B.core q by simp [x, en]] at h
    exact (range_comp (T ∘ φ) fun t : ℝ => B.band q (t, 0)).trans h
  obtain ⟨g, hg, ε, hε, hlin⟩ := exists_isIsotopicToIdIn_linear
    (e := fun q => T' ∘ (φ ∘ B.band q)) (e' := fun q => B.band q)
    (fun q => (hφe q).comp_diffeomorphism (φ := T'.toHomeomorph)
      ⟨T'.contMDiff, T'.symm.contMDiff⟩)
    B.isAnnularBand hcore B.disjoint_range_core isOpen_univ fun _ _ => mem_univ _
  have hgT : IsTwistGenerated (𝓡 2) (g ∘ T) :=
    (IsTwistGenerated.of_isotopy hg.isCompactlyIsotopicToId).comp hTg
  obtain ⟨N', hN'⟩ := hN.exists_isGluedAlong_of_isTwistGenerated m.isCollar_collarLow
    m.isCollar_collarLow hgT
  have hNN' := hN.isSurgeryEquivalent_of_isTwistGenerated m.isCollar_collarLow
    m.isCollar_collarLow hgT hN'
  obtain ⟨S', hS', hl', hr'⟩ := hgT.exists_inverse
  set ψ : m.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ m.surface.carrier :=
    φ.trans ⟨⟨g ∘ T, S', hl', hr'⟩, hgT.contMDiff, hS'.contMDiff⟩
  have hψN : IsGluedAlong N' (M.orientation.restrict H.lowPart)
      (-M.orientation.restrict H.lowPart) m.collarLow m.collarLow ψ := hN'
  have hψo := m.isOrientationPreserving_of_isGluedAlong hψN
  obtain ⟨e, δ, hδ, he⟩ := SaddleBands.exists_lowEquiv_collar B B ψ hψo (Equiv.refl _) fun q => by
    obtain ⟨σ, τ, hσ, hτ, h⟩ := hlin q
    refine ⟨σ, τ, 0, ε, hσ, hτ, hε, fun s t hs => ?_⟩
    rw [add_zero]
    exact h (s, t) hs
  have hoff := m.isHomeomorphicOffPoints_double hψN e hδ he
  exact ⟨fun hG => (hG.of_isSurgeryEquivalent hNN').of_isHomeomorphicOffPoints hoff,
    fun hG => (hG.of_isHomeomorphicOffPoints hoff.symm).of_isSurgeryEquivalent hNN'.symm⟩

/-- Every surgery on a manifold with a flow with one source and one sink has a presentation if
and only if every surgery on the double of the lower part has. -/
theorem isSurgeryGood_double_iff
    (hT : ∀ (n : ℕ) (x y : Fin n → SimpleClosedCurve (𝓡 2) m.surface.carrier),
      IsCutSystem x → IsCutSystem y → ∃ T : m.surface.carrier → m.surface.carrier,
        IsTwistGenerated (𝓡 2) T ∧ ∀ i, T '' (y i).range = (x i).range) :
    IsSurgeryGood M ↔ IsSurgeryGood m.double := by
  have hcard := m.card_zeros_two_eq fun n x y hx hy => by
    obtain ⟨T, hTg, h⟩ := hT n x y hx hy
    exact ⟨T, hTg.contMDiff.continuous, hTg.bijective, h⟩
  obtain ⟨e⟩ := nonempty_lowEquiv_of_card_eq (H₁ := H.reverse) (H₂ := H) <| by
    rw [show H.reverse.zeros 1 = H.zeros 2 from H.toLinearZeroFlow.reverse_zeros (by norm_num)]
    exact hcard
  obtain ⟨φ, hφ, hoff⟩ := m.exists_isHomeomorphicOffPoints_regluing e
  rw [← m.isSurgeryGood_double_of_isGluedAlong hT (m.isGluedAlong_regluing φ hφ)]
  exact ⟨fun hG => hG.of_isHomeomorphicOffPoints hoff,
    fun hG => hG.of_isHomeomorphicOffPoints hoff.symm⟩

end Canon.HeegaardFlow.MiddleSurface
