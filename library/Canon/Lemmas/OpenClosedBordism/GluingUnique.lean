/-
Gluings of equivalent open-closed cobordisms are equivalent.
-/
import Canon.Bordism.OpenClosed.Glue
import Canon.Lemmas.Bordism.Oriented.TwoGluingUnique
import Canon.Lemmas.OpenClosedBordism.Equiv

/-!
# Uniqueness of gluings of open-closed cobordisms

## Main results

* `OpenClosedBordism.IsGluing.equiv_of_equiv`: gluings of equivalent cobordisms are equivalent,
  so that gluing gives a composition of equivalence classes.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

noncomputable section

namespace OpenClosedBordism

variable {X Y Z : CompactOrientedCurve}

/-- A collar of the outgoing end is carried to the chosen one near the end by an
orientation-preserving diffeomorphism which fixes both ends. -/
theorem exists_diffeomorph_outCollar (W : OpenClosedBordism X Y)
    {c : EuclideanHalfSpace 1 × Y.carrier → W.carrier} (hc : IsEndCollar W.outEnd c) :
    ∃ (Φ : W.carrier ≃ₘ^∞⟮quarterPlane, quarterPlane⟯ W.carrier) (ε : ℝ), 0 < ε ∧
      W.orientation.Preserves W.orientation Φ ∧ (∀ x, Φ (W.inEnd x) = W.inEnd x) ∧
      (∀ y, Φ (W.outEnd y) = W.outEnd y) ∧
      ∀ p, halfLineCoord p.1 < ε → Φ (c p) = W.outCollar p := by
  obtain ⟨Φ, ε, hε, ho, hfix, hnear⟩ := W.exists_diffeomorph_collar_eq (N := Y) hc.1 hc.2.1
    W.isLocalDiffeomorph_outCollar W.injective_outCollar
    fun y => (hc.2.2 y).trans (W.outCollar_zero y).symm
  refine ⟨Φ, ε, hε, ho, fun x => hfix _ (W.inEnd_notMem_range_outCollar x), fun y => ?_, hnear⟩
  have h := hnear (halfLineMk 0, y) (by simpa using hε)
  rwa [hc.2.2 y, W.outCollar_zero y] at h

/-- A collar of the incoming end is carried to the chosen one near the end by an
orientation-preserving diffeomorphism which fixes both ends. -/
theorem exists_diffeomorph_inCollar (W : OpenClosedBordism X Y)
    {c : EuclideanHalfSpace 1 × X.carrier → W.carrier} (hc : IsEndCollar W.inEnd c) :
    ∃ (Φ : W.carrier ≃ₘ^∞⟮quarterPlane, quarterPlane⟯ W.carrier) (ε : ℝ), 0 < ε ∧
      W.orientation.Preserves W.orientation Φ ∧ (∀ x, Φ (W.inEnd x) = W.inEnd x) ∧
      (∀ y, Φ (W.outEnd y) = W.outEnd y) ∧
      ∀ p, halfLineCoord p.1 < ε → Φ (c p) = W.inCollar p := by
  obtain ⟨Φ, ε, hε, ho, hfix, hnear⟩ := W.exists_diffeomorph_collar_eq (N := X) hc.1 hc.2.1
    W.isLocalDiffeomorph_inCollar W.injective_inCollar
    fun x => (hc.2.2 x).trans (W.inCollar_zero x).symm
  refine ⟨Φ, ε, hε, ho, fun x => ?_, fun y => hfix _ (W.outEnd_notMem_range_inCollar y), hnear⟩
  have h := hnear (halfLineMk 0, x) (by simpa using hε)
  rwa [hc.2.2 x, W.inCollar_zero x] at h

/-- A gluing along any collars of the common end is a gluing along the chosen ones, after
diffeomorphisms of the two pieces which fix their ends. -/
theorem IsGluing.exists_chosen {W₁ : OpenClosedBordism X Y} {W₂ : OpenClosedBordism Y Z}
    {V : OpenClosedBordism X Z} {j₁ : W₁.carrier → V.carrier} {j₂ : W₂.carrier → V.carrier}
    (h : IsGluing W₁ W₂ V j₁ j₂) :
    ∃ (φ₁ : W₁.carrier ≃ₘ^∞⟮quarterPlane, quarterPlane⟯ W₁.carrier)
      (φ₂ : W₂.carrier ≃ₘ^∞⟮quarterPlane, quarterPlane⟯ W₂.carrier),
      BordismB.IsSeamGluing quarterPlane (𝓡∂ 1) W₁.outCollar W₂.inCollar W₁.orientation
          W₂.orientation V.orientation (j₁ ∘ φ₁) (j₂ ∘ φ₂) ∧
        (∀ x, j₁ (φ₁ (W₁.inEnd x)) = V.inEnd x) ∧ ∀ z, j₂ (φ₂ (W₂.outEnd z)) = V.outEnd z := by
  obtain ⟨⟨c₁, c₂, hc₁, hc₂, hg⟩, hi, hj⟩ := h
  obtain ⟨Φ₁, ε₁, hε₁, ho₁, hi₁, -, hn₁⟩ := W₁.exists_diffeomorph_outCollar hc₁
  obtain ⟨Φ₂, ε₂, hε₂, ho₂, -, hj₂, hn₂⟩ := W₂.exists_diffeomorph_inCollar hc₂
  refine ⟨Φ₁.symm, Φ₂.symm, hg.comp_of_collar_eq Φ₁.symm Φ₂.symm ho₁.diffeomorph_symm
    ho₂.diffeomorph_symm (lt_min hε₁ hε₂)
    (fun p hp => by rw [← hn₁ p (hp.trans_le (min_le_left _ _)), Φ₁.symm_apply_apply])
    (fun p hp => by rw [← hn₂ p (hp.trans_le (min_le_right _ _)), Φ₂.symm_apply_apply]),
    fun x => ?_, fun z => ?_⟩
  · conv_lhs => rw [← hi₁ x, Φ₁.symm_apply_apply]
    exact hi x
  · conv_lhs => rw [← hj₂ z, Φ₂.symm_apply_apply]
    exact hj z

variable {W₁ W₁' : OpenClosedBordism X Y} {W₂ W₂' : OpenClosedBordism Y Z}
  {V V' : OpenClosedBordism X Z}
  {j₁ : W₁.carrier → V.carrier} {j₂ : W₂.carrier → V.carrier}
  {j₁' : W₁'.carrier → V'.carrier} {j₂' : W₂'.carrier → V'.carrier}

/-- Gluings of equivalent pairs of cobordisms are equivalent. -/
theorem IsGluing.equiv_of_equiv (h : IsGluing W₁ W₂ V j₁ j₂)
    (h' : IsGluing W₁' W₂' V' j₁' j₂') (h₁ : W₁.Equiv W₁') (h₂ : W₂.Equiv W₂') :
    V.Equiv V' := by
  obtain ⟨φ₁, ho₁, ε₁, hε₁, hin₁, hout₁⟩ := h₁.symm.exists_near
  obtain ⟨φ₂, ho₂, ε₂, hε₂, hin₂, hout₂⟩ := h₂.symm.exists_near
  obtain ⟨χ₁, χ₂, hs, hsi, hsj⟩ := h.exists_chosen
  obtain ⟨χ₁', χ₂', hs', hsi', hsj'⟩ := h'.exists_chosen
  have hg := hs.comp_of_collar_eq φ₁ φ₂ ho₁ ho₂ (lt_min hε₁ hε₂)
    (fun p hp => hout₁ p (hp.trans_le (min_le_left _ _)))
    (fun p hp => hin₂ p (hp.trans_le (min_le_right _ _)))
  obtain ⟨Φ, hΦ, hΦ₁, hΦ₂⟩ := hg.exists_diffeomorph hs' W₁'.injective_outCollar
  have h0 : ∀ {ε : ℝ}, 0 < ε → halfLineCoord (halfLineMk 0) < ε := fun hε => by simpa using hε
  refine ⟨Φ, hΦ, fun x => ?_, fun z => ?_⟩
  · have e : φ₁ (W₁'.inEnd x) = W₁.inEnd x := by
      simpa only [inCollar_zero] using hin₁ (halfLineMk 0, x) (h0 hε₁)
    calc Φ (V.inEnd x) = Φ (((j₁ ∘ χ₁) ∘ φ₁) (W₁'.inEnd x)) := by
          rw [comp_apply, comp_apply, e, hsi x]
      _ = j₁' (χ₁' (W₁'.inEnd x)) := hΦ₁ _
      _ = V'.inEnd x := hsi' x
  · have e : φ₂ (W₂'.outEnd z) = W₂.outEnd z := by
      simpa only [outCollar_zero] using hout₂ (halfLineMk 0, z) (h0 hε₂)
    calc Φ (V.outEnd z) = Φ (((j₂ ∘ χ₂) ∘ φ₂) (W₂'.outEnd z)) := by
          rw [comp_apply, comp_apply, e, hsj z]
      _ = j₂' (χ₂' (W₂'.outEnd z)) := hΦ₂ _
      _ = V'.outEnd z := hsj' z

end OpenClosedBordism
