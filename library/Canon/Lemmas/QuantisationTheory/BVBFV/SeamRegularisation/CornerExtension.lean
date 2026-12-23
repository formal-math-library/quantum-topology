/-
The base form of a rest whose differential is smooth at the corner.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.CornerRest

/-!
# Extending across the corner

If the differential of a form on the squashed pairs is smooth at all heights, a primitive of it is
the form at fixed heights on the two sides, carried along the heights, plus the integral of the
differential along the segments from them.  The form less this primitive is closed off the corner
and can be changed around it.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.referencePrimitive`: the primitive.
* `QuantisationTheory.BVBFV.SeamRegularisation.cornerExtension`: the base form.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.referencePrimitive_properties`
* `QuantisationTheory.BVBFV.SeamRegularisation.cornerExtension_properties`
* `QuantisationTheory.BVBFV.SeamRegularisation.cornerExtension_of_near`
* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamCollar.isRestBase_cornerExtension`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

/-- Fixed heights on the two sides, at the width of the given ones. -/
def referenceHeights (δ : ℝ) (h : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-(δ / 4), δ / 4, h.2.2)

/-- The segment from the fixed heights. -/
def referenceSegment (δ : ℝ) (x : (ℝ × ℝ × ℝ) × ℝ) : ℝ × ℝ × ℝ :=
  (-(δ / 4) + (x.1.1 - -(δ / 4)) * Real.smoothTransition x.2,
    δ / 4 + (x.1.2.1 - δ / 4) * Real.smoothTransition x.2, x.1.2.2)

theorem contDiff_referenceSegment (δ : ℝ) : ContDiff ℝ ∞ (referenceSegment δ) :=
  (contDiff_const.add ((contDiff_fst.fst.sub contDiff_const).mul
    (Real.smoothTransition.contDiff.comp contDiff_snd))).prodMk
  ((contDiff_const.add ((contDiff_fst.snd.fst.sub contDiff_const).mul
    (Real.smoothTransition.contDiff.comp contDiff_snd))).prodMk contDiff_fst.snd.snd)

theorem referenceHeights_mem {δ : ℝ} {h : ℝ × ℝ × ℝ} (hh : h ∈ heightDomain δ) :
    referenceHeights δ h ∈ heightDomain δ ∧ h.2.2 < |(referenceHeights δ h).1| := by
  obtain ⟨-, -, h3, h4⟩ := hh
  have hd : |δ / 4| < δ := by rw [abs_of_pos (by linarith)]; linarith
  refine ⟨⟨?_, hd, h3, h4⟩, ?_⟩
  · show |-(δ / 4)| < δ
    rwa [abs_neg]
  · show h.2.2 < |-(δ / 4)|
    rw [abs_neg, abs_of_pos (by linarith)]
    linarith

theorem referenceSegment_mem {δ : ℝ} {h : ℝ × ℝ × ℝ} (hh : h ∈ heightDomain δ) (τ : ℝ) :
    referenceSegment δ (h, τ) ∈ heightDomain δ :=
  ⟨abs_move_lt (referenceHeights_mem hh).1.1 hh.1 τ,
    abs_move_lt (referenceHeights_mem hh).1.2.1 hh.2.1 τ, hh.2.2⟩

variable {k q : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin k)) S]
  [IsManifold (𝓡 k) ∞ S] {δ δ' : ℝ}
  {Φ : (z : (S × S) × (ℝ × ℝ × ℝ)) →
    TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin (q + 1)]→L[ℝ] ℝ}
  {Θ : (z : (S × S) × (ℝ × ℝ × ℝ)) →
    TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin (q + 1 + 1)]→L[ℝ] ℝ}
  {J : (z : (S × S) × (ℝ × ℝ × ℝ)) →
    TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin q]→L[ℝ] ℝ}

/-- The form at the fixed heights plus the integral of its differential along the segments. -/
def referencePrimitive (δ : ℝ) (Φ : (z : (S × S) × (ℝ × ℝ × ℝ)) →
    TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin (q + 1)]→L[ℝ] ℝ)
    (Θ : (z : (S × S) × (ℝ × ℝ × ℝ)) →
      TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin (q + 1 + 1)]→L[ℝ] ℝ) :
    (z : (S × S) × (ℝ × ℝ × ℝ)) →
      TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin (q + 1)]→L[ℝ] ℝ :=
  Manifold.pullback _ _ (Prod.map id (referenceHeights δ)) Φ +
    stageIntegral Θ (referenceSegment δ)

/-- **The base form**: the primitive plus the rest changed around the corner. -/
def cornerExtension (δ : ℝ) (Φ : (z : (S × S) × (ℝ × ℝ × ℝ)) →
    TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin (q + 1)]→L[ℝ] ℝ)
    (Θ : (z : (S × S) × (ℝ × ℝ × ℝ)) →
      TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin (q + 1 + 1)]→L[ℝ] ℝ)
    (J : (z : (S × S) × (ℝ × ℝ × ℝ)) →
      TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin q]→L[ℝ] ℝ) :
    (z : (S × S) × (ℝ × ℝ × ℝ)) →
      TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin (q + 1)]→L[ℝ] ℝ :=
  referencePrimitive δ Φ Θ + regularisedCorner (Φ - referencePrimitive δ Φ Θ) J

/-- Where both heights are at most eight widths it is the pushed form and the change of the
primitive under pushing. -/
theorem cornerExtension_of_near {z : (S × S) × (ℝ × ℝ × ℝ)} (ha : |z.2.1| ≤ 8 * z.2.2.2)
    (hb : |z.2.2.1| ≤ 8 * z.2.2.2) :
    cornerExtension δ Φ Θ J z = cornerEnd Φ z +
      (referencePrimitive δ Φ Θ z - cornerEnd (referencePrimitive δ Φ Θ) z) := by
  show referencePrimitive δ Φ Θ z + regularisedCorner (Φ - referencePrimitive δ Φ Θ) J z = _
  rw [regularisedCorner_of_near ha hb, cornerEnd, Manifold.pullback_sub]
  show _ + (cornerEnd Φ z - cornerEnd (referencePrimitive δ Φ Θ) z) = _
  abel

variable [T2Space S]
  (hΦ : IsSmoothFormOn (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (offCorner S δ) Φ)
  (hdΦ : ∀ z ∈ offCorner S δ,
    Manifold.extDeriv (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) Φ z = Θ z)
  (hΘ : IsSmoothFormOn (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
    {z : (S × S) × (ℝ × ℝ × ℝ) | z.2 ∈ heightDomain δ} Θ)
  (hdΘ : ∀ z : (S × S) × (ℝ × ℝ × ℝ), z.2 ∈ heightDomain δ →
    Manifold.extDeriv (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) Θ z = 0)

omit [T2Space S] in
include hΦ hdΦ hΘ hdΘ in
/-- **The primitive** is smooth at all heights with the given differential. -/
theorem referencePrimitive_properties :
    IsSmoothFormOn (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
        {z : (S × S) × (ℝ × ℝ × ℝ) | z.2 ∈ heightDomain δ} (referencePrimitive δ Φ Θ) ∧
      ∀ z : (S × S) × (ℝ × ℝ × ℝ), z.2 ∈ heightDomain δ →
        Manifold.extDeriv (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
          (referencePrimitive δ Φ Θ) z = Θ z := by
  have hD : IsOpen {z : (S × S) × (ℝ × ℝ × ℝ) | z.2 ∈ heightDomain δ} :=
    (isOpen_heightDomain δ).preimage continuous_snd
  obtain ⟨hGs, hGd⟩ := stageIntegral_properties (Φ := Θ) ⟨hΘ, hdΘ⟩ hD
    (fun z hz τ => (contDiff_referenceSegment δ).contDiffAt)
    fun z hz τ => referenceSegment_mem hz τ
  have href : ∀ z ∈ {z : (S × S) × (ℝ × ℝ × ℝ) | z.2 ∈ heightDomain δ},
      ContMDiffAt (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
        (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) ∞ (Prod.map id (referenceHeights δ)) z :=
    fun z _ => contMDiffAt_fst.prodMk ((contDiff_const.prodMk (contDiff_const.prodMk
      contDiff_snd.snd) : ContDiff ℝ ∞ (referenceHeights δ)).contMDiff.contMDiffAt.comp z
        contMDiffAt_snd)
  have hmaps : MapsTo (Prod.map id (referenceHeights δ))
      {z : (S × S) × (ℝ × ℝ × ℝ) | z.2 ∈ heightDomain δ} (offCorner S δ) := fun z hz =>
    ⟨(referenceHeights_mem hz).1, Or.inr (Or.inl (referenceHeights_mem hz).2)⟩
  have hP := hΦ.pullback hD href hmaps
  refine ⟨hP.add hGs, fun z hz => ?_⟩
  rw [referencePrimitive, hP.extDeriv_add hGs hz, hΦ.extDeriv_pullback hD href hmaps hz, hGd z hz,
    pullback_apply_congr (η' := Θ) (hdΦ _ (hmaps hz))]
  have e1 : (Prod.map id fun y : ℝ × ℝ × ℝ => referenceSegment δ (y, 1)) =
      fun z : (S × S) × (ℝ × ℝ × ℝ) => z :=
    funext fun y => Prod.ext rfl (by simp [referenceSegment])
  have e0 : (fun y : ℝ × ℝ × ℝ => referenceSegment δ (y, 0)) = referenceHeights δ :=
    funext fun y => by simp [referenceSegment, referenceHeights]
  rw [e1, e0, pullback_id_at]
  abel

omit [T2Space S] in
include hΦ hdΦ hΘ hdΘ in
/-- The form less the primitive is closed off the corner. -/
theorem isClosedOffCorner_sub_referencePrimitive :
    IsClosedOffCorner δ (Φ - referencePrimitive δ Φ Θ) := by
  obtain ⟨hY, hdY⟩ := referencePrimitive_properties hΦ hdΦ hΘ hdΘ
  have hY' := hY.mono (V := offCorner S δ) fun z hz => hz.1
  exact ⟨hΦ.sub hY', fun z hz => by
    rw [hΦ.extDeriv_sub hY' hz, hdΦ z hz, hdY z hz.1, sub_self]⟩

include hΦ hdΦ hΘ hdΘ in
/-- **The base form** is smooth with the given differential, and the form far from the corner. -/
theorem cornerExtension_properties (hδ' : δ' ≤ δ)
    (hJ : IsLoopCorrection δ' (Φ - referencePrimitive δ Φ Θ) J) :
    IsSmoothFormOn (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
        {z : (S × S) × (ℝ × ℝ × ℝ) | z.2 ∈ heightDomain δ'} (cornerExtension δ Φ Θ J) ∧
      (∀ z : (S × S) × (ℝ × ℝ × ℝ), z.2 ∈ heightDomain δ' →
        Manifold.extDeriv (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
          (cornerExtension δ Φ Θ J) z = Θ z) ∧
      ∀ z : (S × S) × (ℝ × ℝ × ℝ), z.2 ∈ heightDomain δ' →
        15 * z.2.2.2 < |z.2.1| ∨ 15 * z.2.2.2 < |z.2.2.1| →
        cornerExtension δ Φ Θ J z = Φ z := by
  have hsub : ∀ {z : (S × S) × (ℝ × ℝ × ℝ)}, z.2 ∈ heightDomain δ' → z.2 ∈ heightDomain δ :=
    fun hz => ⟨hz.1.trans_le hδ', hz.2.1.trans_le hδ', hz.2.2.1, hz.2.2.2.trans_le (by linarith)⟩
  obtain ⟨hY, hdY⟩ := referencePrimitive_properties hΦ hdΦ hΘ hdΘ
  obtain ⟨hc, hcd⟩ := isClosedOffCorner_sub_referencePrimitive hΦ hdΦ hΘ hdΘ
  have hoff : offCorner S δ' ⊆ offCorner S δ := fun z hz => ⟨hsub hz.1, hz.2⟩
  obtain ⟨hr, hdr⟩ := regularisedCorner_properties
    (Φ := Φ - referencePrimitive δ Φ Θ) ⟨hc.mono hoff, fun z hz => hcd z (hoff hz)⟩ hJ
  have hY' := hY.mono (V := {z : (S × S) × (ℝ × ℝ × ℝ) | z.2 ∈ heightDomain δ'})
    fun z hz => hsub hz
  refine ⟨hY'.add hr, fun z hz => ?_, fun z hz hfar => ?_⟩
  · rw [cornerExtension, hY'.extDeriv_add hr hz, hdY z (hsub hz), hdr z hz, add_zero]
  · show referencePrimitive δ Φ Θ z + regularisedCorner (Φ - referencePrimitive δ Φ Θ) J z = _
    rw [regularisedCorner_of_far hz.2.2.1 hfar]
    exact add_sub_cancel _ _

section Collar

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (k + 1)) M]
  [IsManifold (𝓡∂ (k + 1)) ∞ M] {seam : S → M} {V : Set M} {B : S × ℝ → M} {p : M → S}
  {t : M → ℝ}
  {R : (x : M × M) → TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin (q + 1)]→L[ℝ] ℝ}
  {R' : (x : M × M) →
    TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin (q + 1 + 1)]→L[ℝ] ℝ}

omit hΦ hdΦ hΘ hdΘ in
/-- **A rest whose squashed differential is smooth and closed at the corner has a base form.** -/
theorem IsSeamCollar.isRestBase_cornerExtension [CompactSpace S] [T2Space M]
    (h : IsSeamCollar (k := k) seam V B p t δ)
    (hR : IsSeamRegular seam t R R')
    (hΘ : IsSmoothFormOn (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
      {z : (S × S) × (ℝ × ℝ × ℝ) | z.2 ∈ heightDomain δ}
      (Manifold.pullback _ _ (collarPoint B) R'))
    (hdΘ : ∀ z : (S × S) × (ℝ × ℝ × ℝ), z.2 ∈ heightDomain δ →
      Manifold.extDeriv (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
        (Manifold.pullback _ _ (collarPoint B) R') z = 0)
    (hδ' : δ' ≤ δ)
    (hJ : IsLoopCorrection δ' (Manifold.pullback _ _ (collarPoint B) R -
      referencePrimitive δ (Manifold.pullback _ _ (collarPoint B) R)
        (Manifold.pullback _ _ (collarPoint B) R')) J) :
    IsRestBase B δ' R R' (cornerExtension δ (Manifold.pullback _ _ (collarPoint B) R)
      (Manifold.pullback _ _ (collarPoint B) R') J) := by
  obtain ⟨hs, hd⟩ := h.isSmoothFormOn_pullback_collarPoint hR
  obtain ⟨h1, h2, h3⟩ := cornerExtension_properties hs hd hΘ hdΘ hδ' hJ
  exact ⟨h1, h2, h3⟩

end Collar

end QuantisationTheory.BVBFV.SeamRegularisation
