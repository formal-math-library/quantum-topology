import Canon.Other.Proofs.Lemmas.Manifold.PantsPieces.Region
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.BandSlide
import Canon.Other.Proofs.Lemmas.Skein.Transverse

/-!
# Curves, bands and twists in an open part of a surface

A simple closed curve inside an open part of a surface is one of that part, and curves of the
part cross transversely if they do in the surface. The inclusion carries the twist and the slides
along a band of the part to those along the band in the surface.

## Main results

* `Canon.SimpleClosedCurve.exists_of_forall_mem`, `Canon.SimpleClosedCurve.IsTransverse.of_val`;
* `Canon.Band.val_twist`, `Canon.Band.val_slide`.
-/

noncomputable section

open Set Function TopologicalSpace
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {U : Opens F}

namespace SimpleClosedCurve

/-- The velocity in the surface of a curve of an open part. -/
theorem velocity_eq_of_val {γ : SimpleClosedCurve I U} {δ : SimpleClosedCurve I F}
    (h : ∀ t, (γ t : F) = δ t) (t : ℝ) :
    δ.velocity t = mfderiv I I (Subtype.val : U → F) (γ t) (γ.velocity t) := by
  have e : δ.toFun = Subtype.val ∘ γ.toFun := funext fun u => (h u).symm
  rw [velocity, velocity, e, mfderiv_comp t
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    (γ.contMDiff_toFun.mdifferentiableAt (by simp))]
  rfl

/-- A curve inside an open part is a curve of it. -/
theorem exists_of_forall_mem (δ : SimpleClosedCurve I F) (h : ∀ t, δ t ∈ U) :
    ∃ γ : SimpleClosedCurve I U, ∀ t, (γ t : F) = δ t := by
  have hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t => (⟨δ t, h t⟩ : U) :=
    (ContMDiff.subtypeVal_comp_iff _ _).1 δ.contMDiff_toFun
  refine ⟨⟨_, hs, fun t => Subtype.ext (δ.periodic t),
    fun s t e => δ.injective_mod s t (congrArg Subtype.val e), fun t h0 => δ.immersion t ?_⟩,
    fun _ => rfl⟩
  change mfderiv 𝓘(ℝ, ℝ) I (Subtype.val ∘ fun u => (⟨δ u, h u⟩ : U)) t (1 : ℝ) = 0
  rw [mfderiv_comp t ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    (hs.mdifferentiableAt (by simp))]
  exact (congrArg (mfderiv I I (Subtype.val : U → F) ⟨δ t, h t⟩) h0).trans
    (ContinuousLinearMap.map_zero _)

/-- Curves of an open part cross transversely if they do in the surface. -/
theorem IsTransverse.of_val (hE : Module.finrank ℝ E = 2) {γ γ' : SimpleClosedCurve I U}
    {δ δ' : SimpleClosedCurve I F} (ht : δ.IsTransverse δ') (h : ∀ t, (γ t : F) = δ t)
    (h' : ∀ t, (γ' t : F) = δ' t) : γ.IsTransverse γ' := by
  rw [isTransverse_iff_linearIndependent hE] at ht ⊢
  intro s t e
  have hli := ht s t (by rw [← h, e, h'])
  rw [velocity_eq_of_val h, velocity_eq_of_val h', ← e] at hli
  refine LinearIndependent.pair_iff.2 fun a b hab => LinearIndependent.pair_iff.1 hli a b ?_
  let L : E →L[ℝ] E := mfderiv I I (Subtype.val : U → F) (γ s)
  show a • L (γ.velocity s) + b • L (γ'.velocity t) = 0
  rw [← map_smul, ← map_smul, ← map_add, hab, map_zero]

end SimpleClosedCurve

namespace Band

variable {e : ℝ × ℝ → F} {e' : ℝ × ℝ → U}

/-- The inclusion carries the twist along a band of an open part to that along the band in the
surface. -/
theorem val_twist (he : IsAnnularBand I e) (he' : IsAnnularBand I e')
    (h : ∀ q, (e' q : F) = e q) (n : ℤ) (x : U) : ((twist e' n x : U) : F) = twist e n (x : F) := by
  by_cases hx : x ∈ range e'
  · obtain ⟨q, rfl⟩ := hx
    rw [twist_apply he', h, h, twist_apply he]
  · rw [twist_of_notMem hx, twist_of_notMem]
    rintro ⟨q, hq⟩
    exact hx ⟨q, Subtype.ext ((h q).trans hq)⟩

/-- The inclusion carries the slide along a band of an open part to that along the band in the
surface. -/
theorem val_slide (he : IsAnnularBand I e) (he' : IsAnnularBand I e')
    (h : ∀ q, (e' q : F) = e q) (ρ : ℝ → ℝ) (x : U) :
    ((slide e' ρ x : U) : F) = slide e ρ (x : F) := by
  by_cases hx : x ∈ range e'
  · obtain ⟨q, rfl⟩ := hx
    rw [slide_apply he', h, h, slide_apply he]
  · rw [slide_of_notMem hx, slide_of_notMem]
    rintro ⟨q, hq⟩
    exact hx ⟨q, Subtype.ext ((h q).trans hq)⟩

end Band

end Canon

end
