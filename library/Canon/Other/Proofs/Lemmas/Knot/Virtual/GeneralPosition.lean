import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.CuspTimes
import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.GeneralPosition.Theorem
import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.TangencyGeneric
import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.TripleTimes
import Canon.Other.Proofs.Lemmas.Knot.Virtual.MovingLink
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Every link in a thickened surface is isotopic to one with a regular projection

A small perturbation of the link standing still, fixed at time zero, has isolated events only, so
at some time its projection is regular, and the perturbed link up to that time is an isotopy.

## Main results

* `Canon.SurfaceLink.exists_isotopy_isGeneric_mapsTo`;
* `Canon.SurfaceLink.exists_isIsotopic_isGeneric`;
* `Canon.SurfaceLink.exists_isIsotopic_isGaussDiagramOf`.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon

namespace SurfaceFamily

variable {S : ClosedOrientedManifold 2} {hM : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3}
  {A : FibreAtlas (𝓡 2) thickenedModel hM (Skein.thickeningOrientation S.orientation)
    (Prod.fst : ThickenedSurface S → S.carrier)}

/-- A moving link whose degenerations are excluded has a time of general position. -/
lemma IsNondegenerate.exists_isGenericAt {G : SurfaceFamily A} {T : Set S.carrier}
    (hnd : G.IsNondegenerate T) (hT : ∀ x, ∃ c ∈ T, x ∈ A.base c) :
    ∃ τ ∈ Icc (0 : ℝ) 1, G.IsGenericAt τ := by
  have hh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hh' := Ioo_subset_Icc_self hh
  rcases hnd.isGenericAt_or_event hT hh with hg | hev
  · exact ⟨_, hh', hg⟩
  have he : ∀ᶠ τ in 𝓝 (1 / 2 : ℝ), τ ≠ 1 / 2 → G.IsGenericAt τ := by
    rcases hev with ⟨x, hx⟩ | ⟨a, b, hab⟩ | ⟨a, b, c, habc⟩
    · exact hx.eventually_isGenericAt hh'
    · exact hab.eventually_isGenericAt hh'
    · exact SurfaceFamily.IsTripleAt.eventually_isGenericAt (a := ![a, b, c]) hh'
        (by simpa using habc)
  obtain ⟨τ, hτ, hI⟩ := ((eventually_nhdsWithin_iff (s := {(1 / 2 : ℝ)}ᶜ).2 he).and
    (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hh.1 hh.2))).exists
  exact ⟨τ, Ioo_subset_Icc_self hI, hτ⟩

end SurfaceFamily

namespace SurfaceLink

variable {S : ClosedOrientedManifold 2}

/-- A link over an open part of the surface moves inside it to one with a regular projection,
no component being renumbered or reparametrised. -/
theorem exists_isotopy_isGeneric_mapsTo (L : SurfaceLink S) {U : Set S.carrier} (hU : IsOpen U)
    (hL : L.shadowImage ⊆ U) :
    ∃ (Φ : Fin L.numComponents → ℝ × ℝ → ThickenedSurface S)
      (hΦ : ∀ s, IsSurfaceLinkFamily fun i t => Φ i (s, t)),
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) thickenedModel ∞ (Φ i)) ∧
      (∀ i t, Φ i (0, t) = L.curve i t) ∧ (∀ i z, (Φ i z).1 ∈ U) ∧
      (SurfaceLink.mk _ (fun i t => Φ i (1, t)) (hΦ 1)).IsGeneric := by
  rcases isEmpty_or_nonempty (Fin L.numComponents) with hem | hne
  · exact ⟨fun i z => L.curve i z.2, fun _ => L.isFamily, fun i => isEmptyElim i,
      fun i => isEmptyElim i, fun i => isEmptyElim i,
      fun i => isEmptyElim i, fun p => isEmptyElim p.1, fun p => isEmptyElim p.1⟩
  obtain ⟨A⟩ := nonempty_fibreAtlas_thickenedSurface S (by simp)
  set G := L.restingFamily A
  have : Nonempty (Fin G.numComponents) := hne
  obtain ⟨n, W, hW⟩ := G.exists_covering_discs
  have hP : ∀ᶠ q in 𝓝 (0 : G.Coefficients n), ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      (G.perturbCurve W q i z).1 ∈ U := by
    refine eventually_all.2 fun i => (isCompact_Icc.prod isCompact_Icc
      ).eventually_forall_of_forall_eventually fun z _ => ?_
    refine (continuous_fst.comp (G.contMDiff_perturbCurve_uncurry W i).continuous).continuousAt
      |>.preimage_mem_nhds (hU.mem_nhds ?_)
    show (G.perturbCurve W 0 i z).1 ∈ U
    rw [G.perturbCurve_zero W i]
    exact hL (mem_iUnion.2 ⟨i, z.2, rfl⟩)
  obtain ⟨q, h, T, hT, hqU, hnd⟩ := G.exists_perturb_isNondegenerate W hW hP
  obtain ⟨τ, hτ, hg⟩ := hnd.exists_isGenericAt hT
  have hI : ∀ s : ℝ, τ * Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨mul_nonneg hτ.1 (Real.smoothTransition.nonneg s),
      mul_le_one₀ hτ.2 (Real.smoothTransition.nonneg s) (Real.smoothTransition.le_one s)⟩
  refine ⟨fun i z => (G.perturb q h).curve i (τ * Real.smoothTransition z.1, z.2),
    fun s => (G.perturb q h).isSurfaceLinkFamily (hI s), fun i => ?_, fun i t => ?_,
    fun i z => ?_, ?_⟩
  · exact ((G.perturb q h).contMDiff i).comp
      ((contDiff_const.mul (Real.smoothTransition.contDiff.comp contDiff_fst)).prodMk
        contDiff_snd).contMDiff
  · show G.perturbCurve W q i (τ * Real.smoothTransition 0, t) = L.curve i t
    rw [Real.smoothTransition.zero, mul_zero]
    exact G.perturbCurve_of_mul_eq_zero W q i (by simp) t
  · have hper : Function.Periodic
        (fun u => G.perturbCurve W q i (τ * Real.smoothTransition z.1, u)) 1 :=
      G.periodic_perturbCurve W q i _
    have hfr : G.perturbCurve W q i (τ * Real.smoothTransition z.1, Int.fract z.2) =
        G.perturbCurve W q i (τ * Real.smoothTransition z.1, z.2) := by
      simpa using hper.sub_int_mul_eq ⌊z.2⌋ (x := z.2)
    show (G.perturbCurve W q i (τ * Real.smoothTransition z.1, z.2)).1 ∈ U
    rw [← hfr]
    exact hqU i (_, _) ⟨hI z.1, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  · simp only [Real.smoothTransition.one, mul_one]
    exact hg.isGeneric_linkAt hτ

/-- Every link in a thickened closed oriented surface is isotopic to one with a regular
projection. -/
theorem exists_isIsotopic_isGeneric (L : SurfaceLink S) :
    ∃ M : SurfaceLink S, L.IsIsotopic M ∧ M.IsGeneric := by
  obtain ⟨Φ, hΦ, hs, h0, -, hg⟩ :=
    L.exists_isotopy_isGeneric_mapsTo isOpen_univ (subset_univ _)
  exact ⟨⟨_, fun i t => Φ i (1, t), hΦ 1⟩,
    ⟨Equiv.refl _, fun _ => CircleReparam.id, Φ, hs, hΦ, h0, fun _ _ => rfl⟩, hg⟩

/-- Every link in a thickened closed oriented surface is isotopic to one with a regular
projection, which has a Gauss diagram. -/
theorem exists_isIsotopic_isGaussDiagramOf (L : SurfaceLink S) :
    ∃ (M : SurfaceLink S) (G : GaussDiagram), L.IsIsotopic M ∧ G.IsGaussDiagramOf M := by
  obtain ⟨M, h, hM⟩ := L.exists_isIsotopic_isGeneric
  obtain ⟨G, hG⟩ := hM.exists_isGaussDiagramOf
  exact ⟨M, G, h, hG⟩

end SurfaceLink

end Canon
