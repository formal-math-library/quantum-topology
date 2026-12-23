/-
Moving one of two maps into a manifold by an isotopy.
-/
import Canon.Lemmas.Manifold.FamilyInverse
import Canon.Lemmas.Manifold.IntersectionPullback
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.Surface.CircleIntersection
import Canon.Manifold.CompactIsotopy

/-!
# Intersection numbers and isotopies of the target

The inverses of a compactly supported isotopy form a compactly supported isotopy.  Moving the first
of two maps by a diffeomorphism of the target has the same effect on transversality as moving the
second one by the inverse.  The same holds for the intersection number when the diffeomorphism
preserves orientation, as those of an isotopy do.

## Main results

* `Manifold.IsCompactlySupportedIsotopy.symm`, `Manifold.IsCompactlySupportedIsotopy.conj`
* `Manifold.transverse_diffeomorph_comp_iff`
* `Manifold.IsCompactlySupportedIsotopy.intersectionNumber_comp`
-/

open scoped Manifold ContDiff
open Function Module

noncomputable section

namespace Manifold

universe u

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EN HN : Type u} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  {f : A → N} {g : B → N}

/-- The inverses of a compactly supported isotopy form a compactly supported isotopy. -/
theorem IsCompactlySupportedIsotopy.symm [FiniteDimensional ℝ EN] [T2Space N]
    [BoundarylessManifold IN N] [IsManifold IN ∞ N] {ψ : ℝ → N ≃ₘ⟮IN, IN⟯ N}
    (hψ : IsCompactlySupportedIsotopy IN ψ) :
    IsCompactlySupportedIsotopy IN fun t => (ψ t).symm := by
  obtain ⟨hs, h0, K, hK, hfix⟩ := hψ
  refine ⟨fun _ => contMDiffAt_symm_family hs BoundarylessManifold.isInteriorPoint,
    congrArg Diffeomorph.symm h0, K, hK, fun t x hx => ?_⟩
  exact (congrArg (ψ t).symm (hfix t x hx)).symm.trans ((ψ t).symm_apply_apply x)

/-- A compactly supported isotopy read through a diffeomorphism. -/
theorem IsCompactlySupportedIsotopy.conj {ψ : ℝ → N ≃ₘ⟮IN, IN⟯ N}
    (hψ : IsCompactlySupportedIsotopy IN ψ) (h : N ≃ₘ⟮IN, IN⟯ N) :
    IsCompactlySupportedIsotopy IN fun t => (h.trans (ψ t)).trans h.symm := by
  obtain ⟨hs, h0, K, hK, hfix⟩ := hψ
  refine ⟨h.symm.contMDiff.comp (hs.comp (contMDiff_fst.prodMk (h.contMDiff.comp contMDiff_snd))),
    ?_, h ⁻¹' K, h.toHomeomorph.isCompact_preimage.2 hK, fun t x hx => ?_⟩
  · ext x
    simp [h0]
  · exact (congrArg h.symm (hfix t _ hx)).trans (h.symm_apply_apply x)

/-- Two maps are transverse when their images under a diffeomorphism are. -/
theorem transverse_diffeomorph_comp_comp_iff (h : N ≃ₘ⟮IN, IN⟯ N) (hf : MDifferentiable IA IN f)
    (hg : MDifferentiable IB IN g) :
    Transverse IA IB IN (h ∘ f) (h ∘ g) ↔ Transverse IA IB IN f g := by
  refine forall₂_congr fun a b => imp_congr_ctx h.injective.eq_iff fun he => ?_
  have hd := h.contMDiff.mdifferentiable (by simp)
  let D : EN →ₗ[ℝ] EN := (mfderiv IN IN h (f a)).toLinearMap
  have hD : Bijective D :=
    ((h.isLocalDiffeomorph (f a)).mfderivToContinuousLinearEquiv (by simp)).bijective
  have e : sumDeriv IA IB IN (h ∘ f) (h ∘ g) a b = D.comp (sumDeriv IA IB IN f g a b) := by
    have h1 := mfderiv_comp a (hd _) (hf a)
    have h2 := mfderiv_comp b (hd _) (hg b)
    rw [← he] at h2
    refine LinearMap.ext fun p => ?_
    change (show EN from mfderiv IA IN (h ∘ f) a p.1) + (show EN from mfderiv IB IN (h ∘ g) b p.2) =
      D ((show EN from mfderiv IA IN f a p.1) + (show EN from mfderiv IB IN g b p.2))
    rw [map_add, h1, h2]
    rfl
  rw [e]
  exact Surjective.of_comp_iff' hD _

/-- Moving the first of two maps by a diffeomorphism makes them transverse when moving the second
one by the inverse does. -/
theorem transverse_diffeomorph_comp_iff (h : N ≃ₘ⟮IN, IN⟯ N) (hf : MDifferentiable IA IN f)
    (hg : MDifferentiable IB IN g) :
    Transverse IA IB IN (h ∘ f) g ↔ Transverse IB IA IN (h.symm ∘ g) f := by
  have e := transverse_diffeomorph_comp_comp_iff h hf
    ((h.symm.contMDiff.mdifferentiable (by simp)).comp hg)
  rw [show h ∘ (h.symm ∘ g) = g from funext fun b => h.apply_symm_apply (g b)] at e
  exact e.trans ⟨Transverse.symm, Transverse.symm⟩

variable [FiniteDimensional ℝ EA] [IsManifold IA 1 A] [FiniteDimensional ℝ EB] [IsManifold IB 1 B]
  [FiniteDimensional ℝ EN]

/-- Moving the first of two maps by a diffeomorphism that preserves orientation changes the
intersection number as moving the second one by the inverse does. -/
theorem intersectionNumber_diffeomorph_comp [IsManifold IN 1 N] (oA : Orientation IA A)
    (oB : Orientation IB B) {oN : Orientation IN N} {h : N ≃ₘ⟮IN, IN⟯ N} (ho : oN.Preserves oN h)
    (hf : MDifferentiable IA IN f) (hg : MDifferentiable IB IN g) :
    intersectionNumber oA oB oN (h ∘ f) g = intersectionNumber oA oB oN f (h.symm ∘ g) := by
  have hh := h.contMDiff.of_le (m := 1) (by simp)
  have hd : ∀ x, Bijective (mfderiv IN IN h x) := fun x =>
    ((h.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).bijective
  refine finsum_congr fun p => ?_
  have e := intersectionSign_comap (oA := oA) (oB := oB) oN hh hd h.injective (hf p.1)
    (((h.symm.contMDiff.mdifferentiable (by simp)).comp hg) p.2)
  rw [← Orientation.eq_comap_of_preserves hh hd ho,
    show h ∘ (h.symm ∘ g) = g from funext fun b => h.apply_symm_apply (g b)] at e
  exact e.symm

/-- Moving the first of two maps by a stage of an isotopy gives, up to the sign of exchanging the
maps, the intersection number of the second one, moved by the inverse, and the first. -/
theorem IsCompactlySupportedIsotopy.intersectionNumber_comp [IsManifold IN ∞ N]
    {ψ : ℝ → N ≃ₘ⟮IN, IN⟯ N} (hψ : IsCompactlySupportedIsotopy IN ψ) (oA : Orientation IA A)
    (oB : Orientation IB B) (oN : Orientation IN N) (hf : MDifferentiable IA IN f)
    (hg : MDifferentiable IB IN g) (t : ℝ) :
    intersectionNumber oA oB oN (ψ t ∘ f) g =
      (-1) ^ (finrank ℝ EB * finrank ℝ EA) * intersectionNumber oB oA oN ((ψ t).symm ∘ g) f := by
  rw [intersectionNumber_diffeomorph_comp oA oB (oN.preserves_of_diffeomorph_family ψ hψ.1 hψ.2.1 t)
    hf hg, intersectionNumber_swap]

end Manifold
