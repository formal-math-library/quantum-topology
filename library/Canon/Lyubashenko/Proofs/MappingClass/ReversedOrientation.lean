/-
The mapping classes of the reversed orientation.
-/
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Surface.DehnTwist

/-!
# Mapping classes for the reversed orientation

Reversing the orientation keeps the mapping class group, and a right-handed twist becomes the
inverse of one.

## Main definitions

* `Lyubashenko.MappingClass.negModEquiv`: the classes for the reversed orientation.

## Main results

* `Lyubashenko.MappingClass.isDehnTwist_negModEquiv`
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Lyubashenko.MappingClass

section Neg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] (o : Manifold.Orientation I S)

/-- Reversing the orientation keeps the diffeomorphisms. -/
theorem diffeoGroup_neg_eq :
    Surface.diffeoGroup (-o) (∅ : Set S) = Surface.diffeoGroup o (∅ : Set S) := by
  ext f
  have hiff : (-o).Preserves (-o) f ↔ o.Preserves o f :=
    Manifold.Orientation.preserves_neg_neg_iff
  constructor <;> rintro ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩
  exacts [⟨⟨⟨h1, h2, hiff.1 h3⟩, h4⟩, h5⟩, ⟨⟨⟨h1, h2, hiff.2 h3⟩, h4⟩, h5⟩]

/-- The mapping classes of the reversed orientation are those of the orientation. -/
def negModEquiv : Surface.Mod o (∅ : Set S) ≃* Surface.Mod (-o) (∅ : Set S) :=
  QuotientGroup.congr _ _ (MulEquiv.subgroupCongr (diffeoGroup_neg_eq o).symm) (by
    refine Subgroup.ext fun f => Subgroup.mem_map_equiv.trans ?_
    exact Surface.mem_smoothIsotopicToOne.trans ((Iff.of_eq (congrArg₂
      (fun G g => Surface.SmoothIsotopicThrough I G g 1) (diffeoGroup_neg_eq o).symm
      (MulEquiv.subgroupCongr_symm_apply (diffeoGroup_neg_eq o).symm f))).trans
        Surface.mem_smoothIsotopicToOne.symm))

/-- A right-handed twist is the inverse of one for the reversed orientation. -/
theorem isDehnTwist_negModEquiv [T2Space S] {c : Set S} {t : Surface.Mod o (∅ : Set S)}
    (h : Surface.IsDehnTwist o ∅ c t) :
    Surface.IsDehnTwist (-o) ∅ c (negModEquiv o t)⁻¹ := by
  obtain ⟨e, f, he, hsm, hor, -, hcore, hin, hout, rfl⟩ := h
  let r : Circle × Icc (0 : ℝ) 1 → Circle × Icc (0 : ℝ) 1 := fun p => (p.1⁻¹, p.2)
  have hr : ∀ p, r (r p) = p := fun p => Prod.ext (inv_inv _) rfl
  have hsmr : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞ r :=
    ((contMDiff_inv (𝓡 1) ∞).comp contMDiff_fst).prodMk contMDiff_snd
  have hback : ∀ p, Surface.AnnulusTwist.twist 1 (r (Surface.AnnulusTwist.twist 1 p)) = r p :=
    fun p => by
      simp only [r, Surface.AnnulusTwist.twist_apply]
      exact Prod.ext (by simp [mul_comm]) rfl
  have hrange : range (e ∘ r) = range e := (Involutive.surjective hr).range_comp e
  refine ⟨e ∘ r, (MulEquiv.subgroupCongr (diffeoGroup_neg_eq o).symm f)⁻¹,
    he.comp (Homeomorph.mk ⟨r, r, hr, hr⟩ hsmr.continuous hsmr.continuous).isEmbedding,
    hsm.comp hsmr, fun p => ?_, disjoint_empty _, ?_, fun p => ?_, fun x hx => ?_, rfl⟩
  · have hflip : (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves
        (-(Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1))) r := by
      rw [← Manifold.Orientation.neg_prod]
      exact Manifold.Orientation.Preserves.prodMap Surface.reverses_circleOrientation_inv
        (Manifold.Orientation.preservesAt_id _)
        ((contMDiff_inv (𝓡 1) 1).mdifferentiable one_ne_zero) mdifferentiable_id
    exact Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preserves_neg_neg_iff.2 hor (r p)) (hflip p)
      (hsm.mdifferentiableAt (by simp)) (hsmr.mdifferentiableAt (by simp))
  · rw [← hcore, image_comp]
    refine congrArg (e '' ·) (Set.ext fun p => ⟨?_, fun hp => ⟨r p, hp, hr p⟩⟩)
    rintro ⟨q, hq, rfl⟩
    exact hq
  · show (f : S ≃ₜ S).symm (e (r p)) = e (r (Surface.AnnulusTwist.twist 1 p))
    rw [Homeomorph.symm_apply_eq, hin, hback]
  · show (f : S ≃ₜ S).symm x = x
    rw [Homeomorph.symm_apply_eq, hout x (hrange ▸ hx)]

/-- A twist for the reversed orientation gives one for the orientation. -/
theorem exists_isDehnTwist_of_neg [T2Space S] {c : Set S}
    (h : ∃ t, Surface.IsDehnTwist (-o) ∅ c t) : ∃ t, Surface.IsDehnTwist o ∅ c t := by
  obtain ⟨t, ht⟩ := h
  have h' : ∃ t', Surface.IsDehnTwist (- -o) ∅ c t' := ⟨_, isDehnTwist_negModEquiv (-o) ht⟩
  rwa [Manifold.Orientation.neg_neg] at h'

end Neg

end Lyubashenko.MappingClass
