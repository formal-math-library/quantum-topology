import Canon.Geometry.Manifold.Bordism.Cobordism
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Carrying tangent orientations along diffeomorphisms

A diffeomorphism carries every tangent orientation of its source to exactly one tangent
orientation of its target.

## Main statements

* `TangentOrientation.exists_isPreservedBy`: the orientation carried along exists.
* `TangentOrientation.eq_of_isPreservedBy_refl`: two orientations preserved by the identity are
  equal, so the orientation carried along is unique.
-/

noncomputable section

open Set Topology Module
open scoped Manifold ContDiff

namespace TangentOrientation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] {m : ℕ}

/-- A diffeomorphism carries a tangent orientation to one that it preserves. -/
theorem exists_isPreservedBy (o : TangentOrientation I M m) (φ : Diffeomorph I I M N ∞) :
    ∃ o' : TangentOrientation I N m, o.IsPreservedBy o' φ := by
  let A : M → (E ≃ₗ[ℝ] E) := fun x =>
    (φ.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
  have hmap : ∀ (b : Basis (Fin m) ℝ E) (o : Orientation ℝ E (Fin m)) (e : E ≃ₗ[ℝ] E),
      (b.map e).orientation = Orientation.map (Fin m) e o ↔ b.orientation = o := fun b o e => by
    rw [Basis.orientation_map]
    exact (Orientation.map (Fin m) e).injective.eq_iff
  refine ⟨⟨fun y => Orientation.map (Fin m) (A (φ.symm y)) (o.toFun (φ.symm y)), fun y₀ => ?_⟩, ?_⟩
  · obtain ⟨U, hU, v, hv, s, hs⟩ := o.exists_frame (φ.symm y₀)
    refine ⟨φ.symm ⁻¹' U, φ.symm.continuous.continuousAt.preimage_mem_nhds hU,
      fun i y => tangentMap I I φ (v i (φ.symm y)), fun i =>
        (φ.contMDiff.continuous_tangentMap (by simp)).comp_continuousOn
          ((hv i).comp φ.symm.continuous.continuousOn fun y hy => hy),
      s, fun y hy => ?_⟩
    obtain ⟨b, hb, hbs⟩ := hs (φ.symm y) hy
    refine ⟨Basis.map b (A (φ.symm y)), fun i => ?_, ?_⟩
    · refine ⟨(congrArg φ (hb i).1).trans (φ.apply_symm_apply y), ?_⟩
      have hz : ∀ z, z = φ.symm y → (mfderiv I I φ z : E →L[ℝ] E) = mfderiv I I φ (φ.symm y) := by
        rintro _ rfl
        rfl
      show (mfderiv I I φ (φ.symm y) : E →L[ℝ] E) (b i) = _
      rw [← hz _ (hb i).1]
      exact congrArg (mfderiv I I φ (v i (φ.symm y)).proj : E →L[ℝ] E) (hb i).2
    · refine Iff.trans ?_ hbs
      exact hmap b _ _
  · intro x b b' hb
    suffices key : ∀ z, z = x → (b.orientation = o.toFun x ↔
        b'.orientation = Orientation.map (Fin m) (A z) (o.toFun z)) from
      key _ (φ.symm_apply_apply x)
    intro z hz
    subst hz
    have h : b' = Basis.map b (A z) := Basis.eq_of_apply_eq fun i => hb i
    rw [h]
    exact (hmap b _ _).symm

/-- Two tangent orientations preserved by the identity are equal. -/
theorem eq_of_isPreservedBy_refl {o o' : TangentOrientation I M m}
    (h : o.IsPreservedBy o' (Diffeomorph.refl I M ∞)) : o = o' := by
  suffices hfun : o.toFun = o'.toFun by
    obtain ⟨f, hf⟩ := o
    obtain ⟨f', hf'⟩ := o'
    obtain rfl : f = f' := hfun
    rfl
  funext x
  obtain ⟨U, hU, v, hv, s, hs⟩ := o.exists_frame x
  obtain ⟨b, -, -⟩ := hs x (mem_of_mem_nhds hU)
  have key : b.orientation = o.toFun x ↔ b.orientation = o'.toFun x := h x b b fun i => by
    rw [Diffeomorph.coe_refl, mfderiv_id]
    rfl
  have := Module.Finite.of_basis b
  rcases Orientation.eq_or_eq_neg (o.toFun x) (o'.toFun x)
    (Module.finrank_eq_card_basis b).symm with he | he
  · exact he
  · rcases b.orientation_eq_or_eq_neg (o.toFun x) with hb | hb
    · exact hb.trans (key.1 hb.symm)
    · have h1 : b.orientation = o'.toFun x := neg_injective (hb.symm.trans he)
      exact absurd ((key.2 h1).trans hb) (Module.Ray.ne_neg_self _)

end TangentOrientation
