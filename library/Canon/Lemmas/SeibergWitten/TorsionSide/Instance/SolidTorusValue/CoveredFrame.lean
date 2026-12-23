/-
The coordinate frame of a manifold covered by three-space with translations as deck group.
-/
import Canon.Lemmas.Manifold.ExpFrame
import Canon.Lemmas.SeibergWitten.Cylinder.FlatEstimate
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The coordinate frame of a translation cover

A local diffeomorphism of three-space onto a manifold whose fibres are orbits of translations
carries the coordinate fields to a frame of commuting fields.

## Main results

* `SeibergWitten.Cylinder.exists_coveredFrame`: the frame.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold

noncomputable section

namespace SeibergWitten.Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **The coordinate frame of a translation cover**: its fields commute. -/
theorem exists_coveredFrame {Φ : (Fin 3 → ℝ) → M}
    (hΦ : IsLocalDiffeomorph 𝓘(ℝ, Fin 3 → ℝ) I ∞ Φ) (hsurj : Surjective Φ)
    (hper : ∀ y z, Φ y = Φ z → ∀ w, Φ (w + (z - y)) = Φ w) :
    ∃ (f : Fin 3 → (x : M) → TangentSpace I x) (hf : IsLocalFrameOn I E ∞ f univ),
      (∀ y k, mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y (Pi.single k 1) = f k (Φ y)) ∧
      ∀ i j k x, structureFunction hf i j k x = 0 := by
  have hcm := hΦ.contMDiff
  have hmd : ∀ y, MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) I Φ y := fun y =>
    hcm.mdifferentiableAt (by simp)
  have hbij : ∀ y, Bijective (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y) := fun y =>
    ((hΦ y).mfderivToContinuousLinearEquiv (by simp)).bijective
  -- the differential is invariant under the deck translations
  have hinv : ∀ y z, Φ y = Φ z → ∀ v : Fin 3 → ℝ,
      (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ z v : E) = mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y v := fun y z h v => by
    have hT : HasMFDerivAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (fun w => w + (z - y)) y
        (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) :=
      hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id y).add_const (z - y))
    have h1 := ((hmd (y + (z - y))).hasMFDerivAt.comp y hT).mfderiv
    rw [show Φ ∘ (fun w => w + (z - y)) = Φ from funext (hper y z h)] at h1
    have h2 := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] E => L v) h1
    rw [add_sub_cancel] at h2
    exact h2.symm
  let f : Fin 3 → (x : M) → TangentSpace I x := fun k x =>
    (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ (invFun Φ x) (Pi.single k 1) : E)
  have hstd : ∀ k z, stdFrame k z = (Pi.single k 1 : Fin 3 → ℝ) := fun k z => by
    simp [stdFrame, diagFrame]
    rfl
  have hfΦ : ∀ y k, mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y (Pi.single k 1) = f k (Φ y) := fun y k =>
    (hinv y _ (invFun_eq ⟨y, rfl⟩).symm (Pi.single k 1)).symm
  have hframe : IsLocalFrameOn I E ∞ f univ := by
    refine ⟨fun {x} _ => ?_, fun {x} _ => ?_, fun k => ?_⟩
    · obtain ⟨y, rfl⟩ := hsurj x
      have h' := (isLocalFrameOn_stdFrame.linearIndependent (mem_univ y)).map'
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y).toLinearMap
        (LinearMap.ker_eq_bot.2 (hbij y).injective)
      rwa [show (fun i => f i (Φ y)) = (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y).toLinearMap ∘
        fun i => stdFrame i y from funext fun i => by
          rw [← hfΦ y i, comp_apply, hstd]; rfl]
    · obtain ⟨y, rfl⟩ := hsurj x
      intro v _
      obtain ⟨w, rfl⟩ := (hbij y).surjective v
      have h' := Submodule.mem_map_of_mem
        (f := (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y).toLinearMap)
        (isLocalFrameOn_stdFrame.generating (mem_univ y) (Submodule.mem_top (x := w)))
      rw [Submodule.map_span, ← range_comp] at h'
      rwa [show (fun i => f i (Φ y)) = (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y).toLinearMap ∘
        fun i => stdFrame i y from funext fun i => by
          rw [← hfΦ y i, comp_apply, hstd]; rfl]
    · refine ContMDiff.contMDiffOn fun x => ?_
      obtain ⟨y, rfl⟩ := hsurj x
      obtain ⟨Ψ, hy, hΨ⟩ := hΦ y
      have hjy : Φ y ∈ Ψ.target := by
        rw [hΨ hy]; exact Ψ.map_source hy
      have hs : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ).tangent ∞ fun z : Fin 3 → ℝ =>
          (⟨z, stdFrame k z⟩ : TangentBundle 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ)) :=
        contMDiffOn_univ.1 (isLocalFrameOn_stdFrame.contMDiffOn k)
      refine (((hcm.contMDiff_tangentMap (m := ∞) (by simp)).comp hs).contMDiffAt.comp _
        (Ψ.contMDiffOn_invFun.contMDiffAt (Ψ.open_target.mem_nhds hjy))).congr_of_eventuallyEq ?_
      filter_upwards [Ψ.open_target.mem_nhds hjy] with z hz
      have hz' : Φ (Ψ.invFun z) = z := (hΨ (Ψ.map_target hz)).trans (Ψ.right_inv hz)
      show (⟨z, f k z⟩ : TangentBundle I M) =
        ⟨Φ (Ψ.invFun z), mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ (Ψ.invFun z) (stdFrame k (Ψ.invFun z))⟩
      conv_lhs => rw [← hz']
      rw [hstd]
      exact Bundle.TotalSpace.ext rfl (heq_of_eq (hfΦ _ k).symm)
  refine ⟨f, hframe, hfΦ, fun i j k x => ?_⟩
  obtain ⟨y, rfl⟩ := hsurj x
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hI : ∀ z, (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ z).IsInvertible := fun z =>
    ⟨(hΦ z).mfderivToContinuousLinearEquiv (by simp), rfl⟩
  have hpull : ∀ m, VectorField.mpullback 𝓘(ℝ, Fin 3 → ℝ) I Φ (f m) = stdFrame m :=
    fun m => funext fun z => by
      rw [VectorField.mpullback_apply, ← hfΦ z m, hstd]
      exact (hI z).inverse_apply_self _
  have hd : ∀ m, MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun x => (⟨x, f m x⟩ : TangentBundle I M)) (Φ y) := fun m =>
    ((hframe.contMDiffAt isOpen_univ (mem_univ _) m).mdifferentiableAt (by simp))
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  have h := VectorField.mpullback_mlieBracket (hd i) (hd j) hcm.contMDiffAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  rw [hpull i, hpull j, mlieBracket_stdFrame, VectorField.mpullback_apply] at h
  have h0 : VectorField.mlieBracket I (f i) (f j) (Φ y) = 0 := by
    have := congrArg (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y) h
    rwa [(hI y).self_apply_inverse, map_zero] at this
  rw [structureFunction, h0, map_zero]

end SeibergWitten.Cylinder

end
