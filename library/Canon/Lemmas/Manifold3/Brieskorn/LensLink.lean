/-
The link of `z₀² + z₁² + z₂⁴` as a lens space, with its orientation.
-/
import Canon.Lemmas.Manifold3.Brieskorn
import Canon.Lemmas.Manifold3.Brieskorn.LensLinkEmbedding
import Canon.Lemmas.Manifold.ImmersionFactor

/-!
# The link of `z₀² + z₁² + z₂⁴` is a lens space

The embedding of the orbit space of `{1, i, -1, -i}` onto the surface, read as an embedding onto
the link, and the homeomorphism that two embeddings onto one link give.

## Main results

* `Manifold3.exists_lensLinkEmbedding`: the embedding, with the orientation it induces.
* `Manifold3.exists_homeomorph_reverses_of_linkOrientations`: two embeddings onto one link with
  opposite orientations give an orientation-reversing homeomorphism.
-/

open scoped Manifold ContDiff Quaternion Topology
open Module Complex Metric Set Function

noncomputable section

namespace Manifold3

/-! ### The form of an orientation along a map -/

section Form

variable {p : Fin 3 → ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {F : M → EuclideanSpace ℂ (Fin 3)}

/-- The form that decides the orientation of the link along `F` at `x`. -/
def linkFormAlong (p : Fin 3 → ℕ) (F : M → EuclideanSpace ℂ (Fin 3)) (x : M) :
    TangentSpace (𝓡 3) x [⋀^Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))]→ₗ[ℝ] ℝ :=
  ((kahlerForm.curryLeft (brieskornOutward p (F x))).compLinearMap
    (mvfderiv (𝓡 3) F x).toLinearMap).domDomCongr (finCongr finrank_euclideanSpace_fin.symm)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The value of the form. -/
theorem linkFormAlong_apply (x : M)
    (v : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) → TangentSpace (𝓡 3) x) :
    linkFormAlong p F x v = kahlerSquare (Fin.cons (brieskornOutward p (F x)) fun i : Fin 3 =>
      mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) F x
        (v (finCongr finrank_euclideanSpace_fin.symm i))) :=
  rfl

/-- A basis of positive value has the orientation of the link. -/
theorem basis_orientation_eq_of_linkFormAlong_pos (hor : IsLinkOrientationAlong p F o) {x : M}
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) x))
    (hpos : 0 < linkFormAlong p F x b) : b.orientation = o.toFun x := by
  have hne : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) := ⟨⟨0, by simp⟩⟩
  set b' := b.adjustToOrientation (o.toFun x)
  have hb' : b'.orientation = o.toFun x := b.orientation_adjustToOrientation _
  have h1 : 0 < linkFormAlong p F x b' := hor x b' hb'
  rw [(linkFormAlong p F x).eq_smul_basis_det b, AlternatingMap.smul_apply, smul_eq_mul] at h1
  rw [← hb', b.orientation_eq_iff_det_pos]
  exact (mul_pos_iff_of_pos_left hpos).1 h1

end Form

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

/-- **The orbit space of `{1, i, -1, -i}` embeds onto the link of the exponents `2, 2, 4`**,
carrying the reversed orientation to that of the link. -/
theorem exists_lensLinkEmbedding :
    ∃ F : SphereQuotient Quaternion.quarterSubgroup → EuclideanSpace ℂ (Fin 3),
      Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) ∞ F ∧
        range F = brieskornLink ![2, 2, 4] ∧
        IsLinkOrientationAlong ![2, 2, 4] F
          (-SphereQuotient.orientation Quaternion.quarterSubgroup) := by
  obtain ⟨F, hF, hr, ho⟩ := exists_lensSurfaceEmbedding
  exact ⟨F, hF, hr, ho⟩

/-! ### Two embeddings onto one link -/

/-- Two embeddings onto one link that induce opposite orientations give a homeomorphism that
reverses the orientation. -/
theorem exists_homeomorph_reverses_of_linkOrientations {p : Fin 3 → ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (h : IsBrieskornManifold p M o)
    (h' : IsBrieskornManifold p M (-o)) :
    ∃ e : M ≃ₜ M, ∀ x, MDifferentiableAt (𝓡 3) (𝓡 3) e x ∧ o.PreservesAt (-o) e x := by
  obtain ⟨-, F, hF, hFr, hFo⟩ := h
  obtain ⟨-, K, hK, hKr, hKo⟩ := h'
  let e : M ≃ₜ M := (hF.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (hFr.trans hKr.symm))).trans hK.isEmbedding.toHomeomorph.symm
  have hKe : ∀ x, K (e x) = F x := fun x =>
    congrArg Subtype.val (hK.isEmbedding.toHomeomorph.apply_symm_apply
      (Homeomorph.setCongr (hFr.trans hKr.symm) (hF.isEmbedding.toHomeomorph x)))
  refine ⟨e, fun x => ?_⟩
  have hes : ContMDiffAt (𝓡 3) (𝓡 3) ∞ e x :=
    Manifold.contMDiffAt_of_comp_eq_of_injective_mfderiv hK.contMDiff hF.contMDiff e.continuous
      hKe (hK.isImmersion.injective_mfderiv (by simp) _)
  have hd : MDifferentiableAt (𝓡 3) (𝓡 3) e x := hes.mdifferentiableAt (by simp)
  have hcomp : ∀ v, mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) K (e x)
      (mfderiv (𝓡 3) (𝓡 3) e x v) = mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) F x v :=
    fun v => by
    have h1 := mfderiv_comp x ((hK.contMDiff _).mdifferentiableAt (by simp)) hd
    rw [show K ∘ e = F from funext hKe] at h1
    rw [h1]
    rfl
  let D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (mfderiv (𝓡 3) (𝓡 3) e x).toLinearMap
  have hinj : Injective D := fun v w hvw =>
    hF.isImmersion.injective_mfderiv (by simp) x (by
      rw [← hcomp v, ← hcomp w]
      exact congrArg (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) K (e x)) hvw)
  let A : TangentSpace (𝓡 3) x ≃ₗ[ℝ] TangentSpace (𝓡 3) (e x) :=
    LinearEquiv.ofBijective D ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  have hA' : ∀ v, A v = mfderiv (𝓡 3) (𝓡 3) e x v := fun v => rfl
  have hne : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) := ⟨⟨0, by simp⟩⟩
  let b₀ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) x) :=
    Module.finBasis ℝ (EuclideanSpace ℝ (Fin 3))
  let b := b₀.adjustToOrientation (o.toFun x)
  have hb : b.orientation = o.toFun x := b₀.orientation_adjustToOrientation _
  have hpos : 0 < linkFormAlong p K (e x) (b.map A) := by
    have hb' := hFo x b hb
    refine hb'.trans_eq ?_
    rw [linkFormAlong_apply, hKe]
    refine congrArg kahlerSquare (congrArg (Fin.cons _) (funext fun j => ?_))
    refine (hcomp _).symm.trans ?_
    exact congrArg _ ((hA' _).symm.trans (Basis.map_apply b A _).symm)
  refine ⟨hd, A, hA', ?_⟩
  have hA := basis_orientation_eq_of_linkFormAlong_pos hKo (b.map A) hpos
  rw [Basis.orientation_map, hb] at hA
  exact (orientation_reindex_finCongr_self _ _).trans hA

end Manifold3
