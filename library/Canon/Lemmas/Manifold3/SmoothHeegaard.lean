/-
Smooth Heegaard splittings: first facts and the splitting of the three-sphere into hemispheres.
-/
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.Manifold3.HeegaardManifold
import Canon.Lemmas.Manifold3.SmoothHandlebody
import Canon.Manifold3.HeegaardSplitting
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Smooth Heegaard splittings: first facts

A smooth Heegaard splitting is a topological one, so the facts on those apply: the manifold is
compact and connected and the surface is a closed orientable surface of genus `g`.  The closed
hemispheres of the three-sphere, two balls read by stereographic projection, form a smooth
splitting of genus zero.

## Main results

* `Manifold3.IsSmoothHeegaardSplitting.isHeegaardSplitting`: forgetting smoothness.
* `Manifold3.isSmoothHeegaardSplitting_hemispheres`: the standard splitting of genus zero.
-/

open Set Metric Topology
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {g : ℕ} {H₁ H₂ : Set M}

/-- An embedded handlebody is homeomorphic to the topological model, its frontier going to the
boundary surface. -/
theorem IsSmoothHandlebody.exists_homeomorph_handlebody {H : Set M}
    (h : IsSmoothHandlebody g H) :
    ∃ e : H ≃ₜ handlebody g, ∀ x : H,
      (x : M) ∈ frontier H ↔ (e x : ℂ × ℝ) ∈ frontier (handlebody g) := by
  obtain ⟨f, hf, hinj, rfl⟩ := h
  obtain ⟨E, hE⟩ := exists_homeomorph_smoothHandlebody_handlebody g
  have : CompactSpace (smoothHandlebody g) :=
    isCompact_iff_compactSpace.1 (isCompact_smoothHandlebody g)
  have hc : Continuous fun p : smoothHandlebody g => f p :=
    hf.contMDiffOn.continuousOn.domRestrict
  have hi : Function.Injective fun p : smoothHandlebody g => f p :=
    fun p p' hpp => Subtype.ext (hinj p.2 p'.2 hpp)
  let e₀ : ↥(f '' smoothHandlebody g) ≃ₜ smoothHandlebody g :=
    (Homeomorph.setCongr (image_eq_range f _)).trans
      (hc.isClosedEmbedding hi).toIsEmbedding.toHomeomorph.symm
  refine ⟨e₀.trans E, fun x => ?_⟩
  have he : f (e₀ x) = x := by
    obtain ⟨p, rfl⟩ := e₀.symm.surjective x
    rw [e₀.apply_symm_apply]
    rfl
  rw [IsSmoothHandlebody.frontier_eq hf hinj, Homeomorph.trans_apply, ← hE,
    frontier_smoothHandlebody]
  constructor
  · rintro ⟨q, hq, hqx⟩
    have hq' : q ∈ smoothHandlebody g := by
      rw [← frontier_smoothHandlebody] at hq
      exact (isClosed_smoothHandlebody g).frontier_subset hq
    rwa [← hinj hq' (e₀ x).2 (hqx.trans he.symm)]
  · exact fun hx => ⟨_, hx, he⟩

namespace IsSmoothHeegaardSplitting

/-- The pieces of a smooth splitting can be exchanged. -/
theorem symm (h : IsSmoothHeegaardSplitting g H₁ H₂) : IsSmoothHeegaardSplitting g H₂ H₁ :=
  ⟨h.isSmoothHandlebody_snd, h.isSmoothHandlebody_fst, union_comm H₁ H₂ ▸ h.union_eq_univ,
    (inter_comm H₂ H₁).trans h.inter_eq_frontier_snd,
    (inter_comm H₂ H₁).trans h.inter_eq_frontier_fst⟩

/-- A smooth Heegaard splitting is a topological Heegaard splitting. -/
theorem isHeegaardSplitting (h : IsSmoothHeegaardSplitting g H₁ H₂) :
    IsHeegaardSplitting g H₁ H₂ := by
  refine ⟨h.union_eq_univ, ?_, ?_⟩
  · obtain ⟨e, he⟩ := h.isSmoothHandlebody_fst.exists_homeomorph_handlebody
    refine ⟨e, fun x => ?_⟩
    rw [← he x, ← h.inter_eq_frontier_fst]
    exact ⟨fun hx => ⟨x.2, hx⟩, fun hx => hx.2⟩
  · obtain ⟨e, he⟩ := h.isSmoothHandlebody_snd.exists_homeomorph_handlebody
    refine ⟨e, fun x => ?_⟩
    rw [← he x, ← h.inter_eq_frontier_snd]
    exact ⟨fun hx => ⟨hx, x.2⟩, fun hx => hx.1⟩

end IsSmoothHeegaardSplitting

/-- The closed hemisphere of the three-sphere on the side away from `v` is a smooth handlebody of
genus zero: inverse stereographic projection from `v` carries the ball of radius `2` onto it. -/
theorem isSmoothHandlebody_hemisphere (v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsSmoothHandlebody 0 {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      ⟪(x : EuclideanSpace ℝ (Fin 4)), (v : EuclideanSpace ℝ (Fin 4))⟫ ≤ 0} := by
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  let S := stereographic' 3 v
  have hS : S = chartAt (EuclideanSpace ℝ (Fin 3)) (-v) := by
    show stereographic' 3 v = stereographic' 3 (-(-v))
    rw [neg_neg]
  have htgt : S.target = univ := stereographic'_target v
  have hsrc : S.source = {v}ᶜ := stereographic'_source v
  let P : PartialDiffeomorph (𝓡 3) (𝓡 3) (EuclideanSpace ℝ (Fin 3))
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞ :=
    { toPartialEquiv := S.toPartialEquiv.symm
      open_source := S.open_target
      open_target := S.open_source
      contMDiffOn_toFun := by
        have h := contMDiffOn_chart_symm (I := 𝓡 3) (n := ∞) (x := -v)
        rw [← hS] at h
        exact h
      contMDiffOn_invFun := by
        have h := contMDiffOn_chart (I := 𝓡 3) (n := ∞) (x := -v)
        rw [← hS] at h
        exact h }
  let two : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun x => (2 : ℝ) • x
      invFun := fun x => (2 : ℝ)⁻¹ • x
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      contMDiff_toFun := (contDiff_id.const_smul (2 : ℝ)).contMDiff
      contMDiff_invFun := (contDiff_id.const_smul (2 : ℝ)⁻¹).contMDiff }
  have hinner : ∀ w, ⟪(S.symm w : EuclideanSpace ℝ (Fin 4)), (v : EuclideanSpace ℝ (Fin 4))⟫ =
      (‖w‖ ^ 2 + 4)⁻¹ * (‖w‖ ^ 2 - 4) := fun w => by
    have hv : ‖(v : EuclideanSpace ℝ (Fin 4))‖ = 1 := norm_eq_of_mem_sphere v
    rw [stereographic'_symm_apply]
    simp only [inner_smul_left, inner_add_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hv, ← Submodule.coe_norm, LinearIsometryEquiv.norm_map,
      fun u : (ℝ ∙ (v : EuclideanSpace ℝ (Fin 4)))ᗮ =>
        Submodule.mem_orthogonal_singleton_iff_inner_left.1 u.2]
    ring
  refine ⟨fun w => S.symm ((2 : ℝ) • w), fun w => ?_, ?_, ?_⟩
  · refine ⟨two.toPartialDiffeomorph.trans P, ⟨mem_univ _, ?_⟩, fun y _ => rfl⟩
    show (2 : ℝ) • (w : EuclideanSpace ℝ (Fin 3)) ∈ S.target
    rw [htgt]
    trivial
  · exact fun a _ b _ hab => smul_right_injective _ (two_ne_zero' ℝ)
      (S.symm.injOn (by simp [htgt]) (by simp [htgt]) hab)
  · rw [smoothHandlebody_zero]
    ext x
    simp only [mem_image, mem_closedBall_zero_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hinner, norm_smul, Real.norm_ofNat]
      refine mul_nonpos_iff.2 (Or.inl ⟨by positivity, ?_⟩)
      nlinarith [norm_nonneg w]
    · intro hx
      have hxv : x ≠ v := by
        intro he
        rw [he, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere v] at hx
        norm_num at hx
      have hxs : x ∈ S.source := by simpa [hsrc] using hxv
      refine ⟨(2 : ℝ)⁻¹ • S x, ?_, ?_⟩
      · have h := hinner (S x)
        rw [S.left_inv hxs] at h
        rw [h, mul_nonpos_iff] at hx
        have hpos : 0 < (‖S x‖ ^ 2 + 4)⁻¹ := by positivity
        have h4 : ‖S x‖ ^ 2 - 4 ≤ 0 := hx.elim (fun h => h.2) fun h => absurd h.1 hpos.not_ge
        rw [norm_smul, norm_inv, Real.norm_ofNat]
        nlinarith [norm_nonneg (S x)]
      · simp only [smul_inv_smul₀ (two_ne_zero' ℝ)]
        exact S.left_inv hxs

/-- The two closed hemispheres on either side of a hyperplane through the origin form a smooth
Heegaard splitting of genus zero of the three-sphere. -/
theorem isSmoothHeegaardSplitting_hemispheres (v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsSmoothHeegaardSplitting 0
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        0 ≤ ⟪(x : EuclideanSpace ℝ (Fin 4)), (v : EuclideanSpace ℝ (Fin 4))⟫}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        ⟪(x : EuclideanSpace ℝ (Fin 4)), (v : EuclideanSpace ℝ (Fin 4))⟫ ≤ 0} := by
  have hn : {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      0 ≤ ⟪(x : EuclideanSpace ℝ (Fin 4)), (v : EuclideanSpace ℝ (Fin 4))⟫} =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      ⟪(x : EuclideanSpace ℝ (Fin 4)), ((-v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4))⟫ ≤ 0} := by
    ext x
    simp [inner_neg_right]
  have h1 := isSmoothHandlebody_hemisphere (-v)
  rw [← hn] at h1
  have h2 := isSmoothHandlebody_hemisphere v
  have htop := isHeegaardSplitting_hemispheres (E := EuclideanSpace ℝ (Fin 4)) (by simp)
    (v : EuclideanSpace ℝ (Fin 4)) (norm_eq_of_mem_sphere v)
  have hf : ∀ {A B : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)},
      IsSmoothHandlebody 0 A → IsHeegaardSplitting 0 A B → A ∩ B = frontier A := by
    intro A B hA hAB
    obtain ⟨e, he⟩ := hA.exists_homeomorph_handlebody
    ext x
    constructor
    · rintro ⟨hxA, hxB⟩
      exact (he ⟨x, hxA⟩).2 ((hAB.mem_frontier_iff_fst e _).2 hxB)
    · intro hx
      have hxA : x ∈ A := hA.isCompact.isClosed.frontier_subset hx
      exact ⟨hxA, (hAB.mem_frontier_iff_fst e ⟨x, hxA⟩).1 ((he ⟨x, hxA⟩).1 hx)⟩
  exact ⟨h1, h2, htop.union_eq_univ, hf h1 htop,
    (inter_comm _ _).trans (hf h2 htop.symm)⟩

end Manifold3
