/-
Convex bodies of the plane with round holes.
-/
import Canon.Lemmas.Surface.DiscTheorem
import Canon.Lemmas.Surface.PlanarType
import Canon.Manifold3.Handlebody

/-!
# Convex bodies with holes

A convex body of the plane without `k` disjoint open round discs in its interior is homeomorphic to
the disc with `k` holes.

## Main result

* `Manifold3.nonempty_homeomorph_discWithHoles`
-/

noncomputable section

open Metric Set Topology

namespace Manifold3

variable {K : Set ℂ} {k : ℕ} {c : Fin k → ℂ} {r : ℝ}

/-- A convex body of the plane with `k` round holes is a surface of genus zero with `k + 1` boundary
circles. -/
theorem isOfType_convex_diff_balls (hK : Convex ℝ K) (hKc : IsCompact K)
    (hKi : (interior K).Nonempty) (hr : 0 < r) (hc : ∀ i, closedBall (c i) r ⊆ interior K)
    (hd : Pairwise fun i j => Disjoint (closedBall (c i) r) (closedBall (c j) r)) :
    Surface.IsOfType ↥(K \ ⋃ i, ball (c i) r) 0 (k + 1) 0 := by
  obtain ⟨h, hi, hcl, -⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hK hKi hKc.isBounded
  rw [hKc.isClosed.closure_eq] at hcl
  let L := Complex.orthonormalBasisOneI.repr
  let φ : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) := h.trans L.toHomeomorph
  let a (i : Fin k) : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ :=
    L.symm.toHomeomorph.trans ((Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft (c i)))
  have ha : ∀ i x, ‖a i x - c i‖ = r * ‖x‖ := fun i x => by
    show ‖c i + r • L.symm x - c i‖ = _
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le, LinearIsometryEquiv.norm_map]
  have hball : ∀ i, a i '' ball 0 1 = ball (c i) r := fun i => by
    rw [(a i).image_eq_preimage_symm]
    ext z
    obtain ⟨x, rfl⟩ := (a i).surjective z
    rw [mem_preimage, (a i).symm_apply_apply, mem_ball_zero_iff, mem_ball_iff_norm, ha,
      mul_lt_iff_lt_one_right hr]
  have hcball : ∀ i, a i '' closedBall 0 1 = closedBall (c i) r := fun i => by
    rw [(a i).image_eq_preimage_symm]
    ext z
    obtain ⟨x, rfl⟩ := (a i).surjective z
    rw [mem_preimage, (a i).symm_apply_apply, mem_closedBall_zero_iff, mem_closedBall_iff_norm, ha,
      mul_le_iff_le_one_right hr]
  have hφ : ∀ s : Set ℂ, φ '' s = L '' (h '' s) := fun s => image_comp L h s
  have hφa : ∀ i s, (fun x => φ (a i x)) '' s = φ '' (a i '' s) := fun i s => image_comp φ (a i) s
  have hT := Surface.isOfType_closedBall_diff_discs (fun i x => φ (a i x))
    (fun i => φ.isOpenEmbedding.comp (a i).isOpenEmbedding)
    (fun i => by
      rw [hφa, hcball, hφ]
      refine (image_mono (image_mono (hc i))).trans ?_
      rw [hi, LinearIsometryEquiv.image_ball, map_zero])
    fun i j hij => by
      beta_reduce
      rw [hφa, hφa, hcball, hcball]
      exact (disjoint_image_iff φ.injective).2 (hd hij)
  refine hT.of_homeomorph ((φ.image _).trans (Homeomorph.setCongr ?_)).symm
  rw [image_sdiff φ.injective, image_iUnion, hφ K, hcl, LinearIsometryEquiv.image_closedBall,
    map_zero]
  exact congrArg _ (iUnion_congr fun i => by rw [hφa, hball])

/-- **Convex bodies with holes.**  A convex body of the plane with `k` round holes of one size is
homeomorphic to the disc with `k` holes. -/
theorem nonempty_homeomorph_discWithHoles (hK : Convex ℝ K) (hKc : IsCompact K)
    (hKi : (interior K).Nonempty) (hr : 0 < r) (hc : ∀ i, closedBall (c i) r ⊆ interior K)
    (hd : Pairwise fun i j => Disjoint (closedBall (c i) r) (closedBall (c j) r)) :
    Nonempty (↥(K \ ⋃ i, ball (c i) r) ≃ₜ discWithHoles k) := by
  have h1 := isOfType_convex_diff_balls hK hKc hKi hr hc hd
  have h2 := isOfType_convex_diff_balls (K := closedBall 0 (k + 1)) (c := fun i : Fin k => (i : ℂ))
    (r := 1 / 4) (convex_closedBall _ _) (isCompact_closedBall _ _)
    (by
      rw [interior_closedBall _ (by positivity)]
      exact nonempty_ball.2 (by positivity)) (by norm_num) (fun i => by
      rw [interior_closedBall _ (by positivity)]
      refine closedBall_subset_ball' ?_
      rw [dist_zero_right, Complex.norm_natCast]
      have : ((i : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast i.2
      linarith) fun i j hij => by
      refine closedBall_disjoint_closedBall ?_
      have h1 : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - (j : ℕ)| := by
        have : (i : ℤ) - (j : ℤ) ≠ 0 := sub_ne_zero.2 fun h => hij (Fin.ext (by exact_mod_cast h))
        exact_mod_cast Int.one_le_abs this
      rw [dist_eq_norm, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      linarith
  have h3 : closedBall (0 : ℂ) (k + 1) \ ⋃ i : Fin k, ball ((i : ℕ) : ℂ) (1 / 4) =
      discWithHoles k := by
    ext z
    simp only [mem_sdiff, mem_closedBall_zero_iff, mem_iUnion, mem_ball_iff_norm, not_exists,
      not_lt, discWithHoles, mem_ofPred_eq, Fin.forall_iff]
  exact (Surface.nonempty_homeomorph_of_isOfType h1 h2).map
    fun e => e.trans (Homeomorph.setCongr h3)

end Manifold3
