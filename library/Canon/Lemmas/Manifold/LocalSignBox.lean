/-
Chains pushed through a map with a local sign, and boxes.
-/
import Canon.Lemmas.AlgebraicTopology.BoxChain
import Canon.Lemmas.Manifold.LocalSignCycle
import Canon.Lemmas.Manifold.Orientation.LinearSign

/-!
# Local cycles under a map with a local sign

A continuous map of `ℝⁿ` into an oriented `n`-manifold, injective near `q` and taking the value
there only once, carries a chain which represents the standard orientation at `q` to one which
represents the orientation of the manifold, up to its sign.  The unit cube of `ℝ⁴` is such a chain.

## Main results

* `Manifold.Orientation.HasLocalSign.isLocalCycleAt_push`.
* `Manifold.Orientation.HasLocalSign.isLocalCycleAt_boxChain`: boxes.
-/

open AlgebraicTopology Module Set Metric
open scoped Manifold Topology

noncomputable section

namespace Manifold

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] {o : Orientation I M}

/-- **A map with a local sign carries the local class to the local class**, up to its sign. -/
theorem Orientation.HasLocalSign.isLocalCycleAt_push {f : C(EuclideanSpace ℝ (Fin n), M)}
    {q : EuclideanSpace ℝ (Fin n)} {s : ℤ} {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D)
    (hq : q ∈ D) (hi : InjOn f D) (hfq : ∀ y, f y = f q → y = q) (h : o.HasLocalSign f q s)
    {z : singularChain (EuclideanSpace ℝ (Fin n)) n}
    (hz : IsLocalCycleAt (Orientation.euclidean n) z q) :
    IsLocalCycleAt o (s • singularChainPush n f z) (f q) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hD q hq
  let e := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hδ : 0 < r / (n + 1) := by positivity
  let w : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := e.isUnitSMul fun _ => hδ.ne'.isUnit
  have hw : ∀ i, w i = (r / (n + 1)) • e i := fun i => Basis.isUnitSMul_apply _ _
  have hsum : ∑ i, ‖w i‖ < r := by
    simp only [hw, norm_smul, e, OrthonormalBasis.coe_toBasis, OrthonormalBasis.norm_eq_one,
      mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Real.norm_of_nonneg hδ.le]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  have hω : w.orientation = e.orientation := by
    refine ((Basis.orientation_eq_iff_det_pos _ _).2 ?_).symm
    rw [show (w : Fin n → EuclideanSpace ℝ (Fin n)) = fun i => (r / (n + 1)) • e i from funext hw]
    refine lt_of_lt_of_eq ?_ (e.det.toMultilinearMap.map_smul_univ _ _).symm
    show 0 < (∏ _i : Fin n, r / (n + 1)) • e.det e
    rw [Basis.det_self, smul_eq_mul, mul_one]
    exact Finset.prod_pos fun _ _ => hδ
  have ha : ∀ t, SingularSimplex.affine (frameSimplex w q) t ∈ D := fun t =>
    hball (mem_ball_iff_norm.2 ((norm_affine_frameSimplex_sub_le w _ t).trans_lt hsum))
  obtain ⟨t₀, ht₀, h₀⟩ := exists_pos_affine_frameSimplex_eq w (p := q) (q := q) fun i => by
    rw [sub_self, map_zero]
    simpa using pow_pos (inv_pos.2 (by positivity : (0 : ℝ) < (n : ℝ) + 1)) 2
  have h1 := h.isLocalCycleAt hD f.continuous.continuousOn hi _ ha t₀ ht₀ h₀ w
    (fun i => (frameSimplex_succ_sub_zero w _ i).symm) hω
  have h2 := (Orientation.hasLocalSign_of_det_pos (LinearEquiv.refl ℝ _) q
    (by simp)).isLocalCycleAt (f := id) hD continuousOn_id (injOn_id _) _ ha t₀ ht₀ h₀ w
    (fun i => (frameSimplex_succ_sub_zero w _ i).symm) hω
  obtain ⟨c, u, hu, hc⟩ := h2.homologousRel finrank_euclideanSpace_fin
    BoundarylessManifold.isInteriorPoint hz
  refine h1.of_homologousRel ⟨s • singularChainPush (n + 1) f c, s • singularChainPush n f u,
    Submodule.smul_mem _ _ (singularChainPush_mem_singularChainsIn n f (S := {q}ᶜ) (T := {f q}ᶜ)
      (fun y (hy : y ≠ q) (e : f y = f q) => hy (hfq y e)) hu), ?_⟩
  rw [map_zsmul, singularChainBoundary_singularChainPush]
  change s • singularChainPush n f (singularChainBoundary _ (n + 1) c) = _
  rw [hc, map_sub, map_sub, smul_sub, smul_sub, singularChainPush_single]
  congr 1
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rfl

open Manifold.FlatTorus (cubeVertex cubeCentre)

/-- The image of a box. -/
theorem singularChainPush_boxChain {d : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (g : C(EuclideanSpace ℝ (Fin d), X)) :
    singularChainPush d f (boxChain g) = boxChain (f.comp g) := by
  simp only [boxChain, map_sum, map_zsmul, affineChain, singularChainPush_single]
  rfl

/-- The unit cube represents the standard orientation at the centre of its first simplex. -/
theorem isLocalCycleAt_boxChain_id : IsLocalCycleAt (Orientation.euclidean 4)
    (boxChain (ContinuousMap.id (EuclideanSpace ℝ (Fin 4)))) (cubeCentre 4) := by
  obtain ⟨B, hB, hBo⟩ := Manifold.FlatTorus.exists_basis_cubeVertex (d := 4) one_pos
  refine IsLocalCycleAt.of_homologousRel ?_ (homologousRel_boxChain (ContinuousMap.id _)
    (p₀ := cubeCentre 4) fun q hq => hq).symm
  exact isLocalCycleAt_single_affineSimplexOn_of_eq (g := ContinuousMap.id _) (D := Set.univ)
    finrank_euclideanSpace_fin continuousOn_id Filter.univ_mem rfl
    BoundarylessManifold.isInteriorPoint (fun q _ hq => hq) (ContinuousLinearEquiv.refl ℝ _)
    (hasFDerivAt_id _) (cubeVertex 1) (fun _ => Set.mem_univ _) stdSimplex.barycenter
    (fun k => lt_of_lt_of_eq (by positivity) (stdSimplex.barycenter_apply k).symm)
    Manifold.FlatTorus.affine_cubeVertex_one_barycenter B
    (fun i k hk => (hB i k hk).trans (one_smul _ _)) 1 (Or.inl ⟨hBo, rfl⟩)

/-- A box read through a map represents the orientation at the image of its centre, up to the
sign of the map. -/
theorem Orientation.HasLocalSign.isLocalCycleAt_boxChain {I : ModelWithCorners ℝ
    (EuclideanSpace ℝ (Fin 4)) H} [IsManifold I 1 M] {o : Orientation I M}
    {f : C(EuclideanSpace ℝ (Fin 4), M)} {s : ℤ} {D : Set (EuclideanSpace ℝ (Fin 4))}
    (hD : IsOpen D) (hq : cubeCentre 4 ∈ D) (hi : InjOn f D)
    (hfq : ∀ y, f y = f (cubeCentre 4) → y = cubeCentre 4)
    (h : o.HasLocalSign f (cubeCentre 4) s) :
    IsLocalCycleAt o (s • boxChain f) (f (cubeCentre 4)) := by
  have := h.isLocalCycleAt_push hD hq hi hfq isLocalCycleAt_boxChain_id
  rwa [singularChainPush_boxChain, ContinuousMap.comp_id] at this

end Manifold

end
