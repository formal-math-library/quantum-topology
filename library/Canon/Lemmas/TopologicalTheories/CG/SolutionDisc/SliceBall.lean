/-
The four-ball with the slice disc of a topologically slice knot.
-/
import Canon.Lemmas.Knot.Solvable.CapSurgery
import Canon.Lemmas.Knot.Solvable.Concordance
import Canon.Lemmas.Knot.Solvable.CircleTimesBall
import Canon.Lemmas.Knot.Solvable.Unknot
import Canon.Lemmas.TopManifold.Obstructions
import Canon.TopManifold.SliceDisc
import Canon.TopManifold.SliceKnot

/-!
# The four-ball filled by a solution for the unknot

A topologically slice knot bounds a slice disc in the four-ball.  Off this disc there is room for
the thickened circle `S¹ × D³`, a solution of every level for the unknot without second homology.
So the four-ball has all the properties of the manifold that a solution gives for a knot
topologically concordant to a solvable one (`FarTopology.CG.exists_sliceFilling`).

## Main results

* `FarTopology.CG.exists_sliceFilling_of_isTopologicallySliceKnot`.
-/

open CategoryTheory AlgebraicTopology Set Metric Topology Function
open TopManifold
open scoped Manifold

noncomputable section

namespace FarTopology.CG

open Knot

/-- **The four-ball filled by a solution for the unknot**, with the disc of a slice knot. -/
theorem exists_sliceFilling_of_isTopologicallySliceKnot (m : ℕ)
    {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hK : IsTopologicallySliceKnot K) :
    ∃ (J : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Tube J) (W : Type)
      (_ : TopologicalSpace W) (i : C(T.ZeroSurgerySpace, W)) (Q : Type)
      (_ : TopologicalSpace Q) (_ : CompactSpace Q)
      (e : C(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Q)) (ι : C(W, Q)) (D : Set Q),
      T.IsZeroFramed ∧ IsSolution m i ∧ IsTopologicalManifold 4 Q ∧ ConnectedSpace Q ∧
      Nonempty (Orientation 4 Q) ∧ IsEmbedding e ∧ range e = boundary 4 Q ∧
      IsSliceDisc D (e '' K) ∧ IsClosedEmbedding ι ∧
      IsOpenEmbedding (fun x : ↥(boundary 4 W)ᶜ => ι x) ∧ Disjoint (range ι) D ∧
      Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Q)) ∧
      Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ι)) := by
  obtain ⟨D, hD, h, hh⟩ := hK
  -- the solution
  have hT : (SphereTube.tube 0).IsZeroFramed := (SphereTube.tube_isZeroFramed_iff 0).2 rfl
  obtain ⟨s⟩ := Tube.nonempty_homeomorph_of_isZeroFramed hT hT
    (SphereTube.tube 0).isDehnSurgery_zeroSurgerySpace Surgery.Unknot.isDehnSurgery_tube_zero
  -- room for it
  obtain ⟨q, hq, hqD⟩ : ∃ q : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ‖(q : EuclideanSpace ℝ (Fin 4))‖ < 1 ∧ q ∉ D := by
    by_contra! hn
    have h0 : (⟨0, by simp⟩ : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ interior D :=
      mem_interior.2 ⟨{x | ‖(x : EuclideanSpace ℝ (Fin 4))‖ < 1}, hn,
        isOpen_lt continuous_subtype_val.norm continuous_const, by simp⟩
    rwa [hD.interior_eq_empty (by norm_num)] at h0
  obtain ⟨ε, hε, hεD⟩ := Metric.isOpen_iff.1 hD.2.1.isOpen_compl q hqD
  obtain ⟨g, hg, hgo⟩ := exists_isClosedEmbedding_circle_prod_closedBall
  obtain ⟨R, hR, hgR⟩ := (isCompact_range g.continuous).isBounded.exists_pos_norm_le
  set δ := min ε (1 - ‖(q : EuclideanSpace ℝ (Fin 4))‖)
  have hδ : 0 < δ := lt_min hε (sub_pos.2 hq)
  have hc : δ / (2 * R) ≠ 0 := by positivity
  let A : EuclideanSpace ℝ (Fin 4) ≃ₜ EuclideanSpace ℝ (Fin 4) :=
    (Homeomorph.smulOfNeZero _ hc).trans (Homeomorph.addLeft (q : EuclideanSpace ℝ (Fin 4)))
  have hA : ∀ w, dist (A (g w)) q < δ := fun w => by
    show dist ((q : EuclideanSpace ℝ (Fin 4)) + (δ / (2 * R)) • g w) q < δ
    rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc δ / (2 * R) * ‖g w‖ ≤ δ / (2 * R) * R := by gcongr; exact hgR _ (mem_range_self w)
      _ < δ := by field_simp; linarith
  have hball : ∀ w, A (g w) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun w => by
    rw [mem_closedBall_zero_iff]
    have h1 := norm_le_norm_add_norm_sub' (A (g w)) q
    have h2 := (hA w).trans_le (min_le_right _ _)
    rw [dist_eq_norm] at h2
    linarith
  let ι : C(Circle × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨fun w => ⟨A (g w), hball w⟩, (A.continuous.comp g.continuous).subtype_mk hball⟩
  have hι : IsClosedEmbedding ι := ι.continuous.isClosedEmbedding fun x y hxy =>
    hg.injective (A.injective (congrArg Subtype.val hxy))
  have hint : ∀ (M : Type) [TopologicalSpace M], manifoldInterior 4 M = (boundary 4 M)ᶜ :=
    fun M _ => Set.ext fun _ => ⟨fun h => h, fun h _ => h⟩
  have hιo : IsOpenEmbedding fun x : ↥(boundary 4
      (Circle × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1))ᶜ => ι x := by
    rw [← hint]
    refine ⟨hι.isEmbedding.comp IsEmbedding.subtypeVal, ?_⟩
    convert (A.isOpenEmbedding.comp hgo).isOpen_range.preimage continuous_subtype_val
    exact Set.ext fun y => exists_congr fun x => Subtype.ext_iff
  have hQo : IsOpenEmbedding fun x : ↥(manifoldInterior 4
      (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) => (x : EuclideanSpace ℝ (Fin 4)) := by
    rw [hint, boundary_closedBall]
    refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
    refine (congrArg IsOpen (Set.ext fun x => ⟨?_, fun h => ?_⟩)).mpr
      (isOpen_ball (x := 0) (ε := 1))
    · rintro ⟨y, rfl⟩
      exact mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 y.1.2).lt_of_ne y.2)
    · exact ⟨⟨⟨x, ball_subset_closedBall h⟩, (mem_ball_zero_iff.1 h).ne⟩, rfl⟩
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  have hH (n : ℕ) (hn : n ≠ 0) := subsingleton_singularHomology_of_contractibleSpace
    (ModuleCat.of ℤ (ULift.{0} ℤ)) hn (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
  refine ⟨_, SphereTube.tube 0, _, _, _, closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
    inferInstance, inferInstance, ContinuousMap.inclusion sphere_subset_closedBall, ι, D, hT,
    (isSolution_circle_prod_closedBall m).comp_homeomorph s, isTopologicalManifold_closedBall,
    inferInstance, nonempty_orientation_of_isOpenEmbedding_euclidean _ hQo,
    IsEmbedding.inclusion sphere_subset_closedBall, ?_, ⟨hD, h, hh.trans ?_⟩, hι, hιo, ?_,
    hH 1 one_ne_zero, ?_⟩
  · rw [boundary_closedBall]
    ext x
    exact ⟨fun ⟨y, hy⟩ => hy ▸ mem_sphere_zero_iff_norm.1 y.2,
      fun hx => ⟨⟨x, mem_sphere_zero_iff_norm.2 hx⟩, rfl⟩⟩
  · ext x
    exact exists_congr fun y => and_congr_right fun _ =>
      ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩
  · rw [disjoint_left]
    rintro _ ⟨w, rfl⟩
    exact hεD (mem_ball.2 ((Subtype.dist_eq _ _).trans_lt ((hA w).trans_le (min_le_left _ _))))
  · have := hH 2 two_ne_zero
    have := subsingleton_singularHomology_two_circle_prod_closedBall
    exact ⟨injective_of_subsingleton _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩

end FarTopology.CG
