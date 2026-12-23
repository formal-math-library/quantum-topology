import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.VertexBall
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.SingularVertex
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.OfComplex

/-!
# The discs of the vertices that are not ideal

Let a singular manifold, cut off at its ideal vertices, be a three-manifold. A vertex which is not
ideal is then a point of the manifold off the cuts, so its link is a sphere and its cell is a disc.

## Main results

* `Canon.TruncatedGluing.exists_bijOn_sphere`: the link of such a vertex is a sphere;
* `Canon.TruncatedGluing.exists_disc_inside`: a disc squeezed into an open set round its closed
  unit ball;
* `Canon.TruncatedGluing.exists_vertexDisc`: the disc of its cell, off the cells of the ideal
  vertices.
-/

open Set Metric Topology

noncomputable section

namespace Canon.TruncatedGluing

variable {n : ℕ} {S : OrientedSingularManifold (Fin n)} {I : Set (Fin n)} {M : Type*}
  [TopologicalSpace M] {v : Fin n}

/-- Where the ideal space is a three-manifold with boundary, the link of a vertex which is not
ideal is carried continuously and bijectively onto the unit sphere. -/
theorem exists_bijOn_sphere (hM : IsTopologicalManifoldWithBoundary 3 M)
    (e : idealSpace S I ≃ₜ M) (hv : v ∉ I) :
    ∃ θ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin 3),
      ContinuousOn θ (PLSmoothing.vertexLink S.toAbstractSimplicialComplex v) ∧
        BijOn θ (PLSmoothing.vertexLink S.toAbstractSimplicialComplex v) (sphere 0 1) := by
  let T : Triangulation (ChainMail.Space S) :=
    ⟨n, S.toAbstractSimplicialComplex, Homeomorph.refl _⟩
  let W : Set (ChainMail.Space S) := {x | ∀ i ∈ I, x.1 i < 2 / 3}
  have hW : IsOpen W := by
    rw [show W = ⋂ i ∈ I, {x | x.1 i < 2 / 3} by ext; simp [W]]
    exact I.toFinite.isOpen_biInter fun i _ =>
      isOpen_lt (ChainMail.continuous_coord i) continuous_const
  have hWI : W ⊆ idealSpace S I := fun x hx i hi => (hx i hi).le
  refine T.exists_bijOn_sphere_of_isSingularManifold (v := v) S.isSingularManifold fun U hU => ?_
  refine exists_isOpen_isSimplyConnected_diff_of_isOpenEmbedding hM hW ?_
    (e.isOpenEmbedding.comp
      (IsOpenEmbedding.inclusion hWI (hW.preimage continuous_subtype_val))) hU
  intro i hi
  show (Pi.single v 1 : Fin n → ℝ) i < 2 / 3
  rw [Pi.single_eq_of_ne (ne_of_mem_of_not_mem hi hv)]
  norm_num

/-- A disc can be squeezed into an open set round its closed unit ball, keeping that ball. -/
theorem exists_disc_inside {X : Type*} [TopologicalSpace X]
    {d : EuclideanSpace ℝ (Fin 3) → X} (hd : IsOpenEmbedding d) {O : Set X} (hO : IsOpen O)
    (h : d '' closedBall 0 1 ⊆ O) :
    ∃ d' : EuclideanSpace ℝ (Fin 3) → X, IsOpenEmbedding d' ∧
      d' '' closedBall 0 1 = d '' closedBall 0 1 ∧ range d' ⊆ O ∩ range d := by
  obtain ⟨δ, hδ, hsub⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).exists_thickening_subset_open
    (hO.preimage hd.continuous) (image_subset_iff.1 h)
  rw [thickening_closedBall hδ zero_le_one] at hsub
  set r : ℝ := δ + 1
  set k : ℝ := (Real.sqrt (r ^ 2 - 1))⁻¹
  have hr : 0 < r := by positivity
  have hk0 : 0 < r ^ 2 - 1 := by nlinarith
  have hk : 0 < k := inv_pos.2 (Real.sqrt_pos.2 hk0)
  have hk2 : k ^ 2 * (r ^ 2 - 1) = 1 := by
    rw [inv_pow, Real.sq_sqrt hk0.le, inv_mul_cancel₀ hk0.ne']
  -- space is squeezed onto the ball of radius `r`, the unit sphere staying
  let ρ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun z =>
    r • OpenPartialHomeomorph.univUnitBall (k • z)
  have hρ : IsOpenEmbedding ρ := (Homeomorph.smulOfNeZero r hr.ne').isOpenEmbedding.comp
    (((OpenPartialHomeomorph.univUnitBall (E := EuclideanSpace ℝ (Fin 3))).isOpenEmbedding rfl).comp
      (Homeomorph.smulOfNeZero k hk.ne').isOpenEmbedding)
  have hn : ∀ z, ‖ρ z‖ = r * k * ‖z‖ / Real.sqrt (1 + (k * ‖z‖) ^ 2) := fun z => by
    simp only [ρ]
    rw [OpenPartialHomeomorph.univUnitBall_apply, norm_smul, norm_smul, norm_inv,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_smul, Real.norm_of_nonneg hr.le,
      Real.norm_of_nonneg hk.le]
    ring
  have hone : ∀ z, ‖ρ z‖ ≤ 1 ↔ ‖z‖ ≤ 1 := fun z => by
    rw [hn, div_le_one (by positivity), Real.le_sqrt (by positivity) (by positivity)]
    rw [show (r * k * ‖z‖) ^ 2 = k ^ 2 * (r ^ 2 - 1) * ‖z‖ ^ 2 + (k * ‖z‖) ^ 2 by ring, hk2,
      one_mul, add_le_add_iff_right]
    exact pow_le_one_iff_of_nonneg (norm_nonneg z) two_ne_zero
  have hball : ∀ z, ρ z ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) r := fun z => by
    rw [mem_ball_zero_iff, hn, div_lt_iff₀ (by positivity), mul_assoc]
    exact mul_lt_mul_of_pos_left (Real.lt_sqrt_of_sq_lt (by linarith)) hr
  have himage : ρ '' closedBall 0 1 = closedBall 0 1 := by
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact mem_closedBall_zero_iff.2 ((hone z).2 (mem_closedBall_zero_iff.1 hz))
    · have hw' : r⁻¹ • w ∈ (OpenPartialHomeomorph.univUnitBall
          (E := EuclideanSpace ℝ (Fin 3))).target := by
        show r⁻¹ • w ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1
        rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
          inv_mul_lt_iff₀ hr, mul_one]
        linarith [mem_closedBall_zero_iff.1 hw]
      let z := k⁻¹ • (OpenPartialHomeomorph.univUnitBall
        (E := EuclideanSpace ℝ (Fin 3))).symm (r⁻¹ • w)
      have hz : ρ z = w := by
        simp only [ρ, z, smul_inv_smul₀ hk.ne', OpenPartialHomeomorph.right_inv _ hw',
          smul_inv_smul₀ hr.ne']
      exact ⟨z, mem_closedBall_zero_iff.2 ((hone z).1 (hz.symm ▸ mem_closedBall_zero_iff.1 hw)),
        hz⟩
  refine ⟨d ∘ ρ, hd.comp hρ, by rw [image_comp, himage], ?_⟩
  rintro _ ⟨z, rfl⟩
  exact ⟨hsub (hball z), mem_range_self _⟩

/-- Where the ideal space is a three-manifold with boundary, the cell of a vertex which is not
ideal is the closed unit ball of an embedding of space into its open star, off the cells of the
ideal vertices. -/
theorem exists_vertexDisc (hM : IsTopologicalManifoldWithBoundary 3 M)
    (e : idealSpace S I ≃ₜ M) (hv : v ∉ I) :
    ∃ d : EuclideanSpace ℝ (Fin 3) → ChainMail.Space S, IsOpenEmbedding d ∧
      d '' closedBall 0 1 = ChainMail.vertexCell S v ∧ (∀ z, 0 < (d z).1 v) ∧
      ∀ z, ∀ i ∈ I, d z ∉ ChainMail.vertexCell S i := by
  obtain ⟨θ, hθc, hθ⟩ := exists_bijOn_sphere hM e hv
  obtain ⟨d, hd, hcell, hstar⟩ := ChainMail.exists_vertexDisc_of_bijOn hθc hθ
  let O : Set (ChainMail.Space S) := (⋃ i ∈ I, ChainMail.vertexCell S i)ᶜ
  have hO : IsOpen O := (I.toFinite.isClosed_biUnion fun i _ =>
    ChainMail.isClosed_vertexCell i).isOpen_compl
  have hsub : d '' closedBall 0 1 ⊆ O := hcell.trans_subset fun x hx hx' => by
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx'
    exact disjoint_left.1 (ChainMail.disjoint_vertexCell (ne_of_mem_of_not_mem hi hv)) hxi hx
  obtain ⟨d', hd', himage, hrange⟩ := exists_disc_inside hd hO hsub
  refine ⟨d', hd', himage.trans hcell, fun z => ?_, fun z i hi h => ?_⟩
  · obtain ⟨w, hw⟩ := (hrange (mem_range_self z)).2
    exact hw ▸ hstar w
  · exact (hrange (mem_range_self z)).1 (mem_biUnion hi h)

end Canon.TruncatedGluing

end
