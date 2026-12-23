/-
Transfer between the results of surgeries along subfamilies of solid tori.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.Gluing

/-!
# Transfer between surgeries along subfamilies

An open set `O` of the manifold gives an open piece of the result of the surgery along the solid
tori with index in `I`: the image of `O` off the cores, and the new cores of the components whose
old cores lie in `O`.  If no core in `O` belongs to just one of `I` and `J`, the pieces in the two
results are identified by an orientation-preserving diffeomorphism.

## Main definitions and results

* `Manifold3.ParallelGluing.piece`: the piece of an open set.
* `Manifold3.ParallelGluing.transfer`: the map between two results.
* `Manifold3.ParallelGluing.transferDiffeo`: the diffeomorphism of pieces.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3.ParallelGluing

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {ι : Type*} {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N']
  [IsManifold (𝓡 3) ∞ N']
  {oM : Manifold.Orientation (𝓡 3) M} {κ : ι → ℝ × ℂ → M} {I J : Set ι}
  {oN : Manifold.Orientation (𝓡 3) N} {oN' : Manifold.Orientation (𝓡 3) N'}
  {O O' : Set M} (G : ParallelGluing oM κ I oN) (G' : ParallelGluing oM κ J oN')

/-- The image of a set off the cores with the new cores of the components in it. -/
def piece (O : Set M) : Set N :=
  G.map '' (O \ coresOn κ I) ∪
    {y | ∃ c ∈ I, (range fun t : ℝ => κ c (t, 0)) ⊆ O ∧ ∃ t : ℝ, G.tube c (t, 0) = y}

theorem map_mem_piece {x : M} (hx : x ∈ O) (hx' : x ∉ coresOn κ I) : G.map x ∈ G.piece O :=
  Or.inl ⟨x, ⟨hx, hx'⟩, rfl⟩

theorem piece_mono (h : O ⊆ O') : G.piece O ⊆ G.piece O' := by
  rintro y (⟨x, hx, rfl⟩ | ⟨c, hc, hcO, t, rfl⟩)
  · exact G.map_mem_piece (h hx.1) hx.2
  · exact Or.inr ⟨c, hc, hcO.trans h, t, rfl⟩

/-- The pieces of disjoint sets are disjoint. -/
theorem disjoint_piece (h : Disjoint O O') : Disjoint (G.piece O) (G.piece O') := by
  rw [Set.disjoint_left]
  rintro y (⟨x, hx, rfl⟩ | ⟨c, hc, hcO, t, rfl⟩)
  · rintro (⟨x', hx', e⟩ | ⟨c, hc, -, t, e⟩)
    · exact Set.disjoint_left.1 h hx.1 (G.injOn_map hx.2 hx'.2 e.symm ▸ hx'.1)
    · exact G.tube_notMem c hc t (e ▸ mem_image_of_mem _ hx.2)
  · rintro (⟨x', hx', e⟩ | ⟨c', hc', hcO', t', e⟩)
    · exact G.tube_notMem c hc t (e ▸ mem_image_of_mem _ hx'.2)
    · obtain ⟨rfl, -⟩ := G.tube_injective c' hc' c hc _ _ _ _ e
      exact Set.disjoint_left.1 h (hcO ⟨0, rfl⟩) (hcO' ⟨0, rfl⟩)

theorem tube_add_int_mul {c : ι} (hc : c ∈ I) (t : ℝ) (w : ℂ) (k : ℤ) :
    G.tube c (t + k * (2 * Real.pi), w) = G.tube c (t, w) :=
  (show Function.Periodic (fun t => G.tube c (t, w)) (2 * Real.pi) from
    fun t => G.tube_periodic c hc t w).int_mul k t

/-- A point of a new solid torus off its core is the image of the corresponding point of the old
one. -/
theorem exists_old_eq {c : ι} (hc : c ∈ I) (t : ℝ) {w : ℂ} (hw : w ≠ 0) :
    ∃ u θ : ℝ, w = Complex.exp (u + θ * Complex.I) ∧ θ ∈ Icc (-Real.pi) Real.pi ∧
      u = Real.log ‖w‖ ∧ κ c (θ, Complex.exp (u - t * Complex.I)) ∉ coresOn κ I ∧
      G.tube c (t, w) = G.map (κ c (θ, Complex.exp (u - t * Complex.I))) := by
  refine ⟨Real.log ‖w‖, w.arg, (Complex.exp_log hw).symm, ⟨(Complex.neg_pi_lt_arg w).le,
    Complex.arg_le_pi w⟩, rfl, G.old_notMem c hc _ _ (Complex.exp_ne_zero _), ?_⟩
  rw [G.map_old c hc]
  exact congrArg (fun z => G.tube c (t, z)) (Complex.exp_log hw).symm

/-- A new solid torus lies in the piece of a set which contains the old one. -/
theorem tube_mem_piece {c : ι} (hc : c ∈ I) {a : ℝ}
    (h : ∀ θ ∈ Icc (-Real.pi) Real.pi, ∀ z : ℂ, ‖z‖ < a → κ c (θ, z) ∈ O)
    (hcO : (range fun t : ℝ => κ c (t, 0)) ⊆ O) (t : ℝ) {w : ℂ} (hw : ‖w‖ < a) :
    G.tube c (t, w) ∈ G.piece O := by
  rcases eq_or_ne w 0 with rfl | hw0
  · exact Or.inr ⟨c, hc, hcO, t, rfl⟩
  · obtain ⟨u, θ, -, hθ, rfl, hnm, he⟩ := G.exists_old_eq hc t hw0
    rw [he]
    refine G.map_mem_piece (h θ hθ _ ?_) hnm
    rw [Complex.norm_exp]
    simpa [Real.exp_log (norm_pos_iff.2 hw0)] using hw

theorem bijective_mfderiv_map {x : M} (hx : x ∉ coresOn κ I) :
    Bijective (mfderiv (𝓡 3) (𝓡 3) G.map x) :=
  SurgeryData.bijective_mfderiv_of_preservesAt (G.preservesAt_map x hx)

theorem bijective_mfderiv_tube {c : ι} (hc : c ∈ I) (p : ℝ × ℂ) :
    Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (G.tube c) p) :=
  SurgeryData.bijective_mfderiv_of_preservesAt (G.preserves_tube c hc p)

theorem contMDiffAt_map {x : M} (hx : x ∉ coresOn κ I) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ G.map x :=
  G.contMDiffOn_map.contMDiffAt (G.isClosed_cores.isOpen_compl.mem_nhds hx)

/-- The piece of an open set is open. -/
theorem isOpen_piece (hO : IsOpen O) : IsOpen (G.piece O) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro y (⟨x, hx, rfl⟩ | ⟨c, hc, hcO, t, rfl⟩)
  · rw [← Manifold.map_nhds_eq_of_bijective_mfderiv ((G.contMDiffAt_map hx.2).of_le (by simp))
      (G.bijective_mfderiv_map hx.2)]
    exact mem_of_superset (image_mem_map ((hO.sdiff G.isClosed_cores).mem_nhds hx))
      fun z hz => Or.inl hz
  · obtain ⟨V, W, -, hW, hV, hWm, hVW⟩ := generalized_tube_lemma
      (isCompact_Icc (a := -Real.pi) (b := Real.pi)) (isCompact_singleton (x := (0 : ℂ)))
      (hO.preimage (G.contMDiff_old c hc).continuous)
      (fun ⟨θ, z⟩ hp => by obtain rfl : z = 0 := hp.2; exact hcO ⟨θ, rfl⟩)
    obtain ⟨a, ha, haW⟩ := Metric.isOpen_iff.1 hW 0 (hWm rfl)
    have hnhds : {p : ℝ × ℂ | ‖p.2‖ < a} ∈ 𝓝 ((t, 0) : ℝ × ℂ) :=
      (isOpen_lt continuous_snd.norm continuous_const).mem_nhds (by simpa using ha)
    rw [← Manifold.map_nhds_eq_of_bijective_mfderiv
      (((G.contMDiff_tube c hc) (t, 0)).of_le (by simp)) (G.bijective_mfderiv_tube hc _)]
    refine mem_of_superset (image_mem_map hnhds) ?_
    rintro _ ⟨p, hp, rfl⟩
    exact G.tube_mem_piece hc (fun θ hθ z hz => hVW ⟨hV hθ, haW (by simpa using hz)⟩) hcO p.1 hp

open Classical in
/-- The map from one result of surgery to another which is the identity of the manifold off the
cores and of the new solid tori. -/
def transfer (y : N) : N' :=
  if hy : y ∈ G.map '' (coresOn κ I)ᶜ then G'.map hy.choose else
    G'.tube ((G.cover y).resolve_left hy).choose
      (((G.cover y).resolve_left hy).choose_spec.2.choose, 0)

theorem transfer_map {x : M} (hx : x ∉ coresOn κ I) : G.transfer G' (G.map x) = G'.map x := by
  have hy : G.map x ∈ G.map '' (coresOn κ I)ᶜ := mem_image_of_mem _ hx
  rw [transfer, dif_pos hy, G.injOn_map hy.choose_spec.1 hx hy.choose_spec.2]

theorem transfer_core {c : ι} (hc : c ∈ I) (hc' : c ∈ J) (t : ℝ) :
    G.transfer G' (G.tube c (t, 0)) = G'.tube c (t, 0) := by
  have hy := G.tube_notMem c hc t
  rw [transfer, dif_neg hy]
  set h := (G.cover (G.tube c (t, 0))).resolve_left hy
  obtain ⟨hc₀, -, k, hk⟩ :=
    G.tube_injective _ h.choose_spec.1 c hc _ _ _ _ h.choose_spec.2.choose_spec
  have key : ∀ c₀ t₀, c₀ = c → t₀ - t = k * (2 * Real.pi) →
      G'.tube c₀ (t₀, 0) = G'.tube c (t, 0) := by
    rintro c₀ t₀ rfl h0
    rw [show t₀ = t + k * (2 * Real.pi) by linarith, G'.tube_add_int_mul hc']
  exact key _ _ hc₀ hk

/-- The transfer is the identity in the coordinates of a common new solid torus. -/
theorem transfer_tube {c : ι} (hc : c ∈ I) (hc' : c ∈ J) (t : ℝ) (w : ℂ) :
    G.transfer G' (G.tube c (t, w)) = G'.tube c (t, w) := by
  rcases eq_or_ne w 0 with rfl | hw
  · exact G.transfer_core G' hc hc' t
  · obtain ⟨u, θ, rfl, -, -, hnm, he⟩ := G.exists_old_eq hc t hw
    rw [he, G.transfer_map G' hnm, G'.map_old c hc']

variable (hIJ : Disjoint O (coresOn κ (I \ J ∪ J \ I)))

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
include hIJ in
theorem mem_of_subset_of_disjoint {c : ι} (hc : c ∈ I)
    (hcO : (range fun t : ℝ => κ c (t, 0)) ⊆ O) : c ∈ J := by
  by_contra h
  exact Set.disjoint_left.1 hIJ (hcO ⟨0, rfl⟩) (mem_coresOn.2 ⟨c, Or.inl ⟨hc, h⟩, 0, rfl⟩)

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
include hIJ in
theorem notMem_coresOn_of_disjoint {x : M} (hx : x ∈ O) (hxI : x ∉ coresOn κ I) :
    x ∉ coresOn κ J := fun h => by
  obtain ⟨c, hc, t, rfl⟩ := mem_coresOn.1 h
  by_cases hcI : c ∈ I
  · exact hxI (mem_coresOn.2 ⟨c, hcI, t, rfl⟩)
  · exact Set.disjoint_left.1 hIJ hx (mem_coresOn.2 ⟨c, Or.inr ⟨hc, hcI⟩, t, rfl⟩)

include hIJ in
theorem transfer_mem_piece {y : N} (hy : y ∈ G.piece O) : G.transfer G' y ∈ G'.piece O := by
  rcases hy with ⟨x, hx, rfl⟩ | ⟨c, hc, hcO, t, rfl⟩
  · rw [G.transfer_map G' hx.2]
    exact G'.map_mem_piece hx.1 (notMem_coresOn_of_disjoint hIJ hx.1 hx.2)
  · have hc' := mem_of_subset_of_disjoint hIJ hc hcO
    rw [G.transfer_core G' hc hc']
    exact Or.inr ⟨c, hc', hcO, t, rfl⟩

include hIJ in
theorem transfer_left_inverse {y : N} (hy : y ∈ G.piece O) :
    G'.transfer G (G.transfer G' y) = y := by
  rcases hy with ⟨x, hx, rfl⟩ | ⟨c, hc, hcO, t, rfl⟩
  · rw [G.transfer_map G' hx.2,
      G'.transfer_map G (notMem_coresOn_of_disjoint hIJ hx.1 hx.2)]
  · have hc' := mem_of_subset_of_disjoint hIJ hc hcO
    rw [G.transfer_core G' hc hc', G'.transfer_core G hc' hc]

include hIJ in
theorem contMDiffOn_transfer (hO : IsOpen O) :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (G.transfer G') (G.piece O) := by
  rintro y (⟨x, hx, rfl⟩ | ⟨c, hc, hcO, t, rfl⟩)
  · refine (Manifold.contMDiffAt_of_comp_eventuallyEq (by simp) (G.contMDiffAt_map hx.2)
      (G.bijective_mfderiv_map hx.2)
      (G'.contMDiffAt_map (notMem_coresOn_of_disjoint hIJ hx.1 hx.2)) ?_).contMDiffWithinAt
    filter_upwards [(hO.sdiff G.isClosed_cores).mem_nhds hx] with z hz using
      G.transfer_map G' hz.2
  · have hc' := mem_of_subset_of_disjoint hIJ hc hcO
    exact (Manifold.contMDiffAt_of_comp_eventuallyEq (by simp) (G.contMDiff_tube c hc _)
      (G.bijective_mfderiv_tube hc _) (G'.contMDiff_tube c hc' _)
      (Eventually.of_forall fun p => G.transfer_tube G' hc hc' p.1 p.2)).contMDiffWithinAt

include hIJ in
/-- The transfer preserves orientation on the piece of an open set. -/
theorem preservesAt_transfer (hO : IsOpen O) {y : N} (hy : y ∈ G.piece O) :
    oN.PreservesAt oN' (G.transfer G') y := by
  have hd : MDifferentiableAt (𝓡 3) (𝓡 3) (G.transfer G') y :=
    (((G.contMDiffOn_transfer G' hIJ hO) y hy).contMDiffAt
      ((G.isOpen_piece hO).mem_nhds hy)).mdifferentiableAt (by simp)
  rcases hy with ⟨x, hx, rfl⟩ | ⟨c, hc, hcO, t, rfl⟩
  · refine (G.preservesAt_map x hx.2).of_comp_right ?_ hd
      ((G.contMDiffAt_map hx.2).mdifferentiableAt (by simp))
    refine (G'.preservesAt_map x (notMem_coresOn_of_disjoint hIJ hx.1 hx.2)).congr_of_eventuallyEq ?_
    filter_upwards [(hO.sdiff G.isClosed_cores).mem_nhds hx] with z hz using
      (G.transfer_map G' hz.2).symm
  · have hc' := mem_of_subset_of_disjoint hIJ hc hcO
    refine (G.preserves_tube c hc (t, 0)).of_comp_right ?_ hd
      ((G.contMDiff_tube c hc).mdifferentiableAt (by simp))
    exact (G'.preserves_tube c hc' (t, 0)).congr_of_eventuallyEq
      (Eventually.of_forall fun p => (G.transfer_tube G' hc hc' p.1 p.2).symm)

/-- The diffeomorphism of the pieces of an open set which meets no core of just one of the two
surgeries. -/
def transferDiffeo (hO : IsOpen O) : PartialDiffeomorph (𝓡 3) (𝓡 3) N N' ∞ where
  toFun := G.transfer G'
  invFun := G'.transfer G
  source := G.piece O
  target := G'.piece O
  map_source' _ hy := G.transfer_mem_piece G' hIJ hy
  map_target' _ hy := G'.transfer_mem_piece G (union_comm (I \ J) (J \ I) ▸ hIJ) hy
  left_inv' _ hy := G.transfer_left_inverse G' hIJ hy
  right_inv' _ hy := G'.transfer_left_inverse G (union_comm (I \ J) (J \ I) ▸ hIJ) hy
  open_source := G.isOpen_piece hO
  open_target := G'.isOpen_piece hO
  contMDiffOn_toFun := G.contMDiffOn_transfer G' hIJ hO
  contMDiffOn_invFun := G'.contMDiffOn_transfer G (union_comm (I \ J) (J \ I) ▸ hIJ) hO

end Manifold3.ParallelGluing

end
