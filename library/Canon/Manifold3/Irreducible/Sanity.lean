/-
Tests for spheres bounding balls and for irreducibility.
-/
import Canon.Manifold3.Irreducible
import Canon.Lemmas.Manifold3.RoundSphere
import Canon.Lemmas.Schoenflies.BallSeparates
import Canon.Lemmas.Topology.Separating
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Manifold3.IrreducibleEuclidean
import Canon.Lemmas.Manifold3.IrreducibleCovering
import Canon.Lemmas.Manifold3.IrreducibleComplement
import Canon.Lemmas.Manifold3.IrreducibleHandlebody
import Canon.Lemmas.Manifold3.IrreduciblePrime
import Canon.Lemmas.Schoenflies.SmoothCollar
import Canon.Knot.Complement
import Canon.Knot.Tube
import Canon.Knot.Sphere
import Canon.Knot.FigureEight
import Canon.Lemmas.Manifold3.ConnectedSum.MapsInto
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Tests for `Manifold3.BoundsBall` and `Manifold3.IsIrreducible`

Euclidean 3-space, the 3-sphere and the 3-torus are irreducible (Alexander's theorem); in the form
of the sources, every smoothly embedded 2-sphere in `ℝ³` has a bicollar and bounds a 3-ball. The
closed 3-ball, the solid torus, the standard handlebodies, and the complement of every connected
subset of the 3-sphere (knot complements and knot exteriors) are irreducible as well. Irreducible
3-manifolds are prime: a summand of a connected sum that is irreducible is a 3-sphere. The round
sphere bounds the round ball in `ℝ³`; in the punctured space `ℝ³ ∖ {0}` it bounds no ball, so the
punctured space is not irreducible, and neither are `S² × S¹` and `S² × [0, 1]`. Both notions are
invariant under homeomorphisms, a set bounding a ball is a compact copy of the 2-sphere, a
bicollared sphere that bounds a ball separates the space, and in a 3-manifold the interior of an
embedded closed ball is automatically open.
-/

namespace Manifold3

open Topology Metric Set
open scoped Manifold ContDiff

section

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- The round unit sphere of `ℝ³` bounds a ball: the closed unit ball. -/
theorem boundsBall_unit_sphere : BoundsBall {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ = 1} := by
  refine ⟨Subtype.val, IsEmbedding.subtypeVal, ?_, ?_⟩
  · have : (Subtype.val '' {x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) = ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      ext y
      simp only [mem_image, mem_ofPred_eq, Subtype.exists, mem_closedBall, dist_zero_right,
        exists_and_left, exists_prop, exists_eq_right_right, mem_ball]
      exact ⟨fun h => h.1, fun h => ⟨h, h.le⟩⟩
    rw [this]; exact isOpen_ball
  · ext y
    simp only [mem_image, mem_ofPred_eq, Subtype.exists, mem_closedBall, dist_zero_right,
      exists_and_left, exists_prop, exists_eq_right_right]
    exact ⟨fun h => h.1, fun h => ⟨h, h.le⟩⟩

/-- The empty set bounds no ball. -/
theorem not_boundsBall_empty : ¬ BoundsBall (∅ : Set M) := by
  rintro ⟨f, -, -, h⟩
  have : f ⟨EuclideanSpace.single 0 1, by simp⟩ ∈ (∅ : Set M) :=
    h ▸ ⟨⟨EuclideanSpace.single 0 1, by simp⟩, by simp, rfl⟩
  exact this

/-- A set that bounds a ball is not empty. -/
theorem BoundsBall.nonempty {S : Set M} (h : BoundsBall S) : S.Nonempty :=
  nonempty_iff_ne_empty.mpr fun h0 => not_boundsBall_empty (h0 ▸ h)

/-- A single point bounds no ball: the two poles of the sphere have distinct images. -/
theorem not_boundsBall_singleton (p : M) : ¬ BoundsBall ({p} : Set M) := by
  rintro ⟨f, hf, -, h⟩
  have h1 : f ⟨EuclideanSpace.single 0 1, by simp⟩ ∈ ({p} : Set M) :=
    h ▸ ⟨⟨EuclideanSpace.single 0 1, by simp⟩, by simp, rfl⟩
  have h2 : f ⟨-EuclideanSpace.single 0 1, by simp⟩ ∈ ({p} : Set M) :=
    h ▸ ⟨⟨-EuclideanSpace.single 0 1, by simp⟩, by simp, rfl⟩
  have h3 := congrArg Subtype.val (hf.injective (h1.trans h2.symm))
  have h4 : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) 0 =
      (-EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) 0 := congrFun (congrArg _ h3) 0
  simp at h4
  linarith

/-- A set that bounds a ball is compact. -/
theorem BoundsBall.isCompact {S : Set M} (h : BoundsBall S) : IsCompact S := by
  obtain ⟨f, hf, -, rfl⟩ := h
  refine IsCompact.image ?_ hf.continuous
  have hc : IsClosed {x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
      ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} :=
    isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact hc.isCompact

/-- A set that bounds a ball is homeomorphic to the 2-sphere. -/
theorem BoundsBall.nonempty_homeomorph_sphere {S : Set M} (h : BoundsBall S) :
    Nonempty (S ≃ₜ {x : EuclideanSpace ℝ (Fin 3) // ‖x‖ = 1}) := by
  obtain ⟨f, hf, -, rfl⟩ := h
  have e1 : {x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
      ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} ≃ₜ
      f '' {x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} :=
    (hf.comp IsEmbedding.subtypeVal).toHomeomorph.trans
      (Homeomorph.setCongr (by rw [range_comp, Subtype.range_coe]))
  have e2 : {x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
      ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} ≃ₜ {x : EuclideanSpace ℝ (Fin 3) // ‖x‖ = 1} :=
    { toFun := fun x => ⟨(x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1), x.2⟩
      invFun := fun y => ⟨⟨y, mem_closedBall_zero_iff.mpr y.2.le⟩, y.2⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨e1.symm.trans e2⟩

/-- The open unit ball of `ℝ³` bounds no ball, since it is not compact. -/
theorem not_boundsBall_ball : ¬ BoundsBall {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ < 1} := by
  intro h
  have e : {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ < 1} = ball 0 1 := by
    ext x
    simp
  rw [e] at h
  have h1 : closure (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) = ball 0 1 :=
    h.isCompact.isClosed.closure_eq
  rw [closure_ball _ one_ne_zero] at h1
  have : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) ∈
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by simp
  rw [h1] at this
  simp at this

/-- Bounding a ball is invariant under homeomorphisms of the ambient space. -/
theorem BoundsBall.image_homeomorph {S : Set M} (h : BoundsBall S) (e : M ≃ₜ N) :
    BoundsBall (e '' S) := by
  obtain ⟨f, hf, ho, rfl⟩ := h
  refine ⟨e ∘ f, e.isEmbedding.comp hf, ?_, ?_⟩
  · rw [image_comp]; exact e.isOpenMap _ ho
  · rw [image_comp]

/-- Every round sphere of `ℝ³` bounds a ball. -/
theorem boundsBall_sphere (p : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r) :
    BoundsBall (sphere p r) := by
  have h := boundsBall_unit_sphere.image_homeomorph
    ((Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft p))
  convert h using 1
  ext y
  simp only [mem_sphere_iff_norm, Homeomorph.trans_apply, Homeomorph.smulOfNeZero_apply,
    Homeomorph.coe_addLeft, mem_image, mem_ofPred_eq]
  constructor
  · intro hy
    refine ⟨r⁻¹ • (y - p), ?_, ?_⟩
    · rw [norm_smul, hy, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_cancel₀ hr.ne']
    · rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  · rintro ⟨x, hx, rfl⟩
    rw [add_sub_cancel_left, norm_smul, hx, mul_one, Real.norm_of_nonneg hr.le]

/-- Irreducibility is invariant under homeomorphisms. -/
theorem IsIrreducible.of_homeomorph (h : IsIrreducible M) (e : M ≃ₜ N) : IsIrreducible N := by
  intro c hc
  have := (h (e.symm ∘ c) (e.symm.isOpenEmbedding.comp hc)).image_homeomorph e
  convert this using 1
  ext y
  simp [mem_image]

/-- The empty space is irreducible: it contains no sphere. -/
theorem isIrreducible_of_isEmpty [IsEmpty M] : IsIrreducible M := by
  intro c
  exact (IsEmpty.false (c (⟨EuclideanSpace.single 0 1, by simp⟩, 0))).elim

/-- In an irreducible space, every subset cut out as the level `t = 0` of a bicollar
`S² × ℝ → M` is a compact copy of the 2-sphere bounding a ball. -/
theorem IsIrreducible.boundsBall_of_collar (h : IsIrreducible M)
    (c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M) (hc : IsOpenEmbedding c) :
    BoundsBall (c '' {p | p.2 = 0}) := by
  have := h c hc
  convert this using 1
  ext y
  simp only [mem_image, mem_ofPred_eq, Prod.exists, mem_range]
  constructor
  · rintro ⟨x, t, rfl, rfl⟩; exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩; exact ⟨x, 0, rfl, rfl⟩

end

/-- In the punctured space `ℝ³ ∖ {0}` the round unit sphere bounds no ball: a ball bounded by it
would be compact and would fill the punctured unit ball or the exterior. -/
theorem not_boundsBall_sphere_punctured :
    ¬ BoundsBall {y : {x : EuclideanSpace ℝ (Fin 3) // x ≠ 0} |
      ‖(y : EuclideanSpace ℝ (Fin 3))‖ = 1} := by
  change ¬ BoundsBall {y : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) |
    ‖(y : EuclideanSpace ℝ (Fin 3))‖ = 1}
  rintro ⟨f, hf, ho, hS⟩
  have hE : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have h0 := RoundSphere.zero_mem_range_of_image_eq_sphere hE
    (D := closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (I := {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1})
    (B := {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1})
    (g := fun x => (f x : EuclideanSpace ℝ (Fin 3)))
    (by
      ext x
      have hx : ‖(x : EuclideanSpace ℝ (Fin 3))‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
      simpa using lt_or_eq_of_le hx)
    (by
      have h1 : IsPreconnected (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
        (convex_ball _ _).isPreconnected
      have h2 : (Subtype.val '' {x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
          ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) = ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
        ext y
        simp only [mem_image, mem_ofPred_eq, Subtype.exists, mem_closedBall, dist_zero_right,
          exists_and_left, exists_prop, exists_eq_right_right, mem_ball]
        exact ⟨fun h => h.1, fun h => ⟨h, h.le⟩⟩
      exact (IsInducing.subtypeVal.isPreconnected_image).mp (h2 ▸ h1))
    ⟨⟨0, by simp⟩, by simp⟩
    (continuous_subtype_val.comp hf.continuous)
    (Subtype.val_injective.comp hf.injective)
    (by
      have := (isOpen_compl_singleton (x := (0 : EuclideanSpace ℝ (Fin 3)))).isOpenMap_subtype_val
        _ ho
      rwa [← image_comp] at this)
    (by
      have : (fun x => (f x : EuclideanSpace ℝ (Fin 3))) = Subtype.val ∘ f := rfl
      rw [this, image_comp, hS]
      ext y
      simp only [mem_image, mem_ofPred_eq, Subtype.exists, mem_compl_iff, mem_singleton_iff,
        exists_and_left, exists_prop, exists_eq_right_right, mem_sphere_iff_norm, sub_zero]
      refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
      rintro rfl
      simp at h)
    (by
      rw [Set.disjoint_left]
      intro x hx hx'
      exact (ne_of_lt hx) hx')
  obtain ⟨x, hx⟩ := h0
  exact (f x).2 hx

/-- The punctured space `ℝ³ ∖ {0}`, a 3-manifold homeomorphic to `S² × ℝ`, is not irreducible: the
round unit sphere is bicollared by polar coordinates and bounds no ball. -/
theorem not_isIrreducible_punctured :
    ¬ IsIrreducible {x : EuclideanSpace ℝ (Fin 3) // x ≠ 0} := by
  change ¬ IsIrreducible ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3)))
  intro h
  obtain ⟨c, hc⟩ := RoundSphere.exists_homeomorph_radial (EuclideanSpace ℝ (Fin 3))
  have := h c c.isOpenEmbedding
  have key : ¬ BoundsBall {y : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) |
      ‖(y : EuclideanSpace ℝ (Fin 3))‖ = 1} := not_boundsBall_sphere_punctured
  apply key
  convert this using 1
  ext y
  simp only [mem_ofPred_eq, mem_range]
  constructor
  · intro hy
    refine ⟨(c.symm y).1, ?_⟩
    have h1 : c ((c.symm y).1, (c.symm y).2) = y := by simp
    have h2 := hc (c.symm y).1 (c.symm y).2
    rw [h1] at h2
    have h3 : Real.exp (c.symm y).2 = 1 := by
      have := congrArg norm h2
      rw [hy, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
        at this
      exact this.symm
    have h4 : (c.symm y).2 = 0 := by
      rwa [Real.exp_eq_one_iff] at h3
    rw [← h4]
    exact h1
  · rintro ⟨x, rfl⟩
    rw [hc x 0, Real.exp_zero, one_smul, norm_eq_of_mem_sphere]

/-- In `ℝ³ × ℚ` the flat sphere `S² × {0}` bounds no ball: the interior of a ball is a non-empty
connected open set, and `ℝ³ × ℚ` has none. So the flat ball `x ↦ (x, 0)` does not count: its
interior is not an open set. -/
theorem not_boundsBall_sphere_prod_rat :
    ¬ BoundsBall {p : EuclideanSpace ℝ (Fin 3) × ℚ | ‖p.1‖ = 1 ∧ p.2 = 0} := by
  rintro ⟨f, hf, ho, -⟩
  exact RoundSphere.not_isPreconnected_of_isOpen_prod_rat ho
    ⟨f ⟨0, by simp⟩, ⟨0, by simp⟩, by simp, rfl⟩
    ((RoundSphere.isPreconnected_setOf_norm_lt_one _).image f hf.continuous.continuousOn)

/-- A product with the rationals contains no bicollared sphere, so it is irreducible: the image
of an open embedding of `S² × ℝ` would be a non-empty connected open set. In particular an
embedding of `S² × ℝ` that is not open, such as `p ↦ (p, 0)` into `(S² × ℝ) × ℚ`, does not count
as a bicollar. -/
theorem isIrreducible_prod_rat (X : Type*) [TopologicalSpace X] : IsIrreducible (X × ℚ) := by
  intro c hc
  have hE : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_sphere hE 0 zero_le_one)
  exact (RoundSphere.not_isPreconnected_of_isOpen_prod_rat hc.isOpen_range (range_nonempty c)
    (isPreconnected_range hc.continuous)).elim

/-- The product `S² × S¹` is not irreducible: the sphere `S² × {1}` is bicollared and its
complement is connected, whereas a sphere that bounds a ball separates. -/
theorem not_isIrreducible_sphere_prod_circle :
    ¬ IsIrreducible ({x : EuclideanSpace ℝ (Fin 3) // ‖x‖ = 1} × Circle) := by
  intro h'
  have e : {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ = 1} = sphere 0 1 := by
    ext x
    simp
  have h : IsIrreducible (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :=
    h'.of_homeomorph ((Homeomorph.setCongr e).prodCongr (Homeomorph.refl Circle))
  have hE : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  obtain ⟨c, hc, -, hno⟩ := Schoenflies.exists_bicollar_not_ball hE
  exact hno (h c hc)

/-- In a Hausdorff space, a bicollared sphere that bounds a ball separates the space. -/
theorem not_isPreconnected_compl_of_boundsBall {M : Type*} [TopologicalSpace M] [T2Space M]
    (c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M) (hc : IsOpenEmbedding c)
    (h : BoundsBall (range fun x => c (x, 0))) : ¬ IsPreconnected (range fun x => c (x, 0))ᶜ := by
  have hE : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  obtain ⟨f, hf, ho, hS⟩ := h
  exact Schoenflies.not_isPreconnected_compl_of_ball hE c hc f hf ho hS

section

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- Bounding a ball is preserved by open embeddings of the ambient space. -/
theorem BoundsBall.image_of_isOpenEmbedding {S : Set M} (h : BoundsBall S) {j : M → N}
    (hj : IsOpenEmbedding j) : BoundsBall (j '' S) := by
  obtain ⟨f, hf, hopen, himg⟩ := h
  refine ⟨j ∘ f, hj.isEmbedding.comp hf, ?_, ?_⟩
  · rw [image_comp]
    exact hj.isOpenMap _ hopen
  · rw [image_comp, himg]

/-- A set that bounds a ball in a non-compact Hausdorff space separates it, whether or not it has a
collar: the inside and the outside of the ball lie in different components of the complement. -/
theorem BoundsBall.not_isPreconnected_compl [T2Space M] [NoncompactSpace M] {S : Set M}
    (h : BoundsBall S) : ¬ IsPreconnected Sᶜ := by
  obtain ⟨f, hf, hopen, rfl⟩ := h
  intro hconn
  have hrange := range_eq_univ_of_isPreconnected_compl_image_sphere hf hopen hconn
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  exact noncompact_univ M (hrange ▸ isCompact_range hf.continuous)

/-- In an irreducible space every level of a bicollar bounds a ball, not only the level `0`. -/
theorem IsIrreducible.boundsBall_level (h : IsIrreducible M)
    {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M} (hc : IsOpenEmbedding c) (t : ℝ) :
    BoundsBall (range fun x => c (x, t)) := by
  have h1 := h (c ∘ Prod.map id fun s => s + t)
    (hc.comp ((Homeomorph.refl _).prodCongr (Homeomorph.addRight t)).isOpenEmbedding)
  simpa using h1

/-- In an irreducible Hausdorff space every embedded sphere separates. -/
theorem IsIrreducible.not_isPreconnected_compl [T2Space M] (h : IsIrreducible M)
    {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M} (hc : IsOpenEmbedding c) :
    ¬ IsPreconnected (range fun x => c (x, 0))ᶜ :=
  not_isPreconnected_compl_of_boundsBall c hc (h c hc)

/-- A space with at most one point contains no embedded sphere, so it is irreducible. -/
theorem isIrreducible_of_subsingleton [Subsingleton M] : IsIrreducible M := by
  intro c hc
  have h01 : ((⟨EuclideanSpace.single 0 1, by simp⟩, 0) :
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) ≠ (⟨EuclideanSpace.single 0 1, by simp⟩, 1) := by
    simp
  exact absurd (hc.injective (Subsingleton.elim _ _)) h01

end

/-- The unit sphere of the closed unit ball, regarded as a space of its own (a 3-manifold with
boundary), bounds a ball: the whole space. -/
theorem boundsBall_sphere_closedBall :
    BoundsBall {x : {y : EuclideanSpace ℝ (Fin 3) // ‖y‖ ≤ 1} |
      ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} := by
  have e : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 = {y | ‖y‖ ≤ 1} := by
    ext y
    simp
  refine ⟨Homeomorph.setCongr e, (Homeomorph.setCongr e).isEmbedding, ?_, ?_⟩
  · exact (Homeomorph.setCongr e).isOpenMap _
      (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const)
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      exact ⟨⟨y, mem_closedBall_zero_iff.mpr y.2⟩, hy, rfl⟩

/-- The unit sphere of the hyperplane `ℝ³ × {0}` bounds no ball in `ℝ³ × ℝ`: it is the boundary of
a flat ball, whose interior is not open, and it does not separate `ℝ³ × ℝ`. -/
theorem not_boundsBall_sphere_prod_zero :
    ¬ BoundsBall {p : EuclideanSpace ℝ (Fin 3) × ℝ | ‖p.1‖ = 1 ∧ p.2 = 0} := by
  rintro ⟨f, hf, hopen, himg⟩
  refine image_sphere_ne_sphere_prod_singleton hf hopen (himg.trans ?_)
  ext p
  simp

/-- The 2-sphere `{u} × S²` bounds no ball in `S¹ × S²`. -/
theorem not_boundsBall_singleton_prod_sphere (u : Circle) :
    ¬ BoundsBall {p : Circle × {x : EuclideanSpace ℝ (Fin 3) // ‖x‖ = 1} | p.1 = u} := by
  have e : {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ = 1} = sphere 0 1 := by
    ext x
    simp
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
      simp) 0 zero_le_one)
  intro h
  obtain ⟨f, hf, hopen, himg⟩ :=
    h.image_homeomorph ((Homeomorph.refl Circle).prodCongr (Homeomorph.setCongr e))
  refine Circle.image_sphere_ne_singleton_prod_univ _ u hf hopen (himg.trans ?_)
  ext ⟨a, b⟩
  simp only [mem_image, mem_ofPred_eq, Prod.exists, mem_prod, mem_singleton_iff, mem_univ,
    and_true]
  constructor
  · rintro ⟨a', b', rfl, h2⟩
    exact (congrArg Prod.fst h2).symm
  · rintro rfl
    exact ⟨a, (Homeomorph.setCongr e).symm b, rfl, by simp⟩

/-- The product `S¹ × S²`, with the factors in this order, is not irreducible: the sphere
`{1} × S²` has a bicollar and bounds no ball. -/
theorem not_isIrreducible_circle_prod_sphere :
    ¬ IsIrreducible (Circle × {x : EuclideanSpace ℝ (Fin 3) // ‖x‖ = 1}) := by
  intro h'
  have e : {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ = 1} = sphere 0 1 := by
    ext x
    simp
  have h : IsIrreducible (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    h'.of_homeomorph ((Homeomorph.refl Circle).prodCongr (Homeomorph.setCongr e))
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
      simp) 0 zero_le_one)
  obtain ⟨c, hc, hr⟩ := Circle.exists_isOpenEmbedding_range_eq_singleton_prod
    (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  obtain ⟨f, hf, hopen, himg⟩ := h c hc
  exact Circle.image_sphere_ne_singleton_prod_univ _ 1 hf hopen (himg.trans hr)

/-- In a 3-manifold, with or without boundary, the interior of an embedded closed ball is
always open (invariance of domain). So there a set bounds a ball exactly when it is the image of
the unit sphere under an embedding of the closed unit ball: the notion of the sources. -/
theorem boundsBall_iff_of_chartedSpace {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {S : Set M} :
    BoundsBall S ↔ ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → M,
      IsEmbedding f ∧ f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} = S := by
  constructor
  · rintro ⟨f, hf, -, hS⟩
    exact ⟨f, hf, hS⟩
  · rintro ⟨f, hf, hS⟩
    exact ⟨f, hf, Brouwer.isOpen_image_ball_of_continuous_of_injective rfl I.continuous
      I.injective (fun q => ⟨chartAt H q, mem_chart_source H q⟩) hf.continuous hf.injective, hS⟩

/-- A 3-manifold, with or without boundary, is irreducible exactly when every bicollared sphere
in it is the boundary sphere of an embedded closed ball. -/
theorem isIrreducible_iff_of_chartedSpace {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] :
    IsIrreducible M ↔ ∀ c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M, IsOpenEmbedding c →
      ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → M, IsEmbedding f ∧
        f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} = range fun x => c (x, 0) :=
  forall₂_congr fun _ _ => boundsBall_iff_of_chartedSpace I

/-- **Alexander's theorem**: Euclidean 3-space is irreducible. Every bicollared sphere in `ℝ³`
bounds a ball, by the generalized Schoenflies theorem. -/
theorem isIrreducible_euclideanSpace : IsIrreducible (EuclideanSpace ℝ (Fin 3)) :=
  fun _ hc => exists_ball_of_bicollar_euclidean hc

/-- The 3-sphere is irreducible. -/
theorem isIrreducible_sphere3 : IsIrreducible {x : EuclideanSpace ℝ (Fin 4) // ‖x‖ = 1} := by
  have e : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 = {x | ‖x‖ = 1} := by
    ext x
    simp
  exact IsIrreducible.of_homeomorph (M := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (fun _ hc => exists_ball_of_bicollar_sphere hc) (Homeomorph.setCongr e)

/-- The 3-torus is irreducible: a sphere in it lifts to the universal cover `ℝ³`, where it bounds
a ball that is disjoint from its translates. -/
theorem isIrreducible_torus : IsIrreducible ((Circle × Circle) × Circle) :=
  fun _ hc => exists_ball_of_bicollar_torus3 hc

/-- In Euclidean 3-space every bicollared sphere separates. -/
theorem not_isPreconnected_compl_of_collar_euclideanSpace
    (c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → EuclideanSpace ℝ (Fin 3))
    (hc : IsOpenEmbedding c) : ¬ IsPreconnected (range fun x => c (x, 0))ᶜ :=
  not_isPreconnected_compl_of_boundsBall c hc (exists_ball_of_bicollar_euclidean hc)

/-- The standard handlebody of every genus is irreducible. -/
theorem isIrreducible_handlebody (g : ℕ) : IsIrreducible (handlebody g) := fun _ hc =>
  exists_ball_of_bicollar_handlebody finrank_euclideanSpace_fin g hc

/-- The solid torus `D² × S¹` is irreducible. -/
theorem isIrreducible_closedBall_prod_circle : IsIrreducible (closedBall (0 : ℂ) 1 × Circle) :=
  fun _ hc => exists_ball_of_bicollar_solidTorus finrank_euclideanSpace_fin hc

/-- The closed 3-ball is irreducible. -/
theorem isIrreducible_closedBall :
    IsIrreducible {x : EuclideanSpace ℝ (Fin 3) // ‖x‖ ≤ 1} := by
  have e : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 = {x | ‖x‖ ≤ 1} := by
    ext x
    simp
  have h : IsIrreducible (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun _ hc =>
    exists_ball_of_bicollar_closedBall finrank_euclideanSpace_fin hc
  exact h.of_homeomorph (Homeomorph.setCongr e)

/-- The complement of a connected subset of the 3-sphere is irreducible: a bicollared sphere in
the complement bounds a ball of the 3-sphere on either side, and the connected set lies on one
side. -/
theorem isIrreducible_compl_of_isPreconnected_sphere3
    {C : Set {x : EuclideanSpace ℝ (Fin 4) // ‖x‖ = 1}} (hC : IsPreconnected C) :
    IsIrreducible {x : {x : EuclideanSpace ℝ (Fin 4) // ‖x‖ = 1} // x ∉ C} := by
  have e : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 = {x | ‖x‖ = 1} := by
    ext x
    simp
  let h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ {x : EuclideanSpace ℝ (Fin 4) // ‖x‖ = 1} :=
    Homeomorph.setCongr e
  have hC' : IsPreconnected (h ⁻¹' C) := by
    rw [← h.image_symm]
    exact hC.image _ h.symm.continuous.continuousOn
  exact IsIrreducible.of_homeomorph (M := ↥(h ⁻¹' C)ᶜ)
    (fun _ hc => exists_ball_of_bicollar_compl_of_isPreconnected hC' hc)
    (h.subtype fun _ => Iff.rfl)

/-- Knot complements are irreducible: the complement of every knot in the 3-sphere. -/
theorem isIrreducible_knot_complement
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    IsIrreducible K.complement := by
  have hK : IsPreconnected K.carrier := by
    have : K.carrier = range (K 0) := by
      unfold Knot.Link.carrier
      exact iSup_unique _
    rw [this]
    exact isPreconnected_range (K.contMDiff 0).continuous
  exact fun _ hc => exists_ball_of_bicollar_compl_of_isPreconnected hK hc

/-- The complement of the figure-eight knot in the 3-sphere is irreducible. -/
theorem isIrreducible_figureEight_complement :
    IsIrreducible Knot.figureEight.toSphere.complement :=
  isIrreducible_knot_complement _

/-- Knot exteriors are irreducible: the complement of an open tubular neighbourhood of a knot in
the 3-sphere. -/
theorem isIrreducible_knot_exterior
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K) :
    IsIrreducible T.exterior := by
  have hT : IsPreconnected T.openTube := by
    have : T.openTube = T 0 '' (univ ×ˢ ball (0 : ℂ) 1) := by
      unfold Knot.Tube.openTube
      exact iSup_unique _
    rw [this]
    exact (isPreconnected_univ.prod (convex_ball (0 : ℂ) 1).isPreconnected).image _
      (T.contMDiff 0).continuous.continuousOn
  exact fun _ hc => exists_ball_of_bicollar_compl_of_isPreconnected hT hc

/-- **Irreducible 3-manifolds are prime**: if an irreducible 3-manifold is a connected sum of two
connected 3-manifolds, then one of the two summands is the 3-sphere. -/
theorem IsIrreducible.nonempty_homeomorph_sphere3_of_isConnectedSum
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
    [T2Space M] [T2Space N] [T2Space P] [ConnectedSpace M] [ConnectedSpace N]
    {oM : Manifold.Orientation I M} {oN : Manifold.Orientation I N}
    {oP : Manifold.Orientation I P} (hP : IsIrreducible P) (h : IsConnectedSum oM oN oP) :
    Nonempty (M ≃ₜ {x : EuclideanSpace ℝ (Fin 4) // ‖x‖ = 1}) ∨
      Nonempty (N ≃ₜ {x : EuclideanSpace ℝ (Fin 4) // ‖x‖ = 1}) := by
  have e : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 = {x | ‖x‖ = 1} := by
    ext x
    simp
  obtain ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, -, h6, h7, h8, h9, -, -, h12, h13, h14⟩ :=
    isConnectedSum_iff_mapsInto.1 h
  rcases nonempty_homeomorph_sphere_of_sum hP
      (h1.isLocalHomeomorph.isOpenEmbedding_of_injective h2)
      (h3.isLocalHomeomorph.isOpenEmbedding_of_injective h4) h6.isLocalHomeomorphOn h7
      h8.isLocalHomeomorphOn h9 h12 h13 h14 with hg | hg
  · exact Or.inl (hg.map fun g => g.trans (Homeomorph.setCongr e))
  · exact Or.inr (hg.map fun g => g.trans (Homeomorph.setCongr e))

/-- Irreducibility survives the removal of a connected set that reaches the boundary, such as a
2-handle attached to the rest of the manifold: in an irreducible 3-manifold with boundary, a ball
bounded by a sphere lies in the interior, so it does not contain such a set. -/
theorem IsIrreducible.compl_of_isPreconnected_of_boundary {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H) {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace H M] (hM : IsIrreducible M) {C : Set M} (hC : IsPreconnected C)
    (hCb : (C ∩ I.boundary M).Nonempty) : IsIrreducible {x : M // x ∉ C} := by
  obtain ⟨x, hxC, hx⟩ := hCb
  exact fun _ hc => exists_ball_of_bicollar_compl_of_isBoundaryPoint I hM hC hxC hx hc

/-- A smoothly embedded 2-sphere in `ℝ³`, the image of an injective smooth immersion
`ι : S² → ℝ³`, is one of the spheres over which the definition of irreducibility quantifies: it
has a bicollar, an open embedding of `S² × ℝ` that restricts to `ι` on `S² × {0}`. -/
theorem exists_bicollar_of_smooth_embedding
    {ι : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)}
    (hι : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ ι) (hinj : Function.Injective ι)
    (himm : ∀ s, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ι s)) :
    ∃ c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → EuclideanSpace ℝ (Fin 3),
      IsOpenEmbedding c ∧ ∀ s, c (s, 0) = ι s :=
  Schoenflies.exists_collar_of_contMDiff_embedding (n := 2) (hι.of_le (by decide)) hinj himm

/-- **Alexander's theorem** as the sources state it: every smoothly embedded 2-sphere in `ℝ³`
bounds a 3-ball. The sphere is the image of an injective smooth immersion `ι : S² → ℝ³`; no
bicollar is assumed. -/
theorem boundsBall_range_of_smooth_embedding
    {ι : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)}
    (hι : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ ι) (hinj : Function.Injective ι)
    (himm : ∀ s, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ι s)) :
    BoundsBall (range ι) :=
  Schoenflies.exists_ball_of_contMDiff_embedding (n := 2) (by norm_num)
    (hι.of_le (by decide)) hinj himm

/-- In `S² × [0, 1]`, a 3-manifold with two boundary spheres, the middle sphere is parallel to both
of them and bounds no ball: in a spherical shell of `ℝ³` the ball would fill the inside. -/
theorem not_boundsBall_sphere_prod_unitInterval :
    ¬ BoundsBall {p : {x : EuclideanSpace ℝ (Fin 3) // ‖x‖ = 1} × unitInterval |
      (p.2 : ℝ) = 1 / 2} := by
  rintro ⟨f, hf, -, hS⟩
  have hE : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  -- the shell `1/2 ≤ ‖x‖ ≤ 3/2`
  let j : {x : EuclideanSpace ℝ (Fin 3) // ‖x‖ = 1} × unitInterval → EuclideanSpace ℝ (Fin 3) :=
    fun p => ((p.2 : ℝ) + 1 / 2) • (p.1 : EuclideanSpace ℝ (Fin 3))
  have hj : Continuous j := by fun_prop
  have hnorm : ∀ p, ‖j p‖ = (p.2 : ℝ) + 1 / 2 := fun p => by
    rw [norm_smul, p.1.2, mul_one, Real.norm_of_nonneg (by linarith [p.2.2.1])]
  have hjinj : Function.Injective j := by
    intro p q h
    have h2 : (p.2 : ℝ) = q.2 := by
      have := congrArg norm h
      rw [hnorm, hnorm] at this
      linarith
    have h3 : ((p.2 : ℝ) + 1 / 2) • (p.1 : EuclideanSpace ℝ (Fin 3)) =
        ((q.2 : ℝ) + 1 / 2) • (q.1 : EuclideanSpace ℝ (Fin 3)) := h
    rw [h2] at h3
    have h0 : (q.2 : ℝ) + 1 / 2 ≠ 0 := ne_of_gt (by linarith [q.2.2.1])
    exact Prod.ext (Subtype.ext (smul_right_injective _ h0 h3)) (Subtype.ext h2)
  have h0 := RoundSphere.zero_mem_range_of_image_eq_sphere hE
    (D := closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (I := {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1})
    (B := {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1}) (g := j ∘ f)
    (by
      ext x
      have hx : ‖(x : EuclideanSpace ℝ (Fin 3))‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
      simpa using lt_or_eq_of_le hx)
    (by
      rw [← IsInducing.subtypeVal.isPreconnected_image]
      convert (convex_ball (0 : EuclideanSpace ℝ (Fin 3)) 1).isPreconnected using 1
      ext y
      simp only [mem_image, mem_ofPred_eq, Subtype.exists, mem_closedBall, dist_zero_right,
        exists_and_left, exists_prop, exists_eq_right_right, mem_ball]
      exact ⟨fun h => h.1, fun h => ⟨h, h.le⟩⟩)
    ⟨⟨0, by simp⟩, by simp⟩ (hj.comp hf.continuous) (hjinj.comp hf.injective)
    (Brouwer.isOpen_image_ball_of_continuous_of_injective rfl continuous_id Function.injective_id
      (fun q => ⟨OpenPartialHomeomorph.refl _, mem_univ q⟩) (hj.comp hf.continuous)
      (hjinj.comp hf.injective))
    (by
      rw [image_comp, hS]
      ext y
      simp only [mem_image, mem_ofPred_eq, mem_sphere_iff_norm, sub_zero]
      constructor
      · rintro ⟨p, hp, rfl⟩
        rw [hnorm, hp]
        norm_num
      · intro hy
        refine ⟨(⟨y, hy⟩, ⟨1 / 2, by norm_num, by norm_num⟩), rfl, ?_⟩
        show ((1 / 2 : ℝ) + 1 / 2) • y = y
        norm_num)
    (by
      rw [Set.disjoint_left]
      intro x hx hx'
      exact (ne_of_lt hx) hx')
  obtain ⟨x, hx⟩ := h0
  have := hnorm (f x)
  rw [show j (f x) = 0 from hx, norm_zero] at this
  linarith [(f x).2.2.1]

/-- The product `S² × [0, 1]`, a 3-manifold with two boundary spheres, is not irreducible: also a
sphere that is parallel to the boundary has to bound a ball. -/
theorem not_isIrreducible_sphere_prod_unitInterval :
    ¬ IsIrreducible ({x : EuclideanSpace ℝ (Fin 3) // ‖x‖ = 1} × unitInterval) := by
  intro h
  have e : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 = {x | ‖x‖ = 1} := by
    ext x
    simp
  have hσ : IsOpenEmbedding unitInterval.sigmoid :=
    ⟨isEmbedding_sigmoid, by rw [unitInterval.range_sigmoid]; exact isOpen_Ioo⟩
  have h1 := h (Prod.map (Homeomorph.setCongr e) unitInterval.sigmoid)
    ((Homeomorph.setCongr e).isOpenEmbedding.prodMap hσ)
  refine not_boundsBall_sphere_prod_unitInterval ?_
  convert h1 using 1
  ext p
  simp only [mem_ofPred_eq, mem_range, Prod.map]
  constructor
  · intro hp
    refine ⟨(Homeomorph.setCongr e).symm p.1, Prod.ext (by simp) (Subtype.ext ?_)⟩
    show Real.sigmoid 0 = p.2
    rw [Real.sigmoid_zero, hp]
    norm_num
  · rintro ⟨x, rfl⟩
    show Real.sigmoid 0 = 1 / 2
    rw [Real.sigmoid_zero]
    norm_num

end Manifold3
