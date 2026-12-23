/-
Surfaces with one boundary circle: the circle and the boundary word.
-/
import Canon.Lemmas.Surface.DiscClassification
import Canon.Lemmas.Surface.FiniteOrderSimple.BoundaryFree
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Surface.KernelCovering
import Mathlib.Analysis.Convex.Contractible

/-!
# Surfaces with one boundary circle

For a space of type `(g, 1, 0)`, `g ≥ 0`: the boundary is an embedded circle through any of its
points, and the fundamental group at a point of the circle is free on `2 g` generators in which
the class of the circle is the surface relator.

## Main results

* `Surface.IsOfType.exists_boundaryCircle`
* `Surface.IsOfType.exists_mulEquiv_circleClass`
-/

open Set Topology Metric

namespace Surface

variable {A : Type} [TopologicalSpace A] {g : ℕ}

/-- The boundary of a surface of type `(g, 1, 0)` is an embedded circle, which may be started at
any of its points. -/
theorem IsOfType.exists_boundaryCircle (hA : IsOfType A g 1 0) {x : A}
    (hx : x ∈ TopManifold.boundary 2 A) :
    ∃ γ : C(Circle, A), Function.Injective γ ∧ range γ = TopManifold.boundary 2 A ∧ γ 1 = x := by
  have hbd := hA.topManifold_boundary_eq_setOf_not_isPlanarAt
  obtain ⟨D, P, hD, hdisj, hDP, -, ⟨e⟩⟩ := hA
  have hM : ∀ y : standard g, IsPlanarAt y := StandardModel.exists_chart g
  have hcirc : ∀ y : A, y ∈ TopManifold.boundary 2 A ↔
      (e y : standard g) ∈ range (D 0 ∘ circlePlane) := by
    intro y
    rw [hbd, mem_ofPred_eq, ← isPlanarAt_homeomorph_iff e,
      not_isPlanarAt_compl_discs_iff D (P : Set (standard g)) hM (fun j => (hD j).continuous)
        P.finite_toSet, range_comp, range_circlePlane]
    simp [Fin.exists_fin_one]
  have hmem : ∀ z : Circle, D 0 (circlePlane z) ∈
      ((⋃ j, D j '' ball 0 1) ∪ (P : Set (standard g)))ᶜ := fun z =>
    circles_subset_compl_discs D P (fun j => (hD j).injective) hdisj hDP
      (mem_iUnion.2 ⟨0, circlePlane z, mem_sphere_zero_iff_norm.2 (norm_circlePlane z), rfl⟩)
  obtain ⟨z₀, hz₀⟩ := (hcirc x).1 hx
  let γ : C(Circle, A) := ⟨fun z => e.symm ⟨D 0 (circlePlane (z₀ * z)), hmem _⟩,
    e.symm.continuous.comp (((hD 0).continuous.comp (continuous_circlePlane.comp
      (continuous_const.mul continuous_id))).subtype_mk _)⟩
  refine ⟨γ, fun z w h => ?_, Set.ext fun y => ⟨?_, fun hy => ?_⟩, ?_⟩
  · exact mul_left_cancel (injective_circlePlane ((hD 0).injective
      (congrArg Subtype.val (e.symm.injective h))))
  · rintro ⟨z, rfl⟩
    exact (hcirc _).2 ⟨z₀ * z, by simp [γ]⟩
  · obtain ⟨z, hz⟩ := (hcirc y).1 hy
    refine ⟨z₀⁻¹ * z, (Homeomorph.symm_apply_eq e).2 (Subtype.ext ?_)⟩
    simpa using hz
  · show e.symm _ = x
    exact (Homeomorph.symm_apply_eq e).2 (Subtype.ext (by simpa using hz₀))

/-- **The boundary word at a point of the boundary.**  The fundamental group of a surface of type
`(g, 1, 0)` at a point of its boundary circle is free on `2 g` generators in which the class of
the circle is the surface relator. -/
theorem IsOfType.exists_mulEquiv_circleClass (hA : IsOfType A g 1 0) (γ : C(Circle, A))
    (hγi : Function.Injective γ) (hγb : ∀ z, ¬ IsPlanarAt (γ z)) :
    ∃ e : FundamentalGroup A (γ 1) ≃* FreeGroup (Fin g ⊕ Fin g),
      e (FundamentalGroup.circleClass γ) = surfaceRelator g := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · obtain ⟨e⟩ := hA.nonempty_homeomorph_closedBall
    have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      (convex_closedBall 0 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
    have : SimplyConnectedSpace A := e.toHomotopyEquiv.simplyConnectedSpace
    have : Subsingleton (FundamentalGroup A (γ 1)) :=
      inferInstanceAs (Subsingleton (Path.Homotopic.Quotient (γ 1) (γ 1)))
    have : Subsingleton (FreeGroup (Fin 0 ⊕ Fin 0)) := inferInstance
    have : Unique (FundamentalGroup A (γ 1)) := uniqueOfSubsingleton 1
    have : Unique (FreeGroup (Fin 0 ⊕ Fin 0)) := uniqueOfSubsingleton 1
    exact ⟨MulEquiv.ofUnique, Subsingleton.elim _ _⟩
  · obtain ⟨e, y, hy, hey⟩ :=
      FiniteOrderSimple.exists_mulEquiv_boundary hg hA γ hγi hγb (γ 1)
    obtain ⟨a, ha⟩ :=
      isConj_iff.1 (hy.iff_isConj.1 (FundamentalGroup.representsLoop_circleClass γ))
    refine ⟨(MulAut.conj a⁻¹).trans e, ?_⟩
    rw [MulEquiv.trans_apply, ← ha, MulAut.conj_apply, ← hey]
    congr 1
    group

end Surface
