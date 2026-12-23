/-
Collars of the parametrised boundary circles of a surface of finite type.
-/
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Surface.BordismModel
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.TopManifold.Boundary

/-!
# Collars of the boundary circles of a surface of finite type

A space of type `(g, n, 0)` is homeomorphic to a smooth surface with collared boundary.  So any
parametrisation of its boundary by finitely many disjoint circles is the edge of a collar.

## Main results

* `Surface.IsOfType.exists_collar_of_boundary_eq`: the collar.
-/

open Set Function Topology Manifold AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace Surface

variable {T : Type} [TopologicalSpace T] {g n : ℕ}

/-- **Collars with prescribed edge.**  If finitely many disjoint embedded circles `edge i` make up
the boundary of a space of type `(g, n, 0)`, then some collar of the boundary has them, with
their parametrisations, as its edge. -/
theorem IsOfType.exists_collar_of_boundary_eq (hT : IsOfType T g n 0) {ι : Type} [Fintype ι]
    [TopologicalSpace ι] [DiscreteTopology ι] (edge : ι → C(Circle, T))
    (hemb : ∀ i, IsEmbedding (edge i))
    (hdisj : Pairwise fun i j => Disjoint (range (edge i)) (range (edge j)))
    (hbd : TopManifold.boundary 2 T = ⋃ i, range (edge i)) :
    ∃ c : EuclideanHalfSpace 1 × (ι × Circle) → T, IsOpenEmbedding c ∧
      ∀ i z, c (halfLineMk 0, (i, z)) = edge i z := by
  have := hT.t2Space
  obtain ⟨W, -, -, ⟨e⟩⟩ := hT.exists_bordism_tensorPow
  let N := BraidRep.tensorPow BordismB.circle n
  have h0 : (halfLineMk 0).1 0 = (0 : ℝ) := halfLineCoord_mk 0 |>.trans (max_self _)
  have hz : ∀ p : EuclideanHalfSpace 1, p.1 0 = 0 → p = halfLineMk 0 := fun p hp => by
    rw [← halfLineMk_coord p]
    exact congrArg halfLineMk hp
  -- the two parametrisations of the boundary
  let a : N.carrier → T := fun y => e (W.outCollar (halfLineMk 0, y))
  let b : ι × Circle → T := fun q => edge q.1 q.2
  have ha : IsClosedEmbedding a := by
    have hc : Continuous a :=
      e.continuous.comp (W.isOpenEmbedding_outCollar.continuous.comp (by fun_prop))
    exact hc.isClosedEmbedding fun y y' h =>
      (Prod.ext_iff.1 (W.injective_outCollar (e.injective h))).2
  have hb : IsClosedEmbedding b := by
    have hc : Continuous b := continuous_prod_of_discrete_left.2 fun i => (edge i).continuous
    refine hc.isClosedEmbedding ?_
    rintro ⟨i, z⟩ ⟨j, w⟩ h
    obtain rfl : i = j := by_contra fun hij =>
      disjoint_left.1 (hdisj hij) (mem_range_self z) ⟨w, h.symm⟩
    exact Prod.ext rfl ((hemb i).injective h)
  have hW : (𝓡∂ 2).boundary W.carrier = range fun y => W.outCollar (halfLineMk 0, y) := by
    rw [W.boundary_eq]
    ext x
    simp only [mem_union, mem_image, mem_range, mem_ofPred_eq]
    constructor
    · rintro (⟨p, -, -⟩ | ⟨⟨p, y⟩, hp, rfl⟩)
      · exact isEmptyElim p.2
      · exact ⟨y, by rw [← hz p hp]⟩
    · rintro ⟨y, rfl⟩
      exact Or.inr ⟨(halfLineMk 0, y), h0, rfl⟩
  have hab : range a = range b := by
    have h1 : range a = TopManifold.boundary 2 T := by
      rw [← TopManifold.image_boundary e, TopManifold.boundary_eq_modelBoundary, hW, ← range_comp]
      rfl
    have h2 : range b = ⋃ i, range (edge i) := by
      ext x
      simp [b]
    rw [h1, h2, hbd]
  let φ : ι × Circle ≃ₜ N.carrier :=
    hb.isEmbedding.toHomeomorph.trans
      ((Homeomorph.setCongr hab.symm).trans ha.isEmbedding.toHomeomorph.symm)
  refine ⟨fun p => e (W.outCollar (p.1, φ p.2)), e.isOpenEmbedding.comp
    (W.isOpenEmbedding_outCollar.comp
      (((Homeomorph.refl _).prodCongr φ).isOpenEmbedding)), fun i z => ?_⟩
  exact congrArg Subtype.val (ha.isEmbedding.toHomeomorph.apply_symm_apply
    ((Homeomorph.setCongr hab.symm) (hb.isEmbedding.toHomeomorph (i, z))))

end Surface
