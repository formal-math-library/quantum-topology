/-
The fundamental chain of an oriented ordered gluing.
-/
import Canon.Lemmas.SingularHomology.SmallChainMap
import Canon.Lemmas.Triangulation.OrderedGluingSpace
import Canon.Topology.Triangulation.LocalClass
import Canon.Topology.Triangulation.NormalPath

/-!
# The chain of an oriented ordered gluing

The tetrahedra of an ordered gluing, followed by any map of the glued space and taken with the
signs of an orientation, form a cycle.

## Main definitions and results

* `OrderedGluing.imageChain`: the signed chain of the images of the tetrahedra.
* `OrderedGluing.sbdry_imageChain`: the boundary of this chain vanishes.
-/

noncomputable section

open SingularSubdivision Finsupp

namespace OrderedGluing

/-- Corresponding points of paired triangles have the same image in the glued space. -/
theorem toSpace_face_partner (K : OrderedGluing) (f : Fin K.numTet × Fin 4) (u : Splx 2) :
    K.toSpace f.1 (face 2 f.2 u) = K.toSpace (K.partner f).1 (face 2 (K.partner f).2 u) := by
  have key : ∀ (i : Fin 4) (c : Fin 3), face 2 i u (i.succAbove c) = u c := fun i c =>
    stdSimplex.map_apply_of_injOn (s := Set.univ) Fin.succAbove_right_injective.injOn
      (Set.subset_univ _) (Set.mem_univ c)
  refine Quot.sound ⟨f.2, ?_, rfl, fun c => (key _ c).trans (key f.2 c).symm⟩
  by_contra h0
  obtain ⟨c, -, hc⟩ := (stdSimplex.support_map f.2.succAbove u).le h0
  exact Fin.succAbove_ne f.2 c hc

/-- **The chain of an oriented gluing is a cycle.** -/
theorem sbdry_sum_eq_zero {K : OrderedGluing} {ε : Fin K.numTet → ℤ} (hε : K.IsOrientation ε)
    {Y : Type*} [TopologicalSpace Y] (g : K.Space → Y) (τ : Fin K.numTet → C(Splx 3, Y))
    (hτ : ∀ t x, τ t x = g (K.toSpace t x)) :
    sbdry Y 2 (∑ t, single (τ t) (ε t)) = 0 := by
  classical
  have hface : ∀ f : Fin K.numTet × Fin 4,
      (τ (K.partner f).1).comp (face 2 (K.partner f).2) = (τ f.1).comp (face 2 f.2) := fun f =>
    ContinuousMap.ext fun u =>
      (hτ _ _).trans ((congrArg g (K.toSpace_face_partner f u).symm).trans (hτ _ _).symm)
  rw [map_sum, Finset.sum_congr rfl fun t _ => show sbdry Y 2 (single (τ t) (ε t)) =
      ∑ i : Fin 4, single ((τ t).comp (face 2 i)) (ε t * (-1) ^ (i : ℕ)) by
    rw [← smul_single_one, map_smul, sbdry_single, Finset.smul_sum]
    simp only [smul_single, smul_eq_mul, mul_one]]
  rw [← Fintype.sum_prod_type' (f := fun t (i : Fin 4) =>
    single ((τ t).comp (face 2 i)) (ε t * (-1) ^ (i : ℕ)))]
  refine Finset.sum_involution (fun f _ => K.partner f) (fun f _ => ?_)
    (fun f _ _ => K.partner_ne f) (fun _ _ => Finset.mem_univ _) (fun f _ => K.partner_partner f)
  rw [hface f, hε.2 f, ← single_add, add_neg_cancel, single_zero]

/-- The signed chain of the images of the tetrahedra under a map of the glued space. -/
def imageChain (K : OrderedGluing) (ε : Fin K.numTet → ℤ) {Y : Type*} [TopologicalSpace Y]
    (g : C(K.Space, Y)) : SChain Y 3 :=
  ∑ t, single (g.comp (K.simplexMap t)) (ε t)

/-- With the signs of an orientation it is a cycle. -/
theorem sbdry_imageChain {K : OrderedGluing} {ε : Fin K.numTet → ℤ} (hε : K.IsOrientation ε)
    {Y : Type*} [TopologicalSpace Y] (g : C(K.Space, Y)) : sbdry Y 2 (K.imageChain ε g) = 0 :=
  sbdry_sum_eq_zero hε g _ fun _ _ => rfl

end OrderedGluing

end
