import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.PrismPoints
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.StraightSimplex
import Canon.Other.Proofs.Manifold.SingularChain

/-!
# Straight simplices in the prisms of generators

A singular simplex of a realisation with nested boxes is straight in the prism of a generator if
it is the prism map after an affine map whose vertices lie over the corners of the simplex of the
coordinates.
-/

noncomputable section

namespace Canon.LinkHomology

open Set

namespace CubePlus

variable {n : ℕ}

/-- A corner of the simplex on the coordinates of a vertex: the origin, or the unit point of a
coordinate of the vertex. -/
def simplexCorner (u : CubeVertex n) (a : Option (Fin n)) (i : Fin n) : ℝ :=
  if a = some i ∧ u i = true then 1 else 0

/-- A corner lies in the simplex. -/
theorem simplexCorner_mem (u : CubeVertex n) (a : Option (Fin n)) :
    (∀ i, u i = true → 0 ≤ simplexCorner u a i) ∧ simplexSum u (simplexCorner u a) ≤ 1 := by
  refine ⟨fun i _ => by rw [simplexCorner]; split_ifs <;> norm_num, ?_⟩
  rcases a with - | j
  · simp [simplexSum, simplexCorner]
  · rw [simplexSum, Finset.sum_eq_single j (fun i _ h => by simp [simplexCorner, h.symm]) (by simp)]
    rw [simplexCorner]
    split_ifs <;> norm_num

/-- The simplex of a vertex is convex. -/
theorem convex_simplexPoints (u : CubeVertex n) :
    Convex ℝ {s : Fin n → ℝ | (∀ i, u i = true → 0 ≤ s i) ∧ simplexSum u s ≤ 1} := by
  rintro s ⟨hs, hs'⟩ s' ⟨ht, ht'⟩ a b ha hb hab
  refine ⟨fun i hi => add_nonneg (mul_nonneg ha (hs i hi)) (mul_nonneg hb (ht i hi)), ?_⟩
  have e : simplexSum u (a • s + b • s') = a * simplexSum u s + b * simplexSum u s' := by
    simp only [simplexSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  show simplexSum u (a • s + b • s') ≤ 1
  rw [e]
  calc a * simplexSum u s + b * simplexSum u s' ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hs' ha) (mul_le_mul_of_nonneg_left ht' hb)
    _ = 1 := by rw [mul_one, mul_one, hab]

end CubePlus

namespace BurnsideCubeFunctor.NestedBoxes

open CubePlus

variable {n k q : ℕ} {F : BurnsideCubeFunctor n} (N : F.NestedBoxes k)

/-- The point of the simplex of a vertex under a straight simplex on given corners. -/
def cornerSimplex (u : CubeVertex n) (a : Fin (q + 1) → Option (Fin n)) :
    C(stdSimplex ℝ (Fin (q + 1)), SimplexPoint u) :=
  ⟨fun t => ⟨straightSimplex (fun j => simplexCorner u (a j)) t,
      straightSimplex_mem (convex_simplexPoints u) (fun j => simplexCorner_mem u (a j)) t⟩,
    (ContinuousMap.continuous _).subtype_mk _⟩

/-- The straight simplex of the prism of a generator on given corners and points of the common
coordinates. -/
def straightPrism {u : CubeVertex n} (x : F.obj u)
    (v : Fin (q + 1) → Option (Fin n) × (Fin k → ℝ)) :
    SingularSimplex N.refinement.Realization q :=
  (⟨fun z => N.prism x z.1 z.2, N.continuous_prism x⟩ :
      C(SimplexPoint u × (Fin k → ℝ), N.refinement.Realization)).comp
    ((cornerSimplex u (Prod.fst ∘ v)).prodMk (straightSimplex (Prod.snd ∘ v)))

/-- The straight simplex evaluated at a point. -/
theorem straightPrism_apply {u : CubeVertex n} (x : F.obj u)
    (v : Fin (q + 1) → Option (Fin n) × (Fin k → ℝ)) (t : stdSimplex ℝ (Fin (q + 1))) :
    N.straightPrism x v t =
      N.prism x (cornerSimplex u (Prod.fst ∘ v) t) (straightSimplex (Prod.snd ∘ v) t) :=
  rfl

end BurnsideCubeFunctor.NestedBoxes

end Canon.LinkHomology

end
