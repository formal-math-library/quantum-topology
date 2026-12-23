/-
The gluing rule of the topological vertex in the variable of Chern–Simons theory.
-/
import Canon.Lemmas.FurtherTheory.VertexGluingSymmetry

/-!
# The gluing rule in the variable of Chern–Simons theory

A toric Calabi–Yau threefold has a web in the plane, dual to its triangulation: each triangle has
three legs, the outward normals of its sides.  Aganagic, Klemm, Mariño and Vafa glue the vertices
along the compact edges of the web, with an integer for each edge that is a product of legs.  The
coefficients `GromovWitten.ToricTriangulation.gluingCoeff`, which have `1/q` in the vertices and the
framing integers of the triangulation, are those of this rule.

## Main definitions

* `GromovWitten.ToricTriangulation.webLeg`: the legs.
* `GromovWitten.ToricTriangulation.legProduct`: the product of plane vectors with the sign for which
  the legs of a vertex, counterclockwise, have product one with those before them.
* `GromovWitten.ToricTriangulation.edgeInteger`: the integer of an edge.

## Main results

* `GromovWitten.ToricTriangulation.legProduct_webLeg`: the products of the legs of a vertex.
* `GromovWitten.ToricTriangulation.gluingCoeff_eq_vertexRule`: the rule.
-/

noncomputable section

namespace GromovWitten.ToricTriangulation

/-- The product `v ∧ w` of plane vectors. -/
def legProduct (v w : ℤ × ℤ) : ℤ :=
  v.2 * w.1 - v.1 * w.2

variable (X : ToricTriangulation)

/-- The leg of the web that leaves the triangle `σ` through its side `i`. -/
def webLeg (σ : Fin X.numTriangles) (i : Fin 3) : ℤ × ℤ :=
  ((X.vertex σ (i + 1)).2 - (X.vertex σ i).2, (X.vertex σ i).1 - (X.vertex σ (i + 1)).1)

/-- **The legs of a vertex** add up to zero, and counterclockwise each has product one with the leg
before it. -/
theorem legProduct_webLeg (σ : Fin X.numTriangles) :
    ∑ i, X.webLeg σ i = 0 ∧ ∀ i, legProduct (X.webLeg σ (i + 1)) (X.webLeg σ i) = 1 := by
  refine ⟨?_, fun i => ?_⟩
  · ext <;> simp [Fin.sum_univ_three, webLeg, show (1 : Fin 3) + 1 = 2 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl]
  · have h := X.det_rotate σ i
    have h2 : i + 1 + 1 = i + 2 := by rw [add_assoc]; rfl
    simp only [planeDet, Prod.fst_sub, Prod.snd_sub] at h
    simp only [legProduct, webLeg, h2]
    linarith

variable {X}

/-- The integer `v' ∧ v` of a compact edge, for the legs `v` at its source and `v'` at its target
that come before it. -/
def edgeInteger (e : X.InteriorSide) : ℤ :=
  legProduct (X.webLeg e.target.1 (e.target.2 + 2)) (X.webLeg e.source.1 (e.source.2 + 2))

/-- It is the opposite of the framing integer of the side. -/
theorem edgeInteger_eq (e : X.InteriorSide) : edgeInteger e = -e.framing := by
  have h (i : Fin 3) : i + 2 + 1 = i := by rw [add_assoc]; exact add_zero i
  have h' : X.vertex e.target.1 e.target.2 = e.finish := e.2.2.symm
  simp only [edgeInteger, legProduct, webLeg, h, h', InteriorSide.framing, planeDet, apex,
    InteriorSide.start, Prod.fst_sub, Prod.snd_sub]
  ring

open TopologicalVertex in
/-- **The gluing rule of Aganagic, Klemm, Mariño and Vafa.**  A coefficient of the glued vertices is
the sum, over the partitions `R` on the compact edges in the given class, of the product of the
vertices at the partitions of their legs, counterclockwise, and of `(-1)^((n+1)|R|) q^(-nκ_R/2)` for
every edge, `n` being its integer. -/
theorem gluingCoeff_eq_vertexRule (S : X.SourceChoice) (β : ℤ × ℤ →₀ ℤ) :
    X.gluingCoeff S β = ∑ᶠ L ∈ {L | X.IsGluingLabelling L ∧ labellingClass S L = β},
      (∏ᶠ e ∈ S.sides, (-1) ^ ((edgeInteger e + 1) * (L e.source).card) *
        RatFunc.X ^ (-edgeInteger e * (L e.source).kappa)) *
      ∏ σ, TopologicalVertex.vertex (L (σ, 0)) (L (σ, 1)) (L (σ, 2)) := by
  have hside (L : Fin X.numTriangles × Fin 3 → YoungDiagram) (e : X.InteriorSide) :
      invertVariable (sideFactor L e) = (-1) ^ ((edgeInteger e + 1) * (L e.source).card) *
        RatFunc.X ^ (-edgeInteger e * (L e.source).kappa) := by
    rw [sideFactor, edgeInteger_eq, map_mul, map_zpow₀, map_zpow₀, map_neg, map_one,
      invertVariable_X, inv_zpow', neg_neg, neg_mul, neg_neg,
      show (e.framing + 1) * ((L e.source).card : ℤ) =
        (-e.framing + 1) * (L e.source).card + 2 * (e.framing * (L e.source).card) by ring,
      zpow_add₀ (neg_ne_zero.2 one_ne_zero), (even_two_mul _).neg_one_zpow, mul_one]
  rw [← FurtherTheory.invertVariable_gluingCoeff, gluingCoeff]
  refine (AddMonoidHom.map_finsum_mem _ invertVariable.toAddMonoidHom
    (X.finite_setOf_labelling S β)).trans (finsum_mem_congr rfl fun L _ => ?_)
  refine (map_mul invertVariable _ _).trans (congrArg₂ (· * ·) ?_ ?_)
  · refine (MonoidHom.map_finprod_mem _ invertVariable.toMonoidHom (Set.toFinite _)).trans ?_
    exact finprod_mem_congr rfl fun e _ => hside L e
  · rw [map_prod]
    exact Finset.prod_congr rfl fun σ _ => invertVariable_invertVariable _

end GromovWitten.ToricTriangulation

end
