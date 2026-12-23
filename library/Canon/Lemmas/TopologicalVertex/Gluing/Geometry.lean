/-
The tangent weights at the fixed points of a toric Calabi-Yau threefold.
-/
import Canon.AlgebraicGeometry.GromovWitten.ToricInvariant
import Canon.Lemmas.TopologicalVertex.Continuation.RationalPair
import Canon.Lemmas.TopologicalVertex.Gluing.Triangles

/-!
# Weights and framings at the fixed points

The weight of a line is the linear form `v ↦ det (e, v)` of its edge `e`.  At a fixed point the
three edges of the triangle sum to zero and any two of them are independent, so the weights sum
to zero and their ratios, the framings of the vertex, are not rational.  Across an interior side
the framing of the source exceeds that of the target by the framing integer.

## Main results

* `GromovWitten.ToricTriangulation.sum_tangentWeight`: the three weights sum to zero.
* `GromovWitten.ToricTriangulation.tangentWeight_div_ne_ratCast`: their ratios are not rational.
* `GromovWitten.ToricTriangulation.legFraming_sub_legFraming`: the framings along a side.
-/

noncomputable section

namespace GromovWitten

/-- The linear form of a lattice vector on the two parameters. -/
def linearWeight : ℤ × ℤ →+ EquivariantField where
  toFun v := (v.1 : EquivariantField) * equivariantParameter 1 -
    (v.2 : EquivariantField) * equivariantParameter 0
  map_zero' := by simp
  map_add' v v' := by push_cast [Prod.fst_add, Prod.snd_add]; ring

/-- Forms are proportional over the rational numbers only for dependent vectors. -/
theorem planeDet_eq_zero_of_linearWeight {u v : ℤ × ℤ} {a b : ℚ} (hb : b ≠ 0)
    (h : algebraMap ℚ EquivariantField a * linearWeight u +
      algebraMap ℚ EquivariantField b * linearWeight v = 0) : planeDet u v = 0 := by
  have hk : ∀ q : ℚ, algebraMap ℚ EquivariantField q =
      algebraMap (MvPolynomial (Fin 2) ℚ) EquivariantField (MvPolynomial.C q) := fun q =>
    RingHom.congr_fun (RingHom.ext_rat (algebraMap ℚ EquivariantField)
      ((algebraMap (MvPolynomial (Fin 2) ℚ) EquivariantField).comp MvPolynomial.C)) q
  have hz : ∀ z : ℤ, (z : EquivariantField) =
      algebraMap (MvPolynomial (Fin 2) ℚ) EquivariantField (MvPolynomial.C (z : ℚ)) := fun z => by
    simp
  simp only [linearWeight, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hk, hz, equivariantParameter,
    ← map_mul, ← map_sub, ← map_add] at h
  rw [IsFractionRing.to_map_eq_zero_iff] at h
  have h1 := congrArg (MvPolynomial.eval ![(0 : ℚ), 1]) h
  have h0 := congrArg (MvPolynomial.eval ![(1 : ℚ), 0]) h
  simp only [map_add, map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X, map_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, sub_zero, zero_sub]
    at h0 h1
  have hd : b * ((planeDet u v : ℤ) : ℚ) = 0 := by
    push_cast [planeDet]
    linear_combination -(u.1 : ℚ) * h0 - (u.2 : ℚ) * h1
  exact_mod_cast (mul_eq_zero.1 hd).resolve_left hb

namespace ToricTriangulation

variable (X : ToricTriangulation)

/-- The edge of a side. -/
def edgeVector (σ : Fin X.numTriangles) (i : Fin 3) : ℤ × ℤ :=
  X.vertex σ (i + 1) - X.vertex σ i

/-- The weight is the form of the edge. -/
theorem tangentWeight_eq (σ : Fin X.numTriangles) (i : Fin 3) :
    X.tangentWeight σ i = linearWeight (X.edgeVector σ i) :=
  rfl

/-- Consecutive edges have determinant one. -/
theorem planeDet_edgeVector (σ : Fin X.numTriangles) (i : Fin 3) :
    planeDet (X.edgeVector σ i) (X.edgeVector σ (i + 1)) = 1 := by
  have h := X.det_rotate σ i
  rw [edgeVector, edgeVector, show i + 1 + 1 = i + 2 by rw [add_assoc]; rfl]
  simp only [planeDet, Prod.fst_sub, Prod.snd_sub] at h ⊢
  linear_combination h

/-- **The three weights sum to zero.** -/
theorem sum_tangentWeight (σ : Fin X.numTriangles) :
    X.tangentWeight σ 0 + X.tangentWeight σ 1 + X.tangentWeight σ 2 = 0 := by
  simp only [tangentWeight_eq, ← map_add, edgeVector]
  rw [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, sub_add_sub_cancel', sub_add_sub_cancel', sub_self, map_zero]

/-- The weights do not vanish. -/
theorem tangentWeight_ne_zero (σ : Fin X.numTriangles) (i : Fin 3) : X.tangentWeight σ i ≠ 0 := by
  intro h
  have := planeDet_eq_zero_of_linearWeight (u := X.edgeVector σ (i + 1))
    (v := X.edgeVector σ i) (a := 0) one_ne_zero (by simp [← tangentWeight_eq, h])
  have hd := X.planeDet_edgeVector σ i
  simp only [planeDet] at this hd
  linarith

/-- **The ratios of two weights are not rational.** -/
theorem tangentWeight_div_ne_ratCast (σ : Fin X.numTriangles) {i j : Fin 3} (hij : i ≠ j) (r : ℚ) :
    X.tangentWeight σ j / X.tangentWeight σ i ≠ r := by
  intro h
  rw [div_eq_iff (X.tangentWeight_ne_zero σ i)] at h
  have h0 := planeDet_eq_zero_of_linearWeight (u := X.edgeVector σ i) (v := X.edgeVector σ j)
    (a := -r) one_ne_zero (by
      rw [← tangentWeight_eq, ← tangentWeight_eq, h, eq_ratCast, Rat.cast_neg, map_one]
      ring)
  have key : ∀ a b : Fin 3, a ≠ b → b = a + 1 ∨ b = a + 2 ∧ a = b + 1 := by decide
  rcases key i j hij with rfl | ⟨-, e⟩
  · rw [X.planeDet_edgeVector] at h0
    exact one_ne_zero h0
  · have hd := X.planeDet_edgeVector σ j
    rw [← e] at hd
    simp only [planeDet] at h0 hd
    linarith

/-- The framing of the leg on the side `i` of a triangle. -/
def legFraming (σ : Fin X.numTriangles) (i : Fin 3) : EquivariantField :=
  X.tangentWeight σ (i + 1) / X.tangentWeight σ i

/-- A leg framing is not rational. -/
theorem legFraming_ne_ratCast (σ : Fin X.numTriangles) (i : Fin 3) (r : ℚ) :
    X.legFraming σ i ≠ r :=
  X.tangentWeight_div_ne_ratCast σ (by revert i; decide) r

variable {X}

/-- The weight of a side changes its sign at the other end. -/
theorem tangentWeight_target (e : X.InteriorSide) :
    X.tangentWeight e.target.1 e.target.2 = -X.tangentWeight e.source.1 e.source.2 := by
  rw [tangentWeight_eq, tangentWeight_eq, ← map_neg, edgeVector, edgeVector, neg_sub]
  obtain ⟨h1, h2⟩ : X.Adjacent e.source e.target := e.2
  rw [h1, h2]

/-- **The framings along an interior side differ by the framing integer.** -/
theorem legFraming_sub_legFraming (e : X.InteriorSide) :
    X.legFraming e.source.1 e.source.2 - X.legFraming e.target.1 e.target.2 =
      (e.framing : EquivariantField) := by
  have ht := tangentWeight_target e
  have hne := X.tangentWeight_ne_zero e.source.1 e.source.2
  rw [legFraming, legFraming, ht]
  field_simp
  have hσ := X.planeDet_edgeVector e.source.1 e.source.2
  have hτ := X.planeDet_edgeVector e.target.1 e.target.2
  obtain ⟨h1, h2⟩ : X.Adjacent e.source e.target := e.2
  rw [tangentWeight_eq, tangentWeight_eq, tangentWeight_eq, sub_neg_eq_add, ← map_add,
    mul_comm, ← zsmul_eq_mul, ← map_zsmul]
  congr 1
  simp only [InteriorSide.framing, InteriorSide.start, InteriorSide.finish, apex, edgeVector,
    planeDet, Prod.fst_sub, Prod.snd_sub, show e.source.2 + 1 + 1 = e.source.2 + 2 by rw [add_assoc]; rfl,
    show e.target.2 + 1 + 1 = e.target.2 + 2 by rw [add_assoc]; rfl] at hσ hτ ⊢
  rw [← h2] at hτ
  rw [← h1] at hτ ⊢
  generalize X.vertex e.source.1 e.source.2 = p at hσ hτ ⊢
  generalize X.vertex e.source.1 (e.source.2 + 1) = p' at hσ hτ ⊢
  generalize X.vertex e.source.1 (e.source.2 + 2) = r at hσ ⊢
  generalize X.vertex e.target.1 (e.target.2 + 2) = r' at hτ ⊢
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · linear_combination ((p'.1 - p.1) - (r'.1 - p.1)) * hσ - ((p'.1 - p.1) + (r.1 - p'.1)) * hτ
  · linear_combination ((p'.2 - p.2) - (r'.2 - p.2)) * hσ - ((p'.2 - p.2) + (r.2 - p'.2)) * hτ

end ToricTriangulation

end GromovWitten
