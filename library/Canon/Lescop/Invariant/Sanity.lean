import Canon.Bordism.Empty
import Canon.Casson.Walker.Sanity
import Canon.Lemmas.Kirby.SurgeryExamples
import Canon.Lemmas.Kirby.SurgeryExistence
import Canon.Lescop.Formula.Sanity
import Canon.Lescop.Invariant

/-!
# Tests for Lescop's invariant

* The 3-sphere has the value `0`, which is also the only value read from a link without
  components.
* The empty manifold has no value.
* A manifold given by the unknot with framing `f` has the value
  `(-1)^(b₋) (-(f² + 2)/24 + |f|/8)`: `-1/12` for `S² × S¹` and opposite values for `f` and `-f`.
* Surgeries on the trefoil with framings `1`, `-1`, `0` have the values `1`, `-1`, `11/12`; on
  integral surgeries on knots the value is `|p| / 2` times the jump of Walker's formula.
* Surgeries on the Borromean rings have the values `1` (the 3-torus), `1` and `-17/6`.
-/

noncomputable section

namespace Lescop.InvariantSanity

open scoped Manifold

/-- The unit sphere of `ℝ⁴` as a closed oriented manifold. -/
def sphere : BordismB.ClosedOrientedManifold 3 where
  carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  orientation := Manifold.sphereOrientation 3

/-- The framed link without components. -/
def emptyLink : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0 :=
  ⟨(Knot.unlink 0).toSphere, fun i => i.elim0⟩

/-- Value. The 3-sphere has the invariant `0`. -/
theorem isLescopInvariant_sphere : IsLescopInvariant sphere 0 :=
  ⟨0, emptyLink, 0, Kirby.isSurgery_sphere_of_fin_zero _,
    (FormulaSanity.isFormulaValue_empty _ _).2 rfl, by simp [IsLescopInvariant.ofFormulaValue]⟩

/-- The sign is `-1` for one negative eigenvalue and `1` for none. -/
theorem ofFormulaValue_unknot (f : ℤ) (x : ℚ) :
    IsLescopInvariant.ofFormulaValue
        (⟨(Knot.unlink 1).toSphere, fun _ => f⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) x =
      (if f < 0 then -x else x) := by
  exact ofFormulaValue_knot _ x

/-- A manifold that is given by the unknot with framing `f` has the value of that presentation:
the sign is `-1` exactly when `f` is negative. -/
theorem isLescopInvariant_unknot (M : BordismB.ClosedOrientedManifold 3) (f : ℤ)
    (hM : Kirby.IsSurgery (FormulaSanity.framedUnknot f) M.carrier M.orientation) :
    IsLescopInvariant M
      ((if f < 0 then -1 else 1) * (-((f : ℚ) ^ 2 + 2) / 24 + |(f : ℚ)| / 8)) := by
  refine ⟨1, _, _, hM, FormulaSanity.isFormulaValue_unknot f, ?_⟩
  rw [show FormulaSanity.framedUnknot f = ⟨(Knot.unlink 1).toSphere, fun _ => f⟩ from rfl,
    ofFormulaValue_unknot]
  split_ifs <;> simp

/-- Value. `S² × S¹`, the surgery on the unknot with framing `0`, has the invariant `-1/12`. -/
theorem isLescopInvariant_unknot_zero (M : BordismB.ClosedOrientedManifold 3)
    (hM : Kirby.IsSurgery (FormulaSanity.framedUnknot 0) M.carrier M.orientation) :
    IsLescopInvariant M (-1 / 12) := by
  convert isLescopInvariant_unknot M 0 hM using 1
  norm_num

/-- Value. The lens spaces with framings `5` and `-5` have opposite invariants, `∓1/2`. -/
theorem isLescopInvariant_unknot_five (M N : BordismB.ClosedOrientedManifold 3)
    (hM : Kirby.IsSurgery (FormulaSanity.framedUnknot 5) M.carrier M.orientation)
    (hN : Kirby.IsSurgery (FormulaSanity.framedUnknot (-5)) N.carrier N.orientation) :
    IsLescopInvariant M (-1 / 2) ∧ IsLescopInvariant N (1 / 2) := by
  constructor
  · convert isLescopInvariant_unknot M 5 hM using 1
    norm_num
  · convert isLescopInvariant_unknot N (-5) hN using 1
    norm_num

/-- Value. On a knot with framing `f` and coefficient `z` the invariant read from it
is `sign · (z - (f² + 1)/24 + |f|/8)`, the sign `-1` exactly for a negative framing. -/
theorem isLescopInvariant_knot
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    {D : Diagram.PD} {o : D.Orientation} (hD : D.IsDiagramOfSphere o K) {z : ℚ}
    (hz : z = secondDerivative (LinkPoly.symmetrizedAlexander D o) / 2 - 1 / 24)
    (f : ℤ) (M : BordismB.ClosedOrientedManifold 3)
    (hM : Kirby.IsSurgery (⟨K, fun _ => f⟩ :
      Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      M.carrier M.orientation) :
    IsLescopInvariant M
      ((if f < 0 then -1 else 1) * (z - ((f : ℚ) ^ 2 + 1) / 24 + |(f : ℚ)| / 8)) := by
  refine ⟨1, _, _, hM, (isFormulaValue_knot_iff
    (⟨K, fun _ => f⟩ : Knot.IntFramedLink (𝓡 3) _ 1) hD _).2 rfl, ?_⟩
  rw [hz, ofFormulaValue_knot]
  split_ifs <;> simp

/-- Agreement with Walker's surgery formula on integral surgeries on knots: with `z = Γ/2 - 1/24`
and framing `p ≠ 0`, so that `H₁` has order `|p|`, the value is `|p| / 2` times the jump of
Walker's formula from the 3-sphere, the Dedekind sum of the lens space included. -/
theorem knot_value_eq_surgeryJump (Γ : ℚ) (p : ℤ) (hp : p ≠ 0) :
    ((if p < 0 then -1 else 1) * (Γ / 2 - 1 / 24 - ((p : ℚ) ^ 2 + 1) / 24 + |(p : ℚ)| / 8)) =
      |(p : ℚ)| / 2 * Casson.IsWalkerInvariant.surgeryJump (1, 0) (0, 1) (p, 1) 1 Γ := by
  rw [Casson.WalkerSanity.surgeryJump_integral, Casson.IsWalkerInvariant.signedDedekindSum]
  have hk : 0 < p.natAbs := Int.natAbs_pos.2 hp
  have hs : dedekindSum 1 p.natAbs =
      ((p.natAbs : ℚ) - 1) * ((p.natAbs : ℚ) - 2) / (12 * p.natAbs) := by
    rw [← DedekindSumSanity.dedekindSum_one _ hk]
    field_simp
  rw [hs]
  rcases lt_or_gt_of_ne hp with h | h
  · have hn : (p.natAbs : ℚ) = -(p : ℚ) := by
      rw [Nat.cast_natAbs, abs_of_neg h]
      push_cast
      rfl
    have hq : (p : ℚ) < 0 := by exact_mod_cast h
    rw [if_pos h, hn, Int.sign_eq_neg_one_of_neg h, abs_of_neg hq]
    field_simp
    push_cast
    ring
  · have hn : (p.natAbs : ℚ) = (p : ℚ) := by
      rw [Nat.cast_natAbs, abs_of_pos h]
    have hq : (0 : ℚ) < p := by exact_mod_cast h
    rw [if_neg (not_lt.2 h.le), hn, Int.sign_eq_one_of_pos h, abs_of_pos hq]
    field_simp
    push_cast
    ring

/-- Value. Some closed oriented manifolds are given by a trefoil with framings `1`, `-1` and `0`:
the first two, homology spheres, have the invariants `1` and `-1`, Casson's invariants of the
Poincaré spheres, and the third `Δ''(1)/2 - 1/12 = 11/12`. -/
theorem exists_isLescopInvariant_trefoil :
    ∃ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
      (P Q Z : BordismB.ClosedOrientedManifold 3),
      (Braid.closureDiagram FormulaSanity.trefoilWord).IsDiagramOf
          (Braid.closureOrientation FormulaSanity.trefoilWord) K ∧
        Kirby.IsSurgery (⟨K.toSphere, fun _ => 1⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
          P.carrier P.orientation ∧
        Kirby.IsSurgery (⟨K.toSphere, fun _ => -1⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
          Q.carrier Q.orientation ∧
        Kirby.IsSurgery (⟨K.toSphere, fun _ => 0⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
          Z.carrier Z.orientation ∧
        IsLescopInvariant P 1 ∧ IsLescopInvariant Q (-1) ∧ IsLescopInvariant Z (11 / 12) := by
  obtain ⟨K, hK, -⟩ := FormulaSanity.isZeta_trefoil
  have hz : (23 / 24 : ℚ) = secondDerivative (LinkPoly.symmetrizedAlexander
      (Braid.closureDiagram FormulaSanity.trefoilWord)
      (Braid.closureOrientation FormulaSanity.trefoilWord)) / 2 - 1 / 24 := by
    rw [FormulaSanity.secondDerivative_trefoil]
    norm_num
  have ex : ∀ f : ℤ, ∃ M : BordismB.ClosedOrientedManifold 3,
      Kirby.IsSurgery (⟨K.toSphere, fun _ => f⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        M.carrier M.orientation := fun f => by
    obtain ⟨M, i1, i2, i3, o, i4, hs⟩ := Kirby.exists_isSurgery_of_intFramedLink
      (⟨K.toSphere, fun _ => f⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    have : CompactSpace M := hs.compactSpace
    exact ⟨⟨M, o⟩, hs⟩
  obtain ⟨P, hP⟩ := ex 1
  obtain ⟨Q, hQ⟩ := ex (-1)
  obtain ⟨Z, hZ⟩ := ex 0
  refine ⟨K, P, Q, Z, hK, hP, hQ, hZ, ?_, ?_, ?_⟩
  · convert isLescopInvariant_knot _ hK.toSphere hz 1 P hP using 1
    norm_num
  · convert isLescopInvariant_knot _ hK.toSphere hz (-1) Q hQ using 1
    norm_num
  · convert isLescopInvariant_knot _ hK.toSphere hz 0 Z hZ using 1
    norm_num

/-- Value. Surgeries on the Borromean rings with the framings `(0, 0, 0)`, `(1, 1, 1)` and
`(2, 3, 5)` have the invariants `1`, the value of the 3-torus, `1` and `-17/6`. -/
theorem exists_isLescopInvariant_borromean :
    ∃ (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3)
      (T P Q : BordismB.ClosedOrientedManifold 3),
      L.IsBorromeanRings ∧
        Kirby.IsSurgery (⟨L, fun _ => 0⟩ : Knot.IntFramedLink (𝓡 3) _ 3) T.carrier T.orientation ∧
        Kirby.IsSurgery (⟨L, fun _ => 1⟩ : Knot.IntFramedLink (𝓡 3) _ 3) P.carrier P.orientation ∧
        Kirby.IsSurgery (⟨L, ![2, 3, 5]⟩ : Knot.IntFramedLink (𝓡 3) _ 3) Q.carrier Q.orientation ∧
        IsLescopInvariant T 1 ∧ IsLescopInvariant P 1 ∧ IsLescopInvariant Q (-17 / 6) := by
  obtain ⟨L, hB, hE, h0, h1, h2⟩ := FormulaSanity.exists_isFormulaValue_borromean
  have ex : ∀ f : Fin 3 → ℤ, ∃ M : BordismB.ClosedOrientedManifold 3,
      Kirby.IsSurgery (⟨L, f⟩ : Knot.IntFramedLink (𝓡 3) _ 3) M.carrier M.orientation := fun f => by
    obtain ⟨M, i1, i2, i3, o, i4, hs⟩ := Kirby.exists_isSurgery_of_intFramedLink
      (⟨L, f⟩ : Knot.IntFramedLink (𝓡 3) _ 3)
    have : CompactSpace M := hs.compactSpace
    exact ⟨⟨M, o⟩, hs⟩
  obtain ⟨T, hT⟩ := ex fun _ => 0
  obtain ⟨P, hP⟩ := ex fun _ => 1
  obtain ⟨Q, hQ⟩ := ex ![2, 3, 5]
  have hsign : ∀ f : Fin 3 → ℤ, (∀ i, 0 ≤ f i) → ∀ x,
      IsLescopInvariant.ofFormulaValue (⟨L, f⟩ : Knot.IntFramedLink (𝓡 3) _ 3) x = x :=
    fun f hf x => by
      rw [IsLescopInvariant.ofFormulaValue, hE, Matrix.diagonal_map (by simp),
        Matrix.negInertia_diagonal]
      simp [fun i => not_lt.2 (hf i)]
  refine ⟨L, T, P, Q, hB, hT, hP, hQ, ⟨3, _, _, hT, h0, ?_⟩, ⟨3, _, _, hP, h1, ?_⟩,
    ⟨3, _, _, hQ, h2, ?_⟩⟩
  · exact (hsign _ (fun _ => le_rfl) _).symm
  · exact (hsign _ (fun _ => Int.one_nonneg) _).symm
  · exact (hsign _ (fun i => by fin_cases i <;> decide) _).symm

/-- The value read from a link without components is `0` alone. -/
theorem ofFormulaValue_of_fin_zero
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) (x : ℚ)
    (hx : IsFormulaValue L x) : IsLescopInvariant.ofFormulaValue L x = 0 := by
  rw [IsLescopInvariant.ofFormulaValue, (FormulaSanity.isFormulaValue_empty L x).1 hx, mul_zero]

/-- Law. A manifold given by surgery on a framed link has an invariant, and that presentation
gives it just one. -/
theorem exists_isLescopInvariant_of_isSurgery {n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (M : BordismB.ClosedOrientedManifold 3) (hM : Kirby.IsSurgery L M.carrier M.orientation) :
    ∃ z, IsLescopInvariant M z ∧ ∀ x, IsFormulaValue L x →
      IsLescopInvariant.ofFormulaValue L x = z := by
  obtain ⟨x, hx⟩ := exists_isFormulaValue L
  exact ⟨_, ⟨n, L, x, hM, hx, rfl⟩, fun y hy => by rw [hy.unique hx]⟩

/-- The sign counts negative eigenvalues, not negative framings: linking number `2` and framings
`1`, `0` give a matrix of determinant `-4`, the formula value `-1/4` and the invariant `1/4`. -/
theorem exists_ofFormulaValue_torus :
    ∃ L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
      IsFormulaValue ⟨L, ![1, 0]⟩ (-1 / 4) ∧
        IsLescopInvariant.ofFormulaValue ⟨L, ![1, 0]⟩ (-1 / 4) = 1 / 4 := by
  obtain ⟨L, -, hE, hv⟩ := FormulaSanity.exists_isFormulaValue_torus_iff
  refine ⟨L, (hv _).2 rfl, ?_⟩
  have hn := (Matrix.posInertia_negInertia_of_card_two_of_det_neg
    (B := (!![1, 2; 2, 0] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ))
    (Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose])
    (Fintype.card_fin 2) (by rw [Matrix.det_fin_two]; norm_num)).2
  rw [IsLescopInvariant.ofFormulaValue, hE, hn]
  norm_num

/-- Non-example. The empty manifold has no invariant: surgery gives no empty manifold. -/
theorem not_isLescopInvariant_empty (z : ℚ) :
    ¬IsLescopInvariant (BordismB.ClosedOrientedManifold.empty 3) z := by
  rintro ⟨n, L, x, h, -, -⟩
  exact Kirby.not_isSurgery_of_isEmpty h

end Lescop.InvariantSanity

end
