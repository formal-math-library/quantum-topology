/-
The state sum of the boundary of the 4-simplex for an orientation of the 3-sphere.
-/
import Canon.Lemmas.SpineCalculus.Pentachoron.DTriangulation
import Canon.Lemmas.SpineCalculus.Pentachoron.Evaluation
import Canon.Lemmas.SpineCalculus.Pentachoron.Orientation
import Canon.Lemmas.SpineCalculus.Dilogarithm.Homogeneous

/-!
# The value on the boundary of the 4-simplex

Some orientation of the 3-sphere makes the tetrahedra `0, 2, 4` the positive ones, and for it the
state sum is `1 / N²` times an `N`-th root of unity, though there are five vertices and ten faces.

## Main results

* `SpineCalculus.Pentachoron.exists_stateSum_eq`: the value from the signs.
* `SpineCalculus.Pentachoron.exists_stateSum_withCharge_eq`: the values for a family of charges.
* `SpineCalculus.Pentachoron.isPositive_iff`: the signs of the five tetrahedra.
-/

noncomputable section

open AlgebraicTopology Set TuraevViro QuantumHyperbolic

namespace SpineCalculus.Pentachoron

open DoubledSphere (S3)

/-- A sign comes out of the root of a bracket. -/
theorem edgeRoot_sign_mul {N : ℕ} (hN : Odd N) {ε : ℂ} (hε : ε = 1 ∨ ε = -1) (b : ℂ) :
    Dilogarithm.edgeRoot N (ε * b) = ε * Dilogarithm.edgeRoot N b := by
  refine Dilogarithm.eq_of_sq_eq_of_pow_eq hN ?_ ?_
  · rw [mul_pow, Dilogarithm.edgeRoot_sq, Dilogarithm.edgeRoot_sq, mul_pow]
    rcases hε with rfl | rfl <;> norm_num
  · rw [Dilogarithm.sign_mul_pow hN hε, Dilogarithm.edgeRoot_pow hN, Dilogarithm.edgeRoot_pow hN]

/-- The roots of the state sum are those of the five labels, up to a factor for each
tetrahedron. -/
theorem exists_numeratorRoot_eq (x₀ : S3) {N : ℕ} (hN : Odd N) (t : Fin 5) :
    ∃ l : ℂ, l ≠ 0 ∧ ∀ j,
      numeratorRoot (dTriangulation x₀) N t j = l * labelRoots N points t j := by
  choose r hr e using fun k => exists_moveVec_cocycle t 0 k
  have hD : (dTriangulation x₀).denominator t ^ (N : ℂ)⁻¹ ≠ 0 :=
    (Complex.cpow_ne_zero_iff).2
      (Or.inl (Finset.prod_ne_zero_iff.2 fun k _ => (dTriangulation x₀).ne_infty t k))
  have hr0 : ∀ k, r k ≠ 0 := fun k => by rcases hr k with h | h <;> simp [h]
  refine ⟨(∏ k, r k) / (dTriangulation x₀).denominator t ^ (N : ℂ)⁻¹,
    div_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => hr0 k) hD, fun j => ?_⟩
  refine (congrFun (Dilogarithm.numeratorRoot_eq_quadRoot_div (dTriangulation x₀) hN t) j).trans ?_
  beta_reduce
  rw [div_mul_eq_mul_div]
  refine congrArg (· / (dTriangulation x₀).denominator t ^ (N : ℂ)⁻¹) ?_
  have hv : (fun k => moveVec ((dTriangulation x₀).z t ((dTriangulation x₀).vertex t 0)
      ((dTriangulation x₀).vertex t k)) ![0, 1]) = fun k =>
      r k • ![points (Fin.succAbove t k) - points (Fin.succAbove t 0), 1] := funext e
  rw [hv]
  have hE : ∀ a b : Fin 4, Dilogarithm.edgeRoot N
      (det2 (r a • ![points (Fin.succAbove t a) - points (Fin.succAbove t 0), 1])
        (r b • ![points (Fin.succAbove t b) - points (Fin.succAbove t 0), 1])) =
      r a * r b * labelRoot N points (Fin.succAbove t a) (Fin.succAbove t b) := fun a b => by
    rw [show det2 _ _ = r a * r b * (points (Fin.succAbove t a) - points (Fin.succAbove t b)) by
      simp [det2]; ring, edgeRoot_sign_mul hN]
    · rfl
    · rcases hr a with h | h <;> rcases hr b with h' | h' <;> simp [h, h']
  simp only [Dilogarithm.quadRoot, hE, labelRoots, Fin.prod_univ_four]
  fin_cases j <;> simp <;> ring

open Classical in
/-- The state sum as a contraction of entries, for a charge with the pairs of `pairCharge k`. -/
theorem stateSum_withCharge_eq (x₀ : S3) (μ : TopManifold.ROrientation ℤ 3 S3)
    {c : Fin 5 → TetEdge → ℤ} (h : IsIntegralCharge tri cycleEdges c) (k : ℤ)
    (hc : ∀ i : Fin 5,
      ((withCharge x₀ c h).chargedTetrahedron μ i).edgeCharge 0 = pairCharge k i 0 ∧
      ((withCharge x₀ c h).chargedTetrahedron μ i).edgeCharge 1 = pairCharge k i 1)
    (N : ℕ) [NeZero N] :
    stateSum (withCharge x₀ c h) N μ = ((N : ℂ) ^ 5)⁻¹ * ∑ σ : Pair → ZMod N,
      ∏ i, entry N (fun i : Fin 5 => ((dTriangulation x₀).chargedTetrahedron μ i).index = 1)
        (fun i => numeratorRoot (dTriangulation x₀) N i) k σ i := by
  have hterm : ∀ (σ : Pair → ZMod N) (i : Fin 5),
      symDilog N ((withCharge x₀ c h).chargedTetrahedron μ i) ((withCharge x₀ c h).roots N μ i)
        (σ ((withCharge x₀ c h).oppositeFace i 3)) (σ ((withCharge x₀ c h).oppositeFace i 1))
        (σ ((withCharge x₀ c h).oppositeFace i 2)) (σ ((withCharge x₀ c h).oppositeFace i 0))
        ((withCharge x₀ c h).turn N μ i) =
      entry N (fun i : Fin 5 => ((dTriangulation x₀).chargedTetrahedron μ i).index = 1)
        (fun i => numeratorRoot (dTriangulation x₀) N i) k σ i := fun σ i => by
    refine (Dilogarithm.symDilog_eq ((withCharge x₀ c h).chargedTetrahedron μ i)
      _ _ _ _ _ _).trans ?_
    rw [(hc i).1, (hc i).2, (withCharge x₀ c h).turn_roots N μ i]
    rfl
  exact congrArg₂ (· * ·) (congrArg (fun n : ℕ => ((N : ℂ) ^ n)⁻¹) card_vertex)
    (Finset.sum_congr (Finset.ext fun σ => ⟨fun _ => Finset.mem_univ (α := Pair → ZMod N) σ,
      fun _ => Finset.mem_univ (α := tri.Face → ZMod N) σ⟩) fun σ _ =>
        Finset.prod_congr (Finset.ext fun i => ⟨fun _ => Finset.mem_univ (α := Fin 5) i,
          fun _ => Finset.mem_univ (α := tri.Tet) i⟩) fun i _ => hterm σ i)

/-- **The state sum of the boundary of the 4-simplex**, for all charges with the pairs of
`pairCharge k`. -/
theorem exists_stateSum_withCharge_eq (x₀ : S3) (μ : TopManifold.ROrientation ℤ 3 S3)
    (hpos : ∀ t, IsPositive (dTriangulation x₀) μ t ↔ t = (0 : Fin 5) ∨ t = (2 : Fin 5) ∨
      t = (4 : Fin 5)) (N : ℕ) [NeZero N] (hN : Odd N) :
    ∃ ξ : ℂ, ξ ^ N = 1 ∧ ∀ (c : Fin 5 → TetEdge → ℤ) (h : IsIntegralCharge tri cycleEdges c)
      (k : ℤ), (∀ i : Fin 5,
        ((withCharge x₀ c h).chargedTetrahedron μ i).edgeCharge 0 = pairCharge k i 0 ∧
        ((withCharge x₀ c h).chargedTetrahedron μ i).edgeCharge 1 = pairCharge k i 1) →
      stateSum (withCharge x₀ c h) N μ =
        Dilogarithm.chi N (-(Dilogarithm.half N * (k : ZMod N) *
          (Dilogarithm.half N * (k : ZMod N)))) * ξ / (N : ℂ) ^ 2 := by
  classical
  let P : Fin 5 → Prop := fun i => ((dTriangulation x₀).chargedTetrahedron μ i).index = 1
  obtain ⟨ξ, hξ, h⟩ := exists_contraction_points (N := N) hN P
    (fun i => ((dTriangulation x₀).index_chargedTetrahedron_eq_one_iff μ i).trans (hpos i))
    injective_points (q := fun i => numeratorRoot (dTriangulation x₀) N i)
    (exists_numeratorRoot_eq x₀ hN)
  refine ⟨ξ, hξ, fun c hc k hk => ?_⟩
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  rw [stateSum_withCharge_eq x₀ μ hc k hk N, h k]
  field_simp

/-- The value with the first charge. -/
theorem exists_stateSum_eq (x₀ : S3) (μ : TopManifold.ROrientation ℤ 3 S3)
    (hpos : ∀ t, IsPositive (dTriangulation x₀) μ t ↔ t = (0 : Fin 5) ∨ t = (2 : Fin 5) ∨
      t = (4 : Fin 5)) (N : ℕ) [NeZero N] (hN : Odd N) :
    ∃ ξ : ℂ, ξ ^ N = 1 ∧ stateSum (dTriangulation x₀) N μ = ξ / (N : ℂ) ^ 2 := by
  obtain ⟨ξ, hξ, h⟩ := exists_stateSum_withCharge_eq x₀ μ hpos N hN
  refine ⟨ξ, hξ, ?_⟩
  have h0 := h charge isIntegralCharge 0 fun i => by fin_cases i <;> exact ⟨rfl, rfl⟩
  rwa [show withCharge x₀ charge isIntegralCharge = dTriangulation x₀ from rfl, Int.cast_zero,
    mul_zero, zero_mul, neg_zero, AddChar.map_zero_eq_one, one_mul] at h0

theorem simplex_dTriangulation (x₀ : S3) (t : Fin 5) :
    (dTriangulation x₀).simplex t = tetSimplex t :=
  ContinuousMap.ext fun x =>
    (point_tri t _).trans (congrArg (toSphere t) (stdSimplex.map_id_apply x))

/-- The even tetrahedra are positive for the orientations that do not agree with the frame at the
south pole, the odd ones for the others. -/
theorem isPositive_iff (x₀ : S3) (μ : TopManifold.ROrientation ℤ 3 S3) (t : Fin 5) :
    IsPositive (dTriangulation x₀) μ t ↔ (Even t.1 ↔ ¬ DoubledSphere.AgreesAtSouth μ) := by
  have key : ∀ s : C(stdSimplex ℝ (Fin 4), S3), s = tetSimplex t →
      (relativeHomology.ofSimplex ℤ univ ({s stdSimplex.barycenter}ᶜ : Set S3) (subset_univ _) 3 s =
          (μ.toFun (s stdSimplex.barycenter)).val ↔
        (Even t.1 ↔ ¬ DoubledSphere.AgreesAtSouth μ)) := by
    rintro s rfl
    exact tetSimplex_eq_iff μ t
  exact key _ (simplex_dTriangulation x₀ t)

end SpineCalculus.Pentachoron

end
