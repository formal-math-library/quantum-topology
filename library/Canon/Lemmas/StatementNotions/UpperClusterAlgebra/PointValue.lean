/-
Values of rational functions at a point.
-/
import Canon.Cluster.SemifieldClusterComplex
import Canon.Lemmas.Cluster.SemifieldGroupRing

/-!
# Values at a point

The field of a seed is the field of rational functions in its cluster, so its elements have values
at points. Elements of the cluster algebra have integral values at a point where all cluster
variables have.

## Main definition

* `StatementNotions.HasPointValue S c z r`: the element `z` has the value `r` where the cluster of `S`
  has the values `c`.
-/

noncomputable section

namespace StatementNotions

open Cluster ClusterAlgebra MvPolynomial

variable {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F]
  [Algebra (MonoidAlgebra ℤ P) F] {ι : Type*}

/-- The value of a polynomial at the point `c`, with every element of `P` set equal to `1`. -/
def pointEval (P : Type*) [CoefficientSemifield P] (c : ι → ℚ) :
    MvPolynomial ι (MonoidAlgebra ℤ P) →+* ℚ :=
  eval₂Hom ((Int.castRingHom ℚ).comp (MonoidAlgebra.lift ℤ ℤ P (1 : P →* ℤ)).toRingHom) c

/-- The element `z` is a quotient of polynomials in the cluster of `S`, with denominator not zero
at `c`, and has the value `r` there. -/
def HasPointValue (S : SemifieldSeed P F ι) (c : ι → ℚ) (z : F) (r : ℚ) : Prop :=
  ∃ a b : MvPolynomial ι (MonoidAlgebra ℤ P),
    z * aeval S.x b = aeval S.x a ∧ pointEval P c b ≠ 0 ∧ r * pointEval P c b = pointEval P c a

namespace HasPointValue

variable {S : SemifieldSeed P F ι} {c : ι → ℚ} {z w : F} {r s : ℚ}

/-- The value at a point is unique. -/
theorem unique (hr : HasPointValue S c z r) (hs : HasPointValue S c z s) : r = s := by
  obtain ⟨a, b, hz, hb, hr⟩ := hr
  obtain ⟨a', b', hz', hb', hs⟩ := hs
  have h : a * b' = a' * b := S.algebraicIndependent (by
    change aeval S.x (a * b') = aeval S.x (a' * b)
    rw [map_mul, map_mul, ← hz, ← hz']
    ring)
  have := congrArg (pointEval P c) h
  rw [map_mul, map_mul, ← hr, ← hs] at this
  exact mul_right_cancel₀ (mul_ne_zero hb hb') (by linarith)

/-- The cluster variables have the coordinates of the point as values. -/
theorem x (S : SemifieldSeed P F ι) (c : ι → ℚ) (i : ι) : HasPointValue S c (S.x i) (c i) :=
  ⟨X i, 1, by simp, by simp, by simp [pointEval]⟩

/-- The elements of the group ring have integral values. -/
theorem coefficient (S : SemifieldSeed P F ι) (c : ι → ℚ) (a : MonoidAlgebra ℤ P) :
    ∃ n : ℤ, HasPointValue S c (algebraMap _ F a) n :=
  ⟨MonoidAlgebra.lift ℤ ℤ P (1 : P →* ℤ) a, C a, 1, by simp, by simp, by simp [pointEval]⟩

/-- Values of sums. -/
theorem add (hz : HasPointValue S c z r) (hw : HasPointValue S c w s) :
    HasPointValue S c (z + w) (r + s) := by
  obtain ⟨a, b, hz, hb, hr⟩ := hz
  obtain ⟨a', b', hw, hb', hs⟩ := hw
  refine ⟨a * b' + a' * b, b * b', ?_, ?_, ?_⟩
  · simp only [map_mul, map_add, ← hz, ← hw]
    ring
  · simpa only [map_mul] using mul_ne_zero hb hb'
  · simp only [map_mul, map_add, ← hr, ← hs]
    ring

/-- Values of products. -/
theorem mul (hz : HasPointValue S c z r) (hw : HasPointValue S c w s) :
    HasPointValue S c (z * w) (r * s) := by
  obtain ⟨a, b, hz, hb, hr⟩ := hz
  obtain ⟨a', b', hw, hb', hs⟩ := hw
  refine ⟨a * a', b * b', ?_, ?_, ?_⟩
  · simp only [map_mul, ← hz, ← hw]
    ring
  · simpa only [map_mul] using mul_ne_zero hb hb'
  · simp only [map_mul, ← hr, ← hs]
    ring

/-- An element with a nonzero value has an inverse with the inverse value. -/
theorem inv (hz : HasPointValue S c z r) (hr : r ≠ 0) : HasPointValue S c z⁻¹ r⁻¹ := by
  obtain ⟨a, b, hz, hb, hra⟩ := hz
  have ha : pointEval P c a ≠ 0 := hra ▸ mul_ne_zero hr hb
  have ha' : aeval S.x a ≠ 0 := fun h => ha (by
    rw [S.algebraicIndependent (h.trans (map_zero (aeval S.x)).symm), map_zero])
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact ha' (by rw [← hz, zero_mul])
  refine ⟨b, a, ?_, ha, ?_⟩
  · rw [← hz, inv_mul_cancel_left₀ hz0]
  · rw [← hra, inv_mul_cancel_left₀ hr]

/-- Values of quotients. -/
theorem div (hz : HasPointValue S c z r) (hw : HasPointValue S c w s) (hs : s ≠ 0) :
    HasPointValue S c (z / w) (r / s) := by
  simpa only [div_eq_mul_inv] using hz.mul (hw.inv hs)

/-- If all cluster variables have integral values at a point, then so has every element of the
cluster algebra. -/
theorem of_mem_clusterAlgebra [Fintype ι] [DecidableEq ι]
    (h : ∀ z ∈ S.clusterVariables, ∃ n : ℤ, HasPointValue S c z n) (hz : z ∈ S.clusterAlgebra) :
    ∃ n : ℤ, HasPointValue S c z n := by
  induction hz using Algebra.adjoin_induction with
  | mem z hz => exact h z hz
  | algebraMap a => exact coefficient S c a
  | add z w _ _ hz hw =>
    obtain ⟨n, hn⟩ := hz
    obtain ⟨m, hm⟩ := hw
    exact ⟨n + m, by simpa using hn.add hm⟩
  | mul z w _ _ hz hw =>
    obtain ⟨n, hn⟩ := hz
    obtain ⟨m, hm⟩ := hw
    exact ⟨n * m, by simpa using hn.mul hm⟩

/-- A Laurent polynomial in the cluster has a value where no variable is zero. -/
theorem exists_of_mem_laurentRing (hc : ∀ i, c i ≠ 0) (hz : z ∈ S.laurentRing) :
    ∃ r, HasPointValue S c z r := by
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨_, x S c i⟩
    · exact ⟨_, (x S c i).inv (hc i)⟩
  | algebraMap a => exact (coefficient S c a).elim fun _ h => ⟨_, h⟩
  | add z w _ _ hz hw =>
    obtain ⟨r, hr⟩ := hz
    obtain ⟨s, hs⟩ := hw
    exact ⟨_, hr.add hs⟩
  | mul z w _ _ hz hw =>
    obtain ⟨r, hr⟩ := hz
    obtain ⟨s, hs⟩ := hw
    exact ⟨_, hr.mul hs⟩

/-- A Laurent polynomial in the cluster has an integral value where all its variables are `1`. -/
theorem of_mem_laurentRing (hz : z ∈ S.laurentRing) :
    ∃ n : ℤ, HasPointValue S (fun _ => 1) z n := by
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨1, by simpa using x S (fun _ => 1) i⟩
    · exact ⟨1, by simpa using (x S (fun _ => 1) i).inv one_ne_zero⟩
  | algebraMap a => exact coefficient S _ a
  | add z w _ _ hz hw =>
    obtain ⟨n, hn⟩ := hz
    obtain ⟨m, hm⟩ := hw
    exact ⟨n + m, by simpa using hn.add hm⟩
  | mul z w _ _ hz hw =>
    obtain ⟨n, hn⟩ := hz
    obtain ⟨m, hm⟩ := hw
    exact ⟨n * m, by simpa using hn.mul hm⟩

end HasPointValue

end StatementNotions
