/-
Diagonal projections and commutation of local matrices on a region.
-/
import Canon.Lemmas.TopologicalFour.LTwoSignature.Local

/-!
# Commutation on a region

`SignCommOn p U ε T M` says that `T M = ε M T` on the rows sitting in `U`.  For local matrices
the signs multiply under products, the region shrinking by the radii.

## Main definitions

* `TopologicalFour.LTwo.nbhd`: the points within a given distance of a set.
* `TopologicalFour.LTwo.SignCommOn`: commutation up to a sign on a region.
-/

open Matrix

namespace TopologicalFour.LTwo

variable {X : Type*} [PseudoMetricSpace X]

/-- The points within distance `s` of the set `C`. -/
def nbhd (C : Set X) (s : ℝ) : Set X := {y | ∃ z ∈ C, dist y z ≤ s}

/-- A set lies in each of its neighbourhoods. -/
theorem subset_nbhd (C : Set X) {s : ℝ} (hs : 0 ≤ s) : C ⊆ nbhd C s :=
  fun y hy => ⟨y, hy, (dist_self y).symm ▸ hs⟩

/-- Neighbourhoods grow with the radius. -/
theorem nbhd_mono (C : Set X) {s t : ℝ} (h : s ≤ t) : nbhd C s ⊆ nbhd C t :=
  fun _ ⟨z, hz, hd⟩ => ⟨z, hz, hd.trans h⟩

/-- A point near a point near `C` is near `C`. -/
theorem mem_nbhd_of_dist {C : Set X} {s r : ℝ} {x y : X} (hx : x ∈ nbhd C s)
    (h : dist x y ≤ r) : y ∈ nbhd C (s + r) := by
  obtain ⟨z, hz, hd⟩ := hx
  refine ⟨z, hz, (dist_triangle y x z).trans ?_⟩
  rw [dist_comm y x]
  linarith

variable {R : Type*} [Ring R] {I J : Type} [Fintype J] [DecidableEq J]
  {p : J → X}

omit [PseudoMetricSpace X] in
/-- Products of diagonal projections. -/
theorem locus_mul_locus (U V : Set X) :
    (locus p U * locus p V : Matrix J J R) = locus p (U ∩ V) := by
  classical
  rw [locus, locus, locus, diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases h : p i ∈ U <;> by_cases h' : p i ∈ V <;> simp [h, h']

omit [PseudoMetricSpace X] [Fintype J] in
/-- The projection on all points is the identity. -/
theorem locus_univ : (locus p Set.univ : Matrix J J R) = 1 := by
  simp [locus]

omit [PseudoMetricSpace X] [Fintype J] in
/-- Diagonal projections are self-adjoint. -/
theorem conjTranspose_locus [StarRing R] (U : Set X) :
    (locus p U : Matrix J J R)ᴴ = locus p U := by
  classical
  rw [locus, diagonal_conjTranspose]
  congr 1
  funext i
  by_cases h : p i ∈ U <;> simp [Pi.star_apply, h]

/-- On the rows in `U` a local matrix only sees the columns near `U`. -/
theorem IsLocal.locus_mul_eq {r : ℝ} {M : Matrix J J R} (hM : IsLocal p p r M) {U V : Set X}
    (h : ∀ x ∈ U, ∀ y, dist x y ≤ r → y ∈ V) :
    locus p U * M = locus p U * M * locus p V := by
  classical
  ext i j
  by_cases hi : p i ∈ U
  · by_cases hj : p j ∈ V
    · simp [locus, hi, hj]
    · have : M i j = 0 := by
        by_contra hne
        exact hj (h _ hi _ (hM i j hne))
      simp [locus, this]
  · simp [locus, hi]

omit [PseudoMetricSpace X] in
/-- A matrix that is diagonal in the positions commutes with the projections. -/
theorem commute_locus {T : Matrix J J R} (hT : ∀ i j, T i j ≠ 0 → p i = p j) (U : Set X) :
    Commute (locus p U) T := by
  classical
  ext i j
  by_cases h : T i j = 0
  · simp [locus, h]
  · have hij := hT i j h
    by_cases hi : p i ∈ U
    · simp [locus, hi, hij ▸ hi]
    · simp [locus, hi, hij ▸ hi]

/-- On the rows in `U`: `T M = ε M T`. -/
def SignCommOn (p : J → X) (U : Set X) (ε : ℤ) (T M : Matrix J J R) : Prop :=
  locus p U * (T * M) = ε • (locus p U * (M * T))

namespace SignCommOn

variable {U V : Set X} {ε δ : ℤ} {T M N : Matrix J J R}

omit [PseudoMetricSpace X] in
/-- Smaller regions inherit commutation. -/
theorem mono (h : SignCommOn p U ε T M) (hVU : V ⊆ U) : SignCommOn p V ε T M := by
  have hV : (locus p V : Matrix J J R) = locus p V * locus p U := by
    rw [locus_mul_locus, Set.inter_eq_left.2 hVU]
  rw [SignCommOn, hV, mul_assoc, h, mul_smul_comm, ← mul_assoc (locus p V)]

omit [PseudoMetricSpace X] in
/-- Commutation is closed under sums. -/
theorem add (h : SignCommOn p U ε T M) (h' : SignCommOn p U ε T N) :
    SignCommOn p U ε T (M + N) := by
  simp only [SignCommOn, mul_add, add_mul, smul_add, show _ = _ from h, show _ = _ from h']

omit [PseudoMetricSpace X] in
/-- Commutation is closed under differences. -/
theorem sub (h : SignCommOn p U ε T M) (h' : SignCommOn p U ε T N) :
    SignCommOn p U ε T (M - N) := by
  simp only [SignCommOn, mul_sub, sub_mul, smul_sub, show _ = _ from h, show _ = _ from h']

omit [PseudoMetricSpace X] in
/-- Commutation is closed under rational multiples. -/
theorem smul [Algebra ℚ R] (h : SignCommOn p U ε T M) (c : ℚ) :
    SignCommOn p U ε T (c • M) := by
  simp only [SignCommOn, mul_smul_comm, smul_mul_assoc, show _ = _ from h]
  rw [smul_comm]

omit [PseudoMetricSpace X] in
/-- A matrix commuting with `T` commutes on every region. -/
theorem of_commute (h : Commute T M) : SignCommOn p U 1 T M := by
  rw [SignCommOn, one_smul, h.eq]

omit [PseudoMetricSpace X] in
/-- The sign may be rewritten. -/
theorem sign (h : SignCommOn p U ε T M) (hεδ : ε = δ) : SignCommOn p U δ T M := hεδ ▸ h

/-- The signs multiply under products of local matrices. -/
theorem mul {r : ℝ} (hM : IsLocal p p r M) (hUV : ∀ x ∈ U, ∀ y, dist x y ≤ r → y ∈ V)
    (h : SignCommOn p U ε T M) (h' : SignCommOn p V δ T N) :
    SignCommOn p U (ε * δ) T (M * N) := by
  have hU := hM.locus_mul_eq hUV
  calc locus p U * (T * (M * N)) = (locus p U * (T * M)) * N := by simp only [mul_assoc]
    _ = ε • (locus p U * M * (T * N)) := by rw [h, smul_mul_assoc]; simp only [mul_assoc]
    _ = ε • (locus p U * M * (locus p V * (T * N))) := by
      rw [← mul_assoc (locus p U * M) (locus p V), ← hU]
    _ = (ε * δ) • (locus p U * (M * N * T)) := by
      rw [h', mul_smul_comm, smul_smul, ← mul_assoc (locus p U * M) (locus p V), ← hU]
      simp only [mul_assoc]

/-- The signs multiply, on neighbourhoods of a set. -/
theorem mul_nbhd {C : Set X} {s t r : ℝ} (hM : IsLocal p p r M) (hst : s + r ≤ t)
    (h : SignCommOn p (nbhd C s) ε T M) (h' : SignCommOn p (nbhd C t) δ T N) :
    SignCommOn p (nbhd C s) (ε * δ) T (M * N) :=
  h.mul hM (fun _ hx _ hd => nbhd_mono C hst (mem_nbhd_of_dist hx hd)) h'

end SignCommOn

end TopologicalFour.LTwo
