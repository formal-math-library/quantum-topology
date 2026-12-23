import Canon.Lemmas.Links5.Connection.Invariant
import Canon.Lemmas.Links5.Connection.Level

/-!
# The vectors of open strings

An open string `(ρ, η)` consists of a path `ρ` of a system and a path `η` of the graph. For a
connection the path `ρ = ξ m` consists of a path `ξ` in the upper graph and a vertical edge `m`.

## Main definitions

* `Published5.openVector`: the vector of an open string.

## Main results

* `Published5.openVector_eq_sum`, `Published5.openVector_connection`: an open string is a sum of
  longer ones.
* `Published5.toCLM_leftMul_openVector`, `Published5.apply_openVector`: products with strings.
* `Published5.eq_zero_of_inner_openVector`: the open strings span a dense subspace.
-/

open Links5 Published5.PathSystem UniformSpace
open scoped InnerProductSpace Matrix

noncomputable section

namespace Published5

variable {K L : PointedGraph} {R : PathSystem L} {α : Connection K L} {n : ℕ}

/-- The vector of the open string `(ρ, η)`. -/
def openVector {w : L.Vertex} (ρ : R.path n w) (η : L.Path n w) : R.Space :=
  ofLevel R n (Pi.single w (Matrix.single ρ η 1))

/-- An open string is the sum of the open strings that are longer by one edge. -/
theorem openVector_eq_sum {w : L.Vertex} (ρ : R.path n w) (η : L.Path n w) : openVector ρ η =
    ∑ v, ∑ σ : L.Edge w v, ∑ ρ', R.rewrite n v ρ' ⟨w, ρ, σ⟩ •
      openVector (n := n + 1) ρ' (⟨w, η, σ⟩ : L.Path (n + 1) v) := by
  have h1 : ∀ {I J N : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [DecidableEq N]
      (A : Matrix I J ℂ) (j : J) (k : N),
      A * Matrix.single j k (1 : ℂ) = ∑ i, A i j • Matrix.single i k (1 : ℂ) := fun A j k => by
    ext i l
    by_cases hl : l = k
    · subst hl
      simp [Matrix.sum_apply, Matrix.single_apply]
    · simp [Matrix.sum_apply, hl, Ne.symm hl]
  simp only [openVector, ← map_smul, ← map_sum]
  rw [← ofLevel_succ]
  refine congrArg _ (funext fun u => ?_)
  rw [amplify_single, Matrix.mul_sum, Finset.sum_apply,
    Finset.sum_eq_single_of_mem u (Finset.mem_univ u) fun v _ hv => ?_, Finset.sum_apply]
  · refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_eq_same]
    exact h1 _ _ _
  · simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_eq_of_ne hv.symm, smul_zero,
      Finset.sum_const_zero]

/-- For a connection the coefficients are the numbers of the cells. -/
theorem openVector_connection {x : K.Vertex} {z : L.Vertex} (ξ : K.Path n x) (m : α.Edge x z)
    (η : L.Path n z) : openVector (R := α.paths) ⟨x, ξ, m⟩ η =
      ∑ w, ∑ l : L.Edge z w, ∑ y, ∑ k : K.Edge x y, ∑ m' : α.Edge y w, α.val k m m' l •
        openVector (R := α.paths) (n := n + 1) ⟨y, ⟨x, ξ, k⟩, m'⟩ ⟨z, η, l⟩ := by
  refine (openVector_eq_sum _ η).trans (Finset.sum_congr rfl fun w _ =>
    Finset.sum_congr rfl fun l _ => ?_)
  refine (Fintype.sum_sigma _).trans (Finset.sum_congr rfl fun y _ =>
    (Fintype.sum_prod_type _).trans ?_)
  refine (Fintype.sum_sigma (ι := K.Vertex) (α := fun v => K.Path n v × K.Edge v y) _).trans ?_
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ x) fun v _ hv => ?_]
  · refine (Fintype.sum_prod_type _).trans ?_
    rw [Finset.sum_eq_single_of_mem ξ (Finset.mem_univ ξ) fun p _ hp => ?_]
    · exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m' _ =>
        congrArg (· • _) ((exchange_apply w x ξ ξ k m' m l).trans (if_pos rfl))
    · exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun m' _ =>
        (congrArg (· • _) ((exchange_apply w x p ξ k m' m l).trans (if_neg hp))).trans
        (zero_smul ℂ _)
  · exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun m' _ =>
      (congrArg (· • _) (exchange_apply_of_ne w hv p.1 ξ p.2 m' m l)).trans (zero_smul ℂ _)

/-- The product of a string and an open string. -/
theorem toCLM_leftMul_openVector {a : K.Strings}
    (ha : ∀ i ≥ n, a.1 (i + 1) = amplify K.Edge (a.1 i))
    {x : K.Vertex} {z : L.Vertex} (ξ : K.Path n x) (m : α.Edge x z) (η : L.Path n z) :
    toCLM (α.leftMul a) (openVector (R := α.paths) ⟨x, ξ, m⟩ η) =
      ∑ σ, a.1 n x σ ξ • openVector (R := α.paths) ⟨x, σ, m⟩ η := by
  refine (toCLM_ofLevel (T := α.leftMul a) (fun i hi w => ?_) _).trans ?_
  · exact (congrArg (fun b : ∀ v, Matrix (K.Path (i + 1) v) (K.Path (i + 1) v) ℂ =>
      amplify α.Edge b w * α.paths.rewrite i w) (ha i hi)).trans
      (amplify_amplify_mul_exchange (a.1 i) w)
  · simp only [openVector, ← map_smul, ← map_sum]
    refine congrArg _ (funext fun w => ?_)
    obtain rfl | hw := eq_or_ne w z
    · ext ⟨v, σ, e⟩ θ
      refine (amplify_mul_apply (a.1 n) w _ v σ e θ).trans ?_
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_eq_same, Matrix.sum_apply,
        Matrix.smul_apply, Matrix.single_apply]
      obtain rfl | hv := eq_or_ne v x
      · simp [ite_and]
      · simp [hv.symm]
    · simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_eq_of_ne hw, Matrix.mul_zero, smul_zero,
        Finset.sum_const_zero]

/-- The product of an open string and a string. -/
theorem apply_openVector {b : L.Strings} (hb : ∀ i ≥ n, b.1 (i + 1) = amplify L.Edge (b.1 i))
    {f : R.Space →L[ℂ] R.Space} (hf : ∀ x, f (vector x) = vector (comp x b)) {w : L.Vertex}
    (ρ : R.path n w) (η : L.Path n w) : f (openVector ρ η) = ∑ θ, b.1 n w η θ • openVector ρ θ := by
  have h : StartsAt n b := fun i hi w => (Matrix.mul_one _).trans
    ((congrFun (hb i hi) w).trans (Matrix.one_mul _).symm)
  obtain ⟨X, h1, hX⟩ := exists_intertwiner (R := R) n (Pi.single w (Matrix.single ρ η 1))
  rw [openVector, ← h1, ofLevel_eq_vector hX, hf, ← ofLevel_eq_vector (StartsAt.comp hX h)]
  simp only [openVector, ← map_smul, ← map_sum]
  refine congrArg _ (funext fun v => ?_)
  refine (congrArg (fun Y => Y v * b.1 n v) h1).trans ?_
  obtain rfl | hv := eq_or_ne v w
  · ext σ θ
    simp [Matrix.mul_apply, Matrix.single_apply, Matrix.sum_apply, ite_and]
  · simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_eq_of_ne hv, Matrix.zero_mul, smul_zero,
      Finset.sum_const_zero]

/-- The open strings span a dense subspace. -/
theorem eq_zero_of_inner_openVector {u : R.Space}
    (h : ∀ (n : ℕ) (w : L.Vertex) (ρ : R.path n w) (η : L.Path n w), ⟪openVector ρ η, u⟫_ℂ = 0) :
    u = 0 := by
  refine (dense_range_vector R).eq_zero_of_inner_right ℂ ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨n, hn⟩ := (eventually_startsAt x).exists
  rw [← ofLevel_eq_vector hn, eq_sum_single (x.1 n)]
  simp only [map_sum, map_smul, sum_inner, inner_smul_left]
  exact Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun ρ _ => Finset.sum_eq_zero fun η _ =>
    mul_eq_zero_of_right _ (h n w ρ η)

end Published5
