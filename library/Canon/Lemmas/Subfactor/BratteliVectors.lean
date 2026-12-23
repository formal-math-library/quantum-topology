import Canon.Subfactor.BratteliDiagram
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.SimpleModule.IsAlgClosed

/-!
# The dimension vectors of a Bratteli diagram

If the simple summands of two consecutive levels of a tower are matrix algebras of sizes `a x` and
`b y`, the inclusion matrix sends the first vector of sizes to the second: `b y` is the sum of the
`a x` weighted by the numbers of edges.  A minimal idempotent of the summand of `x` becomes in the
summand of `y` an idempotent whose trace is that number of edges, and the traces add up.

## Main results

* `Matrix.finrank_span_corner`: the corner cut out by an idempotent matrix has dimension the
  square of its trace.
* `Subfactor.size_eq_sum`: the sizes of the summands of two nested algebras.
* `Subfactor.IsBratteliDiagram.exists_dimension_vectors`: the recursion of the sizes.
-/

open Module Matrix

namespace Matrix

variable {ι : Type*} [Fintype ι]

/-- The trace of an idempotent complex matrix is a natural number. -/
theorem exists_natCast_eq_trace (P : Matrix ι ι ℂ) (hP : P * P = P) :
    ∃ m : ℕ, P.trace = (m : ℂ) := by
  classical
  have h : LinearMap.IsProj (LinearMap.range (Matrix.toLin' P)) (Matrix.toLin' P) :=
    ⟨fun x => LinearMap.mem_range_self _ x, fun x hx => by
      obtain ⟨y, rfl⟩ := hx
      rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, hP]⟩
  exact ⟨_, by rw [← Matrix.trace_toLin'_eq, h.trace]⟩

/-- The space `P M P` cut out of the matrices by an idempotent `P` has dimension `(tr P) ^ 2`. -/
theorem finrank_span_corner (P : Matrix ι ι ℂ) (hP : P * P = P) :
    (finrank ℂ (Submodule.span ℂ (Set.range fun X => P * X * P)) : ℂ) = P.trace ^ 2 := by
  classical
  let L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
    (LinearMap.mulLeft ℂ P).comp (LinearMap.mulRight ℂ P)
  have hL : ∀ X, L X = P * X * P := fun X => by simp [L, mul_assoc]
  have hspan : Submodule.span ℂ (Set.range fun X => P * X * P) = LinearMap.range L := by
    rw [← Submodule.span_eq (LinearMap.range L), LinearMap.coe_range]
    congr 1
    exact Set.range_eq_iff _ _ |>.2
      ⟨fun X => ⟨X, hL X⟩, fun _ ⟨X, h⟩ => ⟨X, (hL X).symm.trans h⟩⟩
  have h : LinearMap.IsProj (LinearMap.range L) L :=
    ⟨fun x => LinearMap.mem_range_self _ x, fun x hx => by
      obtain ⟨y, rfl⟩ := hx
      simp only [hL, mul_assoc, hP]
      simp only [← mul_assoc, hP]⟩
  rw [hspan, ← h.trace, LinearMap.trace_eq_matrix_trace ℂ (Matrix.stdBasis ℂ ι ι),
    Matrix.trace, Matrix.trace, pow_two, Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [LinearMap.toMatrix_apply, hL, Matrix.mul_apply, Matrix.stdBasis, Pi.single_apply,
    ite_apply, Finset.sum_ite_eq']

end Matrix

namespace Subfactor

variable {B : Type*} [Ring B] [Algebra ℂ B]

section Units

variable {A : Subalgebra ℂ B} {k : ℕ} {d : Fin k → ℕ}
  (E : A ≃ₐ[ℂ] Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ)

/-- The unit of the `i`-th matrix summand. -/
noncomputable def summandUnit (i : Fin k) : B :=
  (E.symm (Pi.single i 1) : A)

/-- The idempotent at the diagonal place `r` of the `i`-th matrix summand. -/
noncomputable def diagonalUnit (i : Fin k) (r : Fin (d i)) : B :=
  (E.symm (Pi.single i (Matrix.single r r 1)) : A)

/-- A central element of a product of matrix algebras is a scalar in each summand. -/
theorem exists_scalar_of_central {z : Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ}
    (hz : ∀ w, z * w = w * z) (i : Fin k) : ∃ c : ℂ, z i = Matrix.scalar _ c := by
  obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_of_commute_single (M := z i) fun a b _ => by
    have h := congrFun (hz (Pi.single i (Matrix.single a b 1))) i
    simpa [Commute, SemiconjBy] using h.symm
  exact ⟨c, hc.symm⟩

/-- The units of the summands are central, and are primitive. -/
theorem isPrimitiveCentralIdempotent_summandUnit [∀ i, NeZero (d i)] (i : Fin k) :
    IsPrimitiveCentralIdempotent A (summandUnit E i) := by
  have hcent : ∀ w : Π j, Matrix (Fin (d j)) (Fin (d j)) ℂ,
      Pi.single i (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) * w = w * Pi.single i 1 := fun w => by
    funext j
    rcases eq_or_ne j i with rfl | h
    · simp
    · simp [Pi.single_eq_of_ne h]
  refine ⟨SetLike.coe_mem _, fun h => ?_, ?_, fun a ha => ?_, fun q hq hqq hqc => ?_⟩
  · have h' : E.symm (Pi.single i 1) = 0 := Subtype.ext h
    simpa using congrFun (E.symm.injective (h'.trans (map_zero _).symm)) i
  · rw [summandUnit, ← Subalgebra.coe_mul, ← map_mul, hcent, ← Pi.single_mul, one_mul]
  · have := congrArg Subtype.val (congrArg E.symm (hcent (E ⟨a, ha⟩)))
    simpa [summandUnit] using this
  · have hz : ∀ w, E ⟨q, hq⟩ * w = w * E ⟨q, hq⟩ := fun w => E.symm.injective <| by
      simpa using Subtype.ext (hqc _ (E.symm w).2)
    obtain ⟨c, hc⟩ := exists_scalar_of_central hz i
    have hcc : c * c = c := by
      have h := congrFun (congrArg E (Subtype.ext hqq : (⟨q, hq⟩ * ⟨q, hq⟩ : A) = ⟨q, hq⟩)) i
      rw [map_mul, Pi.mul_apply, hc, ← map_mul] at h
      exact Matrix.scalar_inj.1 h
    have hmul : q * summandUnit E i =
        (E.symm (Pi.single i (Matrix.scalar _ c)) : A) := by
      rw [summandUnit]
      change ((⟨q, hq⟩ * E.symm (Pi.single i 1) : A) : B) = _
      congr 1
      apply E.injective
      rw [map_mul, E.apply_symm_apply, E.apply_symm_apply]
      funext j
      rcases eq_or_ne j i with rfl | h
      · simp [hc]
      · simp [Pi.single_eq_of_ne h]
    rcases IsIdempotentElem.iff_eq_zero_or_one.1 hcc with rfl | rfl
    · left; rw [hmul]; simp
    · right; rw [hmul]; simp [summandUnit]

/-- The units of the factors of a product of matrix algebras add up to one. -/
theorem sum_single_one :
    ∑ i, (Pi.single i 1 : Π j, Matrix (Fin (d j)) (Fin (d j)) ℂ) = 1 := by
  funext j
  simp

/-- Every primitive central idempotent is the unit of one of the summands. -/
theorem exists_summandUnit_eq [∀ i, NeZero (d i)] {c : B}
    (hc : IsPrimitiveCentralIdempotent A c) : ∃ i, summandUnit E i = c := by
  obtain ⟨hmem, hne, hcc, hcent, hmin⟩ := hc
  by_contra hno
  push Not at hno
  have hz : ∀ i, c * summandUnit E i = 0 := fun i => by
    obtain ⟨hu, -, huu, huc, humin⟩ := isPrimitiveCentralIdempotent_summandUnit E i
    rcases hmin _ hu huu huc with h | h
    · rw [hcent _ hu]; exact h
    rcases humin c hmem hcc hcent with h' | h'
    · exact h'
    · exact absurd (h'.symm.trans ((hcent _ hu).trans h)) (hno i)
  apply hne
  have hsum : ∑ i, summandUnit E i = 1 := by
    simp only [summandUnit]
    rw [← AddSubmonoidClass.coe_finsetSum, ← map_sum, sum_single_one, map_one]
    rfl
  rw [← mul_one c, ← hsum, Finset.mul_sum, Finset.sum_eq_zero fun i _ => hz i]

/-- The units of different summands differ. -/
theorem summandUnit_injective [∀ i, NeZero (d i)] : Function.Injective (summandUnit E) :=
  fun i j h => by
    by_contra hne
    have h' := congrFun (E.symm.injective (Subtype.ext h)) i
    simp [Pi.single_eq_of_ne hne] at h'

/-- The diagonal idempotents are minimal, each under the unit of its summand. -/
theorem isMinimalIdempotent_diagonalUnit (i : Fin k) (r : Fin (d i)) :
    IsMinimalIdempotent A (diagonalUnit E i r) ∧
      diagonalUnit E i r * summandUnit E i = diagonalUnit E i r := by
  refine ⟨⟨SetLike.coe_mem _, fun h => ?_, ?_, fun a ha => ⟨E ⟨a, ha⟩ i r r, ?_⟩⟩, ?_⟩
  · have h' : E.symm (Pi.single i (Matrix.single r r 1)) = 0 := Subtype.ext h
    have := congrFun (congrFun (congrFun (E.symm.injective (h'.trans (map_zero _).symm)) i) r) r
    simp at this
  · simp [diagonalUnit, ← Subalgebra.coe_mul, ← map_mul, ← Pi.single_mul]
  · change ((E.symm (Pi.single i _) * ⟨a, ha⟩ * E.symm (Pi.single i _) : A) : B) =
      ((E ⟨a, ha⟩ i r r • E.symm (Pi.single i _) : A) : B)
    congr 1
    apply E.injective
    simp only [map_mul, map_smul, E.apply_symm_apply]
    funext j
    rcases eq_or_ne j i with rfl | h
    · simp [Matrix.single_mul_mul_single, Matrix.smul_single]
    · simp [Pi.single_eq_of_ne h]
  · simp [diagonalUnit, summandUnit, ← Subalgebra.coe_mul, ← map_mul, ← Pi.single_mul]

/-- The diagonal idempotents add up to one. -/
theorem sum_diagonalUnit : ∑ i, ∑ r, diagonalUnit E i r = 1 := by
  have h : ∀ i, ∑ r, (Pi.single i (Matrix.single r r 1) :
      Π j, Matrix (Fin (d j)) (Fin (d j)) ℂ) = Pi.single i 1 := fun i => by
    rw [← Matrix.sum_single_one]
    exact (map_sum (AddMonoidHom.single (fun j => Matrix (Fin (d j)) (Fin (d j)) ℂ) i) _ _).symm
  simp only [diagonalUnit, ← AddSubmonoidClass.coe_finsetSum, ← map_sum, h, sum_single_one,
    map_one]
  rfl

/-- The dimension is the sum of the squares of the sizes of the summands. -/
theorem finrank_eq_sum_sq (E : A ≃ₐ[ℂ] Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    finrank ℂ A = ∑ i, d i ^ 2 := by
  rw [E.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
  simp [Module.finrank_matrix, pow_two]

/-- The corner that an idempotent `e` of a product of matrix algebras cuts out of the `i`-th summand
has dimension the square of the trace of `e` in that summand. -/
theorem finrank_span_corner_summandUnit (i : Fin k) {e : B} (he : e ∈ A) (hee : e * e = e) :
    (finrank ℂ (Submodule.span ℂ
      ((fun c => e * summandUnit E i * c * (summandUnit E i * e)) '' (A : Set B))) : ℂ) =
      (E ⟨e, he⟩ i).trace ^ 2 := by
  set P : Matrix (Fin (d i)) (Fin (d i)) ℂ := E ⟨e, he⟩ i with hPdef
  have hP : P * P = P := by
    rw [hPdef, ← Pi.mul_apply, ← map_mul]
    exact congrFun (congrArg E (Subtype.ext hee)) i
  have key : ∀ c : A, e * summandUnit E i * c * (summandUnit E i * e) =
      (E.symm (Pi.single i (P * E c i * P)) : A) := fun c => by
    change ((⟨e, he⟩ * E.symm (Pi.single i 1) * c * (E.symm (Pi.single i 1) * ⟨e, he⟩) : A) : B) = _
    congr 1
    apply E.injective
    simp only [map_mul, E.apply_symm_apply]
    funext j
    rcases eq_or_ne j i with rfl | h
    · simp [P, mul_assoc]
    · simp [Pi.single_eq_of_ne h]
  let inj : Matrix (Fin (d i)) (Fin (d i)) ℂ →ₗ[ℂ] B :=
    A.val.toLinearMap.comp (E.symm.toLinearMap.comp
      (LinearMap.single ℂ (fun j => Matrix (Fin (d j)) (Fin (d j)) ℂ) i))
  have hinj : Function.Injective inj := Subtype.val_injective.comp
    (E.symm.injective.comp
      (Pi.single_injective (M := fun j => Matrix (Fin (d j)) (Fin (d j)) ℂ) i))
  have hset : (fun c => e * summandUnit E i * c * (summandUnit E i * e)) '' (A : Set B) =
      inj '' Set.range fun X => P * X * P := by
    ext z
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨_, ⟨E ⟨c, hc⟩ i, rfl⟩, (key ⟨c, hc⟩).symm⟩
    · rintro ⟨_, ⟨X, rfl⟩, rfl⟩
      refine ⟨_, (E.symm (Pi.single i X)).2, (key _).trans ?_⟩
      simp [inj]
  rw [hset, ← Submodule.map_span, ← (Submodule.equivMapOfInjective inj hinj _).finrank_eq,
    Matrix.finrank_span_corner _ hP]

/-- Let `A ⊆ A'` be products of matrix algebras of sizes `a i` and `b j`.  If the `i`-th summand of
`A` occurs `m i j` times in the `j`-th summand of `A'`, then `b j` is the sum of the numbers
`a i * m i j`. -/
theorem size_eq_sum {A' : Subalgebra ℂ B} (hle : A ≤ A') {l : ℕ} {b : Fin l → ℕ}
    (F : A' ≃ₐ[ℂ] Π j, Matrix (Fin (b j)) (Fin (b j)) ℂ) {m : Fin k → Fin l → ℕ}
    (hm : ∀ i j e, IsMinimalIdempotent A e → e * summandUnit E i = e →
      finrank ℂ (Submodule.span ℂ
        ((fun c => e * summandUnit F j * c * (summandUnit F j * e)) '' (A' : Set B))) =
          m i j ^ 2) (j : Fin l) : b j = ∑ i, d i * m i j := by
  have htr : ∀ i r, (F ⟨diagonalUnit E i r, hle (SetLike.coe_mem _)⟩ j).trace = (m i j : ℂ) :=
    fun i r => by
      obtain ⟨he, heu⟩ := isMinimalIdempotent_diagonalUnit E i r
      have h := finrank_span_corner_summandUnit F j (hle he.1) he.2.2.1
      obtain ⟨t, ht⟩ := Matrix.exists_natCast_eq_trace (F ⟨_, hle he.1⟩ j) (by
        rw [← Pi.mul_apply, ← map_mul]
        exact congrFun (congrArg F (Subtype.ext he.2.2.1)) j)
      rw [hm i j _ he heu, ht] at h
      rw [ht, Nat.pow_left_injective two_ne_zero (by exact_mod_cast h.symm : t ^ 2 = m i j ^ 2)]
  have h1 : ∑ i, ∑ r, (⟨diagonalUnit E i r, hle (SetLike.coe_mem _)⟩ : A') = 1 := Subtype.ext (by
    simpa [AddSubmonoidClass.coe_finsetSum] using sum_diagonalUnit E)
  have h2 := congrArg (fun w => (F w j).trace) h1
  simp only [map_sum, Finset.sum_apply, Matrix.trace_sum, htr, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, map_one, Pi.one_apply, Matrix.trace_one] at h2
  exact_mod_cast h2.symm

end Units

/-- **The inclusion matrix sends the sizes to the sizes.** On consecutive levels the simple
summands are matrix algebras of positive sizes `a i`, `b j` with `b j = ∑ i, a i * m i j`, `m`
the numbers of edges. -/
theorem IsBratteliDiagram.exists_dimension_vectors {ι : Type*} {A : ℕ → Subalgebra ℂ B}
    {V : ℕ → Set ι} {mult : ι → ι → ℕ} (h : IsBratteliDiagram A V mult) (n : ℕ) :
    ∃ (k l : ℕ) (x : Fin k → ι) (y : Fin l → ι) (a : Fin k → ℕ) (b : Fin l → ℕ),
      Function.Injective x ∧ Set.range x = V n ∧ Function.Injective y ∧
        Set.range y = V (n + 1) ∧ (∀ i, 0 < a i) ∧ (∀ j, 0 < b j) ∧
        finrank ℂ (A n) = ∑ i, a i ^ 2 ∧ finrank ℂ (A (n + 1)) = ∑ j, b j ^ 2 ∧
        ∀ j, b j = ∑ i, a i * mult (x i) (y j) := by
  obtain ⟨hle, hfin, p, hp, hinj, honto, hmult⟩ := h
  have := (hfin n).1; have := (hfin n).2
  have := (hfin (n + 1)).1; have := (hfin (n + 1)).2
  obtain ⟨k, a, ha, ⟨E⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ (A n)
  obtain ⟨l, b, hb, ⟨F⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ (A (n + 1))
  choose x hx hpx using fun i => honto n _ (isPrimitiveCentralIdempotent_summandUnit E i)
  choose y hy hpy using fun j => honto (n + 1) _ (isPrimitiveCentralIdempotent_summandUnit F j)
  refine ⟨k, l, x, y, a, b, fun i i' e => summandUnit_injective E ((hpx i).symm.trans
    ((congrArg (p n) e).trans (hpx i'))), ?_, fun j j' e => summandUnit_injective F
    ((hpy j).symm.trans ((congrArg (p (n + 1)) e).trans (hpy j'))), ?_,
    fun i => (ha i).pos, fun j => (hb j).pos, finrank_eq_sum_sq E, finrank_eq_sum_sq F,
    fun j => ?_⟩
  · refine Set.Subset.antisymm (Set.range_subset_iff.2 hx) fun z hz => ?_
    obtain ⟨i, hi⟩ := exists_summandUnit_eq E (hp n z hz)
    exact ⟨i, hinj n (hx i) hz ((hpx i).trans hi)⟩
  · refine Set.Subset.antisymm (Set.range_subset_iff.2 hy) fun z hz => ?_
    obtain ⟨i, hi⟩ := exists_summandUnit_eq F (hp (n + 1) z hz)
    exact ⟨i, hinj (n + 1) (hy i) hz ((hpy i).trans hi)⟩
  · refine size_eq_sum E (hle n) F (m := fun i j => mult (x i) (y j)) (fun i j e he heu => ?_) j
    rw [← hpy]
    exact hmult n _ (hx i) _ (hy j) e he (by rw [hpx, heu])

end Subfactor
