import Canon.Lemmas.NilHecke.Staircase
import Canon.Lemmas.NilHecke.PDerivation

/-!
# Degrees of nilHecke elements and of their operators

The variables have degree `2`. An element of the presented nilHecke algebra is a combination of
words of degree `d` if and only if its operator changes the degree of every polynomial by `d`
(`NilHeckeAlgebra.mem_gradedPart_iff`).
-/

open MvPolynomial

namespace MvPolynomial

variable {R σ G : Type*} [CommRing R] [AddCommGroup G]

/-- A component of a product with a homogeneous factor. -/
theorem weightedHomogeneousComponent_mul_of_isWeightedHomogeneous (w : σ → G) {h : MvPolynomial σ R}
    {c : G} (hh : IsWeightedHomogeneous w h c) (Q : MvPolynomial σ R) (e : G) :
    weightedHomogeneousComponent w e (Q * h) = weightedHomogeneousComponent w (e - c) Q * h := by
  classical
  conv_lhs => rw [h.as_sum, Finset.mul_sum, map_sum]
  conv_rhs => rw [h.as_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [show monomial m (coeff m h) = coeff m h • monomial m (1 : R) by
      rw [smul_monomial, smul_eq_mul, mul_one],
    mul_smul_comm, map_smul, weightedHomogeneousComponent_mul_monomial, mul_smul_comm,
    hh (mem_support_iff.mp hm)]

variable {n : ℕ} [IsDomain R]

/-- A divided difference lowers the degree by the weight of a variable. -/
theorem divDiff_isWeightedHomogeneous (c : ℤ) (i : Fin n) {e : ℤ}
    {P : MvPolynomial (Fin (n + 1)) R} (hP : IsWeightedHomogeneous (fun _ : Fin (n + 1) => c) P e) :
    IsWeightedHomogeneous (fun _ : Fin (n + 1) => c) (divDiff R i P) (e - c) := by
  classical
  let w : Fin (n + 1) → ℤ := fun _ => c
  have hd : IsWeightedHomogeneous w (X i.castSucc - X i.succ : MvPolynomial (Fin (n + 1)) R) c :=
    (isWeightedHomogeneous_X R w _).sub (isWeightedHomogeneous_X R w _)
  have hs : IsWeightedHomogeneous w (rename (Equiv.swap i.castSucc i.succ) P) e := by
    intro m hm
    obtain ⟨v, rfl, hv⟩ := coeff_rename_ne_zero _ P m hm
    rw [show Finsupp.weight w (Finsupp.mapDomain _ v) = Finsupp.weight w v from
      Finsupp.linearCombination_mapDomain ℕ (v' := w) (Equiv.swap i.castSucc i.succ) v]
    exact hP hv
  have h : weightedHomogeneousComponent w e ((X i.castSucc - X i.succ) * divDiff R i P) =
      (X i.castSucc - X i.succ) * divDiff R i P := by
    rw [mul_divDiff_eq_sub_rename]
    exact (hP.sub hs).weightedHomogeneousComponent_same
  rw [mul_comm, weightedHomogeneousComponent_mul_of_isWeightedHomogeneous w hd] at h
  rw [← mul_right_cancel₀ (sub_ne_zero.mpr
    ((X_injective (R := R)).ne (Fin.castSucc_lt_succ (i := i)).ne)) h]
  exact weightedHomogeneousComponent_isWeightedHomogeneous _ _

/-- The operator of a permutation lowers the degree by the length times the weight of a
variable. -/
theorem divDiffOfPerm_isWeightedHomogeneous (c : ℤ) (v : Equiv.Perm (Fin (n + 1))) {e : ℤ}
    {P : MvPolynomial (Fin (n + 1)) R} (hP : IsWeightedHomogeneous (fun _ : Fin (n + 1) => c) P e) :
    IsWeightedHomogeneous (fun _ : Fin (n + 1) => c) (divDiffOfPerm R v P)
      (e - Equiv.Perm.coxeterLength n v * c) := by
  rw [← Schubert.length_reducedWord n v]
  unfold divDiffOfPerm
  induction Equiv.Perm.reducedWord n v with
  | nil => simpa using hP
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, List.length_cons, Nat.cast_succ,
      add_one_mul, ← sub_sub]
    exact divDiff_isWeightedHomogeneous c i ih

end MvPolynomial

namespace NilHeckeAlgebra

variable (R : Type*) [CommRing R] (n : ℕ)

/-- A product of two combinations of words has the sum of the degrees. -/
theorem gradedPart_map_mul {d e : ℤ} {a b : NilHeckeAlgebra R n}
    (ha : a ∈ (NilAffineHecke.gradedPart R n d).map (RingQuot.mkAlgHom R (Rel R n)).toLinearMap)
    (hb : b ∈ (NilAffineHecke.gradedPart R n e).map (RingQuot.mkAlgHom R (Rel R n)).toLinearMap) :
    a * b ∈ (NilAffineHecke.gradedPart R n (d + e)).map
      (RingQuot.mkAlgHom R (Rel R n)).toLinearMap := by
  obtain ⟨f, hf, rfl⟩ := ha
  obtain ⟨g, hg, rfl⟩ := hb
  refine ⟨f * g, ?_, map_mul (RingQuot.mkAlgHom R (Rel R n)) f g⟩
  refine (Submodule.span_mul_span R _ _).trans_le (Submodule.span_mono ?_)
    (Submodule.mul_mem_mul hf hg)
  rintro _ ⟨_, ⟨l, hl, rfl⟩, _, ⟨l', hl', rfl⟩, rfl⟩
  exact ⟨l ++ l', by simp [← hl, ← hl'], by simp⟩

/-- The unit has degree `0`. -/
theorem one_mem_gradedPart_map :
    (1 : NilHeckeAlgebra R n) ∈ (NilAffineHecke.gradedPart R n 0).map
      (RingQuot.mkAlgHom R (Rel R n)).toLinearMap :=
  ⟨1, Submodule.subset_span ⟨[], rfl, rfl⟩, map_one (RingQuot.mkAlgHom R (Rel R n))⟩

/-- A dot has degree `2`. -/
theorem x_mem_gradedPart_map (i : Fin (n + 1)) :
    x R i ∈ (NilAffineHecke.gradedPart R n 2).map (RingQuot.mkAlgHom R (Rel R n)).toLinearMap :=
  ⟨_, Submodule.subset_span ⟨[Sum.inl i], rfl, rfl⟩, by simp [x]⟩

/-- A crossing has degree `-2`. -/
theorem u_mem_gradedPart_map (j : Fin n) :
    u R j ∈ (NilAffineHecke.gradedPart R n (-2)).map (RingQuot.mkAlgHom R (Rel R n)).toLinearMap :=
  ⟨_, Submodule.subset_span ⟨[Sum.inr j], rfl, rfl⟩, by simp [u]⟩

/-- A homogeneous polynomial gives an element of the same degree. -/
theorem polynomialInclusion_mem_gradedPart {d : ℤ} {f : MvPolynomial (Fin (n + 1)) R}
    (hf : IsWeightedHomogeneous (fun _ : Fin (n + 1) => (2 : ℤ)) f d) :
    polynomialInclusion R n f ∈ (NilAffineHecke.gradedPart R n d).map
      (RingQuot.mkAlgHom R (Rel R n)).toLinearMap := by
  have hmon : ∀ m : Fin (n + 1) →₀ ℕ, polynomialInclusion R n (monomial m 1) ∈
      (NilAffineHecke.gradedPart R n (Finsupp.weight (fun _ : Fin (n + 1) => (2 : ℤ)) m)).map
        (RingQuot.mkAlgHom R (Rel R n)).toLinearMap := by
    intro m
    induction m using Finsupp.induction_linear with
    | zero =>
      rw [map_zero, show monomial (0 : Fin (n + 1) →₀ ℕ) (1 : R) = 1 from C_1, map_one]
      exact one_mem_gradedPart_map R n
    | add f g hf hg =>
      rw [map_add, ← one_mul (1 : R), ← monomial_mul, map_mul]
      exact gradedPart_map_mul R n hf hg
    | single a k =>
      induction k with
      | zero =>
        rw [Finsupp.single_zero, map_zero,
          show monomial (0 : Fin (n + 1) →₀ ℕ) (1 : R) = 1 from C_1, map_one]
        exact one_mem_gradedPart_map R n
      | succ k ih =>
        rw [Finsupp.single_add, map_add, ← one_mul (1 : R), ← monomial_mul, map_mul]
        refine gradedPart_map_mul R n ih ?_
        rw [← X, polynomialInclusion_X_eq_x]
        simpa [Finsupp.weight_apply] using x_mem_gradedPart_map R n a
  rw [f.as_sum, map_sum]
  refine sum_mem fun m hm => ?_
  rw [← mul_one (coeff m f), ← smul_eq_mul, ← smul_monomial, map_smul, ← hf (mem_support_iff.mp hm)]
  exact Submodule.smul_mem _ _ (hmon m)

/-- An element is a combination of words of degree `d` if and only if its operator changes the
degree of every polynomial by `d`. -/
theorem mem_gradedPart_iff [IsDomain R] (d : ℤ) (a : NilHeckeAlgebra R n) :
    a ∈ (NilAffineHecke.gradedPart R n d).map (RingQuot.mkAlgHom R (Rel R n)).toLinearMap ↔
      ∀ (e : ℤ) (P : MvPolynomial (Fin (n + 1)) R),
        IsWeightedHomogeneous (fun _ : Fin (n + 1) => (2 : ℤ)) P e →
          IsWeightedHomogeneous (fun _ : Fin (n + 1) => (2 : ℤ)) (polynomialRep R n a P)
            (e + d) := by
  classical
  let w : Fin (n + 1) → ℤ := fun _ => 2
  constructor
  · rintro ⟨f, hf, rfl⟩
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, rfl, rfl⟩ := hx
      induction l with
      | nil => intro e P hP; simpa using hP
      | cons v l ih =>
        intro e P hP
        simp only [List.map_cons, List.prod_cons, AlgHom.toLinearMap_apply, map_mul,
          Module.End.mul_apply, List.sum_cons]
        have h := ih e P hP
        simp only [AlgHom.toLinearMap_apply] at h
        rcases v with i | j
        · change IsWeightedHomogeneous w (polynomialRep R n (x R i) _) _
          rw [polynomialRep_x_apply, Sum.elim_inl,
            show ∀ s : ℤ, e + (2 + s) = 2 + (e + s) from fun s => by ring]
          exact (isWeightedHomogeneous_X R w i).mul h
        · change IsWeightedHomogeneous w (polynomialRep R n (u R j) _) _
          rw [polynomialRep_u_eq_divDiff, Sum.elim_inr,
            show ∀ s : ℤ, e + (-2 + s) = e + s - 2 from fun s => by ring]
          exact divDiff_isWeightedHomogeneous 2 j h
    | zero => intro e P _; simpa using isWeightedHomogeneous_zero R w (e + d)
    | add x y _ _ hx hy =>
      intro e P hP
      simpa only [map_add, LinearMap.add_apply] using (hx e P hP).add (hy e P hP)
    | smul r x _ hx =>
      intro e P hP
      simpa only [map_smul, LinearMap.smul_apply, smul_eq_C_mul] using (hx e P hP).C_mul r
  · intro h
    obtain ⟨f, rfl⟩ := exists_eq_sum R a
    have hword : ∀ v : Equiv.Perm (Fin (n + 1)), partialOfPerm R v ∈
        (NilAffineHecke.gradedPart R n (-(2 * Equiv.Perm.coxeterLength n v : ℕ) : ℤ)).map
          (RingQuot.mkAlgHom R (Rel R n)).toLinearMap := by
      intro v
      rw [← Schubert.length_reducedWord n v, partialOfPerm]
      induction Equiv.Perm.reducedWord n v with
      | nil => simpa using one_mem_gradedPart_map R n
      | cons i l ih =>
        rw [List.map_cons, List.prod_cons, List.length_cons,
          show (-((2 * (l.length + 1) : ℕ) : ℤ)) =
            -2 + -((2 * l.length : ℕ) : ℤ) by push_cast; ring]
        exact gradedPart_map_mul R n (u_mem_gradedPart_map R n i) ih
    let g v := weightedHomogeneousComponent w
      (d + (2 * Equiv.Perm.coxeterLength n v : ℕ)) (f v)
    suffices heq : ∑ v, polynomialInclusion R n (f v) * partialOfPerm R v =
        ∑ v, polynomialInclusion R n (g v) * partialOfPerm R v by
      rw [heq]
      refine sum_mem fun v _ => ?_
      have := gradedPart_map_mul R n (polynomialInclusion_mem_gradedPart R n
        (weightedHomogeneousComponent_isWeightedHomogeneous (w := w)
          (d + (2 * Equiv.Perm.coxeterLength n v : ℕ)) (f v))) (hword v)
      rwa [add_neg_cancel_right] at this
    refine polynomialRep_injective R n ((basisMonomials (Fin (n + 1)) R).ext fun m => ?_)
    have hm := h _ _ (isWeightedHomogeneous_monomial w m (1 : R) rfl)
    rw [coe_basisMonomials]
    dsimp only
    rw [← hm.weightedHomogeneousComponent_same]
    rw [polynomialRep_sum, polynomialRep_sum]
    simp only [LinearMap.sum_apply, Module.End.mul_apply, LinearMap.mulLeft_apply, map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [weightedHomogeneousComponent_mul_of_isWeightedHomogeneous w
      (divDiffOfPerm_isWeightedHomogeneous 2 v (isWeightedHomogeneous_monomial w m (1 : R) rfl))]
    congr 3
    push_cast
    ring

end NilHeckeAlgebra
