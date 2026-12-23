/-
The torsion of a complex of based free modules whose homology is cyclic in degree 0, presented
by a square matrix in degree 1 and zero above.
-/
import Canon.Lemmas.Torsion.QuasiIso
import Canon.Lemmas.Torsion.BasisMatrix

/-!
# The torsion of a complex from its homology in degrees `0` and `1`

Let `R` be a domain with a homomorphism `ι` to a field `K`, and let `D` be a complex of based
free `R`-modules of finite rank that vanishes above some degree.  If `H₀(D)` is `R / a`, `H₁(D)`
is the cokernel of a square matrix `P` and `Hᵢ(D) = 0` for `i ≥ 2`, with `ι a ≠ 0` and
`ι (det P) ≠ 0`, then `K ⊗ D` is acyclic and its torsion is `det P / a` up to a unit of `R`.
For the infinite cyclic covering of a knot exterior, with `R = ℤ[t, t⁻¹]`, `a = t - 1` and `P` a
square presentation matrix of the Alexander module, this is Milnor's formula `Δ(t) / (t - 1)`.

The complex `D` is compared with the model complex `R^n → R^(n+1) → R`, whose first differential
sends the last basis vector to `a` and whose second differential is `P` followed by a zero row:
generators and relations of `H₀(D)` and `H₁(D)` give a chain map from the model complex to `D`
that is an isomorphism on homology, so the two torsions differ by a unit.

## Main statements

* `Torsion.modelMatrix`, `Torsion.acyclicTorsion_modelMatrix`: the model complex, and its torsion
  `det P / a` over a field.
* `Torsion.basisMatrix`, `Torsion.acyclicTorsion_extendScalars_eq_matrixComplex`, used here, are
  in `Canon/Lemmas/Torsion/BasisMatrix.lean`.
* `Torsion.exists_generators_of_homology`: generators and relations of the homology in degrees
  `0` and `1` in terms of chains.
* `Torsion.exists_unit_acyclicTorsion_extendScalars_eq_det_div`: the torsion of `D`.
-/

open CategoryTheory

namespace Torsion

variable {R : Type} [CommRing R] {K : Type} [Field K] (ι : R →+* K)

/-- The ranks `1, n + 1, n, 0, 0, …` of the model complex. -/
def modelRank (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => n + 1
  | 2 => n
  | _ => 0

/-- The matrices of the model complex `R^n → R^(n+1) → R`: the first sends the last basis vector
to `a` and the others to `0`; the second is `P` with a zero row added at the end. -/
def modelMatrix {S : Type} [Zero S] (a : S) {n : ℕ} (P : Matrix (Fin n) (Fin n) S) :
    ∀ i, Matrix (Fin (modelRank n i)) (Fin (modelRank n (i + 1))) S
  | 0 => Matrix.of fun _ j => Fin.lastCases (motive := fun _ => S) a (fun _ => 0) j
  | 1 => Matrix.of fun i j => Fin.lastCases (motive := fun _ => S) 0 (fun i' => P i' j) i
  | (_ + 2) => 0

section Model

variable {S : Type} [CommRing S] (a : S) {n : ℕ} (P : Matrix (Fin n) (Fin n) S)

/-- The entries of the first matrix of the model complex. -/
theorem modelMatrix_zero_apply (p : Fin (modelRank n 0)) (q : Fin (modelRank n (0 + 1))) :
    modelMatrix a P 0 p q = if (q : ℕ) = n then a else 0 := by
  have key : ∀ q : Fin (n + 1), Fin.lastCases (motive := fun _ => S) a (fun _ => 0) q =
      if (q : ℕ) = n then a else 0 := by
    intro q
    refine Fin.lastCases ?_ (fun q' => ?_) q
    · simp
    · simp [q'.isLt.ne]
  exact key q

/-- The entries of the second matrix of the model complex. -/
theorem modelMatrix_one_apply (p : Fin (modelRank n 1)) (q : Fin (modelRank n (1 + 1))) :
    modelMatrix a P 1 p q = if h : (p : ℕ) < n then P ⟨p, h⟩ ⟨q, q.isLt⟩ else 0 := by
  have key : ∀ (p : Fin (n + 1)) (q : Fin n),
      Fin.lastCases (motive := fun _ => S) 0 (fun i' => P i' q) p =
        if h : (p : ℕ) < n then P ⟨p, h⟩ q else 0 := by
    intro p q
    refine Fin.lastCases ?_ (fun p' => ?_) p
    · simp
    · simp
  exact key p q

/-- Consecutive matrices of the model complex have product zero. -/
theorem modelMatrix_mul (i : ℕ) : modelMatrix a P i * modelMatrix a P (i + 1) = 0 := by
  match i with
  | 0 =>
    ext p q
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [modelMatrix_zero_apply, modelMatrix_one_apply]
    by_cases hj : (j : ℕ) = n
    · rw [dif_neg (by omega), mul_zero]
    · rw [if_neg hj, zero_mul]
  | 1 => exact Matrix.mul_zero _
  | i + 2 => exact Matrix.zero_mul _

/-- The first matrix of the model complex multiplies the last coordinate by `a`. -/
theorem modelMatrix_zero_mulVec (x : Fin (modelRank n (0 + 1)) → S) (p : Fin (modelRank n 0))
    (q : Fin (modelRank n (0 + 1))) (hq : (q : ℕ) = n) :
    (modelMatrix a P 0).mulVec x p = a * x q := by
  change ∑ j, modelMatrix a P 0 p j * x j = _
  rw [Finset.sum_eq_single q]
  · rw [modelMatrix_zero_apply, if_pos hq]
  · intro j _ hj
    rw [modelMatrix_zero_apply, if_neg (fun h => hj (Fin.ext (h.trans hq.symm))), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ q) h

/-- The second matrix of the model complex is `P` followed by the coordinate `0`. -/
theorem modelMatrix_one_mulVec (y : Fin (modelRank n (1 + 1)) → S) (p : Fin (modelRank n 1)) :
    (modelMatrix a P 1).mulVec y p =
      if h : (p : ℕ) < n then P.mulVec (fun q : Fin n => y ⟨q, q.isLt⟩) ⟨p, h⟩ else 0 := by
  change ∑ j, modelMatrix a P 1 p j * y j = _
  by_cases h : (p : ℕ) < n
  · rw [dif_pos h]
    change _ = ∑ j : Fin n, P ⟨p, h⟩ j * y ⟨j, j.isLt⟩
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [modelMatrix_one_apply, dif_pos h]
    rfl
  · rw [dif_neg h]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [modelMatrix_one_apply, dif_neg h, zero_mul]

/-- A sum over the basis of the model complex in degree `0`. -/
theorem sum_modelRank_zero {V : Type} [AddCommMonoid V] (F : Fin (modelRank n 0) → V) :
    ∑ q, F q = F ⟨0, Nat.one_pos⟩ := by
  have h : ∀ F : Fin 1 → V, ∑ q, F q = F ⟨0, Nat.one_pos⟩ := fun F => by
    rw [Fin.sum_univ_one]
    rfl
  exact h F

/-- A sum over the basis of the model complex in degree `1`. -/
theorem sum_modelRank_one {V : Type} [AddCommMonoid V] (F : Fin (modelRank n 1) → V) :
    ∑ q, F q = ∑ j : Fin n, F ⟨j, Nat.lt_succ_of_lt j.isLt⟩ + F ⟨n, Nat.lt_succ_self n⟩ := by
  have h : ∀ F : Fin (n + 1) → V,
      ∑ q, F q = ∑ j : Fin n, F ⟨j, Nat.lt_succ_of_lt j.isLt⟩ + F ⟨n, Nat.lt_succ_self n⟩ :=
    fun F => by
      rw [Fin.sum_univ_castSucc]
      rfl
  exact h F

/-- The image of the model complex under a ring homomorphism is a model complex. -/
theorem modelMatrix_map {S' : Type} [CommRing S'] (φ : S →+* S') (i : ℕ) :
    (modelMatrix a P i).map φ = modelMatrix (φ a) (P.map φ) i := by
  match i with
  | 0 =>
    ext p q
    rw [Matrix.map_apply, modelMatrix_zero_apply, modelMatrix_zero_apply]
    split_ifs
    · rfl
    · exact map_zero φ
  | 1 =>
    ext p q
    rw [Matrix.map_apply, modelMatrix_one_apply, modelMatrix_one_apply]
    split_ifs
    · rfl
    · exact map_zero φ
  | i + 2 => exact Matrix.map_zero _ (map_zero φ)

end Model

section Field

variable (a : K) {n : ℕ}

/-- The model complex with `P = 1` is acyclic when `a ≠ 0`. -/
theorem acyclic_modelMatrix_one (ha : a ≠ 0) :
    (matrixComplex (modelMatrix a (1 : Matrix (Fin n) (Fin n) K))
      (modelMatrix_mul a 1)).Acyclic := by
  set C := matrixComplex (modelMatrix a (1 : Matrix (Fin n) (Fin n) K)) (modelMatrix_mul a 1)
    with hC
  apply acyclic_of_subsingleton_homology
  intro i
  have hzero : ∀ ξ : C.homology i, ξ = 0 := by
    intro ξ
    obtain ⟨y, rfl⟩ := homologyπ_surjective C i ξ
    rw [homologyπ_eq_zero_iff]
    match i, y with
    | 0, y =>
      obtain ⟨x, hx⟩ : ∃ x : Fin (modelRank n 0) → K, x = (C.iCycles 0).hom y := ⟨_, rfl⟩
      refine ⟨(Pi.single ⟨n, Nat.lt_succ_self n⟩ (x ⟨0, Nat.one_pos⟩ / a) :
        Fin (modelRank n (0 + 1)) → K), ?_⟩
      refine (matrixComplex_d_apply _ (modelMatrix_mul a 1) 0 _).trans (Eq.trans ?_ hx)
      funext p
      rw [modelMatrix_zero_mulVec a 1 _ p ⟨n, Nat.lt_succ_self n⟩ rfl, Pi.single_eq_same,
        mul_div_cancel₀ _ ha]
      exact congrArg x (Fin.ext (by
        have h := p.isLt
        change (p : ℕ) < 1 at h
        change 0 = (p : ℕ)
        omega))
    | 1, y =>
      obtain ⟨x, hx⟩ : ∃ x : Fin (modelRank n (0 + 1)) → K, x = (C.iCycles 1).hom y := ⟨_, rfl⟩
      have hd : (modelMatrix a (1 : Matrix (Fin n) (Fin n) K) 0).mulVec x = 0 := by
        refine (matrixComplex_d_apply _ (modelMatrix_mul a 1) 0 x).symm.trans ?_
        rw [hx]
        exact d_iCycles_apply C 1 0 y
      have hlast : x ⟨n, Nat.lt_succ_self n⟩ = 0 := by
        have h := congrFun hd ⟨0, Nat.one_pos⟩
        rw [modelMatrix_zero_mulVec a 1 x _ ⟨n, Nat.lt_succ_self n⟩ rfl] at h
        exact (mul_eq_zero.1 h).resolve_left ha
      refine ⟨(fun j => x ⟨j, Nat.lt_succ_of_lt j.isLt⟩ : Fin (modelRank n (1 + 1)) → K), ?_⟩
      refine (matrixComplex_d_apply _ (modelMatrix_mul a 1) 1 _).trans (Eq.trans ?_ hx)
      funext p
      rw [modelMatrix_one_mulVec]
      by_cases h : (p : ℕ) < n
      · rw [dif_pos h, Matrix.one_mulVec]
      · rw [dif_neg h]
        have hp : p = ⟨n, Nat.lt_succ_self n⟩ :=
          Fin.ext (by have h' := p.isLt; change (p : ℕ) < n + 1 at h'; change (p : ℕ) = n; omega)
        rw [hp, hlast]
    | 2, y =>
      obtain ⟨x, hx⟩ : ∃ x : Fin (modelRank n (1 + 1)) → K, x = (C.iCycles 2).hom y := ⟨_, rfl⟩
      have hd : (modelMatrix a (1 : Matrix (Fin n) (Fin n) K) 1).mulVec x = 0 := by
        refine (matrixComplex_d_apply _ (modelMatrix_mul a 1) 1 x).symm.trans ?_
        rw [hx]
        exact d_iCycles_apply C 2 1 y
      have hx0 : x = 0 := by
        funext j
        have hj : (j : ℕ) < n := j.isLt
        have h := congrFun hd ⟨j, Nat.lt_succ_of_lt hj⟩
        rw [modelMatrix_one_mulVec, dif_pos hj, Matrix.one_mulVec] at h
        exact h
      rw [← hx, hx0]
      exact zero_mem _
    | i + 3, y =>
      have hsub : Subsingleton (C.X (i + 3)) := (inferInstance : Subsingleton (Fin 0 → K))
      rw [Subsingleton.elim ((C.iCycles (i + 3)).hom y) 0]
      exact zero_mem _
  exact ⟨fun ξ η => (hzero ξ).trans (hzero η).symm⟩

/-- The numbers `0, 1, n, 0, …` of vectors of the model complex that are not cycles. -/
def modelBoundaryRank (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => n
  | _ => 0

/-- The ranks of the model complex in terms of the numbers of vectors that are not cycles. -/
theorem modelRank_eq (n i : ℕ) :
    modelRank n i = modelBoundaryRank n (i + 1) + 0 + modelBoundaryRank n i := by
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => exact (Nat.zero_add n).symm
  | i + 3 => rfl

/-- Writing the numbers of basis vectors in another way does not change the torsion. -/
theorem acyclicTorsion_reindex {C : ChainComplex (ModuleCat.{0} K) ℕ} {N N' : ℕ → ℕ}
    (c : ∀ i, Module.Basis (Fin (N i)) K (C.X i)) (h : ∀ i, N i = N' i) :
    acyclicTorsion C (fun i => (c i).reindex (finCongr (h i))) = acyclicTorsion C c := by
  obtain rfl : N = N' := funext h
  congr 1
  funext i
  ext j
  simp

/-- Equal sequences of matrices have the same complex. -/
theorem acyclicTorsion_matrixComplex_congr {N : ℕ → ℕ}
    {M₁ M₂ : ∀ i, Matrix (Fin (N i)) (Fin (N (i + 1))) K} (h : ∀ i, M₁ i = M₂ i)
    (h₁ : ∀ i, M₁ i * M₁ (i + 1) = 0) (h₂ : ∀ i, M₂ i * M₂ (i + 1) = 0) :
    ((matrixComplex M₁ h₁).Acyclic ↔ (matrixComplex M₂ h₂).Acyclic) ∧
      acyclicTorsion (matrixComplex M₁ h₁) (matrixBasis M₁ h₁ fun _ => Equiv.refl _) =
        acyclicTorsion (matrixComplex M₂ h₂) (matrixBasis M₂ h₂ fun _ => Equiv.refl _) := by
  obtain rfl : M₁ = M₂ := funext h
  exact ⟨Iff.rfl, rfl⟩

/-- The torsion of the model complex with `P = 1`. -/
theorem acyclicTorsion_modelMatrix_one (ha : a ≠ 0) :
    acyclicTorsion (matrixComplex (modelMatrix a (1 : Matrix (Fin n) (Fin n) K))
      (modelMatrix_mul a 1)) (matrixBasis _ _ fun _ => Equiv.refl _) = a⁻¹ := by
  have hC := acyclic_modelMatrix_one a (n := n) ha
  set C := matrixComplex (modelMatrix a (1 : Matrix (Fin n) (Fin n) K)) (modelMatrix_mul a 1)
    with hCdef
  set c₀ := matrixBasis (modelMatrix a (1 : Matrix (Fin n) (Fin n) K)) (modelMatrix_mul a 1)
    (fun _ => Equiv.refl _) with hc₀
  have hc : ∀ i (p : Fin (modelBoundaryRank n (i + 1) + 0 + modelBoundaryRank n i)),
      (c₀ i).reindex (finCongr (modelRank_eq n i)) p =
        (Pi.single (Fin.cast (modelRank_eq n i).symm p) 1 : Fin (modelRank n i) → K) := by
    intro i p
    rw [Module.Basis.reindex_apply]
    exact matrixBasis_apply _ _ _ i _
  let lam : ∀ i, Fin (modelBoundaryRank n (i + 1)) → K := fun i _ =>
    match i with
    | 0 => a
    | _ + 1 => 1
  have hlam : ∀ i j, lam i j ≠ 0 := by
    intro i j
    match i with
    | 0 => exact ha
    | i + 1 => exact one_ne_zero
  rw [← acyclicTorsion_reindex c₀ (modelRank_eq n),
    acyclicTorsion_eq_torsion _ (emptyHomologyBasis C hC),
    torsion_eq_prod_of_adapted (r := modelBoundaryRank n) (k := fun _ => 0) (lam := lam) rfl hlam
      ?_ (fun i j => j.elim0) 3 ?_]
  · rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
    change (∏ _j : Fin 1, a) ^ ((-1 : ℤ) ^ (0 + 1)) *
      (∏ _j : Fin n, (1 : K)) ^ ((-1 : ℤ) ^ (1 + 1)) *
      (∏ _j : Fin 0, (1 : K)) ^ ((-1 : ℤ) ^ (2 + 1)) = a⁻¹
    simp
  · intro i j
    match i with
    | 0 =>
      have hj : (j : ℕ) = 0 := by
        have h := j.isLt
        change (j : ℕ) < 1 at h
        omega
      rw [hc (0 + 1), hc 0]
      refine (matrixComplex_d_apply _ (modelMatrix_mul a 1) 0 _).trans ?_
      funext p
      rw [modelMatrix_zero_mulVec a 1 _ p (Fin.cast (modelRank_eq n (0 + 1)).symm
        (Fin.natAdd (modelBoundaryRank n (0 + 1 + 1) + 0) j)) (by
          change n + 0 + (j : ℕ) = n
          omega), Pi.single_eq_same, mul_one]
      have hp : p = Fin.cast (modelRank_eq n 0).symm
          (Fin.castAdd (modelBoundaryRank n 0) (Fin.castAdd 0 j)) :=
        Fin.ext (by
          have h := p.isLt
          change (p : ℕ) < 1 at h
          change (p : ℕ) = (j : ℕ)
          omega)
      refine Eq.trans ?_ (show a * (Pi.single (Fin.cast (modelRank_eq n 0).symm
        (Fin.castAdd (modelBoundaryRank n 0) (Fin.castAdd 0 j))) (1 : K) :
          Fin (modelRank n 0) → K) p = _ from rfl)
      rw [hp, Pi.single_eq_same, mul_one]
    | 1 =>
      have hj : (j : ℕ) < n := j.isLt
      rw [hc (1 + 1), hc 1]
      refine (matrixComplex_d_apply _ (modelMatrix_mul a 1) 1 _).trans ?_
      funext p
      refine Eq.trans ?_ (show (Pi.single (Fin.cast (modelRank_eq n 1).symm
        (Fin.castAdd (modelBoundaryRank n 1) (Fin.castAdd 0 j))) (1 : K) :
          Fin (modelRank n 1) → K) p = _ from (one_mul _).symm)
      rw [modelMatrix_one_mulVec, Pi.single_apply]
      by_cases h : (p : ℕ) < n
      · rw [dif_pos h, Matrix.one_mulVec, Pi.single_apply]
        by_cases hpj : (p : ℕ) = (j : ℕ)
        · rw [if_pos (Fin.ext (by change (p : ℕ) = 0 + 0 + (j : ℕ); omega)),
            if_pos (Fin.ext (by change (p : ℕ) = (j : ℕ); omega))]
        · rw [if_neg (fun h' => hpj (by
              have h'' := congrArg Fin.val h'
              change (p : ℕ) = 0 + 0 + (j : ℕ) at h''
              omega)),
            if_neg (fun h' => hpj (congrArg Fin.val h'))]
      · rw [dif_neg h, if_neg (fun h' => h (by
          have h'' := congrArg Fin.val h'
          change (p : ℕ) = (j : ℕ) at h''
          omega))]
    | i + 2 => exact j.elim0
  · intro i hi
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 3 := ⟨i - 3, by omega⟩
    exact ⟨rfl, rfl⟩

/-- The matrices `1, 1, P, 1, …` that carry the model complex with `P = 1` to the model complex
of `P`. -/
def modelConj (P : Matrix (Fin n) (Fin n) K) :
    ∀ i, Matrix (Fin (modelRank n i)) (Fin (modelRank n i)) K
  | 0 => 1
  | 1 => 1
  | 2 => P
  | _ + 3 => 1

/-- The matrices `1, 1, P, 1, …` intertwine the model complex of `P` with that of `1`. -/
theorem modelConj_mul (P : Matrix (Fin n) (Fin n) K) (i : ℕ) :
    modelConj P i * modelMatrix a P i = modelMatrix a 1 i * modelConj P (i + 1) := by
  match i with
  | 0 => exact (Matrix.one_mul _).trans (Matrix.mul_one _).symm
  | 1 =>
    refine (Matrix.one_mul _).trans ?_
    ext p q
    rw [Matrix.mul_apply, modelMatrix_one_apply]
    by_cases h : (p : ℕ) < n
    · rw [dif_pos h, Finset.sum_eq_single (⟨p, h⟩ : Fin (modelRank n (1 + 1)))]
      · rw [modelMatrix_one_apply, dif_pos h]
        exact ((congrArg (· * _) (Matrix.one_apply_eq (⟨p, h⟩ : Fin n))).trans (one_mul _)).symm
      · intro j _ hj
        rw [modelMatrix_one_apply, dif_pos h]
        exact (congrArg (· * _) (Matrix.one_apply_ne (i := (⟨p, h⟩ : Fin n))
          (j := (⟨j, j.isLt⟩ : Fin n)) (fun h' => hj (Fin.ext (congrArg Fin.val h').symm)))).trans
          (zero_mul _)
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    · rw [dif_neg h]
      refine (Finset.sum_eq_zero fun j _ => ?_).symm
      rw [modelMatrix_one_apply, dif_neg h, zero_mul]
  | 2 => exact (Matrix.mul_zero _).trans (Matrix.zero_mul _).symm
  | i + 3 => exact (Matrix.mul_zero _).trans (Matrix.zero_mul _).symm

/-- **The torsion of the model complex** over a field: for `a ≠ 0` and `det P ≠ 0` the model
complex is acyclic and its torsion in the standard bases is `det P / a`. -/
theorem acyclicTorsion_modelMatrix (a : K) (ha : a ≠ 0) {n : ℕ} (P : Matrix (Fin n) (Fin n) K)
    (hP : P.det ≠ 0) :
    (matrixComplex (modelMatrix a P) (modelMatrix_mul a P)).Acyclic ∧
      acyclicTorsion (matrixComplex (modelMatrix a P) (modelMatrix_mul a P))
        (matrixBasis _ _ fun _ => Equiv.refl _) = P.det / a := by
  have hm : ∀ i, 2 < i → modelRank n i = 0 := by
    intro i hi
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 3 := ⟨i - 3, by omega⟩
    rfl
  have hD : ∀ i, IsUnit (modelConj P i).det := by
    intro i
    match i with
    | 0 =>
      rw [show modelConj P 0 = 1 from rfl, Matrix.det_one]
      exact isUnit_one
    | 1 =>
      rw [show modelConj P 1 = 1 from rfl, Matrix.det_one]
      exact isUnit_one
    | 2 => exact isUnit_iff_ne_zero.2 hP
    | i + 3 =>
      rw [show modelConj P (i + 3) = 1 from rfl, Matrix.det_one]
      exact isUnit_one
  have h := acyclicTorsion_matrixComplex_conj (modelMatrix a 1) (modelMatrix_mul a 1)
    (modelMatrix a P) (modelMatrix_mul a P) (modelConj P) hD (modelConj_mul a P)
    (fun _ => Equiv.refl _) 2 hm
  have hprod : (∏ i ∈ Finset.range (2 + 1), (modelConj P i).det ^ ((-1 : ℤ) ^ i)) = P.det := by
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
    change (1 : Matrix (Fin 1) (Fin 1) K).det ^ ((-1 : ℤ) ^ 0) *
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K).det ^ ((-1 : ℤ) ^ 1) * P.det ^ ((-1 : ℤ) ^ 2) = _
    simp
  rw [hprod, acyclicTorsion_modelMatrix_one a ha] at h
  have hval : acyclicTorsion (matrixComplex (modelMatrix a P) (modelMatrix_mul a P))
      (matrixBasis _ _ fun _ => Equiv.refl _) = P.det / a := by
    rw [h, div_eq_mul_inv]
  refine ⟨?_, hval⟩
  by_contra hC
  have h0 := (acyclicTorsion_eq_zero_iff (matrixBasis (modelMatrix a P) (modelMatrix_mul a P)
    fun _ => Equiv.refl _) 2 hm).2 hC
  rw [hval] at h0
  exact div_ne_zero hP ha h0

end Field

section Comparison

variable (D : ChainComplex (ModuleCat.{0} R) ℕ)

/-- **Generators and relations of the homology in degrees `0` and `1`.**  If the homology of a
complex `D` is `R / a` in degree `0` and the cokernel of a square matrix `P` in degree `1`, then
there are a chain `x₀` of degree `0` that generates `H₀`, a chain `η` with `∂η = a x₀`, cycles
`z j` of degree `1` that generate `H₁`, and chains `w j` whose boundaries are the combinations of
the `z i` given by the columns of `P`; the only relations are the multiples of `a` and the
combinations of the columns of `P`. -/
theorem exists_generators_of_homology {n : ℕ} (a : R) (P : Matrix (Fin n) (Fin n) R)
    (e0 : D.homology 0 ≃ₗ[R] R ⧸ Ideal.span {a})
    (e1 : D.homology 1 ≃ₗ[R] (Fin n → R) ⧸ LinearMap.range P.mulVecLin) :
    ∃ (x₀ : D.X 0) (η : D.X 1) (z : Fin n → D.X 1) (w : Fin n → D.X 2),
      (D.d 1 0).hom η = a • x₀ ∧ (∀ j, (D.d 1 0).hom (z j) = 0) ∧
      (∀ j, (D.d 2 1).hom (w j) = ∑ i, P i j • z i) ∧
      (∀ x : D.X 0, ∃ (r : R) (y : D.X 1), x = r • x₀ + (D.d 1 0).hom y) ∧
      (∀ (r : R) (y : D.X 1), r • x₀ = (D.d 1 0).hom y → a ∣ r) ∧
      (∀ x : D.X 1, (D.d 1 0).hom x = 0 →
        ∃ (v : Fin n → R) (y : D.X 2), x = ∑ j, v j • z j + (D.d 2 1).hom y) ∧
      (∀ (v : Fin n → R) (y : D.X 2), ∑ j, v j • z j = (D.d 2 1).hom y →
        ∃ u, v = P.mulVec u) := by
  -- degree `0`
  obtain ⟨y₀, hy₀⟩ := homologyπ_surjective D 0 (e0.symm (Submodule.Quotient.mk 1))
  have he0 : ∀ r : R, e0 (r • (D.homologyπ 0).hom y₀) = Submodule.Quotient.mk r := by
    intro r
    rw [map_smul, hy₀, LinearEquiv.apply_symm_apply, ← Submodule.Quotient.mk_smul, smul_eq_mul,
      mul_one]
  have hrel0 : ∀ r : R, (∃ y, (D.d 1 0).hom y = r • (D.iCycles 0).hom y₀) ↔ a ∣ r := by
    intro r
    have h1 := homologyπ_eq_zero_iff D 0 (r • y₀)
    rw [map_smul, map_smul] at h1
    rw [← Ideal.mem_span_singleton, ← Submodule.Quotient.mk_eq_zero, ← he0 r,
      LinearEquiv.map_eq_zero_iff, h1]
    rfl
  obtain ⟨η, hη⟩ := (hrel0 a).2 dvd_rfl
  -- degree `1`
  have hy₁ : ∀ j : Fin n, ∃ y : D.cycles 1,
      (D.homologyπ 1).hom y = e1.symm (Submodule.Quotient.mk (Pi.single j 1)) :=
    fun j => homologyπ_surjective D 1 _
  choose y₁ hy₁ using hy₁
  have he1 : ∀ v : Fin n → R, e1 (∑ j, v j • (D.homologyπ 1).hom (y₁ j)) =
      Submodule.Quotient.mk v := by
    intro v
    rw [map_sum]
    simp only [map_smul, hy₁, LinearEquiv.apply_symm_apply]
    have hv : v = ∑ j, v j • (Pi.single j 1 : Fin n → R) := by
      funext k
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv, ← Submodule.mkQ_apply, map_sum]
    simp only [map_smul, Submodule.mkQ_apply]
  have hrel1 : ∀ v : Fin n → R, (∃ y, (D.d 2 1).hom y = ∑ j, v j • (D.iCycles 1).hom (y₁ j)) ↔
      ∃ u, v = P.mulVec u := by
    intro v
    have h1 := homologyπ_eq_zero_iff D 1 (∑ j, v j • y₁ j)
    simp only [map_sum, map_smul] at h1
    have h2 : (∃ u, v = P.mulVec u) ↔ v ∈ LinearMap.range P.mulVecLin :=
      ⟨fun ⟨u, hu⟩ => ⟨u, hu.symm⟩, fun ⟨u, hu⟩ => ⟨u, hu.symm⟩⟩
    rw [h2, ← Submodule.Quotient.mk_eq_zero, ← he1 v, LinearEquiv.map_eq_zero_iff, h1]
    rfl
  have hw : ∀ j : Fin n, ∃ y, (D.d 2 1).hom y = ∑ i, P i j • (D.iCycles 1).hom (y₁ i) := by
    intro j
    refine (hrel1 fun i => P i j).2 ⟨Pi.single j 1, ?_⟩
    rw [Matrix.mulVec_single_one]
    rfl
  choose w hw using hw
  refine ⟨(D.iCycles 0).hom y₀, η, fun j => (D.iCycles 1).hom (y₁ j), w, hη,
    fun j => d_iCycles_apply D 1 0 (y₁ j), hw, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨y, rfl⟩ := exists_cycle_zero D x
    obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (e0 ((D.homologyπ 0).hom y))
    have h1 : (D.homologyπ 0).hom (y - r • y₀) = 0 := by
      rw [map_sub, map_smul, sub_eq_zero]
      apply e0.injective
      rw [he0, hr]
    obtain ⟨y', hy'⟩ := (homologyπ_eq_zero_iff D 0 _).1 h1
    refine ⟨r, y', ?_⟩
    rw [hy', map_sub, map_smul]
    abel
  · intro r y hy
    exact (hrel0 r).1 ⟨y, hy.symm⟩
  · intro x hx
    obtain ⟨y, rfl⟩ := exists_cycle_of_d_eq_zero D 0 x hx
    obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (e1 ((D.homologyπ 1).hom y))
    have h1 : (D.homologyπ 1).hom (y - ∑ j, v j • y₁ j) = 0 := by
      have h3 : (D.homologyπ 1).hom (∑ j, v j • y₁ j) =
          ∑ j, v j • (D.homologyπ 1).hom (y₁ j) := by
        simp only [map_sum, map_smul]
      rw [map_sub, sub_eq_zero, h3]
      apply e1.injective
      rw [he1, hv]
    obtain ⟨y', hy'⟩ := (homologyπ_eq_zero_iff D 1 _).1 h1
    refine ⟨v, y', ?_⟩
    rw [hy', map_sub]
    simp only [map_sum, map_smul]
    abel
  · intro v y hy
    exact (hrel1 v).1 ⟨y, hy.symm⟩

/-- The matrix whose columns are the coordinates of the vectors of a family. -/
noncomputable def columnMatrix {V : Type} [AddCommGroup V] [Module R V] {k : ℕ} {κ : Type}
    (b : Module.Basis (Fin k) R V) (g : κ → V) : Matrix (Fin k) κ R :=
  Matrix.of fun p q => b.equivFun (g q) p

/-- The matrix of a family of vectors sends coefficients to the coordinates of the linear
combination. -/
theorem columnMatrix_mulVec {V : Type} [AddCommGroup V] [Module R V] {k : ℕ} {κ : Type}
    [Fintype κ] (b : Module.Basis (Fin k) R V) (g : κ → V) (v : κ → R) :
    (columnMatrix b g).mulVec v = b.equivFun (∑ q, v q • g q) := by
  funext p
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

/-- The product of the matrix of a family of vectors with a matrix is the matrix of the
combinations of the vectors given by the columns. -/
theorem columnMatrix_mul {V : Type} [AddCommGroup V] [Module R V] {k : ℕ} {κ κ' : Type}
    [Fintype κ] (b : Module.Basis (Fin k) R V) (g : κ → V) (A : Matrix κ κ' R) :
    columnMatrix b g * A = columnMatrix b fun q => ∑ p, A p q • g p := by
  ext p q
  exact congrFun (columnMatrix_mulVec b g fun p => A p q) p

variable {N : ℕ → ℕ} (c : ∀ i, Module.Basis (Fin (N i)) R (D.X i))

/-- The product of the matrix of a differential with the matrix of a family of chains is the
matrix of the boundaries. -/
theorem basisMatrix_mul_columnMatrix {κ : Type} (i : ℕ) (g : κ → D.X (i + 1)) :
    basisMatrix D c i * columnMatrix (c (i + 1)) g =
      columnMatrix (c i) fun q => (D.d (i + 1) i).hom (g q) := by
  ext p q
  exact congrFun (basisMatrix_mulVec_equivFun D c i (g q)) p

/-- The images of the basis vectors of the model complex under a chain map: a chain `x₀` in
degree `0`, chains `z j` followed by a chain `η` in degree `1`, and chains `w j` in degree
`2`. -/
noncomputable def modelImage {n : ℕ} (x₀ : D.X 0) (η : D.X 1) (z : Fin n → D.X 1)
    (w : Fin n → D.X 2) : ∀ i, Fin (modelRank n i) → D.X i
  | 0 => fun _ => x₀
  | 1 => fun q => if h : (q : ℕ) < n then z ⟨q, h⟩ else η
  | 2 => fun q => w ⟨q, q.isLt⟩
  | _ + 3 => fun _ => 0

/-- **The torsion of a complex with homology `R / a` in degree `0`, the cokernel of a square
matrix `P` in degree `1`, and nothing else.**  Let `D` be a complex of based free modules of finite
rank over a domain `R` that vanishes above some degree, and `ι` a homomorphism from `R` to a field
`K` with `ι a ≠ 0` and `ι (det P) ≠ 0`.  Then `K ⊗ D` is acyclic, and its torsion for the bases
`1 ⊗ c i` is `det P / a` up to a unit of `R`. -/
theorem exists_unit_acyclicTorsion_extendScalars_eq_det_div [IsDomain R]
    (D : ChainComplex (ModuleCat.{0} R) ℕ) {N : ℕ → ℕ}
    (c : ∀ i, Module.Basis (Fin (N i)) R (D.X i)) (m : ℕ) (hm : ∀ i, m < i → N i = 0)
    (a : R) (ha : ι a ≠ 0) {n : ℕ} (P : Matrix (Fin n) (Fin n) R) (hP : ι P.det ≠ 0)
    (h0 : Nonempty (D.homology 0 ≃ₗ[R] R ⧸ Ideal.span {a}))
    (h1 : Nonempty (D.homology 1 ≃ₗ[R] (Fin n → R) ⧸ LinearMap.range P.mulVecLin))
    (h2 : ∀ i, 2 ≤ i → Subsingleton (D.homology i)) :
    (ExtendScalars.complex ι D).Acyclic ∧
      ∃ u : Rˣ, acyclicTorsion (ExtendScalars.complex ι D)
        (fun i => ExtendScalars.basis ι (c i)) = ι u * ι P.det / ι a := by
  obtain ⟨e0⟩ := h0
  obtain ⟨e1⟩ := h1
  have ha0 : a ≠ 0 := fun h => ha (by rw [h, map_zero])
  have hP0 : P.det ≠ 0 := fun h => hP (by rw [h, map_zero])
  obtain ⟨x₀, η, z, w, hη, hz, hw, hQ0s, hQ0i, hQ1s, hQ1i⟩ :=
    exists_generators_of_homology D a P e0 e1
  have hQ2 : ∀ i, 1 ≤ i → ∀ x : D.X (i + 1), (D.d (i + 1) i).hom x = 0 →
      ∃ y, x = (D.d (i + 1 + 1) (i + 1)).hom y := by
    intro i hi x hx
    obtain ⟨y, rfl⟩ := exists_cycle_of_d_eq_zero D i x hx
    have hsub := h2 (i + 1) (by omega)
    obtain ⟨y', hy'⟩ := (homologyπ_eq_zero_iff D (i + 1) y).1 (Subsingleton.elim _ _)
    exact ⟨y', hy'.symm⟩
  -- the chain map from the model complex
  set g := modelImage D x₀ η z w with hg
  have hcomm : ∀ i, basisMatrix D c i * columnMatrix (c (i + 1)) (g (i + 1)) =
      columnMatrix (c i) (g i) * modelMatrix a P i := by
    intro i
    match i with
    | 0 =>
      rw [basisMatrix_mul_columnMatrix, columnMatrix_mul]
      congr 1
      funext q
      rw [sum_modelRank_zero, modelMatrix_zero_apply]
      change (D.d 1 0).hom (if h : (q : ℕ) < n then z ⟨q, h⟩ else η) = _ • x₀
      by_cases h : (q : ℕ) < n
      · rw [dif_pos h, hz, if_neg (by omega), zero_smul]
      · have hq : (q : ℕ) = n := by
          have h' := q.isLt
          change (q : ℕ) < n + 1 at h'
          omega
        rw [dif_neg h, hη, if_pos hq]
    | 1 =>
      rw [basisMatrix_mul_columnMatrix, columnMatrix_mul]
      congr 1
      funext q
      rw [sum_modelRank_one, modelMatrix_one_apply, dif_neg (lt_irrefl n), zero_smul, add_zero]
      refine (hw ⟨q, q.isLt⟩).trans (Finset.sum_congr rfl fun j _ => ?_)
      rw [modelMatrix_one_apply, dif_pos j.isLt]
      change _ = _ • (if h : (j : ℕ) < n then z ⟨j, h⟩ else η)
      rw [dif_pos j.isLt]
    | i + 2 =>
      ext p q
      exact q.elim0
  -- coordinates of boundaries
  have hd : ∀ i (w' : Fin (N (i + 1)) → R), (basisMatrix D c i).mulVec w' =
      (c i).equivFun ((D.d (i + 1) i).hom ((c (i + 1)).equivFun.symm w')) := by
    intro i w'
    rw [← basisMatrix_mulVec_equivFun, LinearEquiv.apply_symm_apply]
  have hsurj₀ : ∀ x : Fin (N 0) → R, ∃ y w', x = (columnMatrix (c 0) (g 0)).mulVec y +
      (basisMatrix D c 0).mulVec w' := by
    intro x
    obtain ⟨r, y', hx⟩ := hQ0s ((c 0).equivFun.symm x)
    refine ⟨fun _ => r, (c 1).equivFun y', ?_⟩
    rw [columnMatrix_mulVec, basisMatrix_mulVec_equivFun, ← map_add, sum_modelRank_zero]
    change x = (c 0).equivFun (r • x₀ + _)
    rw [← hx, LinearEquiv.apply_symm_apply]
  have hinj₀ : ∀ y : Fin (modelRank n 0) → R,
      (∃ w', (columnMatrix (c 0) (g 0)).mulVec y = (basisMatrix D c 0).mulVec w') →
        ∃ v, y = (modelMatrix a P 0).mulVec v := by
    rintro y ⟨w', hw'⟩
    rw [columnMatrix_mulVec, sum_modelRank_zero, hd] at hw'
    obtain ⟨s, hs⟩ := hQ0i _ _ ((c 0).equivFun.injective hw')
    refine ⟨Pi.single ⟨n, Nat.lt_succ_self n⟩ s, ?_⟩
    funext p
    rw [modelMatrix_zero_mulVec a P _ p ⟨n, Nat.lt_succ_self n⟩ rfl, Pi.single_eq_same, ← hs]
    exact congrArg y (Fin.ext (by
      have h := p.isLt
      change (p : ℕ) < 1 at h
      change (p : ℕ) = 0
      omega))
  have hsurj : ∀ i (x : Fin (N (i + 1)) → R), (basisMatrix D c i).mulVec x = 0 →
      ∃ y w', (modelMatrix a P i).mulVec y = 0 ∧
        x = (columnMatrix (c (i + 1)) (g (i + 1))).mulVec y +
          (basisMatrix D c (i + 1)).mulVec w' := by
    intro i x hx
    rw [hd, LinearEquiv.map_eq_zero_iff] at hx
    match i with
    | 0 =>
      obtain ⟨v, y', hX⟩ := hQ1s _ hx
      refine ⟨fun q => if h : (q : ℕ) < n then v ⟨q, h⟩ else 0, (c 2).equivFun y', ?_, ?_⟩
      · funext p
        rw [modelMatrix_zero_mulVec a P _ p ⟨n, Nat.lt_succ_self n⟩ rfl, dif_neg (lt_irrefl n),
          mul_zero]
        rfl
      · rw [columnMatrix_mulVec, basisMatrix_mulVec_equivFun, ← map_add, sum_modelRank_one,
          dif_neg (lt_irrefl n), zero_smul, add_zero]
        have hsum : ∑ j : Fin n, (if h : ((⟨j, Nat.lt_succ_of_lt j.isLt⟩ :
            Fin (modelRank n 1)) : ℕ) < n then v ⟨j, h⟩ else 0) •
              g 1 ⟨j, Nat.lt_succ_of_lt j.isLt⟩ = ∑ j, v j • z j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [dif_pos j.isLt]
          change _ • (if h : (j : ℕ) < n then z ⟨j, h⟩ else η) = _
          rw [dif_pos j.isLt]
        rw [hsum, ← hX, LinearEquiv.apply_symm_apply]
    | i + 1 =>
      obtain ⟨y', hX⟩ := hQ2 (i + 1) (by omega) _ hx
      refine ⟨0, (c (i + 1 + 1 + 1)).equivFun y', Matrix.mulVec_zero _, ?_⟩
      rw [Matrix.mulVec_zero, zero_add, basisMatrix_mulVec_equivFun, ← hX,
        LinearEquiv.apply_symm_apply]
  have hinj : ∀ i (y : Fin (modelRank n (i + 1)) → R), (modelMatrix a P i).mulVec y = 0 →
      (∃ w', (columnMatrix (c (i + 1)) (g (i + 1))).mulVec y =
        (basisMatrix D c (i + 1)).mulVec w') → ∃ v, y = (modelMatrix a P (i + 1)).mulVec v := by
    intro i y hy hw'
    match i with
    | 0 =>
      obtain ⟨w', hw'⟩ := hw'
      have hlast : y ⟨n, Nat.lt_succ_self n⟩ = 0 := by
        have h := congrFun hy ⟨0, Nat.one_pos⟩
        rw [modelMatrix_zero_mulVec a P y _ ⟨n, Nat.lt_succ_self n⟩ rfl] at h
        exact (mul_eq_zero.1 h).resolve_left ha0
      rw [columnMatrix_mulVec, sum_modelRank_one, hlast, zero_smul, add_zero, hd] at hw'
      have hsum : ∑ j : Fin n, y ⟨j, Nat.lt_succ_of_lt j.isLt⟩ •
          g 1 ⟨j, Nat.lt_succ_of_lt j.isLt⟩ =
            ∑ j : Fin n, y ⟨j, Nat.lt_succ_of_lt j.isLt⟩ • z j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        change _ • (if h : (j : ℕ) < n then z ⟨j, h⟩ else η) = _
        rw [dif_pos j.isLt]
      rw [hsum] at hw'
      obtain ⟨u, hu⟩ := hQ1i (fun j => y ⟨j, Nat.lt_succ_of_lt j.isLt⟩) _
        ((c 1).equivFun.injective hw')
      refine ⟨fun q => u ⟨q, q.isLt⟩, ?_⟩
      funext p
      rw [modelMatrix_one_mulVec]
      by_cases h : (p : ℕ) < n
      · rw [dif_pos h]
        exact congrFun hu ⟨p, h⟩
      · rw [dif_neg h]
        have hp : p = ⟨n, Nat.lt_succ_self n⟩ :=
          Fin.ext (by have h' := p.isLt; change (p : ℕ) < n + 1 at h'; change (p : ℕ) = n; omega)
        rw [hp, hlast]
    | 1 =>
      have hy' : P.mulVec (fun q : Fin n => y ⟨q, q.isLt⟩) = 0 := by
        funext p
        have h := congrFun hy ⟨p, Nat.lt_succ_of_lt p.isLt⟩
        rw [modelMatrix_one_mulVec, dif_pos p.isLt] at h
        exact h
      have hy0 := Matrix.eq_zero_of_mulVec_eq_zero hP0 hy'
      refine ⟨0, ?_⟩
      rw [Matrix.mulVec_zero]
      funext q
      exact congrFun hy0 ⟨q, q.isLt⟩
    | i + 2 => exact ⟨0, funext fun q => q.elim0⟩
  have hmN : ∀ i, max m 2 < i → N i = 0 := fun i hi => hm i (lt_of_le_of_lt (le_max_left m 2) hi)
  have hmN' : ∀ i, max m 2 < i → modelRank n i = 0 := by
    intro i hi
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 3 := ⟨i - 3, by have := le_max_right m 2; omega⟩
    rfl
  obtain ⟨hiff, u, hu⟩ := exists_unit_acyclicTorsion_eq_of_quasiIso ι (basisMatrix D c)
    (basisMatrix_mul D c) (modelMatrix a P) (modelMatrix_mul a P)
    (fun i => columnMatrix (c i) (g i)) hcomm hsurj₀ hinj₀ hsurj hinj (max m 2) hmN hmN'
  obtain ⟨hbr_iff, hbr⟩ := acyclicTorsion_extendScalars_eq_matrixComplex ι D c m hm
  obtain ⟨hcg_iff, hcg⟩ := acyclicTorsion_matrixComplex_congr
    (fun i => modelMatrix_map a P ι i) (map_mul_map_eq_zero ι (modelMatrix_mul a P))
    (modelMatrix_mul (ι a) (P.map ι))
  have hdet : (P.map ι).det = ι P.det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  obtain ⟨hacy, hval⟩ := acyclicTorsion_modelMatrix (ι a) ha (P.map ι) (by rw [hdet]; exact hP)
  refine ⟨hbr_iff.2 (hiff.2 (hcg_iff.2 hacy)), u, ?_⟩
  rw [hbr, hu, hcg, hval, hdet, mul_div_assoc]

end Comparison

end Torsion
