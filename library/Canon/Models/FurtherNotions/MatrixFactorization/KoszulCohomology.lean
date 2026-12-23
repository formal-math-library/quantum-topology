/-
The cohomology of Koszul factorizations with zero potential.
-/
import Canon.Lemmas.MatrixFactorization.KoszulRegular
import Canon.Models.FurtherNotions.MatrixFactorization.Cohomology

/-!
# The cohomology of Koszul factorizations given by matrices

Let `a₁, …, a_m` and `b₁, …, b_m` be elements of a commutative ring `R` with `∑ aᵢ bᵢ = 0`, and
choose one element `cᵢ` of every pair `(aᵢ, bᵢ)`. If `c₁, …, c_m` form a weakly regular sequence in
some order, the cohomology of the Koszul factorization `{a, b}`, the tensor product of the
factorizations `R --aᵢ--> R{kᵢ} --bᵢ--> R`, is `R / (c₁, …, c_m)`. It lies in one parity, that of
the product of the odd generators of the factors with `cᵢ = aᵢ` and the even generators of the
others.

## Main results

* `FreeFactorization.koszulCohomologyEquiv`: its isomorphism with `R / (c₁, …, c_m)` for a Koszul
  factorization.
* `FreeFactorization.koszulZeroCohomologyEquiv`: the case `b = 0` with `a₁, …, a_m` weakly regular.
* `FreeFactorization.parity_koszulIndex`, `FreeFactorization.deg_koszulIndex`: the parity and the
  degree of its generator.
-/

open Matrix

namespace FreeFactorization

universe u

variable {R : Type u} [CommRing R] {w : R}

/-- The first component of the differential of a tensor product with `R --a--> R{k} --b--> R`. -/
theorem tensor_rankOne_mulVec_zero (M : FreeFactorization R w) (a b : R) (k : ℤ)
    (v : M.ι × Fin 2 → R) (x : M.ι) :
    ((M.tensor (rankOne a b k)).d *ᵥ v) (x, (0 : Fin 2)) =
      (M.d *ᵥ fun y => v (y, 0)) x + b * (M.sign *ᵥ fun y => v (y, 1)) x := by
  change ∑ p : M.ι × Fin 2, (M.d x p.1 * (1 : Matrix (Fin 2) (Fin 2) R) 0 p.2 +
    M.sign x p.1 * (!![0, b; a, 0] : Matrix (Fin 2) (Fin 2) R) 0 p.2) * v p = _
  rw [Fintype.sum_prod_type, mulVec, mulVec, dotProduct, dotProduct, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fin.sum_univ_two]
  simp
  ring

/-- The second component of the differential of a tensor product with `R --a--> R{k} --b--> R`. -/
theorem tensor_rankOne_mulVec_one (M : FreeFactorization R w) (a b : R) (k : ℤ)
    (v : M.ι × Fin 2 → R) (x : M.ι) :
    ((M.tensor (rankOne a b k)).d *ᵥ v) (x, (1 : Fin 2)) =
      (M.d *ᵥ fun y => v (y, 1)) x + a * (M.sign *ᵥ fun y => v (y, 0)) x := by
  change ∑ p : M.ι × Fin 2, (M.d x p.1 * (1 : Matrix (Fin 2) (Fin 2) R) 1 p.2 +
    M.sign x p.1 * (!![0, b; a, 0] : Matrix (Fin 2) (Fin 2) R) 1 p.2) * v p = _
  rw [Fintype.sum_prod_type, mulVec, mulVec, dotProduct, dotProduct, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fin.sum_univ_two]
  simp
  ring

/-- The sign matrix multiplies a coordinate by the sign of its parity. -/
theorem sign_mulVec (M : FreeFactorization R w) (v : M.ι → R) (x : M.ι) :
    (M.sign *ᵥ v) x = (if M.parity x = 0 then 1 else -1) * v x := by
  rw [sign, mulVec_diagonal]

/-- The basis vector of a Koszul factorization with the odd generator in the factors where `f` is
`true` and the even generator in the others. -/
def koszulIndex : (m : ℕ) → (a b : Fin m → R) → (k : Fin m → ℤ) → (f : Fin m → Bool) →
    (koszul m a b k).ι
  | 0, _, _, _, _ => ()
  | m + 1, a, b, k, f => (koszulIndex m (Fin.init a) (Fin.init b) (Fin.init k) (Fin.init f),
      (if f (Fin.last m) then 1 else 0 : Fin 2))

/-- The parity of this basis vector is the number of the odd generators. -/
theorem parity_koszulIndex : ∀ (m : ℕ) (a b : Fin m → R) (k : Fin m → ℤ) (f : Fin m → Bool),
    (koszul m a b k).parity (koszulIndex m a b k f) = ∑ i, if f i then 1 else 0
  | 0, _, _, _, _ => rfl
  | m + 1, a, b, k, f => by
    refine Eq.trans (congrArg₂ (· + ·) (parity_koszulIndex m _ _ _ _) ?_)
      (Fin.sum_univ_castSucc fun i => if f i then (1 : ZMod 2) else 0).symm
    cases hf : f (Fin.last m)
    · exact congrArg (fun c : Bool => (![0, 1] : Fin 2 → ZMod 2) (if c then 1 else 0)) hf
    · exact congrArg (fun c : Bool => (![0, 1] : Fin 2 → ZMod 2) (if c then 1 else 0)) hf

/-- The degree of this basis vector is the sum of the shifts of the odd generators. -/
theorem deg_koszulIndex : ∀ (m : ℕ) (a b : Fin m → R) (k : Fin m → ℤ) (f : Fin m → Bool),
    (koszul m a b k).deg (koszulIndex m a b k f) = ∑ i, if f i then k i else 0
  | 0, _, _, _, _ => rfl
  | m + 1, a, b, k, f => by
    refine Eq.trans (congrArg₂ (· + ·) (deg_koszulIndex m _ _ _ _) ?_)
      (Fin.sum_univ_castSucc fun i => if f i then k i else 0).symm
    cases hf : f (Fin.last m)
    · exact congrArg (fun c : Bool => (![0, k (Fin.last m)] : Fin 2 → ℤ) (if c then 1 else 0)) hf
    · exact congrArg (fun c : Bool => (![0, k (Fin.last m)] : Fin 2 → ℤ) (if c then 1 else 0)) hf

/-- The pairs `(aᵢ, bᵢ)` with the choices `f i`, the last pair first. -/
def koszulPairs : (m : ℕ) → (a b : Fin m → R) → (f : Fin m → Bool) → List (R × R × Bool)
  | 0, _, _, _ => []
  | m + 1, a, b, f => (a (Fin.last m), b (Fin.last m), f (Fin.last m)) ::
      koszulPairs m (Fin.init a) (Fin.init b) (Fin.init f)

/-- The sign matrix is an involution on vectors. -/
theorem sign_mulVec_sign (M : FreeFactorization R w) (v : M.ι → R) :
    M.sign *ᵥ (M.sign *ᵥ v) = v := by
  rw [mulVec_mulVec, sign_mul_sign, one_mulVec]

/-- The vectors on the basis of `M ⊗ (R ⇄ R)` are pairs of vectors on the basis of `M`: the
coordinates at the even generator, and the coordinates at the odd generator with the signs of the
parities of `M`. -/
def splitEquiv (M : FreeFactorization R w) : (M.ι × Fin 2 → R) ≃ₗ[R] (M.ι → R) × (M.ι → R) where
  toFun v := (fun y => v (y, 0), M.sign *ᵥ fun y => v (y, 1))
  map_add' v v' := Prod.ext rfl (mulVec_add M.sign (fun y => v (y, 1)) fun y => v' (y, 1))
  map_smul' r v := Prod.ext rfl (mulVec_smul M.sign r fun y => v (y, 1))
  invFun p z := if z.2 = 0 then p.1 z.1 else (M.sign *ᵥ p.2) z.1
  left_inv v := by
    funext ⟨y, i⟩
    fin_cases i
    · rfl
    · exact congrFun (M.sign_mulVec_sign fun y => v (y, 1)) y
  right_inv p := Prod.ext rfl (M.sign_mulVec_sign p.2)

/-- The differential of `M ⊗ (R --a--> R{k} --b--> R)` in these coordinates. -/
theorem splitEquiv_mulVec (M : FreeFactorization R w) (a b : R) (k : ℤ) (v : M.ι × Fin 2 → R) :
    splitEquiv M ((M.tensor (rankOne a b k)).d *ᵥ v) =
      (M.d *ᵥ (splitEquiv M v).1 + b • (splitEquiv M v).2,
        a • (splitEquiv M v).1 - M.d *ᵥ (splitEquiv M v).2) := by
  refine Prod.ext (funext fun y => tensor_rankOne_mulVec_zero M a b k v y) ?_
  have h : (fun y => ((M.tensor (rankOne a b k)).d *ᵥ v) (y, (1 : Fin 2))) =
      M.d *ᵥ (fun y => v (y, 1)) + a • (M.sign *ᵥ fun y => v (y, 0)) :=
    funext fun y => tensor_rankOne_mulVec_one M a b k v y
  refine (congrArg (fun z => M.sign *ᵥ z) h).trans ?_
  change _ = a • (fun y => v (y, 0)) - M.d *ᵥ (M.sign *ᵥ fun y => v (y, 1))
  rw [mulVec_add, mulVec_smul, sign_mulVec_sign, mulVec_mulVec, mulVec_mulVec, d_mul_sign,
    neg_mulVec, sub_neg_eq_add, add_comm]

/-- The Koszul factorization given by its matrix is the one on the sum of copies of `R`, and the
coordinate at the basis vector of `f` is the component of the choices `f`, up to a sign. -/
theorem exists_linearEquiv_kos : ∀ (m : ℕ) (a b : Fin m → R) (k : Fin m → ℤ) (f : Fin m → Bool),
    ∃ (e : ((koszul m a b k).ι → R) ≃ₗ[R]
        MatrixFactorization.Kos.Carrier R (koszulPairs m a b f)) (u : ℤˣ),
      (∀ v, MatrixFactorization.Kos.diff R (koszulPairs m a b f) (e v) =
        e ((koszul m a b k).d *ᵥ v)) ∧
      ∀ v, MatrixFactorization.Kos.proj R (koszulPairs m a b f) (e v) =
        u • v (koszulIndex m a b k f)
  | 0, a, b, k, f => ⟨LinearEquiv.funUnique Unit R R, 1, fun v =>
      (congrFun (zero_mulVec (α := R) (m := Unit) (n := Unit) v) ()).symm,
      fun v => (one_smul _ _).symm⟩
  | m + 1, a, b, k, f => by
    obtain ⟨e, u, he, hu⟩ := exists_linearEquiv_kos m (Fin.init a) (Fin.init b) (Fin.init k)
      (Fin.init f)
    let M := koszul m (Fin.init a) (Fin.init b) (Fin.init k)
    refine ⟨(splitEquiv M).trans (e.prodCongr e),
      if f (Fin.last m) then
        (if M.parity (koszulIndex m (Fin.init a) (Fin.init b) (Fin.init k) (Fin.init f)) = 0 then 1
          else -1) * u else u, fun v => ?_, fun v => ?_⟩
    · have h := splitEquiv_mulVec M (a (Fin.last m)) (b (Fin.last m)) (k (Fin.last m)) v
      refine Eq.trans ?_ (congrArg (e.prodCongr e) h).symm
      refine Prod.ext ?_ ?_
      · change MatrixFactorization.Kos.diff R
            (koszulPairs m (Fin.init a) (Fin.init b) (Fin.init f)) (e (splitEquiv M v).1) +
          b (Fin.last m) • e (splitEquiv M v).2 =
            e (M.d *ᵥ (splitEquiv M v).1 + b (Fin.last m) • (splitEquiv M v).2)
        rw [map_add, map_smul, he]
      · change a (Fin.last m) • e (splitEquiv M v).1 -
          MatrixFactorization.Kos.diff R
            (koszulPairs m (Fin.init a) (Fin.init b) (Fin.init f)) (e (splitEquiv M v).2) =
            e (a (Fin.last m) • (splitEquiv M v).1 - M.d *ᵥ (splitEquiv M v).2)
        rw [map_sub, map_smul, he]
    · have h₂ : MatrixFactorization.Kos.proj R (koszulPairs (m + 1) a b f)
          (e (splitEquiv M v).1, e (splitEquiv M v).2) = bif f (Fin.last m) then
            MatrixFactorization.Kos.proj R (koszulPairs m (Fin.init a) (Fin.init b) (Fin.init f))
              (e (splitEquiv M v).2)
          else MatrixFactorization.Kos.proj R
            (koszulPairs m (Fin.init a) (Fin.init b) (Fin.init f)) (e (splitEquiv M v).1) :=
        MatrixFactorization.Kos.proj_cons R _ _ _
      refine h₂.trans ?_
      rw [hu, hu]
      let x := koszulIndex m (Fin.init a) (Fin.init b) (Fin.init k) (Fin.init f)
      change (bif f (Fin.last m) then u • (M.sign *ᵥ fun y => v (y, (1 : Fin 2))) x
        else u • v (x, (0 : Fin 2))) =
          (if f (Fin.last m) then (if M.parity x = 0 then 1 else -1) * u else u) •
            v (x, (if f (Fin.last m) then 1 else 0 : Fin 2))
      cases hf : f (Fin.last m)
      · rfl
      · simp only [cond_true, if_true, sign_mulVec]
        split_ifs
        · rw [one_mul, one_mul]
        · rw [neg_one_mul, neg_one_mul, smul_neg, Units.neg_smul]

omit [CommRing R] in
/-- The list of the pairs `(aᵢ, bᵢ)` with their choices is the one of the function, reversed. -/
theorem koszulPairs_eq : ∀ (m : ℕ) (a b : Fin m → R) (f : Fin m → Bool),
    koszulPairs m a b f = (List.ofFn fun i => (a i, b i, f i)).reverse
  | 0, _, _, _ => rfl
  | m + 1, a, b, f => by
    rw [koszulPairs, koszulPairs_eq m, List.ofFn_succ', List.concat_eq_append, List.reverse_append]
    rfl

/-- The chosen elements of the pairs `(aᵢ, bᵢ)`: `aᵢ` where `f i` is `true`, else `bᵢ`. -/
def koszulChoice {m : ℕ} (a b : Fin m → R) (f : Fin m → Bool) (i : Fin m) : R :=
  bif f i then a i else b i

section Cohomology

variable {m : ℕ} {a b : Fin m → R} {f : Fin m → Bool}

/-- The ideal of the chosen elements of the list is the ideal of the chosen elements. -/
theorem ofList_koszulPairs :
    (Ideal.ofList ((koszulPairs m a b f).map MatrixFactorization.Kos.chosen) • ⊤ :
      Submodule R R) = Ideal.span (Set.range (koszulChoice a b f)) := by
  rw [smul_eq_mul, Ideal.mul_top]
  refine congrArg Ideal.span (Set.ext fun r => ?_)
  simp only [koszulPairs_eq, Set.mem_ofPred_eq, List.mem_map, List.mem_reverse, List.mem_ofFn,
    Set.mem_range, exists_exists_eq_and]
  rfl

/-- If the chosen elements form a weakly regular sequence in some order, so do the chosen elements
of a list that is a permutation of the list of the pairs. -/
theorem exists_perm_isWeaklyRegular {σ : Equiv.Perm (Fin m)}
    (h : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn (koszulChoice a b f ∘ σ))) :
    ∃ l, (koszulPairs m a b f).Perm l ∧
      RingTheory.Sequence.IsWeaklyRegular R (l.map MatrixFactorization.Kos.chosen) := by
  refine ⟨List.ofFn ((fun i => (a i, b i, f i)) ∘ σ), ?_, ?_⟩
  · rw [koszulPairs_eq]
    exact (List.reverse_perm _).trans (σ.ofFn_comp_perm _).symm
  · rwa [List.map_ofFn]

/-- The potential of the list of the pairs is `∑ aᵢ bᵢ`. -/
theorem potential_koszulPairs :
    MatrixFactorization.Kos.potential (koszulPairs m a b f) = ∑ i, a i * b i := by
  rw [koszulPairs_eq, MatrixFactorization.Kos.potential, List.map_reverse, List.sum_reverse,
    List.map_ofFn, List.sum_ofFn]
  rfl

variable (k : Fin m → ℤ) {σ : Equiv.Perm (Fin m)}
  (h : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn (koszulChoice a b f ∘ σ)))
  (h₀ : ∑ i, a i * b i = 0)

include h h₀

/-- The coordinate of a coboundary at the basis vector of the choices lies in the ideal of the
chosen elements. -/
theorem koszul_mulVec_mem (v : (koszul m a b k).ι → R) :
    ((koszul m a b k).d *ᵥ v) (koszulIndex m a b k f) ∈
      Ideal.span (Set.range (koszulChoice a b f)) := by
  obtain ⟨e, u, he, hu⟩ := exists_linearEquiv_kos m a b k f
  have h₁ := MatrixFactorization.Kos.proj_diff_mem (exists_perm_isWeaklyRegular h)
    (fun r => by rw [potential_koszulPairs, h₀, zero_smul]) (e v)
  rw [he, hu, ofList_koszulPairs] at h₁
  have h₂ := Submodule.smul_of_tower_mem _ (u⁻¹ : ℤˣ) h₁
  rwa [smul_smul, inv_mul_cancel, one_smul] at h₂

/-- A cocycle whose coordinate at the basis vector of the choices lies in the ideal of the chosen
elements is a coboundary. -/
theorem exists_koszul_mulVec_eq (z : (koszul m a b k).ι → R) (hz : (koszul m a b k).d *ᵥ z = 0)
    (hm : z (koszulIndex m a b k f) ∈ Ideal.span (Set.range (koszulChoice a b f))) :
    ∃ y, (koszul m a b k).d *ᵥ y = z := by
  obtain ⟨e, u, he, hu⟩ := exists_linearEquiv_kos m a b k f
  obtain ⟨y, hy⟩ := MatrixFactorization.Kos.exists_diff_eq (exists_perm_isWeaklyRegular h)
    (fun r => by rw [potential_koszulPairs, h₀, zero_smul]) (e z) (by rw [he, hz, map_zero]) (by
      rw [hu, ofList_koszulPairs]
      exact Submodule.smul_of_tower_mem _ u hm)
  refine ⟨e.symm y, e.injective ?_⟩
  rw [← he, e.apply_symm_apply, hy]

/-- Every element of `R` is, modulo the ideal of the chosen elements, the coordinate of a cocycle at
the basis vector of the choices. -/
theorem exists_koszul_cocycle (r : R) :
    ∃ z, (koszul m a b k).d *ᵥ z = 0 ∧
      z (koszulIndex m a b k f) - r ∈ Ideal.span (Set.range (koszulChoice a b f)) := by
  obtain ⟨e, u, he, hu⟩ := exists_linearEquiv_kos m a b k f
  obtain ⟨z, hz, hr⟩ := MatrixFactorization.Kos.exists_cocycle (exists_perm_isWeaklyRegular h)
    (fun r => by rw [potential_koszulPairs, h₀, zero_smul]) (u • r)
  refine ⟨e.symm z, e.injective ?_, ?_⟩
  · rw [← he, e.apply_symm_apply, hz, map_zero]
  · have h₁ := hu (e.symm z)
    rw [e.apply_symm_apply] at h₁
    rw [h₁, ← smul_sub, ofList_koszulPairs] at hr
    have h₂ := Submodule.smul_of_tower_mem _ (u⁻¹ : ℤˣ) hr
    rwa [smul_smul, inv_mul_cancel, one_smul] at h₂

/-- The cohomology of a Koszul factorization with `∑ aᵢ bᵢ = 0` whose chosen elements form, in some
order, a weakly regular sequence: it is the quotient of `R` by the ideal of the chosen elements,
through the coordinate at the basis vector of the choices. -/
noncomputable def koszulCohomologyEquiv :
    (koszul m a b k).Cohomology ≃ₗ[R] R ⧸ Ideal.span (Set.range (koszulChoice a b f)) := by
  let φ : LinearMap.ker (koszul m a b k).d.mulVecLin →ₗ[R]
      R ⧸ Ideal.span (Set.range (koszulChoice a b f)) :=
    (Submodule.mkQ _).comp ((LinearMap.proj (koszulIndex m a b k f)).comp (Submodule.subtype _))
  refine (Submodule.quotEquivOfEq _ (LinearMap.ker φ) ?_).trans
    (φ.quotKerEquivOfSurjective fun r => ?_)
  · ext z
    change (∃ y, (koszul m a b k).d *ᵥ y = z.1) ↔
      Submodule.Quotient.mk (z.1 (koszulIndex m a b k f)) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨fun ⟨y, hy⟩ => hy ▸ koszul_mulVec_mem k h h₀ y,
      exists_koszul_mulVec_eq k h h₀ z.1 z.2⟩
  · obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ r
    obtain ⟨z, hz, hr⟩ := exists_koszul_cocycle k h h₀ r
    exact ⟨⟨z, hz⟩, (Submodule.Quotient.eq _).2 hr⟩

/-- The class of a cocycle `z` corresponds to the class of its coordinate at the basis vector of the
choices. -/
theorem koszulCohomologyEquiv_mk (z : LinearMap.ker (koszul m a b k).d.mulVecLin) :
    koszulCohomologyEquiv k h h₀ (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (z.1 (koszulIndex m a b k f)) :=
  rfl

end Cohomology

/-- The cohomology of the Koszul factorization of a weakly regular sequence `a₁, …, a_m` and of the
zero sequence is `R / (a₁, …, a_m)`, through the coordinate at the product of the odd generators. -/
noncomputable def koszulZeroCohomologyEquiv {m : ℕ} {a : Fin m → R} (k : Fin m → ℤ)
    (h : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn a)) :
    (koszul m a 0 k).Cohomology ≃ₗ[R] R ⧸ Ideal.span (Set.range a) :=
  koszulCohomologyEquiv (f := fun _ => true) (σ := 1) k h
    (Finset.sum_eq_zero fun _ _ => mul_zero _)

end FreeFactorization
