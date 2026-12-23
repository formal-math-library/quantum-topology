import Canon.Lemmas.TensorTower.Spin

/-!
# Permutations of the spins

A permutation `σ` of `Fin n` acts on the infinite tensor power of `M_n(ℂ)` at every site at once,
sending the matrix unit `E_{kl}` of each site to `E_{σ k, σ l}`. The action preserves the trace
and the local algebras, and fixes the levels and the Jones projections of the spin tower. The
relative commutants of a group–subgroup subfactor are its fixed points for the permutations of
the cosets.

## Main definitions

* `TensorTower.permute σ`: the star-endomorphism of a permutation.

## Main results

* `TensorTower.permute_mul`, `TensorTower.permute_one`: it is an action.
* `TensorTower.tr_permute`, `TensorTower.permute_mem_spinLevel`, `TensorTower.permute_spinJones`.
-/

namespace TensorTower

variable {n : ℕ} {T T' : Finset ℕ}

/-- The action of a permutation on the configurations of `T`. -/
def permuteConfig (σ : Equiv.Perm (Fin n)) (T : Finset ℕ) : Config n T ≃ Config n T :=
  Equiv.piCongrRight fun _ => σ

/-- The value of a permuted configuration. -/
theorem permuteConfig_apply (σ : Equiv.Perm (Fin n)) (p : Config n T) (m : T) :
    permuteConfig σ T p m = σ (p m) := rfl

/-- The action of a permutation on the local algebra of `T`. -/
noncomputable def permuteLoc (σ : Equiv.Perm (Fin n)) (T : Finset ℕ) :
    Loc n T →⋆ₐ[ℂ] Loc n T where
  toFun x := x.submatrix (permuteConfig σ⁻¹ T) (permuteConfig σ⁻¹ T)
  map_one' := Matrix.submatrix_one_equiv _
  map_mul' x y := (Matrix.submatrix_mul_equiv x y _ _ _).symm
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    show (c • (1 : Loc n T)).submatrix _ _ = c • (1 : Loc n T)
    funext p q
    simp [Matrix.one_apply]
  map_star' x := (Matrix.conjTranspose_submatrix x _ _).symm

/-- The entries of a permuted local operator. -/
theorem permuteLoc_apply (σ : Equiv.Perm (Fin n)) (x : Loc n T) (p q : Config n T) :
    permuteLoc σ T x p q = x (permuteConfig σ⁻¹ T p) (permuteConfig σ⁻¹ T q) := rfl

/-- The action commutes with the inclusions of local algebras. -/
theorem permuteLoc_incl (σ : Equiv.Perm (Fin n)) (h : T ⊆ T') (x : Loc n T) :
    permuteLoc σ T' (incl h x) = incl h (permuteLoc σ T x) := by
  funext p q
  rw [permuteLoc_apply, incl_apply, incl_apply, inclFun_apply, inclFun_apply, permuteLoc_apply]
  have h1 : AgreeOff T (permuteConfig σ⁻¹ T' p) (permuteConfig σ⁻¹ T' q) ↔ AgreeOff T p q := by
    refine forall₂_congr fun m _ => ?_
    rw [permuteConfig_apply, permuteConfig_apply, EmbeddingLike.apply_eq_iff_eq]
  simp only [h1]
  rfl

/-- The underlying function of the action of a permutation. -/
noncomputable def permuteFun (σ : Equiv.Perm (Fin n)) : TensorTower n → TensorTower n :=
  DirectLimit.lift (fun _ _ (h : _ ≤ _) => incl (n := n) h)
    (fun T x => of T (permuteLoc σ T x))
    (fun T T' h x => by rw [permuteLoc_incl, of_incl])

/-- The action of a permutation on a local operator. -/
theorem permuteFun_of (σ : Equiv.Perm (Fin n)) (x : Loc n T) :
    permuteFun σ (of T x) = of T (permuteLoc σ T x) := rfl

/-- The star-endomorphism of the infinite tensor power given by a permutation of the spins. -/
noncomputable def permute (σ : Equiv.Perm (Fin n)) : TensorTower n →⋆ₐ[ℂ] TensorTower n where
  toFun := permuteFun σ
  map_one' := by rw [← map_one (of (n := n) (∅ : Finset ℕ)), permuteFun_of, map_one]
  map_mul' x y := by
    obtain ⟨T, x, y, rfl, rfl⟩ := exists_of₂ x y
    simp only [← map_mul, permuteFun_of]
  map_zero' := by rw [← map_zero (of (n := n) (∅ : Finset ℕ)), permuteFun_of, map_zero]
  map_add' x y := by
    obtain ⟨T, x, y, rfl, rfl⟩ := exists_of₂ x y
    simp only [← map_add, permuteFun_of]
  commutes' c := by
    rw [← AlgHomClass.commutes (of (n := n) (∅ : Finset ℕ)) c, permuteFun_of, AlgHomClass.commutes]
  map_star' x := by
    obtain ⟨T, x, rfl⟩ := exists_of x
    simp only [← map_star, permuteFun_of]

/-- The action of a permutation on a local operator. -/
theorem permute_of (σ : Equiv.Perm (Fin n)) (x : Loc n T) :
    permute σ (of T x) = of T (permuteLoc σ T x) := rfl

/-- The identity permutation acts trivially. -/
theorem permute_one (x : TensorTower n) : permute 1 x = x := by
  obtain ⟨T, x, rfl⟩ := exists_of x
  rw [permute_of]
  congr 1

/-- The action is multiplicative. -/
theorem permute_mul (σ σ' : Equiv.Perm (Fin n)) (x : TensorTower n) :
    permute (σ * σ') x = permute σ (permute σ' x) := by
  obtain ⟨T, x, rfl⟩ := exists_of x
  rw [permute_of, permute_of, permute_of]
  congr 1

/-- A permutation sends the matrix unit `E_{kl}` of a site to `E_{σ k, σ l}`. -/
theorem permute_siteUnit (σ : Equiv.Perm (Fin n)) (a : ℕ) (k l : Fin n) :
    permute σ (siteUnit a k l) = siteUnit a (σ k) (σ l) := by
  unfold siteUnit
  rw [permute_of]
  congr 1
  funext p q
  rw [permuteLoc_apply, Matrix.single_apply, Matrix.single_apply]
  have h : ∀ (i : Fin n) (r : Config n {a}),
      cstEquiv n a i = permuteConfig σ⁻¹ {a} r ↔ cstEquiv n a (σ i) = r := by
    intro i r
    constructor
    · intro h
      funext m
      show σ i = r m
      rw [show i = σ⁻¹ (r m) from congrFun h m]
      simp
    · rintro rfl
      funext m
      show i = σ⁻¹ (σ i)
      simp
  simp only [h]

/-- The action preserves the local algebras. -/
theorem permute_mem_loc (σ : Equiv.Perm (Fin n)) {z : TensorTower n} (hz : z ∈ loc n T) :
    permute σ z ∈ loc n T := by
  obtain ⟨x, rfl⟩ := mem_loc.1 hz
  rw [permute_of]
  exact of_mem_loc _

/-- The action preserves the trace. -/
theorem tr_permute [NeZero n] (σ : Equiv.Perm (Fin n)) (z : TensorTower n) :
    tr (permute σ z) = tr z := by
  obtain ⟨T, x, rfl⟩ := exists_of z
  rw [permute_of, tr_of, tr_of]
  unfold locTr Matrix.trace
  congr 1
  exact (permuteConfig σ⁻¹ T).sum_comp (fun p => x p p)

/-- The action preserves the levels of the spin tower. -/
theorem permute_mem_spinLevel (σ : Equiv.Perm (Fin n)) {k : ℕ} {z : TensorTower n}
    (hz : z ∈ spinLevel n k) : permute σ z ∈ spinLevel n k := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [spinLevel_even] at hz ⊢
    exact permute_mem_loc σ hz
  · obtain ⟨hzl, hzc⟩ := mem_spinLevel_odd.1 hz
    refine mem_spinLevel_odd.2 ⟨permute_mem_loc σ hzl, fun x => ?_⟩
    obtain ⟨y, rfl⟩ := σ.surjective x
    rw [← permute_siteUnit, ← map_mul, ← map_mul, hzc]

/-- The action fixes the Jones projections of the spin tower. -/
theorem permute_spinJones (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    permute σ (spinJones n k) = spinJones n k := by
  cases k with
  | zero => exact map_zero (permute σ)
  | succ k =>
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
    · rw [spinJones_even]
      unfold avgProj
      rw [map_smul, map_sum]
      congr 1
      simp only [map_sum, permute_siteUnit]
      rw [Equiv.sum_comp σ (fun i => ∑ j, siteUnit m i (σ j))]
      exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ (fun j => siteUnit m i j)
    · rw [spinJones_odd]
      unfold matchProj
      simp only [map_sum, map_mul, permute_siteUnit]
      exact Equiv.sum_comp σ (fun i => siteUnit m i i * siteUnit (m + 1) i i)

end TensorTower
