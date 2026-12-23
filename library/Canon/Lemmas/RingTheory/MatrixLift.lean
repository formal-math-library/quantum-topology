/-
Algebras over complete local rings whose fibre is a matrix algebra.
-/
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Nakayama
import Mathlib.Tactic.NoncommRing

/-!
# Matrix algebras over complete local rings

Idempotents of an algebra lift along a complete ideal of scalars, and so do matrix units.

## Main results

* `IsPrecomplete.of_finite`: finite modules over complete rings are complete.
* `IsPrecomplete.exists_isIdempotentElem_sub_mem`: idempotents lift.
* `exists_algEquiv_matrix_of_isAdicComplete`: a finite algebra over a complete local ring is a
  matrix algebra if its fibre is one.
-/

open IsLocalRing TensorProduct

/-- Finite modules over complete rings are complete. -/
theorem IsPrecomplete.of_finite {R M : Type*} [CommRing R] {I : Ideal R} [IsPrecomplete I R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] : IsPrecomplete I M := by
  refine AdicCompletion.of_surjective_iff.1 fun y => ?_
  obtain ⟨z, rfl⟩ := AdicCompletion.ofTensorProduct_surjective_of_finite I M y
  induction z with
  | zero => exact ⟨0, by simp⟩
  | tmul r x =>
    obtain ⟨a, rfl⟩ := AdicCompletion.of_surjective I R r
    exact ⟨a • x, rfl⟩
  | add y z hy hz =>
    obtain ⟨a, ha⟩ := hy
    obtain ⟨b, hb⟩ := hz
    exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩

section

variable {S B : Type*} [CommRing S] [Ring B] [Algebra S B]

/-- **Idempotents lift** along complete ideals. -/
theorem IsPrecomplete.exists_isIdempotentElem_sub_mem {I : Ideal S} [IsPrecomplete I B]
    [IsHausdorff I B] {b : B} (hb : b * b - b ∈ I • (⊤ : Submodule S B)) :
    ∃ c : B, IsIdempotentElem c ∧ c - b ∈ I • (⊤ : Submodule S B) := by
  have hmul {p q : ℕ} {x y : B} (hx : x ∈ I ^ p • (⊤ : Submodule S B))
      (hy : y ∈ I ^ q • (⊤ : Submodule S B)) : x * y ∈ I ^ (p + q) • (⊤ : Submodule S B) := by
    rw [pow_add, Submodule.mul_smul]
    induction hx using Submodule.smul_induction_on' with
    | smul r hr x _ =>
      rw [smul_mul_assoc]
      exact Submodule.smul_mem_smul hr
        (Submodule.smul_top_le_comap_smul_top _ (LinearMap.mulLeft S x) hy)
    | add x _ x' _ hx hx' =>
      rw [add_mul]
      exact add_mem hx hx'
  have hmul' {p : ℕ} {x : B} (y : B) (hx : x ∈ I ^ p • (⊤ : Submodule S B)) :
      x * y ∈ I ^ p • (⊤ : Submodule S B) :=
    Submodule.smul_top_le_comap_smul_top _ (LinearMap.mulRight S y) hx
  let f (k : ℕ) : B := (fun x => 3 * x ^ 2 - 2 * x ^ 3)^[k] b
  have h1 (k) : f (k + 1) = 3 * f k ^ 2 - 2 * f k ^ 3 := Function.iterate_succ_apply' _ _ _
  have hf (k) : f k * f k - f k ∈ I ^ (k + 1) • (⊤ : Submodule S B) := by
    induction k with
    | zero => simpa [f] using hb
    | succ k ih =>
      have h2 : f (k + 1) * f (k + 1) - f (k + 1) =
          (f k * f k - f k) * (f k * f k - f k) * (4 * f k ^ 2 - 4 * f k - 3) := by
        rw [h1]
        noncomm_ring
      rw [h2]
      exact hmul' _ (Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega)) (hmul ih ih))
  have hf' (k) : f k - f (k + 1) ∈ I ^ (k + 1) • (⊤ : Submodule S B) := by
    have h2 : f k - f (k + 1) = (f k * f k - f k) * (2 * f k - 1) := by
      rw [h1]
      noncomm_ring
    exact h2 ▸ hmul' _ (hf k)
  obtain ⟨c, hc⟩ := IsPrecomplete.prec' (I := I) f fun {m n} hmn => by
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ n hmn ih => exact ih.trans (SModEq.sub_mem.2
        (Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega)) (hf' n)))
  replace hc (n) : f n - c ∈ I ^ n • (⊤ : Submodule S B) := SModEq.sub_mem.1 (hc n)
  refine ⟨c, sub_eq_zero.1 (IsHausdorff.haus' (I := I) _ fun n => ?_), ?_⟩
  · have h2 : c * c - c = (f n * f n - f n) - (f n - c) * f n - c * (f n - c) + (f n - c) := by
      noncomm_ring
    rw [SModEq.zero, h2]
    exact add_mem (sub_mem (sub_mem (Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega))
      (hf n)) (hmul' _ (hc n))) (Submodule.smul_top_le_comap_smul_top _ (LinearMap.mulLeft S c)
        (hc n))) (hc n)
  · have h2 : c - b = -((f 1 - c) + (f 0 - f (0 + 1))) := by
      rw [zero_add]
      change c - f 0 = _
      abel
    rw [h2, ← pow_one I]
    exact neg_mem (add_mem (hc 1) (hf' 0))


/-- An algebra with matrix units `x i * y j` whose corner at the idempotent `c` consists of scalars
is a matrix algebra. -/
private theorem nonempty_algEquiv_matrix_of_corner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hinj : Function.Injective (algebraMap S B)) {c : B} (hc : ∀ b, ∃ a : S, c * b * c = a • c)
    {x y : ι → B} (hx : ∀ i, x i * c = x i) (hy : ∀ i, c * y i = y i)
    (hyx : ∀ i j, y i * x j = if i = j then c else 0) (h1 : ∑ i, x i * y i = 1) :
    Nonempty (B ≃ₐ[S] Matrix ι ι S) := by
  let Φ : Matrix ι ι S →ₗ[S] B :=
    ∑ i, ∑ j, (LinearMap.toSpanSingleton S B (x i * y j)) ∘ₗ Matrix.entryLinearMap S S i j
  have hΦ (A : Matrix ι ι S) : Φ A = ∑ i, ∑ j, A i j • (x i * y j) := by simp [Φ]
  have hyΦ (A : Matrix ι ι S) (i) : y i * Φ A = ∑ j, A i j • y j := by
    simp [hΦ, Finset.mul_sum, ← mul_assoc, hyx, hy, ite_mul]
  have hyΦx (A : Matrix ι ι S) (i j) : y i * Φ A * x j = A i j • c := by
    simp [hyΦ, Finset.sum_mul, hyx]
  let φ : Matrix ι ι S →ₐ[S] B := .ofLinearMap Φ (by simp [hΦ, Matrix.one_apply, h1]) fun A C => by
    have h2 : Φ A * Φ C = ∑ i, ∑ j, A i j • (x i * (y j * Φ C)) := by
      simp [hΦ A, Finset.sum_mul, mul_assoc]
    rw [h2, hΦ]
    simp only [hyΦ, Finset.mul_sum, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum,
      mul_smul_comm, mul_smul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  refine ⟨(AlgEquiv.ofBijective φ ⟨(injective_iff_map_eq_zero φ).2 fun A hA => ?_,
    fun b => ?_⟩).symm⟩
  · ext i j
    have h2 : A i j • c = 0 := by
      rw [← hyΦx, show Φ A = 0 from hA, mul_zero, zero_mul]
    refine hinj ?_
    rw [Matrix.zero_apply, map_zero, Algebra.algebraMap_eq_smul_one, ← h1, Finset.smul_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← hx k, mul_assoc, ← mul_smul_comm, ← smul_mul_assoc, h2, zero_mul, mul_zero]
  · choose a ha using hc
    refine ⟨.of fun i j => a (y i * b * x j), ?_⟩
    have h2 (i j) : a (y i * b * x j) • (x i * y j) = (x i * y i) * b * (x j * y j) := calc
      _ = x i * (a (y i * b * x j) • c) * y j := by rw [mul_smul_comm, smul_mul_assoc, hx]
      _ = _ := by
        rw [← ha]
        simp only [← mul_assoc, hx]
        simp only [mul_assoc, hy]
    refine (hΦ _).trans ?_
    simp only [Matrix.of_apply, h2, ← Finset.mul_sum, h1, mul_one, ← Finset.sum_mul, one_mul]

end

/-- **An algebra over a complete local ring whose fibre is a matrix algebra** is one itself. -/
theorem exists_algEquiv_matrix_of_isAdicComplete {S B : Type*} [CommRing S] [IsLocalRing S]
    [IsNoetherianRing S] [IsAdicComplete (maximalIdeal S) S] [Ring B] [Algebra S B]
    [Module.Finite S B] (hinj : Function.Injective (algebraMap S B)) {n : ℕ}
    (e : ResidueField S ⊗[S] B ≃ₐ[ResidueField S] Matrix (Fin n) (Fin n) (ResidueField S)) :
    Nonempty (B ≃ₐ[S] Matrix (Fin n) (Fin n) S) := by
  let θ : B →ₐ[S] Matrix (Fin n) (Fin n) (ResidueField S) :=
    (e.toAlgHom.restrictScalars S).comp Algebra.TensorProduct.includeRight
  have hθ {b : B} (hb : θ b = 0) : b ∈ maximalIdeal S • (⊤ : Submodule S B) := by
    rw [← LinearMap.ker_tensorProductMk]
    exact e.injective (hb.trans (map_zero e).symm)
  have hθ' {b : B} (hb : b ∈ maximalIdeal S • (⊤ : Submodule S B)) : θ b = 0 := by
    have h1 : b ∈ LinearMap.ker (TensorProduct.mk S (S ⧸ maximalIdeal S) B 1) := by
      rwa [LinearMap.ker_tensorProductMk]
    exact (congrArg e h1).trans (map_zero e)
  choose f hf using fun i j : Fin n => TensorProduct.mk_surjective S B (ResidueField S)
    Ideal.Quotient.mk_surjective (e.symm (Matrix.single i j 1))
  replace hf (i j) : θ (f i j) = Matrix.single i j 1 :=
    (congrArg e (hf i j)).trans (e.apply_symm_apply _)
  have hidem {u : B} (hu : u * u = u) (hu' : θ u = 0) : u = 0 := by
    have h1 : LinearMap.range (LinearMap.mulLeft S u) = ⊥ := by
      refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal S) _
        (IsNoetherian.noetherian _) ?_ (maximalIdeal_le_jacobson _)
      rintro _ ⟨b, rfl⟩
      rw [LinearMap.range_eq_map, ← Submodule.map_smul'']
      exact ⟨u * b, hθ (by rw [map_mul, hu', zero_mul]), by
        rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, ← mul_assoc, hu]⟩
    have h2 : u ∈ LinearMap.range (LinearMap.mulLeft S u) := ⟨1, mul_one u⟩
    rwa [h1, Submodule.mem_bot] at h2
  obtain rfl | hn := n.eq_zero_or_pos
  · have h1 : (1 : B) = 0 := hidem (mul_one 1) (Subsingleton.elim _ _)
    exact absurd (hinj ((map_one _).trans (h1.trans (map_zero _).symm))) one_ne_zero
  let o : Fin n := ⟨0, hn⟩
  have := IsPrecomplete.of_finite (I := maximalIdeal S) (M := B)
  obtain ⟨c, hc, hco⟩ := IsPrecomplete.exists_isIdempotentElem_sub_mem (I := maximalIdeal S)
    (b := f o o) (hθ (by simp [hf]))
  replace hco : θ c = Matrix.single o o 1 := by
    rw [← hf, ← sub_eq_zero, ← map_sub, hθ' hco]
  -- the corner
  have hcorner (b : B) : ∃ a : S, c * b * c = a • c := by
    let T := LinearMap.mulLeftRight S (c, c)
    have h1 : LinearMap.range T ≤ Submodule.span S {c} := by
      refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
        (maximalIdeal_le_jacobson _) ?_
      rintro _ ⟨b, rfl⟩
      obtain ⟨a, ha⟩ := residue_surjective (θ b o o)
      have h2 : θ (c * b * c - a • c) = 0 := by
        rw [map_sub, map_mul, map_mul, map_smul, hco, Matrix.single_mul_mul_single,
          Matrix.smul_single, ← ha, one_mul, mul_one, sub_eq_zero, ← ResidueField.algebraMap_eq,
          Algebra.algebraMap_eq_smul_one]
      have h3 : T b = a • c + T (c * b * c - a • c) := by
        simp only [T, LinearMap.mulLeftRight_apply, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
          hc.eq]
        rw [← mul_assoc c (c * b), ← mul_assoc c c, hc.eq, mul_assoc (c * b), hc.eq]
        abel
      rw [h3]
      refine add_mem (Submodule.mem_sup_left (Submodule.smul_mem _ _
        (Submodule.mem_span_singleton_self c))) (Submodule.mem_sup_right ?_)
      rw [LinearMap.range_eq_map, ← Submodule.map_smul'']
      exact ⟨_, hθ h2, rfl⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (h1 ⟨b, rfl⟩)
    exact ⟨a, ha.symm⟩
  choose a ha using hcorner
  let A : Matrix (Fin n) (Fin n) S := .of fun i j => a (f o i * f j o)
  have hA (i j) : c * f o i * (f j o * c) = A i j • c := by
    rw [← mul_assoc, mul_assoc c]
    exact ha _
  have hdet : IsUnit A.det := by
    have h1 : (residue S).mapMatrix A = 1 := by
      ext i j
      have h2 : Matrix.single o i 1 o j = A i j • (1 : ResidueField S) := by
        simpa [hco, hf] using congrFun (congrFun (congrArg θ (hA i j)) o) o
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, ← ResidueField.algebraMap_eq,
        Algebra.algebraMap_eq_smul_one, ← h2, Matrix.single_apply, Matrix.one_apply]
      simp
    refine isUnit_of_map_unit (residue S) _ ?_
    rw [RingHom.map_det, h1, Matrix.det_one]
    exact isUnit_one
  let x (i) : B := f i o * c
  let y (i) : B := ∑ k, A⁻¹ i k • (c * f o k)
  have hyx (i j) : y i * x j = if i = j then c else 0 := by
    simp only [x, y, Finset.sum_mul, smul_mul_assoc, hA, smul_smul]
    rw [← Finset.sum_smul, ← Matrix.mul_apply, A.nonsing_inv_mul hdet, Matrix.one_apply]
    split_ifs <;> simp
  have hx (i) : x i * c = x i := by rw [mul_assoc, hc.eq]
  have hy (i) : c * y i = y i := by simp [y, Finset.mul_sum, ← mul_assoc, hc.eq]
  refine nonempty_algEquiv_matrix_of_corner hinj (fun b => ⟨a b, ha b⟩) hx hy hyx ?_
  have hu (j) : (∑ i, x i * y i) * x j = x j := by
    simp [Finset.sum_mul, mul_assoc, hyx, hx]
  have hu' : (∑ i, x i * y i) * ∑ i, x i * y i = ∑ i, x i * y i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, hu]
  refine (sub_eq_zero.1 (hidem ?_ ?_)).symm
  · exact IsIdempotentElem.one_sub hu'
  · ext i j
    have h1 : θ (x j) = Matrix.single j o 1 := by simp [x, hf, hco]
    have h2 : θ ((1 - ∑ i, x i * y i) * x j) i o = 0 := by
      rw [sub_mul, one_mul, hu, sub_self, map_zero]
      rfl
    rwa [map_mul, h1, Matrix.mul_single_apply_same, mul_one] at h2
