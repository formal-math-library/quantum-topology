/-
The groups of torus bundles of Sol type.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Sol.Generators
import Canon.Lemmas.NormalSurfaces.Conjugacy.TorusMatrix

/-!
# Torus bundle groups of Sol type

Let `A` have determinant one and trace of absolute value above two, or determinant minus one and
trace other than zero.  The group `⟨x, y, t | [x, y], t v t⁻¹ = A v⟩` is a Sol extension of `ℤ` by
`ℤ²`, and two such groups are isomorphic exactly when `A` is conjugate to the other matrix or to
its inverse.

## Main definitions

* `LowDimensionalTopology.Sol.bundlePresentation`: the listed presentation.

## Main results

* `LowDimensionalTopology.Sol.exists_bundleExtension`: the extension.
* `LowDimensionalTopology.Sol.nonempty_bundle_iso_iff`: the classification, decided by `bundleTest`.
-/

open Matrix Multiplicative NormalSurfaces.Conjugacy
open FreeGroup (mk invRev)

namespace LowDimensionalTopology.Sol

/-- The data of a bundle: the entries of its monodromy. -/
abbrev Quad : Type := ℤ × ℤ × ℤ × ℤ

/-- The monodromy is hyperbolic: it is invertible and has no eigenvalue of absolute value one. -/
def IsBundleData (a : Quad) : Prop :=
  (matrixOf a).det = 1 ∧ 2 < |(matrixOf a).trace| ∨
    (matrixOf a).det = -1 ∧ (matrixOf a).trace ≠ 0

/-- The monodromy of a bundle is invertible. -/
theorem IsBundleData.isUnit_det {a : Quad} (h : IsBundleData a) : IsUnit (matrixOf a).det :=
  Int.isUnit_iff.2 (h.imp And.left And.left)

/-- The determinant of the monodromy is its own inverse. -/
theorem IsBundleData.det_mul_det {a : Quad} (h : IsBundleData a) :
    (matrixOf a).det * (matrixOf a).det = 1 :=
  Int.isUnit_mul_self h.isUnit_det

/-- The square of the monodromy keeps the orientation and is hyperbolic. -/
theorem IsBundleData.sq {a : Quad} (h : IsBundleData a) :
    (matrixOf a * matrixOf a).det = 1 ∧ 2 < |(matrixOf a * matrixOf a).trace| := by
  refine ⟨by rw [det_mul, h.det_mul_det], ?_⟩
  have e : (matrixOf a * matrixOf a).trace =
      (matrixOf a).trace * (matrixOf a).trace - 2 * (matrixOf a).det := by
    simp only [trace_fin_two, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  rw [e]
  rcases h with ⟨hd, ht⟩ | ⟨hd, ht⟩
  · rw [hd]
    have := abs_mul_abs_self (matrixOf a).trace
    exact lt_of_lt_of_le (by nlinarith) (le_abs_self _)
  · rw [hd]
    have : 0 < (matrixOf a).trace * (matrixOf a).trace := mul_self_pos.2 ht
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)

/-- The relations of the group of a bundle. -/
structure BundleRelations {H : Type*} [Group H] (A : Matrix (Fin 2) (Fin 2) ℤ) (x y t : H) :
    Prop where
  /-- The fibre commutes. -/
  comm : Commute x y
  /-- The first generator under the monodromy. -/
  conj_x : t * x * t⁻¹ = x ^ A 0 0 * y ^ A 1 0
  /-- The second generator under the monodromy. -/
  conj_y : t * y * t⁻¹ = x ^ A 0 1 * y ^ A 1 1

/-- The presentation of the group of a bundle. -/
def bundlePresentation (a : Quad) : Presentation :=
  (3, [[(0, true), (1, true), (0, false), (1, false)],
    [(2, true), (0, true), (2, false)] ++
      invRev (powWord [(0, true)] a.1 ++ powWord [(1, true)] a.2.2.1),
    [(2, true), (1, true), (2, false)] ++
      invRev (powWord [(0, true)] a.2.1 ++ powWord [(1, true)] a.2.2.2)])

variable {a : Quad}

/-- The relators of the presentation mean the relations. -/
theorem bundle_relators_iff {H : Type*} [Group H] (f : ℕ → H) :
    (∀ r ∈ (bundlePresentation a).2, eval f r = 1) ↔
      BundleRelations (matrixOf a) (f 0) (f 1) (f 2) := by
  simp only [bundlePresentation, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true, eval_cons, eval_append, eval_invRev, eval_powWord, eval_nil, mul_one,
    cond_true, cond_false, mul_inv_eq_one]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 (by simpa [mul_assoc] using h1)),
      by simpa [matrixOf, mul_assoc] using h2, by simpa [matrixOf, mul_assoc] using h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by simp [← mul_assoc, h1.eq], by simpa [matrixOf, mul_assoc] using h2,
      by simpa [matrixOf, mul_assoc] using h3⟩

/-- The generators satisfy the relations. -/
theorem bundleRelations_gen :
    BundleRelations (matrixOf a) (gen (bundlePresentation a) 0) (gen (bundlePresentation a) 1)
      (gen (bundlePresentation a) 2) :=
  (bundle_relators_iff _).1 fun _ => eval_gen_relator

/-- Elements with the relations give a homomorphism. -/
theorem exists_bundleHom {H : Type*} [Group H] {x y t : H}
    (h : BundleRelations (matrixOf a) x y t) :
    ∃ φ : listedGroup (bundlePresentation a) →* H, φ (gen (bundlePresentation a) 0) = x ∧
      φ (gen (bundlePresentation a) 1) = y ∧ φ (gen (bundlePresentation a) 2) = t := by
  obtain ⟨φ, hφ⟩ := exists_hom_of_eval (P := bundlePresentation a)
    (fun k => if k = 0 then x else if k = 1 then y else if k = 2 then t else 1)
    (fun k hk => by
      have hk3 : 3 ≤ k := hk
      simp [show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega])
    ((bundle_relators_iff _).2 (by simpa using h))
  exact ⟨φ, by simpa using hφ 0, by simpa using hφ 1, by simpa using hφ 2⟩

/-- Translations of the lattice. -/
def translation (t : Vec) : Equiv.Perm Vec :=
  Equiv.addRight t

/-- A translation adds. -/
@[simp] theorem translation_apply (t v : Vec) : translation t v = v + t := rfl

/-- Translations add. -/
theorem translation_mul (s t : Vec) : translation s * translation t = translation (t + s) :=
  Equiv.ext fun v => add_assoc v t s

/-- Powers of translations. -/
theorem translation_zpow (t : Vec) (n : ℤ) : translation t ^ n = translation (n • t) := by
  let φ : Multiplicative ℤ →* Equiv.Perm Vec :=
    MonoidHom.mk' (fun k => translation (toAdd k • t)) fun k l => by
      rw [translation_mul, toAdd_mul, add_smul, add_comm]
  have h := map_zpow φ (ofAdd 1) n
  rw [show (ofAdd (1 : ℤ)) ^ n = ofAdd n by rw [← ofAdd_zsmul]; simp] at h
  simpa [φ] using h.symm

/-- A vector as a combination of the basis. -/
theorem vec_eq (v : Vec) : v 0 • (![1, 0] : Vec) + v 1 • (![0, 1] : Vec) = v := by
  ext i
  fin_cases i <;> simp

/-- A column of a matrix. -/
theorem mulVec_basis (M : Matrix (Fin 2) (Fin 2) ℤ) :
    M *ᵥ ![1, 0] = ![M 0 0, M 1 0] ∧ M *ᵥ ![0, 1] = ![M 0 1, M 1 1] := by
  constructor <;> ext i <;> fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- Two homomorphisms out of the lattice that agree on the basis are equal. -/
theorem latticeMap_ext {H : Type*} [Group H] {φ ψ : Multiplicative Vec →* H}
    (h0 : φ (ofAdd ![1, 0]) = ψ (ofAdd ![1, 0])) (h1 : φ (ofAdd ![0, 1]) = ψ (ofAdd ![0, 1])) :
    φ = ψ :=
  MonoidHom.ext fun v => by
    rw [← ofAdd_toAdd v, ← vec_eq (toAdd v), ofAdd_add, ofAdd_zsmul, ofAdd_zsmul, map_mul,
      map_mul, map_zpow, map_zpow, map_zpow, map_zpow, h0, h1]

/-- Composition of a lattice map with a matrix. -/
def mulVecHom (M : Matrix (Fin 2) (Fin 2) ℤ) : Multiplicative Vec →* Multiplicative Vec :=
  MonoidHom.mk' (fun v => ofAdd (M *ᵥ toAdd v)) fun v w => by
    rw [toAdd_mul, mulVec_add, ofAdd_add]

/-- The value of that composition. -/
@[simp] theorem mulVecHom_apply (M : Matrix (Fin 2) (Fin 2) ℤ) (v : Vec) :
    mulVecHom M (ofAdd v) = ofAdd (M *ᵥ v) := rfl

/-- Conjugation is determined by the basis. -/
theorem conj_ext {H : Type*} [Group H] {ι ι' : Multiplicative Vec →* H} (g : H)
    (M : Matrix (Fin 2) (Fin 2) ℤ) (h0 : g * ι (ofAdd ![1, 0]) * g⁻¹ = ι' (ofAdd (M *ᵥ ![1, 0])))
    (h1 : g * ι (ofAdd ![0, 1]) * g⁻¹ = ι' (ofAdd (M *ᵥ ![0, 1]))) (v : Vec) :
    g * ι (ofAdd v) * g⁻¹ = ι' (ofAdd (M *ᵥ v)) :=
  DFunLike.congr_fun (latticeMap_ext (φ := (MulAut.conj g).toMonoidHom.comp ι)
    (ψ := ι'.comp (mulVecHom M)) h0 h1) (ofAdd v)

/-- A unit of the matrices from a determinant one. -/
def unitOfDet (A : Matrix (Fin 2) (Fin 2) ℤ) (h : A.det = 1) : (Matrix (Fin 2) (Fin 2) ℤ)ˣ :=
  ⟨A, A.adjugate, by rw [mul_adjugate, h, one_smul], by rw [adjugate_mul, h, one_smul]⟩

/-- The trace of a power of a hyperbolic matrix is not two. -/
theorem trace_pow_ne_two {A : Matrix (Fin 2) (Fin 2) ℤ} (hd : A.det = 1) (ht : 2 < |A.trace|)
    {n : ℕ} (hn : n ≠ 0) : (A ^ n).trace ≠ 2 := by
  have hsq : A * A = A.trace • A - 1 := by
    rw [det_fin_two] at hd
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Fin.sum_univ_two, trace_fin_two]
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  have hrec : ∀ m, (A ^ (m + 2)).trace = A.trace * (A ^ (m + 1)).trace - (A ^ m).trace :=
    fun m => by
    rw [pow_add A m 2, pow_two, hsq, mul_sub, Matrix.mul_smul, ← pow_succ, mul_one, trace_sub,
      trace_smul, smul_eq_mul]
  have key : ∀ m, |(A ^ m).trace| < |(A ^ (m + 1)).trace| ∧ 2 < |(A ^ (m + 1)).trace| := fun m => by
    induction m with
    | zero => simpa [trace_fin_two] using ht
    | succ m ih =>
      have h1 : |(A ^ (m + 1 + 1)).trace| ≥
          |A.trace| * |(A ^ (m + 1)).trace| - |(A ^ m).trace| := by
        rw [hrec, ← abs_mul]
        exact abs_sub_abs_le_abs_sub _ _
      have h2 : 3 * |(A ^ (m + 1)).trace| ≤ |A.trace| * |(A ^ (m + 1)).trace| :=
        mul_le_mul_of_nonneg_right (by omega) (abs_nonneg _)
      constructor <;> linarith [ih.1, ih.2]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  intro h
  have := (key m).2
  rw [h] at this
  norm_num at this

/-- A hyperbolic matrix has no power but the identity that is unipotent. -/
theorem sq_sub_one_ne_zero {A : Matrix (Fin 2) (Fin 2) ℤ} (hd : A.det = 1) (ht : 2 < |A.trace|)
    {k : ℤ} (hk : k ≠ 0) :
    (((unitOfDet A hd) ^ k : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ) - 1 ≠ 0 ∧
    ((((unitOfDet A hd) ^ k : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ) - 1) *
      ((((unitOfDet A hd) ^ k : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ) - 1)
        ≠ 0 := by
  set W : (Matrix (Fin 2) (Fin 2) ℤ)ˣ := (unitOfDet A hd) ^ k.natAbs
  have hW : ((W : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ) = A ^ k.natAbs := by
    simp [W, unitOfDet]
  have hne : ((W : Matrix (Fin 2) (Fin 2) ℤ) - 1).det ≠ 0 := by
    intro h
    refine trace_pow_ne_two hd ht (Int.natAbs_ne_zero.2 hk) ?_
    rw [← hW]
    have hdW : (W : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by rw [hW, det_pow, hd, one_pow]
    rw [det_fin_two] at h hdW
    simp only [Matrix.sub_apply, one_apply_eq, one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), sub_zero] at h
    rw [trace_fin_two]
    linear_combination hdW - h
  have hcase : (unitOfDet A hd) ^ k = W ∨ (unitOfDet A hd) ^ k = W⁻¹ := by
    rcases Int.natAbs_eq k with e | e
    · exact Or.inl (by conv_lhs => rw [e]; rw [zpow_natCast])
    · exact Or.inr (by conv_lhs => rw [e]; rw [zpow_neg, zpow_natCast])
  suffices h : (((unitOfDet A hd) ^ k : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) :
      Matrix (Fin 2) (Fin 2) ℤ).det ≠ 0 ∧
      ((((unitOfDet A hd) ^ k : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ) - 1).det
        ≠ 0 from
    ⟨fun e => h.2 (by rw [e]; simp), fun e => h.2 (by
      have := congrArg det e
      rw [det_mul] at this
      simpa using this)⟩
  refine ⟨((isUnit_iff_isUnit_det _).1 (Units.isUnit _)).ne_zero, ?_⟩
  rcases hcase with e | e
  · rwa [e]
  · rw [e]
    intro h
    refine hne ?_
    have : (W : Matrix (Fin 2) (Fin 2) ℤ) - 1 = (W : Matrix (Fin 2) (Fin 2) ℤ) *
        (1 - ((W⁻¹ : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ)) := by
      rw [mul_sub, mul_one, Units.mul_inv]
    rw [this, det_mul, ← neg_sub, det_neg, h]
    simp

/-- A power other than the identity of a unit with a hyperbolic square is not unipotent. -/
theorem sq_sub_one_ne_zero_of_sq {U : (Matrix (Fin 2) (Fin 2) ℤ)ˣ}
    (hd : ((U * U : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ).det = 1)
    (ht : 2 < |((U * U : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ).trace|)
    {k : ℤ} (hk : k ≠ 0) :
    (((U ^ k : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ) - 1) *
      (((U ^ k : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ) - 1) ≠ 0 := by
  intro e
  refine (sq_sub_one_ne_zero hd ht hk).2 ?_
  have e2 : (unitOfDet _ hd) ^ k = U ^ k * U ^ k := by
    rw [show unitOfDet _ hd = U * U from Units.ext rfl, (Commute.refl U).mul_zpow]
  rw [e2, Units.val_mul]
  set W := ((U ^ k : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ)
  have h₁ : W * W - 1 = (W + 1) * (W - 1) := by rw [add_mul, one_mul, mul_sub, mul_one]; abel
  have h₂ : W * W - 1 = (W - 1) * (W + 1) := by rw [sub_mul, one_mul, mul_add, mul_one]; abel
  rw [h₁, mul_assoc (W + 1), ← h₁, h₂, ← mul_assoc (W - 1), e, zero_mul, mul_zero]

/-- **The group of a bundle of Sol type is a Sol extension of `ℤ`.** -/
theorem exists_bundleExtension (ha : IsBundleData a) :
    ∃ (ι : Multiplicative Vec →* listedGroup (bundlePresentation a))
      (π : listedGroup (bundlePresentation a) →* Multiplicative ℤ)
      (act : Multiplicative ℤ →* Matrix (Fin 2) (Fin 2) ℤ),
      IsSolExtension ι π act ∧ act (ofAdd 1) = matrixOf a ∧
        ι (ofAdd ![1, 0]) = gen (bundlePresentation a) 0 ∧
        ι (ofAdd ![0, 1]) = gen (bundlePresentation a) 1 ∧
        π (gen (bundlePresentation a) 2) = ofAdd 1 := by
  set A := matrixOf a
  set P := bundlePresentation a
  obtain ⟨hxy, htx, hty⟩ := bundleRelations_gen (a := a)
  let ι := latticeHom (gen P 0) (gen P 1) hxy
  have hι0 : ι (ofAdd ![1, 0]) = gen P 0 := by simp [ι, latticeHom]
  have hι1 : ι (ofAdd ![0, 1]) = gen P 1 := by simp [ι, latticeHom]
  let U := ((isUnit_iff_isUnit_det A).2 ha.isUnit_det).unit
  obtain ⟨ρ₀, hρ0, hρ1, hρ2⟩ := exists_bundleHom (a := a)
    (x := (1 : (Matrix (Fin 2) (Fin 2) ℤ)ˣ)) (y := 1) (t := U) ⟨Commute.refl _, by simp, by simp⟩
  let ρ := (Units.coeHom (Matrix (Fin 2) (Fin 2) ℤ)).comp ρ₀
  obtain ⟨π, hπ0, hπ1, hπ2⟩ := exists_bundleHom (a := a)
    (x := (1 : Multiplicative ℤ)) (y := 1) (t := ofAdd 1) ⟨Commute.refl _, by simp, by simp⟩
  let α : Equiv.Perm Vec := affinePerm A (A.det • A.adjugate)
    (by rw [smul_mul_assoc, adjugate_mul, smul_smul, ha.det_mul_det, one_smul])
    (by rw [mul_smul_comm, mul_adjugate, smul_smul, ha.det_mul_det, one_smul]) 0
  have hα : ∀ e : Vec, α * translation e * α⁻¹ = translation (A *ᵥ e) := fun e => by
    rw [mul_inv_eq_iff_eq_mul]
    ext1 v
    simp [α, mulVec_add]
  obtain ⟨hc0, hc1⟩ := mulVec_basis A
  obtain ⟨σ, hσ0, hσ1, -⟩ := exists_bundleHom (a := a) (x := translation ![1, 0])
    (y := translation ![0, 1]) (t := α) <| by
      refine ⟨Equiv.ext fun v => ?_, ?_, ?_⟩
      · simp
      all_goals rw [hα, translation_zpow, translation_zpow, translation_mul, add_comm]
      · rw [hc0, ← vec_eq ![A 0 0, A 1 0]]; simp [A]
      · rw [hc1, ← vec_eq ![A 0 1, A 1 1]]; simp [A]
  have hρι : ∀ v : Vec, ρ (ι (ofAdd v)) = 1 := fun v => by
    simp [ρ, ι, latticeHom, hρ0, hρ1, P]
  have hπι : ∀ v : Vec, π (ι (ofAdd v)) = 1 := fun v => by
    simp [ι, latticeHom, hπ0, hπ1, P]
  have hσι : ∀ v : Vec, σ (ι (ofAdd v)) 0 = (1 : ℤ) • v := fun v => by
    have h := vec_eq v
    simp only [ι, latticeHom, MonoidHom.mk'_apply, toAdd_ofAdd, map_mul, map_zpow, P, hσ0, hσ1,
      translation_zpow, translation_mul, translation_apply, zero_add, one_smul]
    rw [add_comm, h]
  have hsurj : Function.Surjective π := fun k =>
    ⟨gen P 2 ^ toAdd k, by rw [map_zpow, hπ2, ← ofAdd_zsmul]; simp⟩
  obtain ⟨act, hext, hact⟩ := exists_isSolExtension (ρ := ρ) π hsurj (closure_gen P)
    (fun g ⟨k, hk, e⟩ v => by
      subst e
      have hk3 : k < 3 := hk
      refine conj_ext _ _ ?_ ?_ v <;> interval_cases k
      all_goals simp only [ρ, MonoidHom.comp_apply, P, hρ0, hρ1, hρ2, Units.coeHom_apply,
        Units.val_one, one_mulVec, ι, hι0, hι1]
      · group
      · rw [← hxy.eq]; group
      · rw [show ((U : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ) = A from rfl,
          htx, hc0]
        simp [latticeHom, A]
      · rw [hxy.eq]; group
      · group
      · rw [show ((U : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ) = A from rfl,
          hty, hc1]
        simp [latticeHom, A])
    hρι hπι σ 1 one_ne_zero hσι
    (fun {_} => ⟨zpowersHom _ (QuotientGroup.mk (gen P 2)), fun g ⟨k, hk, e⟩ => by
      subst e
      have hk3 : k < 3 := hk
      interval_cases k
      · rw [hπ0, map_one, eq_comm, QuotientGroup.eq_one_iff]; exact ⟨_, hι0⟩
      · rw [hπ1, map_one, eq_comm, QuotientGroup.eq_one_iff]; exact ⟨_, hι1⟩
      · rw [hπ2, zpowersHom_apply]; simp⟩)
    (fun g hg => by
      have hfac : ρ₀ = (zpowersHom _ U).comp π := hom_ext_gen fun k hk => by
        have hk3 : k < 3 := hk
        interval_cases k <;> simp [hρ0, hρ1, hρ2, hπ0, hπ1, hπ2]
      have : ρ g = ((U ^ toAdd (π g) : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) :
          Matrix (Fin 2) (Fin 2) ℤ) := by
        simp [ρ, hfac, zpowersHom_apply]
      rw [this]
      exact sq_sub_one_ne_zero_of_sq (by rw [Units.val_mul, IsUnit.unit_spec]; exact ha.sq.1)
        (by rw [Units.val_mul, IsUnit.unit_spec]; exact ha.sq.2)
        fun e => hg (toAdd.injective (e.trans toAdd_one.symm)))
  exact ⟨ι, π, act, hext, by rw [← hπ2, hact]; simp [ρ, hρ2, U, A], hι0, hι1, hπ2⟩

/-- The quadruple of the inverse: the adjugate times the determinant. -/
def signedReverse (b : Quad) : Quad :=
  let d := b.1 * b.2.2.2 - b.2.1 * b.2.2.1
  (d * b.2.2.2, d * -b.2.1, d * -b.2.2.1, d * b.1)

/-- The matrix of the reversed quadruple is the adjugate times the determinant. -/
theorem matrixOf_signedReverse (b : Quad) :
    matrixOf (signedReverse b) = (matrixOf b).det • (matrixOf b).adjugate := by
  simp [signedReverse, matrixOf, adjugate_fin_two, det_fin_two]

/-- Whether two hyperbolic monodromies give isomorphic groups. -/
def bundleTest (p : Quad × Quad) : Bool :=
  torusConjTest p || torusConjTest (p.1, signedReverse p.2)

/-- Conjugacy by a matrix of determinant `±1` is decided by the search. -/
theorem torusConjTest_iff {a b : Quad} (ha : IsUnit (matrixOf a).det)
    (hb : IsUnit (matrixOf b).det) :
    torusConjTest (a, b) = true ↔ ∃ M : Matrix (Fin 2) (Fin 2) ℤ,
      (M.det = 1 ∨ M.det = -1) ∧ M * matrixOf a = matrixOf b * M := by
  have h := torusConjTest_eq_true_iff ((isUnit_iff_isUnit_det _).2 ha).unit
    ((isUnit_iff_isUnit_det _).2 hb).unit
  rw [IsUnit.unit_spec, IsUnit.unit_spec, show entriesOf (matrixOf a) = a from rfl,
    show entriesOf (matrixOf b) = b from rfl, isConj_iff] at h
  rw [h]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, Int.isUnit_iff.1 ((isUnit_iff_isUnit_det _).1 k.isUnit),
      by simpa using congrArg Units.val (mul_inv_eq_iff_eq_mul.1 hk)⟩
  · rintro ⟨M, hM, e⟩
    obtain ⟨k, rfl⟩ := (isUnit_iff_isUnit_det M).2 (Int.isUnit_iff.2 hM)
    exact ⟨k, mul_inv_eq_iff_eq_mul.2 (Units.ext (by simpa using e))⟩

/-- The matrix of the reversed quadruple is the adjugate. -/
theorem matrixOf_adjugate (b : Quad) :
    matrixOf (b.2.2.2, -b.2.1, -b.2.2.1, b.1) = (matrixOf b).adjugate := by
  simp [matrixOf, adjugate_fin_two]

/-- Powers in an embedded lattice. -/
theorem lattice_zpow {G : Type*} [Group G] (ι : Multiplicative Vec →* G) (v : Vec) (n : ℤ) :
    ι (ofAdd v) ^ n = ι (ofAdd (n • v)) := by
  rw [← map_zpow, ← ofAdd_zsmul]

/-- A homomorphism from an intertwiner. -/
theorem exists_hom_of_intertwiner {G Q : Type*} [Group G] [Group Q]
    {ι : Multiplicative Vec →* G} {π : G →* Q} {act : Q →* Matrix (Fin 2) (Fin 2) ℤ}
    (h : IsSolExtension ι π act) {M : Matrix (Fin 2) (Fin 2) ℤ} {t : G}
    (hM : M * matrixOf a = act (π t) * M) :
    ∃ φ : listedGroup (bundlePresentation a) →* G,
      φ (gen (bundlePresentation a) 0) = ι (ofAdd (M *ᵥ ![1, 0])) ∧
      φ (gen (bundlePresentation a) 1) = ι (ofAdd (M *ᵥ ![0, 1])) ∧
      φ (gen (bundlePresentation a) 2) = t := by
  refine exists_bundleHom ⟨(Commute.all _ _).map ι, ?_, ?_⟩
  all_goals
    rw [h.conj, mulVec_mulVec, ← hM, ← mulVec_mulVec, lattice_zpow, lattice_zpow, ← map_mul,
      ← ofAdd_add, ← mulVec_smul, ← mulVec_smul, ← mulVec_add]
    simp only [mulVec_basis]
    congr 3
    ext i
    fin_cases i <;> simp

/-- **Two bundle groups of Sol type are isomorphic exactly when the test accepts.** -/
theorem nonempty_bundle_iso_iff {b : Quad} (ha : IsBundleData a) (hb : IsBundleData b) :
    Nonempty (listedGroup (bundlePresentation a) ≃* listedGroup (bundlePresentation b)) ↔
      bundleTest (a, b) = true := by
  obtain ⟨ι, π, act, h, hA, hι0, hι1, hπ⟩ := exists_bundleExtension ha
  obtain ⟨ι', π', act', h', hB, hι0', hι1', hπ'⟩ := exists_bundleExtension hb
  have hinv : act' (ofAdd (-1)) = (matrixOf b).det • (matrixOf b).adjugate := by
    have e : act' (ofAdd (-1)) * matrixOf b = 1 := by
      rw [← hB, ← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one]
    calc act' (ofAdd (-1)) =
          act' (ofAdd (-1)) * (matrixOf b * ((matrixOf b).det • (matrixOf b).adjugate)) := by
          rw [mul_smul_comm, mul_adjugate, smul_smul, hb.det_mul_det, one_smul, mul_one]
      _ = _ := by rw [← mul_assoc, e, one_mul]
  have hd : IsUnit (matrixOf (signedReverse b)).det := by
    rw [matrixOf_signedReverse, ← hinv]
    exact isUnit_det_act act' _
  rw [bundleTest, Bool.or_eq_true, torusConjTest_iff ha.isUnit_det hb.isUnit_det,
    torusConjTest_iff ha.isUnit_det hd, matrixOf_signedReverse]
  constructor
  · rintro ⟨e⟩
    obtain ⟨M, qe, hdet, -, -, hint⟩ := h.exists_intertwiner h' e
    have h1 := hint (ofAdd 1)
    rw [hA] at h1
    obtain ⟨k, hk⟩ : ∃ k, qe (ofAdd 1) = ofAdd k := ⟨_, (ofAdd_toAdd _).symm⟩
    obtain ⟨j, hj⟩ : ∃ j, qe.symm (ofAdd 1) = ofAdd j := ⟨_, (ofAdd_toAdd _).symm⟩
    have hjk : j * k = 1 := by
      have e1 : qe ((ofAdd 1) ^ j) = ofAdd 1 := by
        rw [show (ofAdd (1 : ℤ)) ^ j = ofAdd j by rw [← ofAdd_zsmul]; simp, ← hj,
          qe.apply_symm_apply]
      rw [map_zpow, hk, ← ofAdd_zsmul, smul_eq_mul] at e1
      exact ofAdd.injective e1
    rw [hk] at h1
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (mul_comm j k ▸ hjk) with rfl | rfl
    · exact Or.inl ⟨M, hdet, by rw [h1, hB]⟩
    · exact Or.inr ⟨M, hdet, by rw [h1, hinv]⟩
  · intro hc
    obtain ⟨M, ε, hε, hdet, hM⟩ : ∃ (M : Matrix (Fin 2) (Fin 2) ℤ) (ε : ℤ), ε * ε = 1 ∧
        (M.det = 1 ∨ M.det = -1) ∧ M * act (ofAdd 1) = act' (ofAdd ε) * M := by
      rcases hc with ⟨M, h1, h2⟩ | ⟨M, h1, h2⟩
      · exact ⟨M, 1, by ring, h1, by rw [hA, h2, hB]⟩
      · exact ⟨M, -1, by ring, h1, by rw [hA, h2, hinv]⟩
    obtain ⟨N, rfl⟩ := (isUnit_iff_isUnit_det M).2 (Int.isUnit_iff.2 hdet)
    have hM' : (↑N⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) * act' (ofAdd 1) =
        act (ofAdd ε) * (↑N⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) := by
      rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, Units.eq_mul_inv_iff_mul_eq]
      rcases Int.eq_one_or_neg_one_of_mul_eq_one hε with rfl | rfl
      · exact hM.symm
      · have hid : act (ofAdd 1) * act (ofAdd (-1)) = 1 := by
          rw [← map_mul, ← ofAdd_add]; simp
        have hid' : act' (ofAdd 1) * act' (ofAdd (-1)) = 1 := by
          rw [← map_mul, ← ofAdd_add]; simp
        calc act' (ofAdd 1) * (N : Matrix (Fin 2) (Fin 2) ℤ)
              = act' (ofAdd 1) * ((N : Matrix (Fin 2) (Fin 2) ℤ) * act (ofAdd 1)) *
                  act (ofAdd (-1)) := by
                rw [mul_assoc, mul_assoc, hid, mul_one]
            _ = (N : Matrix (Fin 2) (Fin 2) ℤ) * act (ofAdd (-1)) := by
                rw [hM, ← mul_assoc (act' _), hid', one_mul]
    have hπt : ∀ m : ℤ, π (gen (bundlePresentation a) 2 ^ m) = ofAdd m := fun m => by
      rw [map_zpow, hπ, ← ofAdd_zsmul]; simp
    have hπt' : ∀ m : ℤ, π' (gen (bundlePresentation b) 2 ^ m) = ofAdd m := fun m => by
      rw [map_zpow, hπ', ← ofAdd_zsmul]; simp
    obtain ⟨φ, hf0, hf1, hf2⟩ := exists_hom_of_intertwiner (a := a) h'
      (M := (N : Matrix (Fin 2) (Fin 2) ℤ)) (t := gen (bundlePresentation b) 2 ^ ε)
      (by rw [← hA, hπt']; exact hM)
    obtain ⟨ψ, hg0, hg1, hg2⟩ := exists_hom_of_intertwiner (a := b) h
      (M := (↑N⁻¹ : Matrix (Fin 2) (Fin 2) ℤ)) (t := gen (bundlePresentation a) 2 ^ ε)
      (by rw [← hB, hπt]; exact hM')
    have hψι : ∀ v : Vec, ψ (ι' (ofAdd v)) =
        ι (ofAdd ((↑N⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v)) := fun v =>
      DFunLike.congr_fun (latticeMap_ext (φ := ψ.comp ι') (ψ := ι.comp (mulVecHom _))
        (by simp [hι0', hg0]) (by simp [hι1', hg1])) (ofAdd v)
    have hφι : ∀ v : Vec, φ (ι (ofAdd v)) =
        ι' (ofAdd ((N : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v)) := fun v =>
      DFunLike.congr_fun (latticeMap_ext (φ := φ.comp ι) (ψ := ι'.comp (mulVecHom _))
        (by simp [hι0, hf0]) (by simp [hι1, hf1])) (ofAdd v)
    refine ⟨MonoidHom.toMulEquiv φ ψ (hom_ext_gen fun k hk => ?_) (hom_ext_gen fun k hk => ?_)⟩
    · have hk3 : k < 3 := hk
      rw [MonoidHom.comp_apply, MonoidHom.id_apply]
      interval_cases k
      · rw [hf0, hψι, mulVec_mulVec, Units.inv_mul, one_mulVec, hι0]
      · rw [hf1, hψι, mulVec_mulVec, Units.inv_mul, one_mulVec, hι1]
      · rw [hf2, map_zpow, hg2, ← zpow_mul, hε, zpow_one]
    · have hk3 : k < 3 := hk
      rw [MonoidHom.comp_apply, MonoidHom.id_apply]
      interval_cases k
      · rw [hg0, hφι, mulVec_mulVec, Units.mul_inv, one_mulVec, hι0']
      · rw [hg1, hφι, mulVec_mulVec, Units.mul_inv, one_mulVec, hι1']
      · rw [hg2, map_zpow, hf2, ← zpow_mul, hε, zpow_one]

end LowDimensionalTopology.Sol
