import Canon.Other.Proofs.FiniteType.Duflo.SymmetricAlgebra
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Set.Finite.List

/-!
# Partial derivatives in the symmetric algebra of a super vector space

The universal property of `S(V)`, its superderivations determined by their values on the
generators, and the partial derivatives along a homogeneous basis.

## Main definitions

* `Canon.FiniteType.SuperGrading.symmLift`: the extension of a map with supercommuting values.
* `Canon.FiniteType.SuperGrading.derivation`: a superderivation of `S(V)`.
* `Canon.FiniteType.SuperGrading.coordPartial`: the partial derivative along a basis vector.
-/

noncomputable section

namespace Canon.FiniteType.SuperGrading

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (G : SuperGrading K V)

theorem symmι_mul_symmι {i j : ZMod 2} {x y : V} (hx : x ∈ G.part i) (hy : y ∈ G.part j) :
    G.symmι x * G.symmι y = koszulSign K i j • (G.symmι y * G.symmι x) := by
  simp only [← symmMk_ι, ← map_mul, ← map_smul]
  exact RingQuot.mkAlgHom_rel K (.inl ⟨i, j, x, hx, y, hy, rfl, rfl⟩)

theorem symmι_mul_self {x : V} (hx : x ∈ G.part 1) : G.symmι x * G.symmι x = 0 := by
  simp only [← symmMk_ι, ← map_mul, ← map_zero G.symmMk]
  exact RingQuot.mkAlgHom_rel K (.inr ⟨x, hx, rfl, rfl⟩)

variable {A : Type*} [Semiring A] [Algebra K A]

/-- A linear map whose values supercommute extends to `S(V)`. -/
def symmLift (f : V →ₗ[K] A)
    (hf : ∀ ⦃i j : ZMod 2⦄, ∀ x ∈ G.part i, ∀ y ∈ G.part j,
      f x * f y = koszulSign K i j • (f y * f x))
    (hsq : ∀ x ∈ G.part 1, f x * f x = 0) : G.SymmetricAlgebra →ₐ[K] A :=
  RingQuot.liftAlgHom K ⟨TensorAlgebra.lift K f, fun _ _ h ↦ by
    rcases h with ⟨i, j, x, hx, y, hy, rfl, rfl⟩ | ⟨x, hx, rfl, rfl⟩
    · simpa using hf x hx y hy
    · simpa using hsq x hx⟩

@[simp]
theorem symmLift_symmι (f : V →ₗ[K] A) (hf hsq) (v : V) :
    G.symmLift f hf hsq (G.symmι v) = f v :=
  (RingQuot.liftAlgHom_mkAlgHom_apply (s := G.SymmetricRel) K _ _ (TensorAlgebra.ι K v)).trans
    (TensorAlgebra.lift_ι_apply f v)

/-- An algebra map from `S(V)` is determined by its values on the generators. -/
theorem algHom_ext {F F' : G.SymmetricAlgebra →ₐ[K] A}
    (h : ∀ v, F (G.symmι v) = F' (G.symmι v)) : F = F' :=
  RingQuot.ringQuot_ext' K _ _ (TensorAlgebra.hom_ext (LinearMap.ext h))

/-- The constant term of an element of `S(V)`. -/
def constantTerm : G.SymmetricAlgebra →ₐ[K] K :=
  G.symmLift 0 (fun _ _ _ _ _ _ ↦ by simp) fun _ _ ↦ by simp

@[simp]
theorem constantTerm_symmι (v : V) : G.constantTerm (G.symmι v) = 0 := by
  simp [constantTerm]

/-- The elements of degree at most `n`. -/
def degreeLE (n : ℕ) : Submodule K G.SymmetricAlgebra :=
  (1 ⊔ LinearMap.range G.symmι) ^ n

theorem degreeLE_mono {m n : ℕ} (h : m ≤ n) : G.degreeLE m ≤ G.degreeLE n :=
  pow_le_pow_right' le_sup_left h

theorem mem_degreeLE_symmι (v : V) : G.symmι v ∈ G.degreeLE 1 := by
  rw [degreeLE, pow_one]
  exact Submodule.mem_sup_right ⟨v, rfl⟩

theorem mul_mem_degreeLE {m n : ℕ} {a b : G.SymmetricAlgebra} (ha : a ∈ G.degreeLE m)
    (hb : b ∈ G.degreeLE n) : a * b ∈ G.degreeLE (m + n) := by
  rw [degreeLE, pow_add]
  exact Submodule.mul_mem_mul ha hb

theorem exists_mem_degreeLE (a : G.SymmetricAlgebra) : ∃ n, a ∈ G.degreeLE n := by
  obtain ⟨t, rfl⟩ := G.symmMk_surjective a
  induction t using TensorAlgebra.induction with
  | algebraMap r =>
    refine ⟨0, ?_⟩
    rw [degreeLE, pow_zero, AlgHom.commutes]
    exact Submodule.algebraMap_mem r
  | ι v => exact ⟨1, G.mem_degreeLE_symmι v⟩
  | mul x y hx hy =>
    obtain ⟨⟨m, hm⟩, n, hn⟩ := hx, hy
    exact ⟨m + n, by rw [map_mul]; exact G.mul_mem_degreeLE hm hn⟩
  | add x y hx hy =>
    obtain ⟨⟨m, hm⟩, n, hn⟩ := hx, hy
    exact ⟨max m n, by
      rw [map_add]
      exact add_mem (G.degreeLE_mono (le_max_left m n) hm)
        (G.degreeLE_mono (le_max_right m n) hn)⟩

/-- The map `v ↦ (-1) ^ (p |v|) v` of `V`. -/
def signTwist_o (p : ZMod 2) : V →ₗ[K] V :=
  (G.part 0).projection (G.part 1) G.isCompl +
    koszulSign K p 1 • (G.part 1).projection (G.part 0) G.isCompl.symm

theorem signTwist_apply_mem (p : ZMod 2) {j : ZMod 2} {x : V} (hx : x ∈ G.part j) :
    G.signTwist_o p x = koszulSign K p j • x := by
  rcases zmod_two_eq j with rfl | rfl
  · simp [signTwist_o, (G.part 0).projection_apply_left G.isCompl ⟨x, hx⟩,
      (G.part 1).projection_apply_right G.isCompl.symm ⟨x, hx⟩]
  · simp [signTwist_o, (G.part 1).projection_apply_left G.isCompl.symm ⟨x, hx⟩,
      (G.part 0).projection_apply_right G.isCompl ⟨x, hx⟩]

/-- The map to triangular matrices whose corner is a superderivation of parity `p` with value
`f v` at the generator `v`. -/
def derivationMatrix (p : ZMod 2) (f : V →ₗ[K] G.SymmetricAlgebra) :
    V →ₗ[K] Matrix (Fin 2) (Fin 2) G.SymmetricAlgebra where
  toFun v := !![G.symmι (G.signTwist_o p v), f v; 0, G.symmι v]
  map_add' v w := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  map_smul' c v := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp

/-- A linear map `f` on generators can be the restriction of a superderivation of parity `p` when
each `f x` supercommutes with the generators as an element of parity `|x| + p` does. -/
def IsDerivationData (p : ZMod 2) (f : V →ₗ[K] G.SymmetricAlgebra) : Prop :=
  ∀ ⦃i j : ZMod 2⦄, ∀ x ∈ G.part i, ∀ y ∈ G.part j,
    f x * G.symmι y = koszulSign K (i + p) j • (G.symmι y * f x)

variable {p : ZMod 2} {f : V →ₗ[K] G.SymmetricAlgebra}

theorem derivationMatrix_mul_comm (hf : G.IsDerivationData p f) {i j : ZMod 2} {x y : V}
    (hx : x ∈ G.part i) (hy : y ∈ G.part j) :
    G.derivationMatrix p f x * G.derivationMatrix p f y =
      koszulSign K i j • (G.derivationMatrix p f y * G.derivationMatrix p f x) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [derivationMatrix, Matrix.mul_apply, Fin.sum_univ_two, G.signTwist_apply_mem p hx,
      G.signTwist_apply_mem p hy, smul_smul, G.symmι_mul_symmι hx hy]
  · module
  · rw [hf x hx y hy, hf y hy x hx]
    rcases zmod_two_eq i with rfl | rfl <;> rcases zmod_two_eq j with rfl | rfl <;>
      rcases zmod_two_eq p with rfl | rfl <;>
      simp [show (1 : ZMod 2) + 1 = 0 from rfl] <;> module

theorem derivationMatrix_mul_self (hf : G.IsDerivationData p f) {x : V} (hx : x ∈ G.part 1) :
    G.derivationMatrix p f x * G.derivationMatrix p f x = 0 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [derivationMatrix, Matrix.mul_apply, Fin.sum_univ_two, G.signTwist_apply_mem p hx,
      G.symmι_mul_self hx]
  rw [hf x hx x hx]
  rcases zmod_two_eq p with rfl | rfl <;> simp [show (1 : ZMod 2) + 1 = 0 from rfl]

/-- The matrix of a superderivation at each element. -/
def derivationHom (p : ZMod 2) (f : V →ₗ[K] G.SymmetricAlgebra) (hf : G.IsDerivationData p f) :
    G.SymmetricAlgebra →ₐ[K] Matrix (Fin 2) (Fin 2) G.SymmetricAlgebra :=
  G.symmLift (G.derivationMatrix p f) (fun _ _ _ hx _ hy ↦ G.derivationMatrix_mul_comm hf hx hy)
    fun _ hx ↦ G.derivationMatrix_mul_self hf hx

/-- The superderivation of parity `p` of `S(V)` with value `f v` at the generator `v`. -/
def derivation (p : ZMod 2) (f : V →ₗ[K] G.SymmetricAlgebra) (hf : G.IsDerivationData p f) :
    Module.End K G.SymmetricAlgebra where
  toFun a := G.derivationHom p f hf a 0 1
  map_add' a b := by simp
  map_smul' c a := by simp

variable (hf : G.IsDerivationData p f)

@[simp]
theorem derivation_symmι (v : V) : G.derivation p f hf (G.symmι v) = f v := by
  simp [derivation, derivationHom, derivationMatrix]

@[simp]
theorem derivation_algebraMap (r : K) :
    G.derivation p f hf (algebraMap K G.SymmetricAlgebra r) = 0 := by
  simp [derivation, Matrix.algebraMap_matrix_apply]

@[simp]
theorem derivation_one : G.derivation p f hf 1 = 0 := by
  simpa using G.derivation_algebraMap hf 1

theorem derivationHom_lower (a : G.SymmetricAlgebra) :
    G.derivationHom p f hf a 1 0 = 0 ∧ G.derivationHom p f hf a 1 1 = a := by
  obtain ⟨t, rfl⟩ := G.symmMk_surjective a
  induction t using TensorAlgebra.induction with
  | algebraMap r => simp [Matrix.algebraMap_matrix_apply]
  | ι v =>
    simp [symmMk_ι, derivationHom, derivationMatrix]
  | mul x y hx hy => simp [Matrix.mul_apply, Fin.sum_univ_two, hx, hy]
  | add x y hx hy => simp [hx, hy]

theorem derivation_symmι_mul (v : V) (a : G.SymmetricAlgebra) :
    G.derivation p f hf (G.symmι v * a) =
      f v * a + G.symmι (G.signTwist_o p v) * G.derivation p f hf a := by
  have h0 : G.derivationHom p f hf (G.symmι v) = G.derivationMatrix p f v := by
    simp [derivationHom]
  simp [derivation, Matrix.mul_apply, Fin.sum_univ_two, (G.derivationHom_lower hf a).2, h0,
    derivationMatrix, add_comm]

theorem derivation_mem_degreeLE (hd : ∀ v, f v ∈ G.degreeLE 0) {n : ℕ} {a : G.SymmetricAlgebra}
    (ha : a ∈ G.degreeLE n) : G.derivation p f hf a ∈ G.degreeLE (n - 1) := by
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r => simp
  | add x y i _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mem_mul m hm i x hx ih =>
    obtain ⟨r, hr, w, ⟨v, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hm
    obtain ⟨c, rfl⟩ := Submodule.mem_one.1 hr
    rw [Nat.succ_sub_one, add_mul, map_add, ← Algebra.smul_def, map_smul, derivation_symmι_mul]
    refine add_mem (Submodule.smul_mem _ _ (G.degreeLE_mono (by omega) ih)) (add_mem ?_ ?_)
    · simpa using G.mul_mem_degreeLE (hd v) hx
    · rcases i with _ | i
      · have hx' : x ∈ (1 : Submodule K G.SymmetricAlgebra) := by simpa using hx
        obtain ⟨c', rfl⟩ := Submodule.mem_one.1 hx'
        simp
      · exact G.degreeLE_mono (by omega) (G.mul_mem_degreeLE (G.mem_degreeLE_symmι _) ih)

variable [FiniteDimensional K V]

/-- The coordinate along a basis vector, as a derivative of constant value, is derivation data. -/
theorem isDerivationData_coord (i) :
    G.IsDerivationData (G.homogeneousParity i)
      (Algebra.linearMap K G.SymmetricAlgebra ∘ₗ G.homogeneousBasis.coord i) := by
  intro j k x hx y hy
  rcases eq_or_ne (G.homogeneousParity i) j with h | h
  · simp [h, CharTwo.add_self_eq_zero, Algebra.commutes]
  · have := G.isHomogeneousBasis_homogeneousBasis.repr_eq_zero hx h
    simp [this]

/-- The partial derivative `∂/∂xᵢ` along a vector of the homogeneous basis of `V`: the
superderivation, of the parity of that vector, whose value at a generator is its coordinate. -/
def coordPartial (i : Fin (finrank K (G.part 0)) ⊕ Fin (finrank K (G.part 1))) :
    Module.End K G.SymmetricAlgebra :=
  G.derivation (G.homogeneousParity i) _ (G.isDerivationData_coord i)

theorem coordPartial_mem_degreeLE (i) {n : ℕ} {a : G.SymmetricAlgebra} (ha : a ∈ G.degreeLE n) :
    G.coordPartial i a ∈ G.degreeLE (n - 1) :=
  G.derivation_mem_degreeLE _ (fun v ↦ by simp [degreeLE]) ha

theorem coordPartial_eq_zero (i) {a : G.SymmetricAlgebra} (ha : a ∈ G.degreeLE 0) :
    G.coordPartial i a = 0 := by
  rw [degreeLE, pow_zero] at ha
  obtain ⟨c, rfl⟩ := Submodule.mem_one.1 ha
  exact G.derivation_algebraMap _ c

/-- The iterated partial derivative of a word of basis vectors, the first letter acting first. -/
def wordPartial (w : List (Fin (finrank K (G.part 0)) ⊕ Fin (finrank K (G.part 1)))) :
    Module.End K G.SymmetricAlgebra :=
  (w.map G.coordPartial).reverse.prod

theorem wordPartial_cons (i) (w) (a : G.SymmetricAlgebra) :
    G.wordPartial (i :: w) a = G.wordPartial w (G.coordPartial i a) := by
  simp [wordPartial]

theorem wordPartial_mem_degreeLE (w) {n : ℕ} {a : G.SymmetricAlgebra} (ha : a ∈ G.degreeLE n) :
    G.wordPartial w a ∈ G.degreeLE (n - w.length) := by
  induction w generalizing n a with
  | nil => simpa [wordPartial] using ha
  | cons i w ih =>
    rw [wordPartial_cons, List.length_cons, show n - (w.length + 1) = n - 1 - w.length by omega]
    exact ih (G.coordPartial_mem_degreeLE i ha)

theorem wordPartial_eq_zero (w) {n : ℕ} {a : G.SymmetricAlgebra} (ha : a ∈ G.degreeLE n)
    (h : n < w.length) : G.wordPartial w a = 0 := by
  induction w generalizing n a with
  | nil => simp at h
  | cons i w ih =>
    rw [wordPartial_cons]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [G.coordPartial_eq_zero i ha, map_zero]
    · exact ih (G.coordPartial_mem_degreeLE i ha) (by simp at h; omega)

/-- For every element only finitely many words of partial derivatives do not kill it. -/
theorem finite_support_wordPartial {M : Type*} [AddCommMonoid M] (a : G.SymmetricAlgebra)
    (F : List (Fin (finrank K (G.part 0)) ⊕ Fin (finrank K (G.part 1))) → M)
    (h : ∀ w, G.wordPartial w a = 0 → F w = 0) : (Function.support F).Finite := by
  obtain ⟨n, hn⟩ := G.exists_mem_degreeLE a
  refine (List.finite_length_le _ n).subset fun w hw ↦ ?_
  by_contra hc
  exact hw (h w (G.wordPartial_eq_zero w hn (by simpa using hc)))

end Canon.FiniteType.SuperGrading
