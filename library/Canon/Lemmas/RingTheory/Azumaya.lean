/-
Base changes that are matrix algebras, and Azumaya algebras over local rings through their
fibres over the residue field.
-/
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Algebra.Azumaya.Matrix
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.MatrixAlgebra
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Fibres that are matrix algebras, and Azumaya algebras

For a commutative ring `B`, a commutative `B`-algebra `S` and a `B`-algebra `A`, the first part of
this file computes the base change `S ⊗[B] A` in a few basic cases.

* `Algebra.TensorProduct.nonempty_algEquiv_matrix`: `S ⊗[B] Matrix n n B` is `Matrix n n S`.
* `Matrix.nonempty_algEquiv_center`: `Matrix n n B`, viewed as an algebra over its centre `Z`, is
  `Matrix n n Z`.
* `Algebra.TensorProduct.bijective_algebraMap_of_surjective`: if `B → A` is surjective with kernel
  vanishing in `S`, then `S ⊗[B] A` is `S`.
* `Algebra.TensorProduct.subsingleton_of_isUnit`: if an element of `B` vanishes in `A` and is
  a unit in `S`, then `S ⊗[B] A` is the zero ring.
* `Algebra.TensorProduct.bijective_algebraMap_away`, `Algebra.TensorProduct.subsingleton_away`:
  the base change of `B[1/s]` is `S` when `s` is a unit of `S`, and zero when `s` vanishes in `S`.
* `Ideal.nonempty_algEquiv_matrix_quotient_iff_residueField`: for a maximal ideal `m`, the fibre
  over the field `B ⧸ m` is a matrix algebra exactly when the fibre over the residue field is.
* `Algebra.TensorProduct.bijective_map_val_of_smul_mem`: a subalgebra `L` of `A` containing
  `s • A` has the same base change as `A` along every `S` in which `s` is a unit.
* `Matrix.isEmpty_ringHom_fin_two`: a ring of `2 × 2` matrices has no homomorphism to a nontrivial
  commutative ring.
* `Algebra.TensorProduct.exists_ker_eq_of_algEquiv_matrix`,
  `Algebra.TensorProduct.exists_surjective_algHom_of_algEquiv_matrix`: for an algebra `A` over a
  field `k` and a character `τ : Z →ₐ[k] k` of a commutative `k`-algebra `Z` acting on `A`, if the
  fibre of `A` at the kernel of `τ` is the algebra of `D × D` matrices, then `A` has a surjective
  representation of dimension `D` on which `Z` acts through `τ`, and all such representations of
  positive dimension have dimension `D` and one kernel.
* `Algebra.TensorProduct.surjective_of_algEquiv_matrix`: in the same situation, with `D ≠ 0`,
  every representation of dimension `D` on which `Z` acts through `τ` is surjective.

## Azumaya algebras

For an Azumaya algebra over a local ring the fibre over the residue field is a simple ring, and a
finite free algebra over a local ring whose fibre is Azumaya is Azumaya.  For an algebra `A` over a
commutative ring `B` and a prime `p` of `B` this relates the localisation `B_p ⊗[B] A` being
Azumaya over `B_p` to the fibre `κ(p) ⊗[B] A` being a full matrix algebra.

* `IsAzumaya.isSimpleRing_residueField_tensorProduct`: the fibre of an Azumaya algebra over a
  local ring is a simple ring.
* `IsAzumaya.exists_algEquiv_matrix_residueField_tensorProduct`: if `B_p ⊗[B] A` is Azumaya and
  `κ(p)` is algebraically closed, the fibre `κ(p) ⊗[B] A` is a full matrix algebra.
* `IsAzumaya.nonempty_algEquiv_matrix_sqrt_finrank`: over a domain `B` the size of that matrix
  algebra is the square root of the dimension of `Frac B ⊗[B] A`.
* `IsAzumaya.of_residueField_tensorProduct`: a finite free algebra over a local ring with Azumaya
  fibre is Azumaya.
* `IsAzumaya.atPrime_tensorProduct_of_algEquiv_matrix`: for a module-finite algebra `A` over a
  domain `B`, if the fibre at `p` is the algebra of `n × n` matrices with `n ^ 2` at most the
  dimension of `Frac B ⊗[B] A`, then `B_p ⊗[B] A` is Azumaya over `B_p`.
-/

open scoped TensorProduct

/-- For a maximal ideal `m` of a commutative ring `B` and a `B`-algebra `A`, the fibre of `A`
over the quotient field `B ⧸ m` is the algebra of `n × n` matrices exactly when the fibre over
the residue field `κ(m)` is: the two fields are the same. -/
theorem Ideal.nonempty_algEquiv_matrix_quotient_iff_residueField {B : Type*} [CommRing B]
    (m : Ideal B) [m.IsMaximal] (A : Type*) [Ring A] [Algebra B A] (n : ℕ) :
    Nonempty ((B ⧸ m) ⊗[B] A ≃ₐ[B ⧸ m] Matrix (Fin n) (Fin n) (B ⧸ m)) ↔
      Nonempty (m.ResidueField ⊗[B] A ≃ₐ[m.ResidueField]
        Matrix (Fin n) (Fin n) m.ResidueField) := by
  let σ : (B ⧸ m) ≃ₐ[B] m.ResidueField :=
    AlgEquiv.ofBijective (IsScalarTower.toAlgHom B (B ⧸ m) m.ResidueField)
      m.bijective_algebraMap_quotient_residueField
  let τ : (B ⧸ m) ⊗[B] A ≃ₐ[B] m.ResidueField ⊗[B] A :=
    Algebra.TensorProduct.congr σ AlgEquiv.refl
  let μ : Matrix (Fin n) (Fin n) (B ⧸ m) ≃ₐ[B] Matrix (Fin n) (Fin n) m.ResidueField :=
    σ.mapMatrix
  constructor
  · rintro ⟨e⟩
    exact ⟨AlgEquiv.extendScalarsOfSurjective m.algebraMap_residueField_surjective
      ((τ.symm.trans (e.restrictScalars B)).trans μ)⟩
  · rintro ⟨e⟩
    exact ⟨AlgEquiv.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
      ((τ.trans (e.restrictScalars B)).trans μ.symm)⟩

/-- The base change of the algebra of `n × n` matrices over `B` along a commutative `B`-algebra
`S` is the algebra of `n × n` matrices over `S`. -/
theorem Algebra.TensorProduct.nonempty_algEquiv_matrix (B : Type*) [CommRing B] (S : Type*)
    [CommRing S] [Algebra B S] (n : Type*) [Fintype n] [DecidableEq n] :
    Nonempty (S ⊗[B] Matrix n n B ≃ₐ[S] Matrix n n S) := by
  let e : Matrix n n S ≃ₐ[S] S ⊗[B] Matrix n n B :=
    AlgEquiv.ofRingEquiv (f := (matrixEquivTensor n B S).toRingEquiv) (by
      intro s
      have hs : (matrixEquivTensor n B S).symm (s ⊗ₜ (1 : Matrix n n B)) =
          algebraMap S (Matrix n n S) s := by
        rw [matrixEquivTensor_apply_symm, Algebra.algebraMap_eq_smul_one]
        congr 1
        ext i j
        simp [Matrix.map_apply, Matrix.one_apply]
      rw [← hs]
      change (matrixEquivTensor n B S) ((matrixEquivTensor n B S).symm _) = _
      rw [AlgEquiv.apply_symm_apply, Algebra.TensorProduct.algebraMap_apply]
      rfl)
  exact ⟨e.symm⟩

/-- The base change of an algebra isomorphic to the algebra of `n × n` matrices over `B` along a
commutative `B`-algebra `S` is the algebra of `n × n` matrices over `S`. -/
theorem Algebra.TensorProduct.nonempty_algEquiv_matrix_of_algEquiv (B : Type*) [CommRing B]
    (S : Type*) [CommRing S] [Algebra B S] (A : Type*) [Ring A] [Algebra B A] (n : Type*)
    [Fintype n] [DecidableEq n] (e : A ≃ₐ[B] Matrix n n B) :
    Nonempty (S ⊗[B] A ≃ₐ[S] Matrix n n S) := by
  obtain ⟨e'⟩ := Algebra.TensorProduct.nonempty_algEquiv_matrix B S n
  exact ⟨(Algebra.TensorProduct.congr (AlgEquiv.refl (R := S)) e).trans e'⟩

/-- If `B → A` is surjective and every element of its kernel vanishes in `S`, the base change
`S ⊗[B] A` is `S` itself. -/
theorem Algebra.TensorProduct.bijective_algebraMap_of_surjective {B : Type*} [CommRing B]
    (S : Type*) [CommRing S] [Algebra B S] (A : Type*) [Ring A] [Algebra B A]
    (hsurj : Function.Surjective (algebraMap B A))
    (hker : ∀ b : B, algebraMap B A b = 0 → algebraMap B S b = 0) :
    Function.Bijective (algebraMap S (S ⊗[B] A)) := by
  have hle : RingHom.ker (algebraMap B A) ≤ RingHom.ker (algebraMap B S) := fun b hb =>
    hker b hb
  let g₀ : A →+* S := RingHom.liftOfSurjective (algebraMap B A) hsurj ⟨algebraMap B S, hle⟩
  have hg₀ : ∀ b, g₀ (algebraMap B A b) = algebraMap B S b := fun b =>
    RingHom.liftOfRightInverse_comp_apply _ _ _ ⟨algebraMap B S, hle⟩ b
  let g : A →ₐ[B] S := { g₀ with commutes' := hg₀ }
  let r : S ⊗[B] A →ₐ[S] S :=
    Algebra.TensorProduct.lift (AlgHom.id S S) g (fun s a => Commute.all _ _)
  constructor
  · intro s t hst
    have h := congrArg r hst
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply] at h
    change (Algebra.TensorProduct.lift (AlgHom.id S S) g (fun s a => Commute.all _ _))
        (s ⊗ₜ[B] (1 : A)) =
      (Algebra.TensorProduct.lift (AlgHom.id S S) g (fun s a => Commute.all _ _))
        (t ⊗ₜ[B] (1 : A)) at h
    rw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul, map_one, mul_one,
      mul_one] at h
    exact h
  · intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | tmul s a =>
      obtain ⟨b, rfl⟩ := hsurj a
      refine ⟨b • s, ?_⟩
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
        TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]
    | add x y hx hy =>
      obtain ⟨s, rfl⟩ := hx
      obtain ⟨t, rfl⟩ := hy
      exact ⟨s + t, map_add _ _ _⟩

/-- If an element of `B` becomes zero in the `B`-algebra `A` and a unit in the commutative
`B`-algebra `S`, the base change `S ⊗[B] A` is the zero ring. -/
theorem Algebra.TensorProduct.subsingleton_of_isUnit {B : Type*} [CommRing B] (S : Type*)
    [CommRing S] [Algebra B S] (A : Type*) [Ring A] [Algebra B A] (b : B)
    (hb : algebraMap B A b = 0)
    (hu : IsUnit (algebraMap B S b)) : Subsingleton (S ⊗[B] A) := by
  obtain ⟨u, hu⟩ := hu
  refine subsingleton_of_forall_eq 0 fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => rfl
  | tmul s a =>
    have h1 : s = b • ((↑u⁻¹ : S) * s) := by
      rw [Algebra.smul_def, ← hu, ← mul_assoc, Units.mul_inv, one_mul]
    rw [h1, TensorProduct.smul_tmul, Algebra.smul_def, hb, zero_mul, TensorProduct.tmul_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

/-- If `s` becomes a unit in the commutative `B`-algebra `S`, the base change of the localisation
`B[1/s]` to `S` is `S` itself. -/
theorem Algebra.TensorProduct.bijective_algebraMap_away {B : Type*} [CommRing B] (S : Type*)
    [CommRing S] [Algebra B S] (s : B) (hs : IsUnit (algebraMap B S s)) :
    Function.Bijective (algebraMap S (S ⊗[B] Localization.Away s)) := by
  have hunit : Algebra.algebraMapSubmonoid S (Submonoid.powers s) ≤ IsUnit.submonoid S := by
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    rw [map_pow]
    exact hs.pow n
  exact (IsLocalization.atUnits S (Algebra.algebraMapSubmonoid S (Submonoid.powers s))
    (S := S ⊗[B] Localization.Away s) hunit).bijective

/-- If `s` becomes zero in the commutative `B`-algebra `S`, the base change of the localisation
`B[1/s]` to `S` is the zero ring. -/
theorem Algebra.TensorProduct.subsingleton_away {B : Type*} [CommRing B] (S : Type*) [CommRing S]
    [Algebra B S] (s : B) (hs : algebraMap B S s = 0) :
    Subsingleton (S ⊗[B] Localization.Away s) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have hsx : x = algebraMap B S s •
      ((1 ⊗ₜ[B] (IsLocalization.Away.invSelf s : Localization.Away s) :
        S ⊗[B] Localization.Away s) * x) := by
    rw [← smul_mul_assoc, Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul,
      ← TensorProduct.tmul_smul, Algebra.smul_def, IsLocalization.Away.mul_invSelf,
      ← Algebra.TensorProduct.one_def, one_mul]
  rw [hsx, hs, zero_smul]

/-- The scalar matrices fill the algebra of `1 × 1` matrices over a commutative ring. -/
theorem Matrix.bijective_algebraMap_fin_one (S : Type*) [CommRing S] :
    Function.Bijective (algebraMap S (Matrix (Fin 1) (Fin 1) S)) := by
  constructor
  · intro a b h
    have := congrFun (congrFun h 0) 0
    simpa [Matrix.algebraMap_matrix_apply] using this
  · intro M
    refine ⟨M 0 0, ?_⟩
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [Matrix.algebraMap_matrix_apply]

/-- An algebra that is a copy of its commutative base ring is the algebra of `1 × 1` matrices
over the base ring. -/
theorem Matrix.nonempty_algEquiv_fin_one_of_bijective {S T : Type*} [CommRing S] [Ring T]
    [Algebra S T] (h : Function.Bijective (algebraMap S T)) :
    Nonempty (T ≃ₐ[S] Matrix (Fin 1) (Fin 1) S) :=
  ⟨(AlgEquiv.ofBijective (Algebra.ofId S T) h).symm.trans
    (AlgEquiv.ofBijective (Algebra.ofId S _) (Matrix.bijective_algebraMap_fin_one S))⟩

/-- The ring of `n × n` matrices over a commutative ring `B` is, as an algebra over its own
centre `Z`, the algebra of `n × n` matrices over `Z`. -/
theorem Matrix.nonempty_algEquiv_center (B : Type*) [CommRing B] (n : Type*) [Fintype n]
    [DecidableEq n] [Nonempty n] :
    Nonempty (Matrix n n B ≃ₐ[Subring.center (Matrix n n B)]
      Matrix n n (Subring.center (Matrix n n B))) := by
  have hmem : ∀ b : B, Matrix.scalar n b ∈ Subring.center (Matrix n n B) := fun b => by
    rw [Subring.mem_center_iff]
    intro M
    exact (Matrix.scalar_commute b (fun r => mul_comm b r) M).symm.eq
  let σ : B →+* Subring.center (Matrix n n B) := (Matrix.scalar n).codRestrict _ hmem
  have hσ : Function.Bijective σ := by
    constructor
    · intro a b hab
      have h := congrArg Subtype.val hab
      exact Matrix.scalar_inj.mp h
    · intro z
      have hz : (z : Matrix n n B) ∈ Set.center (Matrix n n B) := z.2
      rw [Matrix.center_eq_range] at hz
      obtain ⟨b, hb⟩ := hz
      exact ⟨b, Subtype.ext hb⟩
  exact ⟨AlgEquiv.ofRingEquiv (f := (RingEquiv.ofBijective σ hσ).mapMatrix) (by
    intro z
    obtain ⟨b, rfl⟩ := hσ.2 z
    have h1 : algebraMap (Subring.center (Matrix n n B)) (Matrix n n B) (σ b) =
        Matrix.scalar n b := rfl
    rw [h1]
    change (Matrix.scalar n b).map σ = _
    rw [Matrix.scalar_apply, Matrix.diagonal_map (map_zero σ), Matrix.algebraMap_eq_diagonal]
    rfl)⟩

/-- Let `L` be a subalgebra of a `B`-algebra `A` that contains `s • a` for every `a` in `A`.
Along a commutative `B`-algebra `S` in which `s` is a unit, the base change of the inclusion of
`L` in `A` is bijective: `S ⊗[B] L` is `S ⊗[B] A`. -/
theorem Algebra.TensorProduct.bijective_map_val_of_smul_mem {B : Type*} [CommRing B] (S : Type*)
    [CommRing S] [Algebra B S] {A : Type*} [Ring A] [Algebra B A] (L : Subalgebra B A) (s : B)
    (hs : IsUnit (algebraMap B S s)) (hL : ∀ a : A, s • a ∈ L) :
    Function.Bijective (Algebra.TensorProduct.map (AlgHom.id S S) L.val) := by
  obtain ⟨u, hu⟩ := hs
  let j : A →ₗ[B] L :=
    { toFun := fun a => ⟨s • a, hL a⟩
      map_add' := fun a b => Subtype.ext (smul_add s a b)
      map_smul' := fun c a => Subtype.ext (smul_comm s c a) }
  have hfun : ∀ z, Algebra.TensorProduct.map (AlgHom.id S S) L.val z =
      LinearMap.lTensor S L.val.toLinearMap z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul a b => rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have h1 : ∀ z : S ⊗[B] L, LinearMap.lTensor S j (LinearMap.lTensor S L.val.toLinearMap z) =
      (u : S) • z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, smul_zero]
    | tmul a b =>
      rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.smul_tmul', smul_eq_mul,
        hu, ← Algebra.smul_def, TensorProduct.smul_tmul]
      rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy, smul_add]
  have h2 : ∀ z : S ⊗[B] A, LinearMap.lTensor S L.val.toLinearMap (LinearMap.lTensor S j z) =
      (u : S) • z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, smul_zero]
    | tmul a b =>
      rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.smul_tmul', smul_eq_mul,
        hu, ← Algebra.smul_def, TensorProduct.smul_tmul]
      rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy, smul_add]
  constructor
  · intro x y hxy
    rw [hfun, hfun] at hxy
    have h := congrArg (LinearMap.lTensor S j) hxy
    rw [h1, h1] at h
    have h' := congrArg (fun w => (↑u⁻¹ : S) • w) h
    simpa [smul_smul] using h'
  · intro w
    refine ⟨LinearMap.lTensor S j ((↑u⁻¹ : S) • w), ?_⟩
    rw [hfun, h2, smul_smul, Units.mul_inv, one_smul]

/-- There is no ring homomorphism from a ring of `2 × 2` matrices to a nontrivial commutative
ring. -/
theorem Matrix.isEmpty_ringHom_fin_two (K : Type*) [Semiring K] (T : Type*) [CommRing T]
    [Nontrivial T] : IsEmpty (Matrix (Fin 2) (Fin 2) K →+* T) := by
  refine ⟨fun χ => ?_⟩
  have h12 : (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) K) * Matrix.single 1 0 1 =
      Matrix.single 0 0 1 := by simp
  have h21 : (Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) K) * Matrix.single 0 1 1 =
      Matrix.single 1 1 1 := by simp
  have h00 : (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) K) * Matrix.single 1 1 1 = 0 := by
    simp
  have hone : (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) K) + Matrix.single 1 1 1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have e1 : χ (Matrix.single 0 0 1) = χ (Matrix.single 1 1 1) := by
    rw [← h12, ← h21, map_mul, map_mul, mul_comm]
  have e2 : χ (Matrix.single 0 0 1) * χ (Matrix.single 0 0 1) = 0 := by
    nth_rewrite 2 [e1]
    rw [← map_mul, h00, map_zero]
  have e3 : χ (Matrix.single 0 0 1) + χ (Matrix.single 0 0 1) = 1 := by
    nth_rewrite 2 [e1]
    rw [← map_add, hone, map_one]
  have e4 : (1 : T) = 0 := by
    calc (1 : T) = (χ (Matrix.single 0 0 1) + χ (Matrix.single 0 0 1)) *
          (χ (Matrix.single 0 0 1) + χ (Matrix.single 0 0 1)) := by rw [e3, mul_one]
      _ = 4 * (χ (Matrix.single 0 0 1) * χ (Matrix.single 0 0 1)) := by ring
      _ = 0 := by rw [e2, mul_zero]
  exact one_ne_zero e4

/-- A representation on which the base ring acts through a character that vanishes on the ideal
`m` factors through the fibre `(Z ⧸ m) ⊗[Z] A`. -/
theorem Algebra.TensorProduct.exists_algHom_quotient_tensor (k : Type*) [Field k] {Z A : Type*}
    [CommRing Z] [Algebra k Z] [Ring A] [Algebra Z A] [Algebra k A] [IsScalarTower k Z A]
    (m : Ideal Z) {T : Type*} [Ring T] [Algebra k T] (ρ : A →ₐ[k] T) (τ : Z →ₐ[k] k)
    (hτ : ∀ z, ρ (algebraMap Z A z) = algebraMap k T (τ z)) (hm : m ≤ RingHom.ker τ) :
    ∃ φ : (Z ⧸ m) ⊗[Z] A →ₐ[k] T, ∀ a, φ (1 ⊗ₜ a) = ρ a := by
  let _ : Algebra Z T := ((algebraMap k T).comp (τ : Z →+* k)).toAlgebra' (fun z t => by
    exact Algebra.commutes (τ z) t)
  have hZT : ∀ z : Z, algebraMap Z T z = algebraMap k T (τ z) := fun z => rfl
  let f : Z ⧸ m →ₐ[Z] T := Ideal.Quotient.liftₐ m (Algebra.ofId Z T) (fun z hz => by
    have : τ z = 0 := hm hz
    rw [Algebra.ofId_apply, hZT, this, map_zero])
  have hf : ∀ z : Z, f (Ideal.Quotient.mk m z) = algebraMap k T (τ z) := fun z => rfl
  let g : A →ₐ[Z] T := { (ρ : A →+* T) with commutes' := fun z => hτ z }
  have hg : ∀ a, g a = ρ a := fun a => rfl
  have hfg : ∀ x y, Commute (f x) (g y) := by
    intro x y
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hf]
    exact Algebra.commutes (τ z) (g y)
  let φ₀ : (Z ⧸ m) ⊗[Z] A →ₐ[Z] T := Algebra.TensorProduct.lift f g hfg
  refine ⟨{ (φ₀ : (Z ⧸ m) ⊗[Z] A →+* T) with commutes' := fun c => ?_ }, fun a => ?_⟩
  · show φ₀ (algebraMap k ((Z ⧸ m) ⊗[Z] A) c) = algebraMap k T c
    rw [Algebra.TensorProduct.algebraMap_apply]
    show f (algebraMap k (Z ⧸ m) c) * g 1 = algebraMap k T c
    rw [map_one, mul_one, IsScalarTower.algebraMap_apply k Z (Z ⧸ m), Ideal.Quotient.algebraMap_eq,
      hf, AlgHom.commutes]
    rfl
  · show f 1 * g a = ρ a
    rw [map_one, one_mul, hg]

/-- If the fibre `(Z ⧸ m) ⊗[Z] A` is the algebra of `D × D` matrices over `k`, a surjective
representation of `A` of dimension `n > 0` on which `Z` acts through a character that vanishes on
`m` has dimension `D`, and its kernel is the kernel of `A → (Z ⧸ m) ⊗[Z] A`. -/
theorem Algebra.TensorProduct.eq_and_apply_eq_zero_iff_of_algEquiv_matrix (k : Type*) [Field k]
    {Z A : Type*} [CommRing Z] [Algebra k Z] [Ring A] [Algebra Z A] [Algebra k A]
    [IsScalarTower k Z A] (m : Ideal Z) {D n : ℕ}
    (e : (Z ⧸ m) ⊗[Z] A ≃ₐ[k] Matrix (Fin D) (Fin D) k)
    (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (hn : 0 < n) (hρ : Function.Surjective ρ)
    (τ : Z →ₐ[k] k) (hτ : ∀ z, ρ (algebraMap Z A z) = algebraMap k _ (τ z))
    (hm : m ≤ RingHom.ker τ) :
    n = D ∧ ∀ a, ρ a = 0 ↔ (1 : Z ⧸ m) ⊗ₜ[Z] a = 0 := by
  obtain ⟨φ, hφ⟩ := Algebra.TensorProduct.exists_algHom_quotient_tensor k m ρ τ hτ hm
  have : NeZero n := ⟨hn.ne'⟩
  let ψ : Matrix (Fin D) (Fin D) k →ₐ[k] Matrix (Fin n) (Fin n) k := φ.comp e.symm.toAlgHom
  have hψs : Function.Surjective ψ := by
    intro M
    obtain ⟨a, rfl⟩ := hρ M
    exact ⟨e (1 ⊗ₜ a), by simp [ψ, hφ]⟩
  have hD : D ≠ 0 := by
    rintro rfl
    have h1 : ψ 1 = ψ 0 := congrArg ψ (Subsingleton.elim _ _)
    rw [map_one, map_zero] at h1
    exact one_ne_zero h1
  have : NeZero D := ⟨hD⟩
  have hψi : Function.Injective ψ :=
    RingHom.injective (ψ : Matrix (Fin D) (Fin D) k →+* Matrix (Fin n) (Fin n) k)
  have hφi : Function.Injective φ := by
    intro t₁ t₂ h
    apply e.injective
    apply hψi
    simpa [ψ] using h
  refine ⟨?_, fun a => ?_⟩
  · have h := (LinearEquiv.ofBijective ψ.toLinearMap ⟨hψi, hψs⟩).finrank_eq
    rw [Module.finrank_matrix, Module.finrank_matrix] at h
    simp only [Fintype.card_fin, Module.finrank_self, mul_one] at h
    exact (Nat.mul_self_inj.mp h).symm
  · rw [← hφ a, map_eq_zero_iff φ hφi]

/-- The residue field at the kernel of a character `τ : Z →ₐ[k] k` is `k`. -/
theorem AlgHom.bijective_algebraMap_quotient_ker (k : Type*) [Field k] {Z : Type*} [CommRing Z]
    [Algebra k Z] (τ : Z →ₐ[k] k) :
    Function.Bijective (algebraMap k (Z ⧸ RingHom.ker (τ : Z →+* k))) := by
  have hne : (RingHom.ker (τ : Z →+* k)) ≠ ⊤ := RingHom.ker_ne_top _
  have : Nontrivial (Z ⧸ RingHom.ker (τ : Z →+* k)) := Ideal.Quotient.nontrivial_iff.mpr hne
  refine ⟨(algebraMap k _).injective, fun q => ?_⟩
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
  refine ⟨τ z, ?_⟩
  rw [IsScalarTower.algebraMap_apply k Z (Z ⧸ RingHom.ker (τ : Z →+* k)),
    Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq, RingHom.mem_ker]
  simp

/-- Let `τ : Z →ₐ[k] k` be a character such that the fibre of `A` at its kernel is the algebra of
`D × D` matrices.  Then all the surjective representations of `A` of positive dimension on which
`Z` acts through `τ` have dimension `D` and one and the same kernel. -/
theorem Algebra.TensorProduct.exists_ker_eq_of_algEquiv_matrix (k : Type*) [Field k]
    {Z A : Type*} [CommRing Z] [Algebra k Z] [Ring A] [Algebra Z A] [Algebra k A]
    [IsScalarTower k Z A] (τ : Z →ₐ[k] k) {D : ℕ}
    (e : (Z ⧸ RingHom.ker (τ : Z →+* k)) ⊗[Z] A ≃ₐ[Z ⧸ RingHom.ker (τ : Z →+* k)]
      Matrix (Fin D) (Fin D) (Z ⧸ RingHom.ker (τ : Z →+* k))) :
    ∃ I : Ideal A, ∀ (n : ℕ) (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k), 0 < n →
      Function.Surjective ρ → (∀ z, ρ (algebraMap Z A z) = algebraMap k _ (τ z)) →
        n = D ∧ RingHom.ker (ρ : A →+* Matrix (Fin n) (Fin n) k) = I := by
  let σ : k ≃ₐ[k] (Z ⧸ RingHom.ker (τ : Z →+* k)) :=
    AlgEquiv.ofBijective (Algebra.ofId k _) (AlgHom.bijective_algebraMap_quotient_ker k τ)
  let e' : (Z ⧸ RingHom.ker (τ : Z →+* k)) ⊗[Z] A ≃ₐ[k] Matrix (Fin D) (Fin D) k :=
    (e.restrictScalars k).trans σ.symm.mapMatrix
  refine ⟨RingHom.ker (Algebra.TensorProduct.includeRight :
    A →ₐ[Z] (Z ⧸ RingHom.ker (τ : Z →+* k)) ⊗[Z] A).toRingHom, ?_⟩
  intro n ρ hn hs hχ
  have key := Algebra.TensorProduct.eq_and_apply_eq_zero_iff_of_algEquiv_matrix k
    (RingHom.ker (τ : Z →+* k)) e' ρ hn hs τ hχ le_rfl
  refine ⟨key.1, ?_⟩
  ext a
  rw [RingHom.mem_ker, RingHom.mem_ker]
  exact key.2 a

/-- Let `τ : Z →ₐ[k] k` be a character such that the fibre of `A` at its kernel is the algebra of
`D × D` matrices.  Then `A` has a surjective representation of dimension `D` on which `Z` acts
through `τ`. -/
theorem Algebra.TensorProduct.exists_surjective_algHom_of_algEquiv_matrix (k : Type*) [Field k]
    {Z A : Type*} [CommRing Z] [Algebra k Z] [Ring A] [Algebra Z A] [Algebra k A]
    [IsScalarTower k Z A] (τ : Z →ₐ[k] k) {D : ℕ}
    (e : (Z ⧸ RingHom.ker (τ : Z →+* k)) ⊗[Z] A ≃ₐ[Z ⧸ RingHom.ker (τ : Z →+* k)]
      Matrix (Fin D) (Fin D) (Z ⧸ RingHom.ker (τ : Z →+* k))) :
    ∃ ρ : A →ₐ[k] Matrix (Fin D) (Fin D) k, Function.Surjective ρ ∧
      ∀ z, ρ (algebraMap Z A z) = algebraMap k _ (τ z) := by
  let σ : k ≃ₐ[k] (Z ⧸ RingHom.ker (τ : Z →+* k)) :=
    AlgEquiv.ofBijective (Algebra.ofId k _) (AlgHom.bijective_algebraMap_quotient_ker k τ)
  let e' : (Z ⧸ RingHom.ker (τ : Z →+* k)) ⊗[Z] A ≃ₐ[k] Matrix (Fin D) (Fin D) k :=
    (e.restrictScalars k).trans σ.symm.mapMatrix
  let ι : A →ₐ[k] (Z ⧸ RingHom.ker (τ : Z →+* k)) ⊗[Z] A :=
    (Algebra.TensorProduct.includeRight :
      A →ₐ[Z] (Z ⧸ RingHom.ker (τ : Z →+* k)) ⊗[Z] A).restrictScalars k
  have hι : ∀ a, ι a = 1 ⊗ₜ a := fun a => rfl
  have hmk : ∀ z : Z, Ideal.Quotient.mk (RingHom.ker (τ : Z →+* k)) z =
      algebraMap k (Z ⧸ RingHom.ker (τ : Z →+* k)) (τ z) := by
    intro z
    rw [IsScalarTower.algebraMap_apply k Z (Z ⧸ RingHom.ker (τ : Z →+* k)),
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq, RingHom.mem_ker]
    simp
  refine ⟨e'.toAlgHom.comp ι, ?_, fun z => ?_⟩
  · intro M
    obtain ⟨t, rfl⟩ := e'.surjective M
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul q a =>
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
      have h1 : (Ideal.Quotient.mk (RingHom.ker (τ : Z →+* k)) z) ⊗ₜ[Z] a =
          (1 : Z ⧸ RingHom.ker (τ : Z →+* k)) ⊗ₜ[Z] (z • a) := by
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one,
          Ideal.Quotient.algebraMap_eq]
      refine ⟨z • a, ?_⟩
      show e' (ι (z • a)) = _
      rw [hι, h1]
    | add t₁ t₂ h₁ h₂ =>
      obtain ⟨a₁, h₁⟩ := h₁
      obtain ⟨a₂, h₂⟩ := h₂
      exact ⟨a₁ + a₂, by rw [map_add, h₁, h₂, map_add]⟩
  · show e' (ι (algebraMap Z A z)) = _
    rw [hι]
    have h1 : (1 : Z ⧸ RingHom.ker (τ : Z →+* k)) ⊗ₜ[Z] (algebraMap Z A z) =
        algebraMap k ((Z ⧸ RingHom.ker (τ : Z →+* k)) ⊗[Z] A) (τ z) := by
      rw [Algebra.TensorProduct.algebraMap_apply, ← hmk, Algebra.algebraMap_eq_smul_one,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← Algebra.algebraMap_eq_smul_one,
        Ideal.Quotient.algebraMap_eq]
    rw [h1, AlgEquiv.commutes]

/-- Let `τ : Z →ₐ[k] k` be a character such that the fibre of `A` at its kernel is the algebra of
`D × D` matrices, with `D ≠ 0`.  Then every representation of `A` of dimension `D` on which `Z`
acts through `τ` is surjective. -/
theorem Algebra.TensorProduct.surjective_of_algEquiv_matrix (k : Type*) [Field k]
    {Z A : Type*} [CommRing Z] [Algebra k Z] [Ring A] [Algebra Z A] [Algebra k A]
    [IsScalarTower k Z A] (τ : Z →ₐ[k] k) {D : ℕ} (hD : D ≠ 0)
    (e : (Z ⧸ RingHom.ker (τ : Z →+* k)) ⊗[Z] A ≃ₐ[Z ⧸ RingHom.ker (τ : Z →+* k)]
      Matrix (Fin D) (Fin D) (Z ⧸ RingHom.ker (τ : Z →+* k)))
    (ρ : A →ₐ[k] Matrix (Fin D) (Fin D) k)
    (hρ : ∀ z, ρ (algebraMap Z A z) = algebraMap k _ (τ z)) :
    Function.Surjective ρ := by
  let σ : k ≃ₐ[k] (Z ⧸ RingHom.ker (τ : Z →+* k)) :=
    AlgEquiv.ofBijective (Algebra.ofId k _) (AlgHom.bijective_algebraMap_quotient_ker k τ)
  let e' : (Z ⧸ RingHom.ker (τ : Z →+* k)) ⊗[Z] A ≃ₐ[k] Matrix (Fin D) (Fin D) k :=
    (e.restrictScalars k).trans σ.symm.mapMatrix
  obtain ⟨φ, hφ⟩ := Algebra.TensorProduct.exists_algHom_quotient_tensor k
    (RingHom.ker (τ : Z →+* k)) ρ τ hρ le_rfl
  have : NeZero D := ⟨hD⟩
  let ψ : Matrix (Fin D) (Fin D) k →ₐ[k] Matrix (Fin D) (Fin D) k := φ.comp e'.symm.toAlgHom
  have hψi : Function.Injective ψ :=
    RingHom.injective (ψ : Matrix (Fin D) (Fin D) k →+* Matrix (Fin D) (Fin D) k)
  have hψs : Function.Surjective ψ :=
    LinearMap.surjective_of_injective (f := ψ.toLinearMap) hψi
  intro M
  obtain ⟨N, rfl⟩ := hψs M
  obtain ⟨a, ha⟩ := Algebra.TensorProduct.includeRight_surjective (R := Z)
    (S := Z ⧸ RingHom.ker (τ : Z →+* k)) A Ideal.Quotient.mk_surjective (e'.symm N)
  refine ⟨a, ?_⟩
  rw [← hφ a]
  show φ (Algebra.TensorProduct.includeRight a) = φ (e'.symm N)
  rw [ha]

namespace IsAzumaya

/-- The base change of the map `x ↦ a * x * b` of an `R`-algebra `A` along a commutative
`R`-algebra `S` is the map `z ↦ (1 ⊗ a) * z * (1 ⊗ b)` of `S ⊗[R] A`. -/
theorem baseChange_mulLeftRight_tmul {R : Type*} [CommRing R] (S : Type*) [CommRing S]
    [Algebra R S] {A : Type*} [Ring A] [Algebra R A] (a : A) (b : Aᵐᵒᵖ) (z : S ⊗[R] A) :
    (AlgHom.mulLeftRight R A (a ⊗ₜ[R] b)).baseChange S z =
      (1 ⊗ₜ[R] a) * z * (1 ⊗ₜ[R] b.unop) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul s x =>
    rw [LinearMap.baseChange_tmul, AlgHom.mulLeftRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      mul_one]
  | add u v hu hv => rw [map_add, hu, hv, mul_add, add_mul]

/-- The base change along a commutative `R`-algebra `S` of a map in the image of
`AlgHom.mulLeftRight`, a sum of maps `x ↦ a * x * b` of an `R`-algebra `A`, preserves every
two-sided ideal of `S ⊗[R] A`. -/
theorem baseChange_mulLeftRight_mem {R : Type*} [CommRing R] (S : Type*) [CommRing S]
    [Algebra R S] {A : Type*} [Ring A] [Algebra R A] (J : TwoSidedIdeal (S ⊗[R] A))
    (t : A ⊗[R] Aᵐᵒᵖ) {y : S ⊗[R] A} (hy : y ∈ J) :
    (AlgHom.mulLeftRight R A t).baseChange S y ∈ J := by
  induction t using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, LinearMap.baseChange_zero, LinearMap.zero_apply]
    exact J.zero_mem
  | tmul a b =>
    rw [baseChange_mulLeftRight_tmul]
    exact J.mul_mem_right _ _ (J.mul_mem_left _ _ hy)
  | add u v hu hv =>
    rw [map_add, LinearMap.baseChange_add, LinearMap.add_apply]
    exact J.add_mem hu hv

/-- The fibre of an Azumaya algebra over a local ring at the residue field is a simple ring. -/
theorem isSimpleRing_residueField_tensorProduct (R : Type*) [CommRing R] [IsLocalRing R]
    (A : Type*) [Ring A] [Algebra R A] [hA : IsAzumaya R A] :
    IsSimpleRing (IsLocalRing.ResidueField R ⊗[R] A) := by
  have hfree : Module.Free R A := Module.free_of_flat_of_isLocalRing
  have hnt : Nontrivial A := by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    have h1 : (1 : R) = 0 := by
      apply hA.toFaithfulSMul.eq_of_smul_eq_smul (M := R) (α := A)
      intro a
      rw [one_smul, zero_smul, ← mul_one a, ← h, mul_zero]
    exact one_ne_zero h1
  let b := Module.Free.chooseBasis R A
  let bκ := Algebra.TensorProduct.basis (IsLocalRing.ResidueField R) b
  have hnt' : Nontrivial (IsLocalRing.ResidueField R ⊗[R] A) := bκ.repr.toEquiv.nontrivial
  -- every endomorphism of the fibre preserves every two-sided ideal
  have key : ∀ (φ : Module.End (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R ⊗[R] A))
      (J : TwoSidedIdeal (IsLocalRing.ResidueField R ⊗[R] A))
      (y : IsLocalRing.ResidueField R ⊗[R] A), y ∈ J → φ y ∈ J := by
    intro φ J y hy
    choose r hr using fun i j => IsLocalRing.residue_surjective (bκ.repr (φ (bκ j)) i)
    let Φ : A →ₗ[R] A := b.constr R fun j => ∑ i, r i j • b i
    obtain ⟨t, ht⟩ := hA.bij.2 Φ
    have hφ : φ = Φ.baseChange (IsLocalRing.ResidueField R) := by
      apply bκ.ext
      intro j
      rw [Algebra.TensorProduct.basis_apply, LinearMap.baseChange_tmul, Module.Basis.constr_basis,
        TensorProduct.tmul_sum]
      conv_lhs => rw [← Algebra.TensorProduct.basis_apply (A := IsLocalRing.ResidueField R) b j,
        ← bκ.sum_repr (φ (bκ j))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hr i j, Algebra.TensorProduct.basis_apply, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', ← TensorProduct.smul_tmul']
      rfl
    rw [hφ, ← ht]
    exact baseChange_mulLeftRight_mem _ J t hy
  refine IsSimpleRing.of_eq_bot_or_eq_top fun J => ?_
  by_cases hJ : J = ⊥
  · exact Or.inl hJ
  · refine Or.inr ?_
    obtain ⟨y, hyJ, hy0⟩ : ∃ y ∈ J, y ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hJ (le_antisymm (fun y hy => by rw [hcon y hy]; exact TwoSidedIdeal.zero_mem _) bot_le)
    obtain ⟨f, hf⟩ : ∃ f : Module.Dual (IsLocalRing.ResidueField R)
        (IsLocalRing.ResidueField R ⊗[R] A), f y ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hy0 ((Module.forall_dual_apply_eq_zero_iff (IsLocalRing.ResidueField R) y).1 hcon)
    refine top_le_iff.1 fun z _ => ?_
    have h := key (((f y)⁻¹ • f).smulRight z) J y hyJ
    rwa [LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hf,
      one_smul] at h

/-- The ring isomorphism `κ(p) ⊗[B_p] (B_p ⊗[B] A) ≃ κ(p) ⊗[B] A` for a prime `p` of a
commutative ring `B` and a `B`-algebra `A`. -/
noncomputable def residueFieldTensorAtPrimeEquiv {B : Type*} [CommRing B] (p : Ideal B)
    [p.IsPrime] (A : Type*) [Ring A] [Algebra B A] :
    p.ResidueField ⊗[Localization.AtPrime p] (Localization.AtPrime p ⊗[B] A) ≃ₐ[p.ResidueField]
      p.ResidueField ⊗[B] A :=
  AlgEquiv.symm <| AlgEquiv.ofLinearEquiv
    (TensorProduct.AlgebraTensorModule.cancelBaseChange B (Localization.AtPrime p)
      p.ResidueField p.ResidueField A).symm
    (by simp [Algebra.TensorProduct.one_def]) <|
      LinearMap.map_mul_of_map_mul_tmul (fun _ _ _ _ ↦ by simp)

/-- If the localisation of a `B`-algebra `A` at a prime `p` is Azumaya over `B_p`, the fibre
`κ(p) ⊗[B] A` of `A` over the residue field of `p` is a simple ring. -/
theorem isSimpleRing_residueField_tensorProduct_of_atPrime {B : Type*} [CommRing B] (p : Ideal B)
    [p.IsPrime] (A : Type*) [Ring A] [Algebra B A]
    (h : IsAzumaya (Localization.AtPrime p) (Localization.AtPrime p ⊗[B] A)) :
    IsSimpleRing (p.ResidueField ⊗[B] A) :=
  IsSimpleRing.of_ringEquiv (residueFieldTensorAtPrimeEquiv p A).toRingEquiv
    (isSimpleRing_residueField_tensorProduct (Localization.AtPrime p)
      (Localization.AtPrime p ⊗[B] A))

/-- If the localisation of a `B`-algebra `A` at a prime `p` with algebraically closed residue
field is Azumaya over `B_p`, the fibre `κ(p) ⊗[B] A` is a full matrix algebra of positive size over
the residue field. -/
theorem exists_algEquiv_matrix_residueField_tensorProduct {B : Type*} [CommRing B] (p : Ideal B)
    [p.IsPrime] [IsAlgClosed p.ResidueField] (A : Type*) [Ring A] [Algebra B A]
    (h : IsAzumaya (Localization.AtPrime p) (Localization.AtPrime p ⊗[B] A)) :
    ∃ (n : ℕ) (_ : NeZero n), Nonempty
      (p.ResidueField ⊗[B] A ≃ₐ[p.ResidueField] Matrix (Fin n) (Fin n) p.ResidueField) := by
  have h1 := isSimpleRing_residueField_tensorProduct_of_atPrime p A h
  have h2 : Module.Finite (Localization.AtPrime p) (Localization.AtPrime p ⊗[B] A) :=
    h.toFinite
  have h3 : Module.Finite p.ResidueField (p.ResidueField ⊗[B] A) :=
    Module.Finite.equiv (residueFieldTensorAtPrimeEquiv p A).toLinearEquiv
  exact IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed p.ResidueField _

/-- If the localisation of an algebra `A` over a domain `B` at a prime `p` is Azumaya over `B_p`,
the dimension of `Frac B ⊗[B] A` over the field of fractions equals the dimension of the fibre
`κ(p) ⊗[B] A` over the residue field. -/
theorem finrank_fractionRing_tensorProduct_eq {B : Type*} [CommRing B] [IsDomain B] (p : Ideal B)
    [p.IsPrime] (A : Type*) [Ring A] [Algebra B A]
    (h : IsAzumaya (Localization.AtPrime p) (Localization.AtPrime p ⊗[B] A)) :
    Module.finrank (FractionRing B) (FractionRing B ⊗[B] A) =
      Module.finrank p.ResidueField (p.ResidueField ⊗[B] A) := by
  have hfree : Module.Free (Localization.AtPrime p) (Localization.AtPrime p ⊗[B] A) :=
    Module.free_of_flat_of_isLocalRing
  have h1 : Module.finrank (FractionRing B)
      (FractionRing B ⊗[Localization.AtPrime p] (Localization.AtPrime p ⊗[B] A)) =
      Module.finrank (FractionRing B) (FractionRing B ⊗[B] A) :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange B (Localization.AtPrime p)
      (FractionRing B) (FractionRing B) A).finrank_eq
  have h2 : Module.finrank p.ResidueField
      (p.ResidueField ⊗[Localization.AtPrime p] (Localization.AtPrime p ⊗[B] A)) =
      Module.finrank p.ResidueField (p.ResidueField ⊗[B] A) :=
    (residueFieldTensorAtPrimeEquiv p A).toLinearEquiv.finrank_eq
  have h3 : Module.finrank (FractionRing B)
      (FractionRing B ⊗[Localization.AtPrime p] (Localization.AtPrime p ⊗[B] A)) =
      Module.finrank (Localization.AtPrime p) (Localization.AtPrime p ⊗[B] A) :=
    Module.finrank_baseChange
  have h4 : Module.finrank p.ResidueField
      (p.ResidueField ⊗[Localization.AtPrime p] (Localization.AtPrime p ⊗[B] A)) =
      Module.finrank (Localization.AtPrime p) (Localization.AtPrime p ⊗[B] A) :=
    Module.finrank_baseChange
  rw [← h1, ← h2, h3, h4]

/-- If the localisation of an algebra `A` over a domain `B` at a prime `p` with algebraically
closed residue field is Azumaya over `B_p`, the fibre `κ(p) ⊗[B] A` is the algebra of `D × D`
matrices over the residue field, where `D ^ 2` is the dimension of `Frac B ⊗[B] A` over the field
of fractions of `B`. -/
theorem nonempty_algEquiv_matrix_sqrt_finrank {B : Type*} [CommRing B] [IsDomain B] (p : Ideal B)
    [p.IsPrime] [IsAlgClosed p.ResidueField] (A : Type*) [Ring A] [Algebra B A]
    (h : IsAzumaya (Localization.AtPrime p) (Localization.AtPrime p ⊗[B] A)) :
    Nonempty (p.ResidueField ⊗[B] A ≃ₐ[p.ResidueField]
      Matrix (Fin (Nat.sqrt (Module.finrank (FractionRing B) (FractionRing B ⊗[B] A))))
        (Fin (Nat.sqrt (Module.finrank (FractionRing B) (FractionRing B ⊗[B] A))))
        p.ResidueField) := by
  obtain ⟨n, _, ⟨e⟩⟩ := exists_algEquiv_matrix_residueField_tensorProduct p A h
  have h1 : Module.finrank (FractionRing B) (FractionRing B ⊗[B] A) = n * n := by
    rw [finrank_fractionRing_tensorProduct_eq p A h, e.toLinearEquiv.finrank_eq,
      Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]
  rw [h1, Nat.sqrt_eq]
  exact ⟨e⟩

/-- For a module-finite algebra `A` over a domain `B` with injective structure map, the vector
space `Frac B ⊗[B] A` over the field of fractions of `B` has positive dimension. -/
theorem finrank_fractionRing_tensorProduct_pos {B : Type*} [CommRing B] [IsDomain B]
    (A : Type*) [Ring A] [Algebra B A] [Module.Finite B A]
    (hinj : Function.Injective (algebraMap B A)) :
    0 < Module.finrank (FractionRing B) (FractionRing B ⊗[B] A) := by
  have h1 : Function.Injective ((Algebra.linearMap B A).lTensor (FractionRing B)) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ hinj
  have h2 : Nontrivial (FractionRing B ⊗[B] A) := by
    refine ⟨⟨(1 : FractionRing B) ⊗ₜ (1 : A), 0, fun h => ?_⟩⟩
    have h3 : ((Algebra.linearMap B A).lTensor (FractionRing B)) (1 ⊗ₜ 1) = 0 := by
      rw [LinearMap.lTensor_tmul, Algebra.linearMap_apply, map_one]
      exact h
    have h4 := h1 (h3.trans (map_zero _).symm)
    have h5 := congrArg (TensorProduct.rid B (FractionRing B)) h4
    rw [TensorProduct.rid_tmul, one_smul, map_zero] at h5
    exact one_ne_zero h5
  exact Module.finrank_pos

/-- A finite free algebra over a local ring whose fibre over the residue field is an Azumaya
algebra is an Azumaya algebra. -/
theorem of_residueField_tensorProduct (R : Type*) [CommRing R] [IsLocalRing R] (M : Type*)
    [Ring M] [Algebra R M] [Module.Free R M] [Module.Finite R M]
    (h : IsAzumaya (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R ⊗[R] M)) :
    IsAzumaya R M := by
  classical
  let b := Module.Free.chooseBasis R M
  let bκ := Algebra.TensorProduct.basis (IsLocalRing.ResidueField R) b
  -- every map `z ↦ x * z * y` of the fibre is the base change of such a map of `M`
  have lift : ∀ s : (IsLocalRing.ResidueField R ⊗[R] M) ⊗[IsLocalRing.ResidueField R]
      (IsLocalRing.ResidueField R ⊗[R] M)ᵐᵒᵖ, ∃ t : M ⊗[R] Mᵐᵒᵖ,
      (AlgHom.mulLeftRight R M t).baseChange (IsLocalRing.ResidueField R) =
        AlgHom.mulLeftRight (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R ⊗[R] M) s := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => exact ⟨0, by rw [map_zero, LinearMap.baseChange_zero, map_zero]⟩
    | tmul x y =>
      obtain ⟨a, rfl⟩ := TensorProduct.mk_surjective R M (IsLocalRing.ResidueField R)
        Ideal.Quotient.mk_surjective x
      obtain ⟨c, hc⟩ := TensorProduct.mk_surjective R M (IsLocalRing.ResidueField R)
        Ideal.Quotient.mk_surjective y.unop
      refine ⟨a ⊗ₜ MulOpposite.op c, LinearMap.ext fun z => ?_⟩
      rw [baseChange_mulLeftRight_tmul, AlgHom.mulLeftRight_apply, ← hc]
      rfl
    | add u v hu hv =>
      obtain ⟨t1, h1⟩ := hu
      obtain ⟨t2, h2⟩ := hv
      exact ⟨t1 + t2, by rw [map_add, LinearMap.baseChange_add, h1, h2, map_add]⟩
  -- an endomorphism with zero base change lies in `𝔪 • ⊤`
  have small : ∀ Ψ : Module.End R M, Ψ.baseChange (IsLocalRing.ResidueField R) = 0 →
      Ψ ∈ (IsLocalRing.maximalIdeal R) • (⊤ : Submodule R (Module.End R M)) := by
    intro Ψ hΨ
    have hc : ∀ i j, b.repr (Ψ (b j)) i ∈ IsLocalRing.maximalIdeal R := by
      intro i j
      have h0 : (1 : IsLocalRing.ResidueField R) ⊗ₜ[R] Ψ (b j) = 0 := by
        have h1 := LinearMap.congr_fun hΨ ((1 : IsLocalRing.ResidueField R) ⊗ₜ[R] b j)
        rwa [LinearMap.baseChange_tmul, LinearMap.zero_apply] at h1
      have h1 := congrArg (fun y => bκ.repr y i) h0
      simp only [bκ, Algebra.TensorProduct.basis_repr_tmul, map_zero, Finsupp.zero_apply,
        one_smul, Finsupp.mapRange_apply] at h1
      exact (IsLocalRing.residue_eq_zero_iff _).1 h1
    have hΨ' : Ψ = ∑ i, ∑ j, b.repr (Ψ (b j)) i • ((b.coord j).smulRight (b i)) := by
      apply b.ext
      intro k
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      conv_lhs => rw [← b.sum_repr (Ψ (b k))]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    rw [hΨ']
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem_smul (hc i j) Submodule.mem_top
  have hsurj : Function.Surjective (AlgHom.mulLeftRight R M) := by
    have hle : (⊤ : Submodule R (Module.End R M)) ≤
        LinearMap.range (AlgHom.mulLeftRight R M).toLinearMap := by
      apply Submodule.le_of_le_smul_of_le_jacobson_bot (I := IsLocalRing.maximalIdeal R)
        (Module.finite_def.1 inferInstance) (IsLocalRing.maximalIdeal_le_jacobson _)
      intro Φ _
      obtain ⟨s, hs⟩ := h.bij.2 (Φ.baseChange (IsLocalRing.ResidueField R))
      obtain ⟨t, ht⟩ := lift s
      have hΦ : Φ = AlgHom.mulLeftRight R M t + (Φ - AlgHom.mulLeftRight R M t) := by abel
      rw [hΦ]
      exact Submodule.add_mem_sup ⟨t, rfl⟩
        (small _ (by rw [LinearMap.baseChange_sub, ht, hs, sub_self]))
    intro Φ
    exact hle Submodule.mem_top
  have hnt : Nontrivial M := by
    have h1 : Nontrivial (IsLocalRing.ResidueField R ⊗[R] M) := by
      refine ⟨⟨0, 1, fun h01 => ?_⟩⟩
      have h2 : (1 : IsLocalRing.ResidueField R) = 0 := by
        apply h.toFaithfulSMul.eq_of_smul_eq_smul (M := IsLocalRing.ResidueField R)
          (α := IsLocalRing.ResidueField R ⊗[R] M)
        intro a
        rw [one_smul, zero_smul, ← mul_one a, ← h01, mul_zero]
      exact one_ne_zero h2
    by_contra hM
    rw [not_nontrivial_iff_subsingleton] at hM
    exact not_subsingleton _ (inferInstance : Subsingleton (IsLocalRing.ResidueField R ⊗[R] M))
  have hfree : Module.Free R Mᵐᵒᵖ := Module.Free.of_equiv (MulOpposite.opLinearEquiv R)
  have hfin : Module.Finite R Mᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv R)
  have hrank : Module.finrank R (M ⊗[R] Mᵐᵒᵖ) ≤ Module.finrank R (Module.End R M) := by
    rw [Module.finrank_tensorProduct, Module.finrank_linearMap,
      ← (MulOpposite.opLinearEquiv R : M ≃ₗ[R] Mᵐᵒᵖ).finrank_eq]
  exact
    { bij := OrzechProperty.bijective_of_surjective_of_finrank_le
        (AlgHom.mulLeftRight R M).toLinearMap hsurj hrank }

/-- A finite module `M` over a local ring `R` that embeds in a field `K` is free as soon as the
dimension of its fibre over the residue field is at most the dimension of `K ⊗[R] M` over `K`. -/
theorem _root_.Module.free_of_finrank_residueField_tensorProduct_le (R : Type*) [CommRing R]
    [IsLocalRing R] (K : Type*) [Field K] [Algebra R K]
    (hK : Function.Injective (algebraMap R K)) (M : Type*) [AddCommGroup M] [Module R M]
    [Module.Finite R M]
    (h : Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R ⊗[R] M) ≤
      Module.finrank K (K ⊗[R] M)) : Module.Free R M := by
  let bκ := Module.finBasis (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R ⊗[R] M)
  choose f hf using fun i => TensorProduct.mk_surjective R M (IsLocalRing.ResidueField R)
    Ideal.Quotient.mk_surjective (bκ i)
  have hspan : Submodule.span R (Set.range f) = ⊤ :=
    IsLocalRing.span_eq_top_of_tmul_eq_basis f bκ hf
  have hspanK : Submodule.span K (Set.range (TensorProduct.mk R K M 1 ∘ f)) = ⊤ := by
    rw [Set.range_comp, ← Submodule.baseChange_span, hspan, Submodule.baseChange_top]
  have hliK : LinearIndependent K (TensorProduct.mk R K M 1 ∘ f) :=
    linearIndependent_of_top_le_span_of_card_le_finrank hspanK.ge (by
      rw [Fintype.card_fin]
      exact h)
  have hli : LinearIndependent R f := by
    refine LinearIndependent.of_comp (TensorProduct.mk R K M 1) ?_
    refine LinearIndependent.restrict_scalars ?_ hliK
    intro r s hrs
    apply hK
    simpa [Algebra.smul_def] using hrs
  exact Module.Free.of_basis (Module.Basis.mk hli hspan.ge)

/-- Let `A` be an algebra over a domain `B`, finitely generated as a module, and `p` a prime of
`B`.  If the fibre `κ(p) ⊗[B] A` is the algebra of `n × n` matrices over the residue field, where
`n > 0` and `n ^ 2` is at most the dimension of `Frac B ⊗[B] A` over the field of fractions, then
the localisation of `A` at `p` is an Azumaya algebra over `B_p`. -/
theorem atPrime_tensorProduct_of_algEquiv_matrix {B : Type*} [CommRing B] [IsDomain B]
    (p : Ideal B) [p.IsPrime] (A : Type*) [Ring A] [Algebra B A] [Module.Finite B A] (n : ℕ)
    [NeZero n] (hn : n ^ 2 ≤ Module.finrank (FractionRing B) (FractionRing B ⊗[B] A))
    (e : p.ResidueField ⊗[B] A ≃ₐ[p.ResidueField] Matrix (Fin n) (Fin n) p.ResidueField) :
    IsAzumaya (Localization.AtPrime p) (Localization.AtPrime p ⊗[B] A) := by
  have h1 : Module.finrank (FractionRing B)
      (FractionRing B ⊗[Localization.AtPrime p] (Localization.AtPrime p ⊗[B] A)) =
      Module.finrank (FractionRing B) (FractionRing B ⊗[B] A) :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange B (Localization.AtPrime p)
      (FractionRing B) (FractionRing B) A).finrank_eq
  have h2 : Module.finrank p.ResidueField
      (p.ResidueField ⊗[Localization.AtPrime p] (Localization.AtPrime p ⊗[B] A)) = n ^ 2 := by
    rw [((residueFieldTensorAtPrimeEquiv p A).trans e).toLinearEquiv.finrank_eq,
      Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, sq]
  have hfree : Module.Free (Localization.AtPrime p) (Localization.AtPrime p ⊗[B] A) :=
    Module.free_of_finrank_residueField_tensorProduct_le (Localization.AtPrime p)
      (FractionRing B) (IsFractionRing.injective _ _) _ (by
        rw [h1]
        exact h2.trans_le hn)
  have hmat : IsAzumaya p.ResidueField (Matrix (Fin n) (Fin n) p.ResidueField) :=
    IsAzumaya.matrix _ _
  exact of_residueField_tensorProduct _ _
    (IsAzumaya.of_AlgEquiv _ _ _ ((residueFieldTensorAtPrimeEquiv p A).trans e).symm)

end IsAzumaya
