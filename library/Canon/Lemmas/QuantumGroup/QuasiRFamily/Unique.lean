/-
The quasi-R-matrix at a unit of a commutative ring is unique in finite type.
-/
import Canon.Lemmas.FurtherNotions.QuasiRFamily.Free
import Canon.Lemmas.QuantumGroup.QuasiRFamily.FiniteType
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Uniqueness of the quasi-R-matrix at a unit of a commutative ring

The components of the quasi-R-matrix over `ℚ(X)` are specialised at a unit `ζ` of a commutative
ring by writing them as sums of tensors `x ⊗ y` of elements of the integral forms `U_A⁻` and
`U_A⁺`.  These forms are spanned over `A = ℤ[X, X⁻¹]` by families that are linearly independent
over `ℚ(X)`, so `U_A⁻ ⊗[A] U_A⁺` embeds in the tensor square of the quantum group and the
specialisation does not depend on the way the component is written.

* `QuantumGroup.injective_lift_span_tmul`: the tensor product over a ring `A` of the `A`-spans
  of two families that are linearly independent over a field `K ⊇ A` embeds in the tensor product
  over `K`.
* `QuantumGroup.RestrictedUq.sum_ofLusztigForm_tmul_congr`: two ways of writing an element of the
  tensor square of the generic quantum group as a sum of tensors of elements of `U_A⁻` and `U_A⁺`
  have the same specialisation.
* `QuantumGroup.RestrictedUq.IsQuasiRMatrix.eq`: in finite type the quasi-R-matrix at a unit of a
  commutative ring is unique.
-/

open scoped TensorProduct

namespace QuantumGroup

/-- Let `b` and `c` be linearly independent families in vector spaces `V` and `W` over a field
`K`, and `A` a commutative ring acting faithfully on `K`.  The tensor product over `A` of the
`A`-spans of the two families embeds in `V ⊗[K] W`. -/
theorem injective_lift_span_tmul {A K V W : Type*} [CommRing A] [Field K] [Algebra A K]
    [FaithfulSMul A K] [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower A K V]
    [AddCommGroup W] [Module K W] [Module A W] [IsScalarTower A K W] {ι κ : Type*}
    {b : ι → V} {c : κ → W} (hb : LinearIndependent K b) (hc : LinearIndependent K c) :
    Function.Injective ((TensorProduct.mapOfCompatibleSMul K A A V W).comp
      (TensorProduct.map (Submodule.span A (Set.range b)).subtype
        (Submodule.span A (Set.range c)).subtype)) := by
  set f := (TensorProduct.mapOfCompatibleSMul K A A V W).comp
    (TensorProduct.map (Submodule.span A (Set.range b)).subtype
      (Submodule.span A (Set.range c)).subtype) with hf
  let bN := Module.Basis.span (hb.restrict_scalars' A)
  let bP := Module.Basis.span (hc.restrict_scalars' A)
  let B := bN.tensorProduct bP
  have hli : LinearIndependent A (f ∘ B) := by
    have h1 : f ∘ B = fun ij : ι × κ => b ij.1 ⊗ₜ[K] c ij.2 := by
      funext ij
      simp only [Function.comp_apply, B, Module.Basis.tensorProduct_apply', hf,
        LinearMap.comp_apply, TensorProduct.map_tmul, Submodule.subtype_apply,
        TensorProduct.mapOfCompatibleSMul_tmul, bN, bP, Module.Basis.span_apply]
    rw [h1]
    exact (hb.tmul_of_flat_left hc).restrict_scalars' A
  intro z z' h
  have e : ∀ z, f z = Finsupp.linearCombination A (f ∘ B) (B.repr z) := fun z => by
    rw [← Finsupp.apply_linearCombination, B.linearCombination_repr]
  rw [e z, e z'] at h
  exact B.repr.injective (hli h)

/-- Let `N` and `P` be the spans over a ring `A` of two families that are linearly independent
over a field `K ⊇ A`, and let `jX : N → X`, `jY : P → Y` be additive maps to modules over a ring
`B` that are semilinear for a ring homomorphism `σ : A → B`.  Two ways of writing an element of
`V ⊗[K] W` as a sum of tensors of elements of `N` and `P` have the same image
`∑ jX x ⊗ jY y` in `X ⊗[B] Y`. -/
theorem sum_tmul_congr_of_linearIndependent {A K V W : Type*} [CommRing A] [Field K]
    [Algebra A K] [FaithfulSMul A K] [AddCommGroup V] [Module K V] [Module A V]
    [IsScalarTower A K V] [AddCommGroup W] [Module K W] [Module A W] [IsScalarTower A K W]
    {ι κ : Type*} {b : ι → V} {c : κ → W} (hb : LinearIndependent K b)
    (hc : LinearIndependent K c) {B X Y : Type*} [CommRing B] [AddCommMonoid X] [Module B X]
    [AddCommMonoid Y] [Module B Y] (σ : A →+* B) {N : Submodule A V} {P : Submodule A W}
    (hN : N = Submodule.span A (Set.range b)) (hP : P = Submodule.span A (Set.range c))
    (jX : N →+ X) (jY : P →+ Y) (hjX : ∀ (a : A) (u : N), jX (a • u) = σ a • jX u)
    (hjY : ∀ (a : A) (v : P), jY (a • v) = σ a • jY v) {n n' : ℕ} (x : Fin n → N)
    (y : Fin n → P) (x' : Fin n' → N) (y' : Fin n' → P)
    (h : ∑ s, (x s : V) ⊗ₜ[K] (y s : W) = ∑ s, (x' s : V) ⊗ₜ[K] (y' s : W)) :
    ∑ s, jX (x s) ⊗ₜ[B] jY (y s) = ∑ s, jX (x' s) ⊗ₜ[B] jY (y' s) := by
  subst hN hP
  let φ : Submodule.span A (Set.range b) →+ Submodule.span A (Set.range c) →+ X ⊗[B] Y :=
    { toFun := fun u =>
        { toFun := fun v => jX u ⊗ₜ[B] jY v
          map_zero' := by rw [map_zero, TensorProduct.tmul_zero]
          map_add' := fun v v' => by rw [map_add, TensorProduct.tmul_add] }
      map_zero' := by
        ext v
        simp
      map_add' := fun u u' => by
        ext v
        simp [TensorProduct.add_tmul] }
  have hφ : ∀ (a : A) u v, φ (a • u) v = φ u (a • v) := by
    intro a u v
    change jX (a • u) ⊗ₜ[B] jY v = jX u ⊗ₜ[B] jY (a • v)
    rw [hjX, hjY, TensorProduct.smul_tmul]
  have key := congrArg (TensorProduct.liftAddHom φ hφ) (injective_lift_span_tmul hb hc
    (a₁ := ∑ s, x s ⊗ₜ[A] y s) (a₂ := ∑ s, x' s ⊗ₜ[A] y' s) (by
      simp only [map_sum, LinearMap.comp_apply, TensorProduct.map_tmul, Submodule.subtype_apply,
        TensorProduct.mapOfCompatibleSMul_tmul]
      exact h))
  simp only [map_sum, TensorProduct.liftAddHom_tmul] at key
  exact key

namespace RestrictedUq

variable {I : Type*} {C : CartanDatum I} {B : Type*} [CommRing B] {ζ : Bˣ}

/-- Two ways of writing an element of the tensor square of the generic quantum group as a sum of
tensors `x ⊗ y`, with `x` in the integral form of the negative part and `y` in that of the positive
part, have the same specialisation at every unit of every commutative ring. -/
theorem sum_ofLusztigForm_tmul_congr {n n' : ℕ}
    (x y : Fin n → Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C))
    (x' y' : Fin n' → Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C))
    (hx : ∀ s, (x s).1 ∈ Uq.lusztigFormNeg ℤ ℚ (RootDatum.rootLattice C))
    (hy : ∀ s, (y s).1 ∈ Uq.lusztigFormPos ℤ ℚ (RootDatum.rootLattice C))
    (hx' : ∀ s, (x' s).1 ∈ Uq.lusztigFormNeg ℤ ℚ (RootDatum.rootLattice C))
    (hy' : ∀ s, (y' s).1 ∈ Uq.lusztigFormPos ℤ ℚ (RootDatum.rootLattice C))
    (h : ∑ s, (x s).1 ⊗ₜ[RatFunc ℚ] (y s).1 = ∑ s, (x' s).1 ⊗ₜ[RatFunc ℚ] (y' s).1) :
    ∑ s, ofLusztigForm (RootDatum.rootLattice C) B ζ (x s) ⊗ₜ[B]
        ofLusztigForm (RootDatum.rootLattice C) B ζ (y s) =
      ∑ s, ofLusztigForm (RootDatum.rootLattice C) B ζ (x' s) ⊗ₜ[B]
        ofLusztigForm (RootDatum.rootLattice C) B ζ (y' s) := by
  obtain ⟨b, hb, -, hbA⟩ :=
    FurtherNotions.QuasiRFamily.exists_basis_lusztigFormNeg (RootDatum.rootLattice C)
  obtain ⟨c, hc, -, hcA⟩ :=
    FurtherNotions.QuasiRFamily.exists_basis_lusztigFormPos (RootDatum.rootLattice C)
  have : IsScalarTower (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)
      (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) :=
    Uq.isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
  have hNle : Uq.lusztigFormNeg ℤ ℚ (RootDatum.rootLattice C) ≤
      Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C) :=
    Algebra.adjoin_mono fun _ hx => Or.inl (Or.inr hx)
  have hPle : Uq.lusztigFormPos ℤ ℚ (RootDatum.rootLattice C) ≤
      Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C) :=
    Algebra.adjoin_mono fun _ hx => Or.inl (Or.inl hx)
  -- the inclusions of the forms of the two parts in the integral form, then the specialisation
  let jN : Subalgebra.toSubmodule (Uq.lusztigFormNeg ℤ ℚ (RootDatum.rootLattice C)) →+
      RestrictedUq (RootDatum.rootLattice C) B ζ :=
    (ofLusztigForm (RootDatum.rootLattice C) B ζ).toAddMonoidHom.comp
      { toFun := fun u => ⟨u.1, hNle u.2⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let jP : Subalgebra.toSubmodule (Uq.lusztigFormPos ℤ ℚ (RootDatum.rootLattice C)) →+
      RestrictedUq (RootDatum.rootLattice C) B ζ :=
    (ofLusztigForm (RootDatum.rootLattice C) B ζ).toAddMonoidHom.comp
      { toFun := fun u => ⟨u.1, hPle u.2⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact sum_tmul_congr_of_linearIndependent hb hc (specializationHom B ζ) hbA.symm hcA.symm jN jP
    (fun a u => ofLusztigForm_smul (RootDatum.rootLattice C) B ζ a ⟨u.1, hNle u.2⟩)
    (fun a v => ofLusztigForm_smul (RootDatum.rootLattice C) B ζ a ⟨v.1, hPle v.2⟩)
    (fun s => ⟨(x s).1, hx s⟩) (fun s => ⟨(y s).1, hy s⟩) (fun s => ⟨(x' s).1, hx' s⟩)
    (fun s => ⟨(y' s).1, hy' s⟩) h

/-- **Uniqueness of the quasi-R-matrix at a unit of a commutative ring.**  In finite type two
quasi-R-matrices at a unit `ζ` of a commutative ring are equal. -/
theorem IsQuasiRMatrix.eq [Fintype I] [DecidableEq I] (hC : C.IsFiniteType)
    {Θ Θ' : (I →₀ ℤ) → RestrictedUq (RootDatum.rootLattice C) B ζ ⊗[B]
      RestrictedUq (RootDatum.rootLattice C) B ζ}
    (h : IsQuasiRMatrix C B ζ Θ) (h' : IsQuasiRMatrix C B ζ Θ') : Θ = Θ' := by
  obtain ⟨Θ₀, h₀, hν⟩ := h.exists_isSpecialization hC
  obtain ⟨Θ₀', h₀', hν'⟩ := h'.exists_isSpecialization hC
  have e0 : Θ₀ = Θ₀' :=
    Uq.IsQuasiRMatrix.eq hC Uq.genericParameter_pow_ne_one h₀ h₀'
  subst e0
  funext ν
  obtain ⟨n, x, y, hxy, h1, h2⟩ := hν ν
  obtain ⟨n', x', y', hxy', h1', h2'⟩ := hν' ν
  have e : Θ ν = ∑ s, ofLusztigForm (RootDatum.rootLattice C) B ζ (x s) ⊗ₜ[B]
      ofLusztigForm (RootDatum.rootLattice C) B ζ (y s) := h2
  have e' : Θ' ν = ∑ s, ofLusztigForm (RootDatum.rootLattice C) B ζ (x' s) ⊗ₜ[B]
      ofLusztigForm (RootDatum.rootLattice C) B ζ (y' s) := h2'
  rw [e, e']
  exact sum_ofLusztigForm_tmul_congr x y x' y' (fun s => (hxy s).1) (fun s => (hxy s).2.2.1)
    (fun s => (hxy' s).1) (fun s => (hxy' s).2.2.1) (h1.symm.trans h1')

end RestrictedUq

end QuantumGroup
