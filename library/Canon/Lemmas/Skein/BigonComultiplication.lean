/-
The comultiplication of the stated skein algebra of the bigon in the tensor product of two
factors: the identification of the two tensor squares, the formula, values and properties.
-/
import Canon.Skein.Bigon.Comultiplication
import Canon.Lemmas.Skein.BigonCoproductExists
import Canon.Lemmas.Skein.BigonCounitLaw

/-!
# The comultiplication of the bigon in the tensor product of two factors

The homomorphism `Skein.Bigon.IsComultiplication.pair R A` from `A ⊗[R] A` to the tensor square
indexed by `Fin 2` sends `x ⊗ y` to the pure tensor of `x` and `y`, and is an isomorphism.  So
the statements on the coproduct of the bigon (`Skein.Bigon.IsCoproduct`) carry over to the
comultiplication with values in `S(B) ⊗ S(B)` (`Skein.Bigon.IsComultiplication`).

## Main results

* `Skein.Bigon.IsComultiplication.pair_tmul`, `Skein.Bigon.IsComultiplication.pair_bijective`:
  the identification of the two tensor squares.
* `Skein.Bigon.isComultiplication_iff`: the comultiplication in terms of the middle line and of
  the lifts to the two halves.
* `Skein.Bigon.isComultiplication_comp_iff`: the comultiplications are the coproducts, read in
  the tensor product of two factors.
* `Skein.Bigon.IsComultiplication.apply_arcs`: the comultiplication of parallel arcs.
* `Skein.Bigon.IsComultiplication.eq`, `Skein.Bigon.IsComultiplication.coassoc`,
  `Skein.Bigon.IsComultiplication.map_algEquiv`, `Skein.Bigon.IsComultiplication.counit_left`,
  `Skein.Bigon.IsComultiplication.counit_right`, `Skein.Bigon.IsComultiplication.injective`:
  with an isomorphism onto `O_{q²}(SL(2))` that sends the single arcs to the generators, the
  comultiplication is unique, coassociative, carried to the comultiplication of
  `O_{q²}(SL(2))`, counital and injective.
* `Skein.Bigon.not_isComultiplication_includeLeft`,
  `Skein.Bigon.IsComultiplication.not_comm`: with such an isomorphism, over a non-trivial ring,
  the map `x ↦ x ⊗ 1` is not a comultiplication, and a comultiplication followed by the
  exchange of the two factors is not one.
-/

open scoped Manifold TensorProduct
open Set QuantumGroup

noncomputable section

namespace Skein

namespace Bigon

/-! ### The two tensor squares -/

section Pair

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- The identification of the two tensor squares sends `x ⊗ y` to the pure tensor with `x` at
the index `0` and `y` at the index `1`. -/
theorem IsComultiplication.pair_tmul (x y : A) :
    IsComultiplication.pair R A (x ⊗ₜ[R] y) = PiTensorProduct.tprod R ![x, y] := by
  rw [IsComultiplication.pair, Algebra.TensorProduct.lift_tmul,
    PiTensorProduct.singleAlgHom_apply, PiTensorProduct.singleAlgHom_apply,
    PiTensorProduct.tprod_mul_tprod]
  congr 1
  ext i
  fin_cases i <;> simp

/-- A homomorphism `e` from the tensor square indexed by `Fin 2` to the tensor product of two
factors with `e (x ⊗ y) = x ⊗ y` is a left inverse of `IsComultiplication.pair`. -/
theorem IsComultiplication.apply_pair (e : (⨂[R] _ : Fin 2, A) →ₐ[R] A ⊗[R] A)
    (he : ∀ x y, e (PiTensorProduct.tprod R ![x, y]) = x ⊗ₜ[R] y) (z : A ⊗[R] A) :
    e (IsComultiplication.pair R A z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul x y => rw [IsComultiplication.pair_tmul, he]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- A homomorphism `e` from the tensor square indexed by `Fin 2` to the tensor product of two
factors with `e (x ⊗ y) = x ⊗ y` is a right inverse of `IsComultiplication.pair`. -/
theorem IsComultiplication.pair_apply (e : (⨂[R] _ : Fin 2, A) →ₐ[R] A ⊗[R] A)
    (he : ∀ x y, e (PiTensorProduct.tprod R ![x, y]) = x ⊗ₜ[R] y) (w : ⨂[R] _ : Fin 2, A) :
    IsComultiplication.pair R A (e w) = w := by
  induction w using PiTensorProduct.induction_on with
  | smul_tprod c f =>
    have hf : f = ![f 0, f 1] := by
      ext i
      fin_cases i <;> rfl
    rw [map_smul, map_smul, hf, he, IsComultiplication.pair_tmul]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The identification of the two tensor squares is bijective. -/
theorem IsComultiplication.pair_bijective :
    Function.Bijective (IsComultiplication.pair R A) := by
  obtain ⟨e, he⟩ := exists_algHom_tprod_pair (R := R) (A := A)
  exact ⟨Function.LeftInverse.injective (IsComultiplication.apply_pair e he),
    Function.RightInverse.surjective (IsComultiplication.pair_apply e he)⟩

/-- **The order of the two factors matters.**  Over the integers, for the idempotents
`(1, 0)` and `(0, 1)` of `ℤ × ℤ`, the identification of the two tensor squares sends `x ⊗ y`
and `y ⊗ x` to different elements: the linear form `u ⊗ v ↦ u₁ v₂` separates them. -/
theorem IsComultiplication.pair_tmul_ne :
    IsComultiplication.pair ℤ (ℤ × ℤ) (((1, 0) : ℤ × ℤ) ⊗ₜ[ℤ] ((0, 1) : ℤ × ℤ)) ≠
      IsComultiplication.pair ℤ (ℤ × ℤ) (((0, 1) : ℤ × ℤ) ⊗ₜ[ℤ] ((1, 0) : ℤ × ℤ)) := by
  intro h
  rw [IsComultiplication.pair_tmul, IsComultiplication.pair_tmul] at h
  have h1 := congrArg (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℤ (Fin 2) ℤ).compLinearMap
    ![LinearMap.fst ℤ ℤ ℤ, LinearMap.snd ℤ ℤ ℤ])) h
  rw [PiTensorProduct.lift.tprod, PiTensorProduct.lift.tprod] at h1
  simp at h1

end Pair

/-! ### The comultiplication and the coproduct -/

section Comultiplication

variable {R : Type*} [CommRing R] {r : Rˣ}

/-- **The comultiplications are the coproducts, read in the tensor product of two factors.**
Let `e` be a homomorphism of algebras from the tensor square indexed by the two halves to the
tensor product of two factors with `e (x ⊗ y) = x ⊗ y`.  A homomorphism `ρ` is a coproduct of
the bigon exactly when `e ∘ ρ` is a comultiplication. -/
theorem isComultiplication_comp_iff
    (e : (⨂[R] _ : Fin 2, StatedSkein orientation R r) →ₐ[R]
      StatedSkein orientation R r ⊗[R] StatedSkein orientation R r)
    (he : ∀ x y, e (PiTensorProduct.tprod R ![x, y]) = x ⊗ₜ[R] y)
    {ρ : StatedSkein orientation R r →ₐ[R] ⨂[R] _ : Fin 2, StatedSkein orientation R r} :
    IsComultiplication R r (e.comp ρ) ↔ IsCoproduct R r ρ := by
  have h : (IsComultiplication.pair R (StatedSkein orientation R r)).comp (e.comp ρ) = ρ :=
    AlgHom.ext fun x => IsComultiplication.pair_apply e he (ρ x)
  rw [IsComultiplication, h]

/-- **The comultiplication in terms of the middle line.**  A homomorphism of algebras `Δ` from
the stated skein algebra of the bigon to the tensor product of two copies of it is a
comultiplication exactly when it sends the class of every stated tangle that is vertically
transverse to the middle line to the sum, over the lifts of the tangle to the two halves, of
the class of the left piece tensor the class of the right piece. -/
theorem isComultiplication_iff
    {Δ : StatedSkein orientation R r →ₐ[R]
      StatedSkein orientation R r ⊗[R] StatedSkein orientation R r} :
    IsComultiplication R r Δ ↔
      ∀ T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ),
        T.IsVerticallyTransverse midLine →
        Δ (StatedSkein.mk orientation R r T) =
          ∑ᶠ T₀ ∈ IsTriangularDecomposition.lifts IsCoproduct.half T,
            StatedSkein.mk orientation R r (T₀ 0) ⊗ₜ[R] StatedSkein.mk orientation R r (T₀ 1) := by
  have hinj := (IsComultiplication.pair_bijective (R := R)
    (A := StatedSkein orientation R r)).1
  have key : ∀ T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ),
      IsComultiplication.pair R (StatedSkein orientation R r)
          (∑ᶠ T₀ ∈ IsTriangularDecomposition.lifts IsCoproduct.half T,
            StatedSkein.mk orientation R r (T₀ 0) ⊗ₜ[R] StatedSkein.mk orientation R r (T₀ 1)) =
        ∑ᶠ T₀ ∈ IsTriangularDecomposition.lifts IsCoproduct.half T,
          PiTensorProduct.tprod R fun f => StatedSkein.mk orientation R r (T₀ f) := by
    intro T
    have hg : Function.Injective (AddMonoidHomClass.toAddMonoidHom
        (IsComultiplication.pair R (StatedSkein orientation R r))) := hinj
    refine (AddMonoidHom.map_finsum_of_injective _ hg _).trans (finsum_congr fun T₀ => ?_)
    refine (AddMonoidHom.map_finsum_of_injective _ hg _).trans (finsum_congr fun _ => ?_)
    refine (IsComultiplication.pair_tmul _ _).trans ?_
    congr 1
    ext i
    fin_cases i <;> rfl
  rw [IsComultiplication, isCoproduct_iff]
  refine forall₂_congr fun T _ => ?_
  rw [← key T]
  exact hinj.eq_iff

end Comultiplication

/-! ### Values -/

section Values

variable {R : Type*} [CommRing R] {r : Rˣ}
  {Δ : StatedSkein orientation R r →ₐ[R]
    StatedSkein orientation R r ⊗[R] StatedSkein orientation R r}

/-- **The comultiplication of parallel arcs.**  A comultiplication sends the element
`α_{η, μ}` to the sum, over the states `ν` on the middle line, of `α_{η, ν} ⊗ α_{ν, μ}`. -/
theorem IsComultiplication.apply_arcs (hΔ : IsComultiplication R r Δ) {n : ℕ}
    (η μ : Fin n → ℤˣ) :
    Δ (arcs R r η μ) = ∑ ν : Fin n → ℤˣ, arcs R r η ν ⊗ₜ[R] arcs R r ν μ := by
  apply (IsComultiplication.pair_bijective (R := R) (A := StatedSkein orientation R r)).1
  rw [map_sum]
  refine (triangularDecomposition_mk_arcs_one R r _ hΔ η μ).trans
    (Finset.sum_congr rfl fun ν _ => ?_)
  exact (IsComultiplication.pair_tmul _ _).symm

/-- The comultiplication of a single arc: `Δ α_{s t} = α_{s +} ⊗ α_{+ t} + α_{s -} ⊗ α_{- t}`. -/
theorem IsComultiplication.apply_arcs_single (hΔ : IsComultiplication R r Δ) (s t : ℤˣ) :
    Δ (arcs R r ![s] ![t]) =
      arcs R r ![s] ![1] ⊗ₜ[R] arcs R r ![1] ![t] +
        arcs R r ![s] ![-1] ⊗ₜ[R] arcs R r ![-1] ![t] := by
  apply (IsComultiplication.pair_bijective (R := R) (A := StatedSkein orientation R r)).1
  rw [map_add, IsComultiplication.pair_tmul, IsComultiplication.pair_tmul]
  exact triangularDecomposition_mk_arcs_single R r _ hΔ s t

/-- **The formula at the empty tangle.**  The empty tangle has one lift to the two halves, the
pair of empty tangles, so the sum of the comultiplication over its lifts is `1 ⊗ 1`, the unit:
the formula agrees with the fact that a homomorphism of algebras keeps the unit. -/
theorem finsum_lifts_empty_tmul :
    ∑ᶠ T₀ ∈ IsTriangularDecomposition.lifts IsCoproduct.half
        (StatedTangle.empty ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
          (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) ℤˣ),
      StatedSkein.mk orientation R r (T₀ 0) ⊗ₜ[R] StatedSkein.mk orientation R r (T₀ 1) =
        1 := by
  have h : IsTriangularDecomposition.lifts IsCoproduct.half
      (StatedTangle.empty ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) ℤˣ) =
      {fun _ => StatedTangle.empty ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) ℤˣ} := by
    ext Q
    exact StatedTangle.isFaceLift_empty_iff IsCoproduct.half Q
  rw [h, finsum_mem_singleton]
  rfl

end Values

/-! ### With an isomorphism onto the quantum coordinate ring -/

section OqSL2

variable {R : Type*} [CommRing R] {r : Rˣ}
  {Δ Δ' : StatedSkein orientation R r →ₐ[R]
    StatedSkein orientation R r ⊗[R] StatedSkein orientation R r}
  (φ : StatedSkein orientation R r ≃ₐ[R] OqSL2 R (r ^ 4))
  (hφ : φ (arcs R r ![1] ![1]) = OqSL2.a ∧ φ (arcs R r ![1] ![-1]) = OqSL2.b ∧
    φ (arcs R r ![-1] ![1]) = OqSL2.c ∧ φ (arcs R r ![-1] ![-1]) = OqSL2.d)

include hφ in
/-- **The comultiplication is unique**, when the stated skein algebra of the bigon is isomorphic
to `O_{q²}(SL(2))` with the single arcs going to the generators. -/
theorem IsComultiplication.eq (hΔ : IsComultiplication R r Δ)
    (hΔ' : IsComultiplication R r Δ') : Δ = Δ' :=
  AlgHom.ext fun x => (IsComultiplication.pair_bijective (R := R)
    (A := StatedSkein orientation R r)).1
      (DFunLike.congr_fun (triangularDecomposition_unique R r φ hφ _ hΔ _ hΔ') x)

include hφ in
/-- **The isomorphism is an isomorphism of bialgebras**: an algebra isomorphism `φ` onto
`O_{q²}(SL(2))` that sends the four single arcs to the generators carries a comultiplication of
the bigon to the comultiplication of `O_{q²}(SL(2))`, `(φ ⊗ φ) (Δ x) = Δ (φ x)`. -/
theorem IsComultiplication.map_algEquiv (hΔ : IsComultiplication R r Δ)
    (x : StatedSkein orientation R r) :
    Algebra.TensorProduct.map (φ : StatedSkein orientation R r →ₐ[R] OqSL2 R (r ^ 4))
        (φ : StatedSkein orientation R r →ₐ[R] OqSL2 R (r ^ 4)) (Δ x) =
      OqSL2.comul (φ x) := by
  obtain ⟨e, he⟩ := exists_algHom_tprod_pair (R := R) (A := StatedSkein orientation R r)
  have h := algEquiv_triangularDecomposition R r φ hφ _ hΔ e he x
  rwa [AlgHom.comp_apply, IsComultiplication.apply_pair e he] at h

include hφ in
/-- **The comultiplication is coassociative**: `(Δ ⊗ id) ∘ Δ = (id ⊗ Δ) ∘ Δ`, up to the
associativity of the tensor product. -/
theorem IsComultiplication.coassoc (hΔ : IsComultiplication R r Δ)
    (x : StatedSkein orientation R r) :
    Algebra.TensorProduct.assoc R R R (StatedSkein orientation R r) (StatedSkein orientation R r)
        (StatedSkein orientation R r)
        (Algebra.TensorProduct.map Δ (AlgHom.id R (StatedSkein orientation R r)) (Δ x)) =
      Algebra.TensorProduct.map (AlgHom.id R (StatedSkein orientation R r)) Δ (Δ x) := by
  obtain ⟨e, he⟩ := exists_algHom_tprod_pair (R := R) (A := StatedSkein orientation R r)
  have hc : e.comp ((IsComultiplication.pair R (StatedSkein orientation R r)).comp Δ) = Δ :=
    AlgHom.ext fun y => IsComultiplication.apply_pair e he (Δ y)
  have h := triangularDecomposition_coassoc R r φ hφ _ hΔ e he x
  rwa [hc] at h

include hφ in
/-- **The left counit law**, for the counit `ε` of `O_{q²}(SL(2))` transported by `φ`:
`(ε ⊗ id) (Δ x) = 1 ⊗ x`. -/
theorem IsComultiplication.counit_left (hΔ : IsComultiplication R r Δ)
    (x : StatedSkein orientation R r) :
    Algebra.TensorProduct.map
        (OqSL2.counit.comp (φ : StatedSkein orientation R r →ₐ[R] OqSL2 R (r ^ 4)))
        (AlgHom.id R (StatedSkein orientation R r)) (Δ x) = 1 ⊗ₜ[R] x := by
  obtain ⟨e, he⟩ := exists_algHom_tprod_pair (R := R) (A := StatedSkein orientation R r)
  have h := triangularDecomposition_counit_left R r φ hφ _ hΔ e he x
  rwa [AlgHom.comp_apply, IsComultiplication.apply_pair e he] at h

include hφ in
/-- **The right counit law**, for the counit `ε` of `O_{q²}(SL(2))` transported by `φ`:
`(id ⊗ ε) (Δ x) = x ⊗ 1`. -/
theorem IsComultiplication.counit_right (hΔ : IsComultiplication R r Δ)
    (x : StatedSkein orientation R r) :
    Algebra.TensorProduct.map (AlgHom.id R (StatedSkein orientation R r))
        (OqSL2.counit.comp (φ : StatedSkein orientation R r →ₐ[R] OqSL2 R (r ^ 4)))
        (Δ x) = x ⊗ₜ[R] 1 := by
  obtain ⟨e, he⟩ := exists_algHom_tprod_pair (R := R) (A := StatedSkein orientation R r)
  have h := triangularDecomposition_counit_right R r φ hφ _ hΔ e he x
  rwa [AlgHom.comp_apply, IsComultiplication.apply_pair e he] at h

include hφ in
/-- **The comultiplication is injective**, as the splitting homomorphism of the source is. -/
theorem IsComultiplication.injective (hΔ : IsComultiplication R r Δ) : Function.Injective Δ :=
  Function.Injective.of_comp (f := IsComultiplication.pair R (StatedSkein orientation R r))
    (triangularDecomposition_injective R r φ hφ _ hΔ)

include hφ in
/-- **The map `x ↦ x ⊗ 1` is not a comultiplication**, over a non-trivial ring: by the left
counit law the arc `α_{+ -}`, which goes to the generator `b`, would be zero. -/
theorem not_isComultiplication_includeLeft [Nontrivial R] :
    ¬ IsComultiplication R r (Algebra.TensorProduct.includeLeft :
      StatedSkein orientation R r →ₐ[R]
        StatedSkein orientation R r ⊗[R] StatedSkein orientation R r) := by
  intro h
  have e1 : (φ : StatedSkein orientation R r →ₐ[R] OqSL2 R (r ^ 4)) (φ.symm OqSL2.b) =
      OqSL2.b := φ.apply_symm_apply _
  have h1 := h.counit_left φ hφ (φ.symm OqSL2.b)
  rw [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.map_tmul,
    AlgHom.comp_apply, e1, OqSL2.counit_b, TensorProduct.zero_tmul] at h1
  have h2 := congrArg (TensorProduct.lid R (StatedSkein orientation R r)) h1
  rw [map_zero, TensorProduct.lid_tmul, one_smul] at h2
  have h3 : (OqSL2.b : OqSL2 R (r ^ 4)) = 0 := by
    rw [← φ.apply_symm_apply OqSL2.b, ← h2, map_zero]
  have h4 := (OqSL2.monomialBasis R (r ^ 4)).ne_zero (Sum.inl (0, 0, 1))
  rw [OqSL2.monomialBasis_inl, pow_zero, pow_zero, one_mul, one_mul, pow_one] at h4
  exact h4 h3

include hφ in
/-- **The comultiplication is not cocommutative**, over a non-trivial ring: a comultiplication
followed by the exchange of the two tensor factors is not a comultiplication.  The
comultiplication of the arc `α_{+ +}` is `α_{+ +} ⊗ α_{+ +} + α_{+ -} ⊗ α_{- +}`, and
`b ⊗ c ≠ c ⊗ b` in the tensor square of `O_{q²}(SL(2))`. -/
theorem IsComultiplication.not_comm [Nontrivial R] (hΔ : IsComultiplication R r Δ) :
    ¬ IsComultiplication R r
      ((Algebra.TensorProduct.comm R (StatedSkein orientation R r)
        (StatedSkein orientation R r) : _ →ₐ[R] _).comp Δ) := by
  intro h
  have heq := h.eq φ hφ hΔ
  have hmap : ∀ z : StatedSkein orientation R r ⊗[R] StatedSkein orientation R r,
      Algebra.TensorProduct.map (φ : StatedSkein orientation R r →ₐ[R] OqSL2 R (r ^ 4))
          (φ : StatedSkein orientation R r →ₐ[R] OqSL2 R (r ^ 4))
          (Algebra.TensorProduct.comm R _ _ z) =
        Algebra.TensorProduct.comm R _ _
          (Algebra.TensorProduct.map (φ : StatedSkein orientation R r →ₐ[R] OqSL2 R (r ^ 4))
            (φ : StatedSkein orientation R r →ₐ[R] OqSL2 R (r ^ 4)) z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  have h1 := hΔ.map_algEquiv φ hφ (φ.symm OqSL2.a)
  rw [φ.apply_symm_apply, OqSL2.comul_a] at h1
  have h2 : Algebra.TensorProduct.map
      (φ : StatedSkein orientation R r →ₐ[R] OqSL2 R (r ^ 4))
      (φ : StatedSkein orientation R r →ₐ[R] OqSL2 R (r ^ 4))
      (Algebra.TensorProduct.comm R _ _ (Δ (φ.symm OqSL2.a))) = _ :=
    congrArg (Algebra.TensorProduct.map
      (φ : StatedSkein orientation R r →ₐ[R] OqSL2 R (r ^ 4))
      (φ : StatedSkein orientation R r →ₐ[R] OqSL2 R (r ^ 4)))
      (DFunLike.congr_fun heq (φ.symm OqSL2.a))
  rw [hmap, h1, map_add, Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.comm_tmul,
    add_right_inj] at h2
  let B := (OqSL2.monomialBasis R (r ^ 4)).tensorProduct (OqSL2.monomialBasis R (r ^ 4))
  have hb : OqSL2.monomialBasis R (r ^ 4) (Sum.inl (0, 0, 1)) = OqSL2.b := by
    rw [OqSL2.monomialBasis_inl, pow_zero, pow_zero, one_mul, one_mul, pow_one]
  have hc : OqSL2.monomialBasis R (r ^ 4) (Sum.inl (1, 0, 0)) = OqSL2.c := by
    rw [OqSL2.monomialBasis_inl, pow_zero, pow_zero, mul_one, mul_one, pow_one]
  have h3 : B (Sum.inl (1, 0, 0), Sum.inl (0, 0, 1)) =
      B (Sum.inl (0, 0, 1), Sum.inl (1, 0, 0)) := by
    rw [Module.Basis.tensorProduct_apply, Module.Basis.tensorProduct_apply, hb, hc]
    exact h2
  have h4 := B.injective h3
  simp at h4

end OqSL2

end Bigon

end Skein
