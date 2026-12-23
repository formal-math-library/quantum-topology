/-
The graded tensor square of `Cliff(1)`: trivial in the Brauer–Wall group iff `-1` is a square.
-/
import Canon.Lemmas.Superalgebra.CliffordOne
import Canon.Lemmas.Superalgebra.EquivalentTrans

/-!
# The graded tensor square of `Cliff(1)`

Let `k` be a field with `2 ≠ 0` and let `C = k[e] / (e ^ 2 - 1)` with `e` odd, the Clifford
algebra `Cliff(1)`.  The graded tensor square of `C` is equivalent to the field `k`, in the sense
of the Brauer–Wall group, exactly when `-1` is a square in `k`.

If `c * c = -1`, then `e ↦ c⁻¹ e` is an isomorphism of `C` onto `k[e] / (e ^ 2 + 1)`, which is
the super-opposite of `C`, and the graded tensor product of `C` with its super-opposite is an
endomorphism superalgebra.

If `-1` is not a square: in the graded tensor square, `e ⊗ e` is even, has square `-1` by the
sign rule, and commutes with the homogeneous elements up to the sign of their degree.  The parity
operator `ε` of a graded vector space `V` has the same property in `End V`, so
`u = (e ⊗ e) ⊗ ε` is an even element of the graded tensor product of the square of `C` with
`End V` that has square `-1` and commutes with all even elements.  The endomorphism superalgebra
of a graded vector space `W` over `k` has no such element: it would commute with the even
endomorphism `x ↦ φ(x) w₀`, for a homogeneous vector `w₀ ≠ 0` and a functional `φ` with
`φ(w₀) = 1` that vanishes on the other degree, so it would multiply `w₀` by a scalar with
square `-1`.

## Main results

* `BrauerWall.exists_mul_self_eq_neg_one_of_commute`: an even endomorphism with square `-1` that
  commutes with the even endomorphisms gives a square root of `-1` in `k`.
* `BrauerWall.omega_tmul_omega_mul_self`, `BrauerWall.omega_tmul_omega_mul`: the element `e ⊗ e`
  of the graded tensor square of `C`.
* `BrauerWall.not_isEquivalent_clifford_tensor_clifford`: the graded tensor square of `Cliff(1)`
  is not equivalent to `k` when `-1` is not a square in `k`.
* `BrauerWall.isomorphic_cliffordGrading_of_eq_mul`: `k[e] / (e ^ 2 - a)` and
  `k[e] / (e ^ 2 - c ^ 2 a)` are isomorphic for `c ≠ 0`.
* `BrauerWall.isEquivalent_clifford_tensor_clifford_of_sq`: the graded tensor square of
  `Cliff(1)` is equivalent to `k` when `-1` is a square in `k`.
* `BrauerWall.isEquivalent_clifford_tensor_clifford_iff`: the two together.
-/

universe u

open scoped TensorProduct

namespace BrauerWall

variable {k : Type u} [Field k]

section Parity

variable {V : Type u} [AddCommGroup V] [Module k V] (𝒱 : ZMod 2 → Submodule k V)
  [DirectSum.Decomposition 𝒱]

/-- The parity operator, the identity on the even vectors and minus the identity on the odd
vectors, is an even endomorphism. -/
theorem parityPow_mem_endGrading (b : ZMod 2) : parityPow 𝒱 b ∈ endGrading 𝒱 0 := fun j v hv => by
  rw [zero_add]
  exact parityPow_mem 𝒱 b hv

/-- The parity operator commutes with the homogeneous endomorphisms up to the sign of their
degree. -/
theorem parityPow_one_mul {i : ZMod 2} {f : Module.End k V} (hf : f ∈ endGrading 𝒱 i) :
    parityPow 𝒱 1 * f = (-1 : ℤˣ) ^ i • (f * parityPow 𝒱 1) := by
  rw [mul_parityPow 𝒱 hf 1, one_mul, smul_smul, Int.units_mul_self, one_smul]

/-- An even endomorphism `w` of a nonzero graded vector space with `w * w = -1` that commutes
with every even endomorphism gives a square root of `-1` in the field: it is a scalar on a
homogeneous vector. -/
theorem exists_mul_self_eq_neg_one_of_commute [Nontrivial V] {w : Module.End k V}
    (hw : w ∈ endGrading 𝒱 0) (hww : w * w = -1)
    (hcomm : ∀ g ∈ endGrading 𝒱 0, w * g = g * w) : ∃ c : k, c * c = -1 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  have hi : ∃ i, componentEnd 𝒱 i x ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx (by rw [← componentEnd_zero_add_one 𝒱 x, hall 0, hall 1, add_zero])
  obtain ⟨i, hi⟩ := hi
  set w0 := componentEnd 𝒱 i x
  have hw0i : w0 ∈ 𝒱 i := componentEnd_mem 𝒱 i x
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one k hi
  set g : Module.End k V := LinearMap.toSpanSingleton k V w0 ∘ₗ φ ∘ₗ componentEnd 𝒱 i
  have hgv : ∀ v, g v = φ (componentEnd 𝒱 i v) • w0 := fun v => rfl
  have hg0 : g ∈ endGrading 𝒱 0 := by
    intro j v hv
    rw [zero_add, hgv, componentEnd_of_mem 𝒱 hv]
    split_ifs with hij
    · subst hij
      exact Submodule.smul_mem _ _ hw0i
    · rw [map_zero, zero_smul]
      exact Submodule.zero_mem _
  have hww0 : w w0 ∈ 𝒱 i := by
    have h := hw i w0 hw0i
    rwa [zero_add] at h
  have h1 : ∃ c : k, w w0 = c • w0 := by
    have h := congrArg (fun f : Module.End k V => f w0) (hcomm g hg0)
    simp only [Module.End.mul_apply] at h
    rw [hgv, hgv, componentEnd_of_mem 𝒱 hw0i, if_pos rfl, hφ, one_smul,
      componentEnd_of_mem 𝒱 hww0, if_pos rfl] at h
    exact ⟨_, h⟩
  obtain ⟨c, hc⟩ := h1
  have h2 := congrArg (fun f : Module.End k V => f w0) hww
  simp only [Module.End.mul_apply, LinearMap.neg_apply, Module.End.one_apply] at h2
  rw [hc, map_smul, hc, smul_smul] at h2
  have h3 : (c * c + 1) • w0 = 0 := by rw [add_smul, one_smul, h2, neg_add_cancel]
  rcases smul_eq_zero.1 h3 with h4 | h4
  · exact ⟨c, eq_neg_of_add_eq_zero_left h4⟩
  · exact absurd h4 hi

end Parity

section Square

/-- The generator `e` of `k[e] / (e ^ 2 - a)` is odd. -/
theorem omega_mem_cliffordGrading_one (a : k) :
    (QuadraticAlgebra.omega : QuadraticAlgebra k a 0) ∈ cliffordGrading a 1 :=
  mem_cliffordGrading_one.2 rfl

/-- The element `e ⊗ e` of the graded tensor square of `k[e] / (e ^ 2 - 1)` is even. -/
theorem omega_tmul_omega_mem :
    ((QuadraticAlgebra.omega : QuadraticAlgebra k 1 0) ᵍ⊗ₜ[k]
        (QuadraticAlgebra.omega : QuadraticAlgebra k 1 0) :
      cliffordGrading (1 : k) ᵍ⊗[k] cliffordGrading (1 : k)) ∈
      TenfoldWay.tensorGrading (cliffordGrading (1 : k)) (cliffordGrading (1 : k)) 0 := by
  have h := GradedTensorProduct.tmul_mem_tensorGrading (cliffordGrading (1 : k))
    (cliffordGrading (1 : k)) (omega_mem_cliffordGrading_one (1 : k))
    (omega_mem_cliffordGrading_one (1 : k))
  rwa [show (1 : ZMod 2) + 1 = 0 from rfl] at h

/-- The element `e ⊗ e` of the graded tensor square of `k[e] / (e ^ 2 - 1)` squares to `-1`, by
the sign rule. -/
theorem omega_tmul_omega_mul_self :
    ((QuadraticAlgebra.omega : QuadraticAlgebra k 1 0) ᵍ⊗ₜ[k]
        (QuadraticAlgebra.omega : QuadraticAlgebra k 1 0) :
      cliffordGrading (1 : k) ᵍ⊗[k] cliffordGrading (1 : k)) *
      ((QuadraticAlgebra.omega : QuadraticAlgebra k 1 0) ᵍ⊗ₜ[k]
        (QuadraticAlgebra.omega : QuadraticAlgebra k 1 0)) = -1 := by
  have h := GradedTensorProduct.tmul_coe_mul_coe_tmul (cliffordGrading (1 : k))
    (cliffordGrading (1 : k)) (QuadraticAlgebra.omega : QuadraticAlgebra k 1 0)
    (⟨QuadraticAlgebra.omega, omega_mem_cliffordGrading_one 1⟩ : cliffordGrading (1 : k) 1)
    (⟨QuadraticAlgebra.omega, omega_mem_cliffordGrading_one 1⟩ : cliffordGrading (1 : k) 1)
    (QuadraticAlgebra.omega : QuadraticAlgebra k 1 0)
  have hω : (QuadraticAlgebra.omega : QuadraticAlgebra k 1 0) * QuadraticAlgebra.omega = 1 :=
    QuadraticAlgebra.omega_mul_omega_eq_mk.trans (QuadraticAlgebra.ext rfl rfl)
  refine h.trans ?_
  change (-1 : ℤˣ) ^ ((1 : ZMod 2) * 1) •
    (((QuadraticAlgebra.omega : QuadraticAlgebra k 1 0) * QuadraticAlgebra.omega) ᵍ⊗ₜ[k]
      ((QuadraticAlgebra.omega : QuadraticAlgebra k 1 0) * QuadraticAlgebra.omega) :
      cliffordGrading (1 : k) ᵍ⊗[k] cliffordGrading (1 : k)) = -1
  rw [hω, mul_one, uzpow_one, Units.neg_smul, one_smul]
  rfl

/-- The element `e ⊗ e` of the graded tensor square of `k[e] / (e ^ 2 - 1)` commutes with the
homogeneous elements up to the sign of their degree. -/
theorem omega_tmul_omega_mul {i : ZMod 2}
    {c : cliffordGrading (1 : k) ᵍ⊗[k] cliffordGrading (1 : k)}
    (hc : c ∈ TenfoldWay.tensorGrading (cliffordGrading (1 : k)) (cliffordGrading (1 : k)) i) :
    ((QuadraticAlgebra.omega : QuadraticAlgebra k 1 0) ᵍ⊗ₜ[k]
        (QuadraticAlgebra.omega : QuadraticAlgebra k 1 0) :
      cliffordGrading (1 : k) ᵍ⊗[k] cliffordGrading (1 : k)) * c =
      (-1 : ℤˣ) ^ i • (c * ((QuadraticAlgebra.omega : QuadraticAlgebra k 1 0) ᵍ⊗ₜ[k]
        (QuadraticAlgebra.omega : QuadraticAlgebra k 1 0))) := by
  refine GradedTensorProduct.tensorGrading_induction (cliffordGrading (1 : k))
    (cliffordGrading (1 : k))
    (motive := fun c => ((QuadraticAlgebra.omega : QuadraticAlgebra k 1 0) ᵍ⊗ₜ[k]
        (QuadraticAlgebra.omega : QuadraticAlgebra k 1 0) :
      cliffordGrading (1 : k) ᵍ⊗[k] cliffordGrading (1 : k)) * c =
      (-1 : ℤˣ) ^ i • (c * ((QuadraticAlgebra.omega : QuadraticAlgebra k 1 0) ᵍ⊗ₜ[k]
        (QuadraticAlgebra.omega : QuadraticAlgebra k 1 0))))
    hc (fun j a b ha hb => ?_) ?_ fun z z' hz hz' => ?_
  · have h1 := GradedTensorProduct.tmul_coe_mul_coe_tmul (cliffordGrading (1 : k))
      (cliffordGrading (1 : k)) (QuadraticAlgebra.omega : QuadraticAlgebra k 1 0)
      (⟨QuadraticAlgebra.omega, omega_mem_cliffordGrading_one 1⟩ : cliffordGrading (1 : k) 1)
      (⟨a, ha⟩ : cliffordGrading (1 : k) j) b
    have h2 := GradedTensorProduct.tmul_coe_mul_coe_tmul (cliffordGrading (1 : k))
      (cliffordGrading (1 : k)) a (⟨b, hb⟩ : cliffordGrading (1 : k) (i - j))
      (⟨QuadraticAlgebra.omega, omega_mem_cliffordGrading_one 1⟩ : cliffordGrading (1 : k) 1)
      (QuadraticAlgebra.omega : QuadraticAlgebra k 1 0)
    have hs : ∀ i j : ZMod 2, j = i + (i - j) := by decide
    dsimp only at h1 h2
    rw [h1, h2, mul_comm QuadraticAlgebra.omega a, mul_comm QuadraticAlgebra.omega b, smul_smul,
      one_mul, mul_one, ← uzpow_add, ← hs]
  · rw [mul_zero, zero_mul, smul_zero]
  · rw [mul_add, add_mul, smul_add, hz, hz']

end Square

section Tensor

variable {A : Type u} [Ring A] [Algebra k A] (𝒜 : ZMod 2 → Submodule k A) [GradedAlgebra 𝒜]
  {B : Type u} [Ring B] [Algebra k B] (ℬ : ZMod 2 → Submodule k B) [GradedAlgebra ℬ]

/-- If even elements `d` of `A` and `ε` of `B` commute with the homogeneous elements up to the
sign of their degree, then `d ⊗ ε` commutes with the even elements of the graded tensor
product of `A` and `B`. -/
theorem tmul_mul_comm_of_mem_zero {d : A} {ε : B} (hd : d ∈ 𝒜 0) (hε : ε ∈ ℬ 0)
    (hdc : ∀ i, ∀ c ∈ 𝒜 i, d * c = (-1 : ℤˣ) ^ i • (c * d))
    (hεf : ∀ i, ∀ f ∈ ℬ i, ε * f = (-1 : ℤˣ) ^ i • (f * ε))
    {t : 𝒜 ᵍ⊗[k] ℬ} (ht : t ∈ TenfoldWay.tensorGrading 𝒜 ℬ 0) :
    (d ᵍ⊗ₜ[k] ε : 𝒜 ᵍ⊗[k] ℬ) * t = t * (d ᵍ⊗ₜ[k] ε) := by
  refine GradedTensorProduct.tensorGrading_induction 𝒜 ℬ
    (motive := fun t => (d ᵍ⊗ₜ[k] ε : 𝒜 ᵍ⊗[k] ℬ) * t = t * (d ᵍ⊗ₜ[k] ε))
    ht (fun j c f hc hf => ?_) ?_ fun z z' hz hz' => ?_
  · have h1 := GradedTensorProduct.tmul_coe_mul_coe_tmul 𝒜 ℬ d (⟨ε, hε⟩ : ℬ 0)
      (⟨c, hc⟩ : 𝒜 j) f
    have h2 := GradedTensorProduct.tmul_coe_mul_coe_tmul 𝒜 ℬ c (⟨f, hf⟩ : ℬ (0 - j))
      (⟨d, hd⟩ : 𝒜 0) ε
    dsimp only at h1 h2
    rw [h1, h2, zero_mul, mul_zero, uzpow_zero, one_smul, one_smul, hdc j c hc, hεf _ f hf,
      zero_sub, uzpow_neg]
    rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ j) with hs | hs
    · rw [hs, inv_one, one_smul, one_smul]
    · rw [hs, inv_neg, inv_one, Units.neg_smul, Units.neg_smul, one_smul, one_smul,
        GradedTensorProduct.tmul, GradedTensorProduct.tmul, TensorProduct.neg_tmul,
        TensorProduct.tmul_neg, neg_neg]
  · rw [mul_zero, zero_mul]
  · rw [mul_add, add_mul, hz, hz']

/-- The product of two pure tensors of even elements in a graded tensor product. -/
theorem tmul_mul_tmul_of_mem_zero {d : A} {ε : B} (hd : d ∈ 𝒜 0) (hε : ε ∈ ℬ 0) (d' : A)
    (ε' : B) :
    (d' ᵍ⊗ₜ[k] ε : 𝒜 ᵍ⊗[k] ℬ) * (d ᵍ⊗ₜ[k] ε') = (d' * d) ᵍ⊗ₜ[k] (ε * ε') := by
  have h := GradedTensorProduct.tmul_coe_mul_coe_tmul 𝒜 ℬ d' (⟨ε, hε⟩ : ℬ 0) (⟨d, hd⟩ : 𝒜 0) ε'
  dsimp only at h
  rw [h, mul_zero, uzpow_zero, one_smul]

end Tensor

section Main

variable {T : Type u} [Ring T] [Algebra k T] (𝒯 : ZMod 2 → Submodule k T) [GradedAlgebra 𝒯]
  {W : Type u} [AddCommGroup W] [Module k W] (𝒲 : ZMod 2 → Submodule k W)
  [DirectSum.Decomposition 𝒲]

/-- If a superalgebra that is isomorphic to the endomorphism superalgebra of a nonzero graded
vector space has an even element `u` with `u * u = -1` that commutes with all even elements,
then `-1` is a square in the field. -/
theorem exists_mul_self_eq_neg_one_of_isomorphic [Nontrivial W]
    (hiso : GradedAlgebra.Isomorphic 𝒯 (endGrading 𝒲)) {u : T} (hu : u ∈ 𝒯 0)
    (huu : u * u = -1) (hcomm : ∀ t ∈ 𝒯 0, u * t = t * u) : ∃ c : k, c * c = -1 := by
  obtain ⟨e, he⟩ := hiso
  have he' := GradedTensorProduct.symm_mem 𝒯 (endGrading 𝒲) e he
  refine exists_mul_self_eq_neg_one_of_commute 𝒲 (w := e u) (he 0 u hu)
    (by rw [← map_mul, huu, map_neg, map_one]) fun g hg => ?_
  have h := congrArg e (hcomm (e.symm g) (he' 0 g hg))
  rwa [map_mul, map_mul, e.apply_symm_apply] at h

end Main

/-- When `-1` is not a square in `k`, the graded tensor square of `Cliff(1)` is not equivalent
to the field: it has an even element with square `-1` that commutes with all even elements,
also after the graded tensor product with an endomorphism superalgebra, and no endomorphism
superalgebra of a graded vector space over `k` has one. -/
theorem not_isEquivalent_clifford_tensor_clifford (h2 : (2 : k) ≠ 0)
    (h : ∀ c : k, c * c ≠ -1) :
    ¬ IsEquivalent ((clifford 1 one_ne_zero h2).tensor (clifford 1 one_ne_zero h2))
      (CentralSimpleSuperalgebra.unit k) := by
  rintro ⟨V, W, _, _, _, _, 𝒱, 𝒲, _, _, _, _, _, _, hiso⟩
  have hiso' : GradedAlgebra.Isomorphic
      (TenfoldWay.tensorGrading
        (TenfoldWay.tensorGrading (cliffordGrading (1 : k)) (cliffordGrading (1 : k)))
        (endGrading 𝒱)) (endGrading 𝒲) :=
    hiso.trans (GradedAlgebra.isomorphic_pureEven_tensor (endGrading 𝒲))
  have key : ∃ c : k, c * c = -1 := by
    refine exists_mul_self_eq_neg_one_of_isomorphic _ 𝒲 hiso'
      (u := ((QuadraticAlgebra.omega : QuadraticAlgebra k 1 0) ᵍ⊗ₜ[k]
          (QuadraticAlgebra.omega : QuadraticAlgebra k 1 0) :
        cliffordGrading (1 : k) ᵍ⊗[k] cliffordGrading (1 : k)) ᵍ⊗ₜ[k]
        parityPow 𝒱 1) ?_ ?_ fun t ht => ?_
    · have hu := GradedTensorProduct.tmul_mem_tensorGrading
        (TenfoldWay.tensorGrading (cliffordGrading (1 : k)) (cliffordGrading (1 : k)))
        (endGrading 𝒱) omega_tmul_omega_mem (parityPow_mem_endGrading 𝒱 1)
      rwa [zero_add] at hu
    · rw [tmul_mul_tmul_of_mem_zero _ _ omega_tmul_omega_mem (parityPow_mem_endGrading 𝒱 1),
        omega_tmul_omega_mul_self, parityPow_mul_self, GradedTensorProduct.tmul,
        TensorProduct.neg_tmul, map_neg]
      rfl
    · exact tmul_mul_comm_of_mem_zero _ _ omega_tmul_omega_mem
        (parityPow_mem_endGrading 𝒱 1) (fun _ _ hc => omega_tmul_omega_mul hc)
        (fun _ _ hf => parityPow_one_mul 𝒱 hf) ht
  obtain ⟨c, hc⟩ := key
  exact h c hc

/-- Rescaling the odd generator: for `c ≠ 0`, the superalgebras `k[e] / (e ^ 2 - a)` and
`k[e] / (e ^ 2 - c ^ 2 a)` are isomorphic as graded algebras, by `e ↦ c⁻¹ e`. -/
theorem isomorphic_cliffordGrading_of_eq_mul {a b c : k} (hc : c ≠ 0) (hb : b = c * c * a) :
    GradedAlgebra.Isomorphic (cliffordGrading a) (cliffordGrading b) := by
  have h1 : (c⁻¹ • (QuadraticAlgebra.omega : QuadraticAlgebra k b 0)) *
      (c⁻¹ • QuadraticAlgebra.omega) =
      a • (1 : QuadraticAlgebra k b 0) + (0 : k) • (c⁻¹ • QuadraticAlgebra.omega) := by
    subst hb
    ext
    · simp [QuadraticAlgebra.re_one]
      field_simp
    · simp [QuadraticAlgebra.im_one]
  have h2 : (c • (QuadraticAlgebra.omega : QuadraticAlgebra k a 0)) *
      (c • QuadraticAlgebra.omega) =
      b • (1 : QuadraticAlgebra k a 0) + (0 : k) • (c • QuadraticAlgebra.omega) := by
    subst hb
    ext
    · simp [QuadraticAlgebra.re_one]
      ring
    · simp [QuadraticAlgebra.im_one]
  refine ⟨AlgEquiv.ofAlgHom (QuadraticAlgebra.lift ⟨_, h1⟩) (QuadraticAlgebra.lift ⟨_, h2⟩)
    (QuadraticAlgebra.algHom_ext ?_) (QuadraticAlgebra.algHom_ext ?_), fun i x hx => ?_⟩
  · ext <;> simp [hc]
  · ext <;> simp [hc]
  · have hx' : ∀ x : QuadraticAlgebra k a 0,
        QuadraticAlgebra.lift ⟨c⁻¹ • (QuadraticAlgebra.omega : QuadraticAlgebra k b 0), h1⟩ x =
          x.re • (1 : QuadraticAlgebra k b 0) + x.im • (c⁻¹ • QuadraticAlgebra.omega) :=
      fun x => rfl
    change QuadraticAlgebra.lift
      ⟨c⁻¹ • (QuadraticAlgebra.omega : QuadraticAlgebra k b 0), h1⟩ x ∈ cliffordGrading b i
    rw [hx']
    obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) i
    · rw [mem_cliffordGrading_zero] at hx ⊢
      simp [hx, QuadraticAlgebra.im_one]
    · rw [mem_cliffordGrading_one] at hx ⊢
      simp [hx]

/-- When `-1` is a square in `k`, the graded tensor square of `Cliff(1)` is equivalent to the
field: `Cliff(1)` is then isomorphic to its super-opposite, by `e ↦ c⁻¹ e` with `c * c = -1`,
and the graded tensor product of a central simple superalgebra with its super-opposite is an
endomorphism superalgebra. -/
theorem isEquivalent_clifford_tensor_clifford_of_sq (h2 : (2 : k) ≠ 0) {c : k}
    (hc : c * c = -1) :
    IsEquivalent ((clifford 1 one_ne_zero h2).tensor (clifford 1 one_ne_zero h2))
      (CentralSimpleSuperalgebra.unit k) := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hc
    exact one_ne_zero (neg_eq_zero.1 hc.symm)
  have h1 : GradedAlgebra.Isomorphic (cliffordGrading (1 : k))
      (Algebra.SuperOpposite.grading (cliffordGrading (1 : k))) :=
    (isomorphic_cliffordGrading_of_eq_mul hc0 (by rw [mul_one, hc])).trans
      (isomorphic_superOpposite_cliffordGrading (1 : k)).symm
  exact (IsEquivalent.of_isomorphic
    (A := (clifford 1 one_ne_zero h2).tensor (clifford 1 one_ne_zero h2))
    (B := (clifford 1 one_ne_zero h2).tensor (clifford 1 one_ne_zero h2).superOpposite)
    ((GradedAlgebra.Isomorphic.refl _).tensor h1)).trans
    (isEquivalent_tensor_superOpposite (clifford 1 one_ne_zero h2))

/-- The graded tensor square of `Cliff(1)` is equivalent to the field exactly when `-1` is a
square in `k`. -/
theorem isEquivalent_clifford_tensor_clifford_iff (h2 : (2 : k) ≠ 0) :
    IsEquivalent ((clifford 1 one_ne_zero h2).tensor (clifford 1 one_ne_zero h2))
      (CentralSimpleSuperalgebra.unit k) ↔ ∃ c : k, c * c = -1 := by
  refine ⟨fun h => ?_, fun ⟨c, hc⟩ => isEquivalent_clifford_tensor_clifford_of_sq h2 hc⟩
  by_contra hne
  exact not_isEquivalent_clifford_tensor_clifford h2 (fun c hc => hne ⟨c, hc⟩) h

end BrauerWall
