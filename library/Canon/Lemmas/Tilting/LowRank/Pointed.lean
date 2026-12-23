import Canon.Lemmas.TensorCat.InvertibleIso
import Canon.Lemmas.Tilting.LowRank.DimensionTable
import Canon.Lemmas.Tilting.LowRank.FrobeniusPerron
import Canon.Lemmas.Tilting.LowRank.IntegerWeightRank
import Canon.Lemmas.Tilting.Modular.UnitObject

/-!
# Invertible simple objects of the quantum group categories of low rank

The class of the indecomposable tilting module of a weight `x` of the Weyl alcove is invertible
exactly when Weyl's quotient `CartanDatum.sinWeylDim` is `1` at `x`
(`Tilting.quantumGroupCategory.isInvertible_functor_obj_iff`).  This file draws the consequences
for the categories of the quantum groups of type `A₁` to `A₄` and `D₄` at the levels of the
classification of the modular categories of rank at most `5`, and for their subcategories of
integer weights.

## General statements

* `Tilting.quantumGroupCategory.nonempty_iso_unit_iff`: the class of the indecomposable tilting
  module of a weight `x` of the alcove is isomorphic to the unit object exactly when `x = 0`.
* `Tilting.quantumGroupCategory.exists_simple_isInvertible_isEmpty_iso_unit`: a weight `x ≠ 0`
  of the alcove with Weyl's quotient `1` gives an invertible simple object that is not
  isomorphic to the unit object.
* `Tilting.quantumGroupCategory.integerWeight.not_isPointed`: a weight of the alcove in the
  root lattice whose Weyl quotient is not `1` shows that the subcategory of integer weights is
  not pointed.
* `Tilting.quantumGroupCategory.integerWeight.nonempty_iso_unit_of_isInvertible`: if Weyl's
  quotient is `1` at no weight of the alcove in the root lattice but `0`, then every invertible
  simple object of the subcategory of integer weights is isomorphic to the unit object.

## The entries

* `Tilting.quantumGroupCategory.isPointed_typeA_levelRMatrixRoot_one`,
  `Tilting.quantumGroupCategory.isPointed_typeD4_levelRMatrixRoot_one`: the categories of type
  `A₁` to `A₄` and `D₄` at the level `1` are pointed.
* `Tilting.quantumGroupCategory.isWeaklyIntegral_typeA_one_levelRMatrixRoot`,
  `Tilting.quantumGroupCategory.not_isPointed_typeA_one_levelRMatrixRoot`,
  `Tilting.quantumGroupCategory.exists_simple_isInvertible_isEmpty_iso_unit_typeA_one`: the
  category of type `A₁` is weakly integral at the levels `2` and `4`, is not pointed at a level
  `k ≥ 2`, and at a level `k ≥ 1` has an invertible simple object other than the unit object.
* `Tilting.quantumGroupCategory.integerWeight.not_isPointed_typeA_one_levelRMatrixRoot`,
  `Tilting.quantumGroupCategory.integerWeight.nonempty_iso_unit_of_isInvertible_typeA_one`,
  `Tilting.quantumGroupCategory.integerWeight.not_isPointed_typeA_two_levelRMatrixRoot_four`: the
  subcategory of integer weights of type `A₁` is not pointed at a level `k ≥ 3`, and at an odd
  level its only invertible simple object is the unit object; the subcategory of integer
  weights of type `A₂` at the level `4` is not pointed.
-/

universe v

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- The parameter at the level `k`, as the exponential `exp (π i / (D κ L))` with the natural
number `κ = k + h^∨`. -/
theorem levelRMatrixRoot_val_add (k : ℕ) :
    (C.levelRMatrixRoot k : ℂ) = Complex.exp (Real.pi * Complex.I /
      (C.lacingNumber * (k + C.dualCoxeterNumber : ℕ) * C.index)) := by
  rw [levelRMatrixRoot_val, Nat.cast_add]

variable {C}

omit [DecidableEq I] in
/-- For the Cartan datum of a simple Lie algebra and a number `ℓ` divisible by all symmetrizers
whose Weyl alcove contains the weight `0`, Weyl's quotient at `x` is `1` exactly when the
products of sines at `x + ρ` and at `ρ` are equal. -/
theorem IsSimple.sinWeylDim_eq_one_iff (hC : C.IsSimple) {ℓ : ℕ} (hℓ : ∀ i, C.d i ∣ ℓ)
    (h0 : (0 : I → ℤ) ∈ C.alcove ℓ) (x : I → ℤ) :
    C.sinWeylDim ℓ x = 1 ↔ C.sinWeylProduct ℓ (x + C.rho) = C.sinWeylProduct ℓ C.rho := by
  have h := hC.sinWeylProduct_add_rho_pos hℓ h0
  rw [zero_add] at h
  rw [sinWeylDim, div_eq_one_iff_eq h.ne']

end QuantumGroup.CartanDatum

namespace Tilting

open QuantumGroup CartanDatum CategoryTheory MonoidalCategory TensorCat

section General

variable {I : Type v} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- **The unit object of the category of a quantum group.**  At `q = exp(πi/(dκ))`, the class
of an indecomposable tilting module whose highest weight `x` lies in the Weyl alcove is
isomorphic to the unit object exactly when `x = 0`. -/
theorem quantumGroupCategory.nonempty_iso_unit_iff (hC : C.IsSimple) {κ : ℕ}
    (hκ : C.dualCoxeterNumber ≤ κ) {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (C.lacingNumber * κ * C.index)))
    {x : I → ℤ} (hx : x ∈ C.alcove (C.lacingNumber * κ))
    {T : (quantumGroupCategory.tilting C (s ^ C.index)).FullSubcategory}
    (hT : IsIndecomposableTilting C (s ^ C.index) x T.obj) :
    Nonempty ((quantumGroupCategory.functor C (s ^ C.index)).obj T ≅
      𝟙_ (quantumGroupCategory C (s ^ C.index))) ↔ x = 0 := by
  obtain ⟨-, hS, hI, -⟩ := quantumGroupCategory.isFusion_of_eq_exp C hC hκ hs
  have h0 := zero_mem_alcove_lacingNumber_mul hC hκ
  have hfin := hC.1
  have : Fact C.IsFiniteType := ⟨hfin⟩
  have := isMonoidal_isTilting_of_isFiniteType C (s ^ C.index) hfin
  -- the class of an indecomposable tilting module of highest weight `0` is the unit object
  have key : ∀ T₀ : (quantumGroupCategory.tilting C (s ^ C.index)).FullSubcategory,
      IsIndecomposableTilting C (s ^ C.index) 0 T₀.obj →
        Nonempty ((quantumGroupCategory.functor C (s ^ C.index)).obj T₀ ≅
          𝟙_ (quantumGroupCategory C (s ^ C.index))) := by
    intro T₀ hT₀
    obtain ⟨φ⟩ := nonempty_iso_unit_of_isIndecomposableTilting_zero C s hfin ⟨T₀.obj, hT₀.1⟩ hT₀
    exact ⟨(quantumGroupCategory.functor C (s ^ C.index)).mapIso
      ((quantumGroupCategory.tilting C (s ^ C.index)).isoMk
        ((isTilting C (s ^ C.index)).ι.mapIso φ))⟩
  constructor
  · rintro ⟨e⟩
    obtain ⟨T₀, hT₀⟩ := (hS 0 h0).1
    obtain ⟨e₀⟩ := key T₀ hT₀
    exact hI x hx 0 h0 T T₀ hT hT₀ ⟨e ≪≫ e₀.symm⟩
  · rintro rfl
    exact key T hT

/-- **Invertible simple objects other than the unit object.**  At `q = exp(πi/(dκ))`, a weight
`x ≠ 0` of the Weyl alcove at which Weyl's quotient is `1` gives an invertible simple object of
the category of the quantum group that is not isomorphic to the unit object. -/
theorem quantumGroupCategory.exists_simple_isInvertible_isEmpty_iso_unit (hC : C.IsSimple)
    {κ : ℕ} (hκ : C.dualCoxeterNumber ≤ κ) {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (C.lacingNumber * κ * C.index)))
    {x : I → ℤ} (hx : x ∈ C.alcove (C.lacingNumber * κ))
    (h1 : C.sinWeylDim (C.lacingNumber * κ) x = 1) (h0 : x ≠ 0) :
    ∃ X : quantumGroupCategory C (s ^ C.index),
      Simple X ∧ IsInvertible X ∧ IsEmpty (X ≅ 𝟙_ (quantumGroupCategory C (s ^ C.index))) := by
  obtain ⟨-, hS, -, -⟩ := quantumGroupCategory.isFusion_of_eq_exp C hC hκ hs
  obtain ⟨⟨T, hT⟩, hsimple⟩ := hS x hx
  exact ⟨_, hsimple T hT,
    (quantumGroupCategory.isInvertible_functor_obj_iff C hC hκ hs hx hT).2 h1,
    ⟨fun e => h0 ((quantumGroupCategory.nonempty_iso_unit_iff C hC hκ hs hx hT).1 ⟨e⟩)⟩⟩

/-- The classes of simple objects of the subcategory of integer weights at `q = exp(πi/(dκ))`
correspond to the weights of the Weyl alcove at `dκ` that lie in the root lattice. -/
theorem quantumGroupCategory.exists_equiv_simpleClass_integerWeight_of_eq_exp (hC : C.IsSimple)
    {κ : ℕ} (hκ : C.dualCoxeterNumber ≤ κ) {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (C.lacingNumber * κ * C.index))) :
    ∃ e : SimpleClass (quantumGroupCategory.integerWeight C (s ^ C.index)).FullSubcategory ≃
        {x : I → ℤ // x ∈ C.alcove (C.lacingNumber * κ) ∧
          x ∈ AddSubgroup.closure (Set.range C.simpleRoot)},
      ∀ (a : SimpleClass (quantumGroupCategory.integerWeight C (s ^ C.index)).FullSubcategory)
        (T : (quantumGroupCategory.tilting C (s ^ C.index)).FullSubcategory),
        IsIndecomposableTilting C (s ^ C.index) (e a).1 T.obj →
          Nonempty (a.out.obj ≅ (quantumGroupCategory.functor C (s ^ C.index)).obj T) := by
  have hord := (orderOf_of_eq_exp C hC hκ hs).2
  have h := quantumGroupCategory.exists_equiv_simpleClass_integerWeight C (s ^ C.index) hC
    (fun hn => absurd (hord ▸ Dvd.intro κ rfl) hn)
    (fun _ => by rw [hord, Nat.mul_div_cancel_left κ hC.lacingNumber_pos]; exact hκ)
  rw [hord] at h
  exact h

/-- **Subcategories of integer weights that are not pointed.**  At `q = exp(πi/(dκ))`, if
Weyl's quotient is not `1` at some weight of the Weyl alcove that lies in the root lattice,
then the subcategory of integer weights of the category of the quantum group is not pointed. -/
theorem quantumGroupCategory.integerWeight.not_isPointed (hC : C.IsSimple) {κ : ℕ}
    (hκ : C.dualCoxeterNumber ≤ κ) {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (C.lacingNumber * κ * C.index)))
    {x : I → ℤ} (hx : x ∈ C.alcove (C.lacingNumber * κ))
    (hxQ : x ∈ AddSubgroup.closure (Set.range C.simpleRoot))
    (h1 : C.sinWeylDim (C.lacingNumber * κ) x ≠ 1) :
    ¬ IsPointed (quantumGroupCategory.integerWeight C (s ^ C.index)).FullSubcategory := by
  intro hp
  obtain ⟨-, hS, -, -⟩ := quantumGroupCategory.isFusion_of_eq_exp C hC hκ hs
  obtain ⟨φ, hφ⟩ :=
    quantumGroupCategory.exists_equiv_simpleClass_integerWeight_of_eq_exp C hC hκ hs
  obtain ⟨T, hT⟩ := (hS x hx).1
  have hφx : (φ (φ.symm ⟨x, hx, hxQ⟩)).1 = x := by rw [Equiv.apply_symm_apply]
  obtain ⟨e⟩ := hφ (φ.symm ⟨x, hx, hxQ⟩) T (by rw [hφx]; exact hT)
  have hinv := (hp (φ.symm ⟨x, hx, hxQ⟩).out inferInstance).map
    (quantumGroupCategory.integerWeight C (s ^ C.index)).ι
  exact h1 ((quantumGroupCategory.isInvertible_functor_obj_iff C hC hκ hs hx hT).1
    (hinv.of_iso e))

/-- **Invertible simple objects with integer weights.**  At `q = exp(πi/(dκ))`, if `0` is the
only weight of the Weyl alcove in the root lattice at which Weyl's quotient is `1`, then every
invertible simple object of the subcategory of integer weights of the category of the quantum
group is isomorphic to the unit object. -/
theorem quantumGroupCategory.integerWeight.nonempty_iso_unit_of_isInvertible (hC : C.IsSimple)
    {κ : ℕ} (hκ : C.dualCoxeterNumber ≤ κ) {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (C.lacingNumber * κ * C.index)))
    (h : ∀ x ∈ C.alcove (C.lacingNumber * κ), x ∈ AddSubgroup.closure (Set.range C.simpleRoot) →
      C.sinWeylDim (C.lacingNumber * κ) x = 1 → x = 0)
    (X : (quantumGroupCategory.integerWeight C (s ^ C.index)).FullSubcategory) (hX : Simple X)
    (hinv : IsInvertible X) :
    Nonempty (X ≅ 𝟙_ (quantumGroupCategory.integerWeight C (s ^ C.index)).FullSubcategory) := by
  obtain ⟨-, hS, -, -⟩ := quantumGroupCategory.isFusion_of_eq_exp C hC hκ hs
  obtain ⟨φ, hφ⟩ :=
    quantumGroupCategory.exists_equiv_simpleClass_integerWeight_of_eq_exp C hC hκ hs
  obtain ⟨T, hT⟩ := (hS _ (φ (SimpleClass.mk X)).2.1).1
  obtain ⟨e⟩ := hφ (SimpleClass.mk X) T hT
  obtain ⟨i⟩ := SimpleClass.nonempty_out_mk_iso X
  -- `X` is the class of `T` in the category of the quantum group
  have e' : X.obj ≅ (quantumGroupCategory.functor C (s ^ C.index)).obj T :=
    (quantumGroupCategory.integerWeight C (s ^ C.index)).ι.mapIso i.symm ≪≫ e
  have hinv' := (hinv.map (quantumGroupCategory.integerWeight C (s ^ C.index)).ι).of_iso e'
  have hx0 := h _ (φ (SimpleClass.mk X)).2.1 (φ (SimpleClass.mk X)).2.2
    ((quantumGroupCategory.isInvertible_functor_obj_iff C hC hκ hs (φ (SimpleClass.mk X)).2.1
      hT).1 hinv')
  obtain ⟨u⟩ := (quantumGroupCategory.nonempty_iso_unit_iff C hC hκ hs
    (φ (SimpleClass.mk X)).2.1 hT).2 hx0
  exact ⟨(quantumGroupCategory.integerWeight C (s ^ C.index)).isoMk (e' ≪≫ u)⟩

end General

/-! ### The entries of the classification of low rank -/

section Entries

/-- In type `A_n` the number `ℓ = d (k + h^∨)` of the level `k` is `k + n + 1`. -/
theorem _root_.QuantumGroup.CartanDatum.typeA_lacingNumber_mul_add {n : ℕ} (hn : 1 ≤ n)
    (k : ℕ) : (typeA n).lacingNumber * (k + (typeA n).dualCoxeterNumber) = k + n + 1 := by
  rw [typeA_lacingNumber hn, typeA_dualCoxeterNumber, one_mul, add_assoc]

/-- **The categories of type `A_n` at the level `1` are pointed**, for `1 ≤ n ≤ 4`: every simple
object of `SU(2)_1`, `SU(3)_1`, `SU(4)_1` and `SU(5)_1` is invertible. -/
theorem quantumGroupCategory.isPointed_typeA_levelRMatrixRoot_one {n : ℕ} (h1 : 1 ≤ n)
    (h4 : n ≤ 4) :
    IsPointed (quantumGroupCategory (typeA n) ((typeA n).levelRMatrixRoot 1 ^ (typeA n).index)) :=
  by
  have hC := isSimple_typeA h1
  have hκ : (typeA n).dualCoxeterNumber ≤ 1 + (typeA n).dualCoxeterNumber := Nat.le_add_left _ _
  refine (quantumGroupCategory.isPointed_iff (typeA n) hC hκ
    ((typeA n).levelRMatrixRoot_val_add 1)).2 fun x hx => ?_
  rw [hC.sinWeylDim_eq_one_iff (fun i => (hC.d_dvd_lacingNumber i).mul_right _)
    (zero_mem_alcove_lacingNumber_mul hC hκ)]
  rw [typeA_lacingNumber_mul_add h1, show 1 + n + 1 = n + 2 by omega] at hx ⊢
  exact sinWeylProduct_typeA_add_two h1 h4 hx

/-- **The category of type `D₄` at the level `1` is pointed**: every simple object of `SO(8)_1`
is invertible. -/
theorem quantumGroupCategory.isPointed_typeD4_levelRMatrixRoot_one :
    IsPointed (quantumGroupCategory typeD4 (typeD4.levelRMatrixRoot 1 ^ typeD4.index)) := by
  have hC := isSimple_typeD4
  have hκ : typeD4.dualCoxeterNumber ≤ 1 + typeD4.dualCoxeterNumber := Nat.le_add_left _ _
  refine (quantumGroupCategory.isPointed_iff typeD4 hC hκ
    (typeD4.levelRMatrixRoot_val_add 1)).2 fun x hx => ?_
  rw [hC.sinWeylDim_eq_one_iff (fun i => (hC.d_dvd_lacingNumber i).mul_right _)
    (zero_mem_alcove_lacingNumber_mul hC hκ)]
  rw [typeD4_lacingNumber, typeD4_dualCoxeterNumber, one_mul] at hx ⊢
  exact sinWeylProduct_typeD4_seven hx

/-- **The categories `SU(2)_2` and `SU(2)_4` are weakly integral**: the category of type `A₁`
at the level `2` or `4` has an integer Frobenius–Perron dimension, `4` or `12`. -/
theorem quantumGroupCategory.isWeaklyIntegral_typeA_one_levelRMatrixRoot {k : ℕ}
    (hk : k = 2 ∨ k = 4) :
    IsWeaklyIntegral ℂ
      (quantumGroupCategory (typeA 1) ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index)) := by
  have hκ : (typeA 1).dualCoxeterNumber ≤ k + (typeA 1).dualCoxeterNumber := Nat.le_add_left _ _
  refine (quantumGroupCategory.isWeaklyIntegral_iff (typeA 1) (isSimple_typeA le_rfl) hκ
    ((typeA 1).levelRMatrixRoot_val_add k)).2 ?_
  rw [typeA_lacingNumber_mul_add le_rfl]
  exact exists_int_finsum_mem_alcove_typeA_one_sq (by omega)

/-- The category of type `A₁` at a level `k ≥ 2` is not pointed: the simple object of the weight
`1` is not invertible. -/
theorem quantumGroupCategory.not_isPointed_typeA_one_levelRMatrixRoot {k : ℕ} (hk : 2 ≤ k) :
    ¬ IsPointed
      (quantumGroupCategory (typeA 1) ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index)) := by
  have hκ : (typeA 1).dualCoxeterNumber ≤ k + (typeA 1).dualCoxeterNumber := Nat.le_add_left _ _
  intro hp
  have h := (quantumGroupCategory.isPointed_iff (typeA 1) (isSimple_typeA le_rfl) hκ
    ((typeA 1).levelRMatrixRoot_val_add k)).1 hp
  rw [typeA_lacingNumber_mul_add le_rfl] at h
  have hx : (fun _ => 1 : Fin 1 → ℤ) ∈ (typeA 1).alcove (k + 1 + 1) := by
    rw [mem_alcove_typeA le_rfl, Fin.sum_univ_one]
    refine ⟨fun _ => zero_le_one, ?_⟩
    push_cast
    omega
  have h1 : (1 : ℤ) = 0 ∨ (1 : ℤ) + 2 = ((k + 1 + 1 : ℕ) : ℤ) :=
    (sinWeylDim_typeA_one_eq_one_iff hx).1 (h _ hx)
  rcases h1 with h1 | h1 <;> omega

/-- The category of type `A₁` at a level `k ≥ 1` has an invertible simple object that is not
isomorphic to the unit object: the simple object of the weight `k`. -/
theorem quantumGroupCategory.exists_simple_isInvertible_isEmpty_iso_unit_typeA_one {k : ℕ}
    (hk : 1 ≤ k) :
    ∃ X : quantumGroupCategory (typeA 1) ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index),
      Simple X ∧ IsInvertible X ∧ IsEmpty (X ≅ 𝟙_ (quantumGroupCategory (typeA 1)
        ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index))) := by
  have hκ : (typeA 1).dualCoxeterNumber ≤ k + (typeA 1).dualCoxeterNumber := Nat.le_add_left _ _
  have hx : (fun _ => (k : ℤ) : Fin 1 → ℤ) ∈ (typeA 1).alcove (k + 1 + 1) := by
    rw [mem_alcove_typeA le_rfl, Fin.sum_univ_one]
    refine ⟨fun _ => Int.natCast_nonneg k, ?_⟩
    push_cast
    omega
  refine quantumGroupCategory.exists_simple_isInvertible_isEmpty_iso_unit (typeA 1)
    (isSimple_typeA le_rfl) hκ ((typeA 1).levelRMatrixRoot_val_add k) (x := fun _ => (k : ℤ))
    ?_ ?_ fun h => ?_
  · rw [typeA_lacingNumber_mul_add le_rfl]
    exact hx
  · rw [typeA_lacingNumber_mul_add le_rfl, sinWeylDim_typeA_one_eq_one_iff hx]
    right
    push_cast
    ring
  · have h0 := congrFun h 0
    simp only [Pi.zero_apply] at h0
    omega

/-- The subcategory of integer weights of the category of type `A₁` at a level `k ≥ 3` is not
pointed: the simple object of the weight `2` is not invertible. -/
theorem quantumGroupCategory.integerWeight.not_isPointed_typeA_one_levelRMatrixRoot {k : ℕ}
    (hk : 3 ≤ k) :
    ¬ IsPointed (quantumGroupCategory.integerWeight (typeA 1)
      ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index)).FullSubcategory := by
  have hκ : (typeA 1).dualCoxeterNumber ≤ k + (typeA 1).dualCoxeterNumber := Nat.le_add_left _ _
  have hx : (fun _ => 2 : Fin 1 → ℤ) ∈ (typeA 1).alcove (k + 1 + 1) := by
    rw [mem_alcove_typeA le_rfl, Fin.sum_univ_one]
    refine ⟨fun _ => zero_le_two, ?_⟩
    push_cast
    omega
  refine quantumGroupCategory.integerWeight.not_isPointed (typeA 1) (isSimple_typeA le_rfl) hκ
    ((typeA 1).levelRMatrixRoot_val_add k) (x := fun _ => 2) ?_ ?_ ?_
  · rw [typeA_lacingNumber_mul_add le_rfl]
    exact hx
  · rw [mem_closure_range_simpleRoot_typeA_one_iff]
  · rw [typeA_lacingNumber_mul_add le_rfl, Ne, sinWeylDim_typeA_one_eq_one_iff hx]
    rintro (h | h) <;> omega

/-- In the subcategory of integer weights of the category of type `A₁` at an odd level, every
invertible simple object is isomorphic to the unit object. -/
theorem quantumGroupCategory.integerWeight.nonempty_iso_unit_of_isInvertible_typeA_one {k : ℕ}
    (hk : Odd k)
    (X : (quantumGroupCategory.integerWeight (typeA 1)
      ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index)).FullSubcategory)
    (hX : Simple X) (hinv : IsInvertible X) :
    Nonempty (X ≅ 𝟙_ (quantumGroupCategory.integerWeight (typeA 1)
      ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index)).FullSubcategory) := by
  have hκ : (typeA 1).dualCoxeterNumber ≤ k + (typeA 1).dualCoxeterNumber := Nat.le_add_left _ _
  refine quantumGroupCategory.integerWeight.nonempty_iso_unit_of_isInvertible (typeA 1)
    (isSimple_typeA le_rfl) hκ ((typeA 1).levelRMatrixRoot_val_add k) (fun x hx hxQ h1 => ?_)
    X hX hinv
  rw [typeA_lacingNumber_mul_add le_rfl] at hx h1
  rw [mem_closure_range_simpleRoot_typeA_one_iff] at hxQ
  rcases (sinWeylDim_typeA_one_eq_one_iff hx).1 h1 with h | h
  · funext i
    rw [Fin.fin_one_eq_zero i]
    exact h
  · exfalso
    obtain ⟨m, rfl⟩ := hk
    push_cast at h
    omega

/-- The subcategory of integer weights of the category of type `A₂` at the level `4` is not
pointed: the simple object of the weight `3ϖ₁` is not invertible. -/
theorem quantumGroupCategory.integerWeight.not_isPointed_typeA_two_levelRMatrixRoot_four :
    ¬ IsPointed (quantumGroupCategory.integerWeight (typeA 2)
      ((typeA 2).levelRMatrixRoot 4 ^ (typeA 2).index)).FullSubcategory := by
  have hC := isSimple_typeA (n := 2) one_le_two
  have hκ : (typeA 2).dualCoxeterNumber ≤ 4 + (typeA 2).dualCoxeterNumber := Nat.le_add_left _ _
  refine quantumGroupCategory.integerWeight.not_isPointed (typeA 2) hC hκ
    ((typeA 2).levelRMatrixRoot_val_add 4) (x := ![3, 0]) ?_ ?_ ?_
  · rw [typeA_lacingNumber_mul_add one_le_two, mem_alcove_typeA one_le_two]
    decide
  · rw [mem_closure_range_simpleRoot_typeA_two_iff]
    decide
  · rw [Ne, hC.sinWeylDim_eq_one_iff (fun i => (hC.d_dvd_lacingNumber i).mul_right _)
      (zero_mem_alcove_lacingNumber_mul hC hκ), typeA_lacingNumber_mul_add one_le_two]
    exact sinWeylProduct_typeA_two_seven_lt.ne'

end Entries

end Tilting
