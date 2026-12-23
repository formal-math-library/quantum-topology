/-
The grading of the Verlinde category by its simple current.
-/
import Canon.Lemmas.TensorCat.Centralizer
import Canon.Lemmas.VerlindeSL.CurrentOrbit

/-!
# The grading by the simple current

In the braided Verlinde category the double braiding of the object `J` of the row of length
`K = l - n` with the object of a diagram with `m` cells is the scalar `a ^ m`, and that of the
rectangle `(K^j)` with it is `a ^ (j m)`.  For a primitive `2 n l`-th root of unity `x = γ q`
with `q = x ^ (-n)` the number `a = x ^ (2 l)` is a primitive `n`-th root of unity, so `J`
centralises exactly the diagrams whose number of cells is divisible by `n`.

## Main results

* `TensorCat.doubleBraiding_tensor_right_of_scalar`: scalar double braidings multiply.
* `VerlindeSL.isPrimitiveRoot_currentScalar`: `a` is a primitive `n`-th root of unity.
* `VerlindeSL.Ver.doubleBraiding_current_T`, `VerlindeSL.Ver.doubleBraiding_rect_T`: the scalars.
* `VerlindeSL.Ver.centralize_current_iff`: the centralised diagrams.
-/

open CategoryTheory MonoidalCategory Limits QuantumGroup KazhdanWenzl YoungDiagram

namespace TensorCat

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] {k : Type*} [Field k] [Linear k C]
  [MonoidalLinear k C]

/-- Scalar double braidings with `A` and with `X` multiply on `A ⊗ X`. -/
theorem doubleBraiding_tensor_right_of_scalar {J A X : C} {a b : k}
    (hA : (β_ J A).hom ≫ (β_ A J).hom = a • 𝟙 (J ⊗ A))
    (hX : (β_ J X).hom ≫ (β_ X J).hom = b • 𝟙 (J ⊗ X)) :
    (β_ J (A ⊗ X)).hom ≫ (β_ (A ⊗ X) J).hom = (a * b) • 𝟙 (J ⊗ A ⊗ X) := by
  have h1 := congrArg (fun z => A ◁ z) hX
  have h2 := congrArg (fun z => z ▷ X) hA
  simp only [whiskerLeft_comp, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id,
    comp_whiskerRight, MonoidalLinear.smul_whiskerRight, id_whiskerRight] at h1 h2
  rw [BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_left_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% h1]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    Iso.hom_inv_id_assoc, reassoc_of% h2, smul_smul, Iso.inv_hom_id, mul_comm b a]

/-- Scalar double braidings of `J` and of `A` with `Y` multiply on `J ⊗ A`. -/
theorem doubleBraiding_tensor_left_of_scalar {J A Y : C} {a b : k}
    (hJ : (β_ J Y).hom ≫ (β_ Y J).hom = a • 𝟙 (J ⊗ Y))
    (hA : (β_ A Y).hom ≫ (β_ Y A).hom = b • 𝟙 (A ⊗ Y)) :
    (β_ (J ⊗ A) Y).hom ≫ (β_ Y (J ⊗ A)).hom = (a * b) • 𝟙 ((J ⊗ A) ⊗ Y) := by
  rw [doubleBraiding_tensor_of_scalar hJ, hA, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id,
    Linear.smul_comp, Category.id_comp, Linear.comp_smul, Iso.hom_inv_id, smul_smul]

end TensorCat

namespace VerlindeSL

/-- The scalar of the double braiding of `J` with the vector object. -/
noncomputable abbrev currentScalar (q : ℂˣ) (n l : ℕ) (γ : ℂ) : ℂ :=
  γ ^ (2 * (l - n)) * ((q : ℂ) ^ 2) ^ (((l - n : ℕ) : ℤ) + -1)

/-- The scalar is a primitive `n`-th root of unity. -/
theorem isPrimitiveRoot_currentScalar {q : ℂˣ} {n l : ℕ} (hn : 2 ≤ n) (hnl : n < l) {γ x : ℂ}
    (hx : IsPrimitiveRoot x (2 * n * l)) (hγ : γ * q = x) (hq : (q : ℂ) = (x ^ n)⁻¹) :
    IsPrimitiveRoot (currentScalar q n l γ) n := by
  have hpos : 0 < 2 * n * l := Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega)
  have h : currentScalar q n l γ = x ^ (2 * l) := by
    have ht : (q : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 q.ne_zero
    have hx0 : x ≠ 0 := hx.ne_zero hpos.ne'
    have hqx : x ^ n = (q : ℂ)⁻¹ := by rw [hq, inv_inv]
    rw [show 2 * l = 2 * (l - n) + (n + n) by omega, pow_add, pow_add, hqx, ← hγ, mul_pow,
      currentScalar, zpow_add₀ ht, zpow_natCast, zpow_neg_one, pow_mul (q : ℂ)]
    field_simp
  rw [h]
  exact hx.pow hpos (by ring)

variable {q : ℂˣ} {n l : ℕ} [BraidedCategory (Ver q n).1]
  {P : PieriSystem ℂ (Ver.vectorObj q n) (Alc n l) (Alc.edge n l)}
  (hn : 2 ≤ n) (hl : orderOf (q ^ 2) = l) (hnl : n < l)
  (hidem : ∀ m μ (s : PieriPath (Alc.edge n l) m μ),
    P.proj m μ s ≫ P.incl m μ s = Ver.wordEnd q n m (alcoveIdem q n l m μ s))
  (γ : ℂ) (hγ : γ ≠ 0) (hβ : (β_ (Ver.vectorObj q n) (Ver.vectorObj q n)).hom =
    γ • ((q : ℂ) ^ 2 • 𝟙 (Ver.vectorObj q n ⊗ Ver.vectorObj q n) -
      (1 + (q : ℂ) ^ 2) • Ver.squareAntisym q n))

include hl hnl hidem hβ in
/-- **The double braiding of `J` with a simple object** is the power of the scalar by the
number of cells. -/
theorem Ver.doubleBraiding_current_T : ∀ (m : ℕ) (μ : Alc n l m),
    (β_ (Ver.current P hn) (P.T m μ)).hom ≫ (β_ (P.T m μ) (Ver.current P hn)).hom =
      currentScalar q n l γ ^ m • 𝟙 _ := by
  have : TensorCat.IsTensor ℂ (Ver q n).1 := Ver.isTensor q n hn (by omega)
  intro m
  induction m with
  | zero =>
    intro μ
    rw [pow_zero, one_smul, P.root_unique μ]
    exact ((TensorCat.centralize_unit_right _).of_iso_right P.unitIso.symm)
  | succ m ih =>
    intro ν
    obtain ⟨⟨⟨μ, h⟩, -⟩⟩ := Alc.nonempty_pieriPath (n := n) (l := l) hn hnl (m + 1) ν
    have h1 := TensorCat.doubleBraiding_tensor_right_of_scalar (ih μ)
      (Ver.doubleBraiding_current (P := P) hn hl hnl hidem γ hβ)
    have h2 : Ver.current P hn ◁ P.inclR μ ν ≫
        ((β_ (Ver.current P hn) (P.T m μ ⊗ Ver.vectorObj q n)).hom ≫
          (β_ (P.T m μ ⊗ Ver.vectorObj q n) (Ver.current P hn)).hom) =
        ((β_ (Ver.current P hn) (P.T (m + 1) ν)).hom ≫
          (β_ (P.T (m + 1) ν) (Ver.current P hn)).hom) ≫ Ver.current P hn ◁ P.inclR μ ν := by
      rw [BraidedCategory.braiding_naturality_right_assoc,
        BraidedCategory.braiding_naturality_left, Category.assoc]
    rw [h1] at h2
    have h3 := congrArg (fun z => z ≫ Ver.current P hn ◁ P.projR μ ν) h2
    simp only [Category.assoc, Linear.comp_smul, Linear.smul_comp, Category.comp_id,
      ← whiskerLeft_comp, P.inclR_projR μ ν h, whiskerLeft_id] at h3
    rw [pow_succ]
    exact h3.symm

include hn hl hnl hidem hγ hβ in
/-- The double braiding of the rectangle `(K^j)` with a simple object. -/
theorem Ver.doubleBraiding_rect_T : ∀ (j : ℕ), j ≤ n → ∀ κ : Alc n l (j * (l - n)),
    (∀ i, κ.1.1.rowLen i = if i < j then l - n else 0) → ∀ (m : ℕ) (μ : Alc n l m),
      (β_ (P.T _ κ) (P.T m μ)).hom ≫ (β_ (P.T m μ) (P.T _ κ)).hom =
        currentScalar q n l γ ^ (j * m) • 𝟙 _ := by
  have : TensorCat.IsTensor ℂ (Ver q n).1 := Ver.isTensor q n hn (by omega)
  intro j
  induction j with
  | zero =>
    intro _ κ hκ m μ
    obtain ⟨e⟩ := Ver.nonempty_iso_of_rowLen (P := P) P.root κ (Nat.zero_mul _).symm fun i => by
      rw [hκ, if_neg (Nat.not_lt_zero i)]
      by_contra h
      have h2 : P.root.1.1 = ⊥ := eq_bot_of_card_eq_zero P.root.1.2.1
      exact notMem_bot _ (h2 ▸ mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h))
    rw [show 0 * m = 0 from Nat.zero_mul m, pow_zero, one_smul]
    exact (TensorCat.centralize_unit_left (P.T m μ)).of_iso_left (P.unitIso.symm ≪≫ e)
  | succ j ih =>
    intro hj κ hκ m μ
    obtain ⟨κ₀, hκ₀⟩ := Alc.exists_rotate_iterate_root hn P.root j (by omega)
    obtain ⟨e⟩ := Ver.nonempty_current_tensor_rect hn hl hnl hidem γ hγ hβ (by omega) κ₀ κ hκ₀ hκ
    have h1 := TensorCat.doubleBraiding_tensor_left_of_scalar
      (Ver.doubleBraiding_current_T hn hl hnl hidem γ hβ m μ) (ih (by omega) κ₀ hκ₀ m μ)
    rw [← cancel_epi (e.hom ▷ P.T m μ), BraidedCategory.braiding_naturality_left_assoc,
      BraidedCategory.braiding_naturality_right, ← Category.assoc, h1, Linear.smul_comp,
      Category.id_comp, Linear.comp_smul, Category.comp_id, ← pow_add,
      show m + j * m = (j + 1) * m by ring]

include hl hnl hidem hβ in
/-- `J` centralises exactly the diagrams with a number of cells divisible by `n`, when the
scalar is a primitive `n`-th root of unity. -/
theorem Ver.centralize_current_iff (ha : IsPrimitiveRoot (currentScalar q n l γ) n) {m : ℕ}
    (μ : Alc n l m) : TensorCat.Centralize (Ver.current P hn) (P.T m μ) ↔ n ∣ m := by
  have : TensorCat.IsTensor ℂ (Ver q n).1 := Ver.isTensor q n hn (by omega)
  rw [← ha.pow_eq_one_iff_dvd, TensorCat.Centralize,
    Ver.doubleBraiding_current_T hn hl hnl hidem γ hβ m μ]
  refine ⟨fun h => ?_, fun h => by rw [h, one_smul]⟩
  have hne : 𝟙 (Ver.current P hn ⊗ P.T m μ) ≠ 0 := fun h0 => by
    have : TensorCat.IsFusion ℂ (Ver q n).1 := Ver.isFusion q n hn (by omega)
    exact TensorCat.not_isZero_tensor_of_isFusion ℂ
      (fun h' => P.ne_zero _ _ ((IsZero.iff_id_eq_zero _).1 h'))
      (fun h' => P.ne_zero _ _ ((IsZero.iff_id_eq_zero _).1 h'))
      ((IsZero.iff_id_eq_zero (Ver.current P hn ⊗ P.T m μ)).2 h0)
  by_contra h1
  have h2 : (currentScalar q n l γ ^ m - 1) • 𝟙 (Ver.current P hn ⊗ P.T m μ) = 0 := by
    rw [sub_smul, one_smul, h, sub_self]
  exact hne ((smul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 h1))

end VerlindeSL
