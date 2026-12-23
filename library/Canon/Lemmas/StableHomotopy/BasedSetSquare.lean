import Canon.Lemmas.StableHomotopy.BasedSetFreeModule

/-!
# The integers as an algebra over themselves along the squaring map

In the model of based sets the integers `(ℤ, 0)` with their product are a commutative S-algebra,
and the squaring map `n ↦ n²` is a map of S-algebras `ℤ → ℤ`. It makes `ℤ` an algebra over `ℤ`
other than `ℤ` itself: through it `r` acts on `a` as `r² a`. This file proves the laws of the
squaring map and the facts about the two actions that the tests of algebras over a commutative
S-algebra use.
-/

open CategoryTheory CoordinateFree

noncomputable section

namespace BasedSetModel

/-- The product of `ℤ` is commutative: `τ` followed by the product is the product. -/
theorem intMul_comm : (braidIso intAlg intAlg).hom ≫ intMul = intMul :=
  hom_ext' fun x => by
    rcases x with _ | ⟨a, b⟩
    · rfl
    · exact mul_comm b.1 a.1

/-- The integers `(ℤ, 0)` as a commutative S-algebra over based sets. -/
def intCommSAlgebra : pointedSmash.CommSAlgebra where
  toSAlgebra := intSAlgebra
  mul_comm := intMul_comm

/-- The squaring map `ℤ → ℤ`, `n ↦ n²`, a map of based sets. -/
def intSq : intAlg ⟶ intAlg := toMk intAlg (fun n : ℤ => n ^ 2) (zero_pow two_ne_zero)

/-- The squaring map on points. -/
@[simp] theorem fn_intSq (n : ℤ) : fn intSq n = n ^ 2 := rfl

/-- The square of a non-base point of `(ℤ, 0)` is a non-base point. -/
theorem fo_intSq (a : Pt intAlg) : fo intSq a = some ⟨a.1 ^ 2, pow_ne_zero 2 a.2⟩ :=
  dif_neg (pow_ne_zero 2 a.2)

/-- `(r, a) ↦ r² a`: the product after squaring the first factor. -/
theorem fn_intSq_smMap_left (r a : Pt intAlg) :
    fn (smMap intSq (𝟙 intAlg) ≫ intMul) (some (r, a)) = r.1 ^ 2 * a.1 := by
  change fn intMul (pair (fo intSq r) (fo (𝟙 intAlg) a)) = _
  rw [fo_intSq, fo_id, pair_some, fn_intMul_some]

/-- `(a, r) ↦ a r²`: the product after squaring the second factor. -/
theorem fn_intSq_smMap_right (a r : Pt intAlg) :
    fn (smMap (𝟙 intAlg) intSq ≫ intMul) (some (a, r)) = a.1 * r.1 ^ 2 := by
  change fn intMul (pair (fo (𝟙 intAlg) a) (fo intSq r)) = _
  rw [fo_intSq, fo_id, pair_some, fn_intMul_some]

/-- `(r, a) ↦ (r²)² a`: the first factor squared twice, then the product. -/
theorem fn_intSq_smMap_left_twice (r a : Pt intAlg) :
    fn (smMap intSq (𝟙 intAlg) ≫ smMap intSq (𝟙 intAlg) ≫ intMul) (some (r, a)) =
      (r.1 ^ 2) ^ 2 * a.1 := by
  change fn (smMap intSq (𝟙 intAlg) ≫ intMul) (pair (fo intSq r) (fo (𝟙 intAlg) a)) = _
  rw [fo_intSq, fo_id, pair_some, fn_intSq_smMap_left]

/-- The squaring map keeps the unit: `1² = 1`. -/
theorem intSq_unit : intUnit ≫ intSq = intUnit :=
  hom_ext' fun x => by
    rcases x with _ | ⟨⟩
    · exact zero_pow two_ne_zero
    · exact one_pow 2

/-- The squaring map is multiplicative: `(ab)² = a² b²`. -/
theorem intSq_mul :
    intMul ≫ intSq = smMap intSq (𝟙 intAlg) ≫ smMap (𝟙 intAlg) intSq ≫ intMul :=
  hom_ext' fun x => by
    rcases x with _ | ⟨a, b⟩
    · rfl
    · change (a.1 * b.1) ^ 2 =
        fn (smMap (𝟙 intAlg) intSq ≫ intMul) (pair (fo intSq a) (fo (𝟙 intAlg) b))
      rw [fo_intSq, fo_id, pair_some, fn_intSq_smMap_right, mul_pow]

/-- The squaring map is central: `a² b = b a²`. -/
theorem intSq_central : smMap intSq (𝟙 intAlg) ≫ intMul =
    (braidIso intAlg intAlg).hom ≫ smMap (𝟙 intAlg) intSq ≫ intMul :=
  hom_ext' fun x => by
    rcases x with _ | ⟨a, b⟩
    · rfl
    · change fn (smMap intSq (𝟙 intAlg) ≫ intMul) (some (a, b)) =
        fn (smMap (𝟙 intAlg) intSq ≫ intMul) (some (b, a))
      rw [fn_intSq_smMap_left, fn_intSq_smMap_right, mul_comm]

/-- The non-base point `-1` of `(ℤ, 0)`. -/
def intNegOne : Pt intAlg := ⟨(-1 : ℤ), by norm_num⟩

/-- **`ℤ` acted on through squares is not the module `ℤ`.** No bijection `g : ℤ → ℤ` of based
sets takes the product to the action `r · a = r² a`: it would satisfy `g r = r² g 1`, so `g (-1)`
and `g 1` would agree. -/
theorem not_isIso_of_comm_sq (g : intAlg ⟶ intAlg)
    (hg : smMap (𝟙 intAlg) g ≫ smMap intSq (𝟙 intAlg) ≫ intMul = intMul ≫ g) : ¬ IsIso g := by
  intro hiso
  have hinj := fn_injective_of_isIso g
  have h1 : fn g (1 : ℤ) ≠ 0 := fun h0 =>
    one_ne_zero (α := ℤ) (hinj (h0.trans (fn_base g).symm))
  have key : ∀ r : Pt intAlg, fn g r.1 = r.1 ^ 2 * fn g (1 : ℤ) := by
    intro r
    have h := congrArg (fun f => fn f (some (r, intOne))) hg
    simp only [fn_comp] at h
    have e : fn (smMap (𝟙 intAlg) g) (some (r, intOne)) = some (r, ⟨fn g (1 : ℤ), h1⟩) := by
      change pair (fo (𝟙 intAlg) r) (ofCar (M := intAlg) (fn g (1 : ℤ))) = _
      rw [fo_id, ofCar_int _ h1, pair_some]
    rw [e] at h
    have h' : fn (smMap intSq (𝟙 intAlg) ≫ intMul) (some (r, ⟨fn g (1 : ℤ), h1⟩)) =
        fn g (fn intMul (some (r, intOne))) := h
    rw [fn_intSq_smMap_left, fn_intMul_some] at h'
    rw [h']
    congr 1
    exact (mul_one r.1).symm
  have h2 := (key intNegOne).trans (key intOne).symm
  exact absurd (hinj h2) (by norm_num [intNegOne, intOne])

end BasedSetModel

end
