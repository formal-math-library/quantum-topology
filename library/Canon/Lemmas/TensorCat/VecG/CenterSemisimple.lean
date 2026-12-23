/-
Semisimplicity of the Drinfeld centre of graded vector spaces.
-/
import Canon.Lemmas.DrinfeldCenter.Fusion
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.TensorCat.Basic
import Canon.TensorCat.DrinfeldCenter
import Canon.TensorCat.TC.Cells
import Canon.TensorCat.VecG
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# When is the Drinfeld centre of `Vec_G` semisimple?

Two results on the Drinfeld centre of the category `TensorCat.VecG k ω` of `G`-graded vector
spaces, in opposite directions.

**A non-semisimple object.**  Let `G` be a group, `k` a commutative ring and `χ : G → k`
additive: `χ (g * h) = χ g + χ h`.  On the sum of two copies of the unit object of
`VecG k 1` (trivial associator) the matrices `[[1, χ g], [0, 1]]` define a half-braiding: it
is the exchange of tensor factors followed by `1 + d ⊗ N`, where `d` multiplies a basis vector
of degree `g` by `χ g` and `N` is the nilpotent endomorphism of the plane.  When `k` is a
domain and some `χ g` is invertible, the resulting object of the Drinfeld centre has no
idempotent endomorphisms besides `0` and `1` and is not simple, so it is not a direct sum of
simple objects.  For the cyclic group of order `p` and a field of characteristic `p` the
reduction modulo `p` is such a `χ`, so the centre of `Vec_{ℤ/p}` is not semisimple in
characteristic `p`.

**Semisimplicity.**  Let `G` be a finite group and `k` a field in which the order of `G` is
not zero.  The one-dimensional objects `δ_g` form a split semisimple family with two-sided
duals; the left and right dimensions of `δ_g` are inverse to each other, so the sum of their
products is the order of `G`, and the centre of `VecG k ω` is a fusion category, for every
cocycle `ω`.

* `TensorCat.CenterTwist.twist`: in any monoidal preadditive category, a half-braiding `β` on
  `X` composed with `1 + d ⊗ N` is a half-braiding, for `N` a square-zero endomorphism of `X`
  commuting with `β` and `d` a natural endomorphism of the identity functor with
  `d (U ⊗ U') = d U ⊗ 1 + 1 ⊗ d U'`.
* `TensorCat.simple_of_isSemisimpleObject_of_idempotents`: a semisimple object with non-zero
  identity and no idempotent endomorphisms besides `0` and `1` is simple.
* `TensorCat.VecG.unipotentObj`: the object of the centre described above.
* `TensorCat.VecG.not_isSemisimple_drinfeldCenter`: the centre of `VecG k 1` is not semisimple
  when some `χ g` is invertible.
* `TensorCat.VecG.isFusion_drinfeldCenter`: the centre of `VecG k ω` is a fusion category when
  the order of `G` is not zero in `k`.
* `TensorCat.FinTensorCat.vecG`: for a finite group `G`, the category `VecG k ω` as a finite
  tensor category, an object of the 3-category of finite tensor categories.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace TensorCat

namespace CenterTwist

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C]

/-- The tensor product of morphisms is compatible with negatives in the first variable. -/
theorem neg_tensorHom {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z) : (-f) ⊗ₘ g = -(f ⊗ₘ g) := by
  rw [eq_neg_iff_add_eq_zero, ← MonoidalPreadditive.add_tensor, neg_add_cancel,
    MonoidalPreadditive.zero_tensor]

variable {X : C} (N : X ⟶ X)

/-- For a square-zero endomorphism `N`, the morphisms `1 + a ⊗ N` multiply by adding the
first tensor factors. -/
theorem id_add_comp_id_add (hN : N ≫ N = 0) {U : C} (a b : U ⟶ U) :
    (𝟙 (U ⊗ X) + a ⊗ₘ N) ≫ (𝟙 (U ⊗ X) + b ⊗ₘ N) = 𝟙 (U ⊗ X) + (a + b) ⊗ₘ N := by
  rw [Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add, Category.id_comp,
    Category.id_comp, Category.comp_id, tensorHom_comp_tensorHom, hN,
    MonoidalPreadditive.tensor_zero, add_zero, add_assoc, ← MonoidalPreadditive.add_tensor,
    add_comm b a]

/-- For a square-zero endomorphism `N`, the morphism `1 - a ⊗ N` is a right inverse of
`1 + a ⊗ N`. -/
theorem id_add_comp_id_sub (hN : N ≫ N = 0) {U : C} (a : U ⟶ U) :
    (𝟙 (U ⊗ X) + a ⊗ₘ N) ≫ (𝟙 (U ⊗ X) - a ⊗ₘ N) = 𝟙 (U ⊗ X) := by
  have h := id_add_comp_id_add N hN a (-a)
  rw [add_neg_cancel, MonoidalPreadditive.zero_tensor, add_zero, neg_tensorHom,
    ← sub_eq_add_neg] at h
  exact h

/-- For a square-zero endomorphism `N`, the morphism `1 - a ⊗ N` is a left inverse of
`1 + a ⊗ N`. -/
theorem id_sub_comp_id_add (hN : N ≫ N = 0) {U : C} (a : U ⟶ U) :
    (𝟙 (U ⊗ X) - a ⊗ₘ N) ≫ (𝟙 (U ⊗ X) + a ⊗ₘ N) = 𝟙 (U ⊗ X) := by
  have h := id_add_comp_id_add N hN (-a) a
  rw [neg_add_cancel, MonoidalPreadditive.zero_tensor, add_zero, neg_tensorHom,
    ← sub_eq_add_neg] at h
  exact h

/-- A half-braiding `b` on `X` twisted by a square-zero endomorphism `N` of `X` that commutes
with `b` and by a derivation `d` of the identity functor (a natural family of endomorphisms
with `d (U ⊗ U') = d U ⊗ 1 + 1 ⊗ d U'`): the isomorphisms `X ⊗ U ≅ U ⊗ X` of `b` followed
by `1 + d U ⊗ N`. -/
def twist (b : HalfBraiding X) (d : ∀ U : C, U ⟶ U) (hN : N ≫ N = 0)
    (hNb : ∀ U : C, N ▷ U ≫ (b.β U).hom = (b.β U).hom ≫ U ◁ N)
    (hnat : ∀ {U U' : C} (f : U ⟶ U'), f ≫ d U' = d U ≫ f)
    (hder : ∀ U U' : C, d (U ⊗ U') = d U ▷ U' + U ◁ d U') : HalfBraiding X where
  β U :=
    { hom := (b.β U).hom ≫ (𝟙 (U ⊗ X) + d U ⊗ₘ N)
      inv := (𝟙 (U ⊗ X) - d U ⊗ₘ N) ≫ (b.β U).inv
      hom_inv_id := by
        rw [Category.assoc, ← Category.assoc (𝟙 (U ⊗ X) + d U ⊗ₘ N),
          id_add_comp_id_sub N hN, Category.id_comp, Iso.hom_inv_id]
      inv_hom_id := by
        rw [Category.assoc, Iso.inv_hom_id_assoc, id_sub_comp_id_add N hN] }
  monoidal U U' := by
    dsimp only
    have h1 : (𝟙 (U ⊗ X) + d U ⊗ₘ N) ▷ U' ≫ (α_ U X U').hom ≫ U ◁ (b.β U').hom ≫
        (α_ U U' X).inv =
        (α_ U X U').hom ≫ U ◁ (b.β U').hom ≫ (α_ U U' X).inv ≫
          (𝟙 ((U ⊗ U') ⊗ X) + (d U ▷ U') ⊗ₘ N) := by
      have e : (d U ⊗ₘ N) ▷ U' ≫ (α_ U X U').hom ≫ U ◁ (b.β U').hom ≫ (α_ U U' X).inv =
          (α_ U X U').hom ≫ U ◁ (b.β U').hom ≫ (α_ U U' X).inv ≫ ((d U ▷ U') ⊗ₘ N) := by
        rw [← tensorHom_id, associator_naturality_assoc, ← id_tensorHom,
          ← Category.assoc (d U ⊗ₘ N ⊗ₘ 𝟙 U'), tensorHom_comp_tensorHom, tensorHom_id, hNb U',
          Category.comp_id, ← Category.id_comp (d U), ← tensorHom_comp_tensorHom,
          Category.assoc, ← id_tensorHom, associator_inv_naturality, tensorHom_id,
          Category.id_comp]
      rw [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, id_whiskerRight,
        Category.id_comp, e, Preadditive.comp_add, Preadditive.comp_add, Preadditive.comp_add,
        Category.comp_id]
    have h2 : U ◁ (𝟙 (U' ⊗ X) + d U' ⊗ₘ N) ≫ (α_ U U' X).inv =
        (α_ U U' X).inv ≫ (𝟙 ((U ⊗ U') ⊗ X) + (U ◁ d U') ⊗ₘ N) := by
      rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add,
        MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id, ← id_tensorHom,
        associator_inv_naturality, id_tensorHom]
    rw [b.monoidal, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]
    rw [h2, reassoc_of% h1, id_add_comp_id_add N hN, hder]
  naturality {U U'} f := by
    dsimp only
    have key : f ▷ X ≫ (𝟙 (U' ⊗ X) + d U' ⊗ₘ N) = (𝟙 (U ⊗ X) + d U ⊗ₘ N) ≫ f ▷ X := by
      rw [Preadditive.comp_add, Preadditive.add_comp, Category.comp_id, Category.id_comp,
        ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hnat f,
        Category.comp_id, Category.id_comp]
    rw [b.naturality_assoc, key, Category.assoc]

end CenterTwist

open CategoryTheory.Limits in
/-- A semisimple object with non-zero identity whose only idempotent endomorphisms are zero and
the identity is simple: a simple direct summand gives a non-zero idempotent, which must be the
identity. -/
theorem simple_of_isSemisimpleObject_of_idempotents {D : Type u} [Category.{v} D]
    [Preadditive D] {Z : D} (hZ : IsSemisimpleObject Z) (h1 : 𝟙 Z ≠ 0)
    (hidem : ∀ e : Z ⟶ Z, e ≫ e = e → e = 0 ∨ e = 𝟙 Z) : Simple Z := by
  obtain ⟨S, hS, i, p, hip⟩ :=
    hZ.exists_simple_retract fun h0 => h1 ((IsZero.iff_id_eq_zero Z).mp h0)
  rcases hidem (p ≫ i) (by rw [Category.assoc, reassoc_of% hip]) with h0 | h
  · have h2 : 𝟙 S = 0 := by
      calc 𝟙 S = i ≫ (p ≫ i) ≫ p := by simp [hip]
        _ = 0 := by rw [h0, zero_comp, comp_zero]
    exact absurd h2 (id_nonzero S)
  · exact Simple.of_iso (Y := S) ⟨p, i, h, hip⟩

namespace VecG

variable {k : Type u} [CommRing k] {G : Type v} [Group G]

/-! ### Trivially graded objects and the exchange of factors -/

/-- The object of `VecG k 1` with basis `ι`, all of whose basis vectors have degree `1`: a
direct sum of copies of the unit object. -/
abbrev trivObj (k : Type u) [CommRing k] (G : Type v) [Group G] (ι : Type) [Fintype ι]
    [DecidableEq ι] : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ) :=
  Obj.of k 1 ι fun _ => 1

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem degPreserving_prodComm_trivObj (U : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) :
    Obj.DegPreserving (trivObj k G ι ⊗ U) (U ⊗ trivObj k G ι) (Equiv.prodComm ι U.ι) :=
  fun p => (mul_one (U.deg p.2)).trans (one_mul (U.deg p.2)).symm

/-- The exchange of a trivially graded object with any object: the basis vector `(i, u)` goes
to `(u, i)`. -/
def trivSwap (ι : Type) [Fintype ι] [DecidableEq ι]
    (U : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) :
    trivObj k G ι ⊗ U ≅ U ⊗ trivObj k G ι :=
  monoIso (Equiv.prodComm ι U.ι) (degPreserving_prodComm_trivObj U) (fun _ => 1)

theorem mat_trivSwap_hom_comp (U : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))
    {W : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)} (f : U ⊗ trivObj k G ι ⟶ W)
    (p : ι × U.ι) (w : W.ι) :
    mat ((trivSwap ι U).hom ≫ f) p w = mat f (p.2, p.1) w := by
  rw [trivSwap, monoIso_hom, mat_mono_comp]
  simp
  rfl

theorem mat_comp_trivSwap_hom (U : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))
    {W : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)} (f : W ⟶ trivObj k G ι ⊗ U)
    (w : W.ι) (q : U.ι × ι) :
    mat (f ≫ (trivSwap ι U).hom) w q = mat f w (q.2, q.1) := by
  rw [trivSwap, monoIso_hom, mat_comp_mono]
  simp
  rfl

/-- The exchange is natural in the trivially graded object. -/
@[reassoc]
theorem trivSwap_natural_left (h : trivObj k G ι ⟶ trivObj k G κ)
    (U : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) :
    h ▷ U ≫ (trivSwap κ U).hom = (trivSwap ι U).hom ≫ U ◁ h := by
  apply hom_ext
  rintro ⟨i, u⟩ ⟨u', j⟩
  rw [mat_comp_trivSwap_hom, mat_trivSwap_hom_comp, mat_whiskerRight, mat_whiskerLeft]

/-- The exchange is natural in the other object. -/
theorem trivSwap_natural_right {U U' : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)}
    (f : U ⟶ U') :
    trivObj k G ι ◁ f ≫ (trivSwap ι U').hom = (trivSwap ι U).hom ≫ f ▷ trivObj k G ι := by
  apply hom_ext
  rintro ⟨i, u⟩ ⟨u', j⟩
  rw [mat_comp_trivSwap_hom, mat_trivSwap_hom_comp, mat_whiskerRight, mat_whiskerLeft]

/-- The exchange with a tensor product is the composite of the exchanges with the factors. -/
theorem trivSwap_tensor (U U' : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) :
    (trivSwap ι (U ⊗ U')).hom =
      (α_ (trivObj k G ι) U U').inv ≫ (trivSwap ι U).hom ▷ U' ≫
        (α_ U (trivObj k G ι) U').hom ≫ U ◁ (trivSwap ι U').hom ≫
          (α_ U U' (trivObj k G ι)).inv := by
  simp only [trivSwap, monoIso_hom, associator_hom_eq, associator_inv_eq]
  rw [mono_whiskerRight, whiskerLeft_mono, mono_comp_mono, mono_comp_mono, mono_comp_mono,
    mono_comp_mono]
  exact mono_congr (fun _ => rfl) (fun _ => by simp)

/-- The half-braiding of a trivially graded object given by the exchange of factors. -/
def trivHalfBraiding (k : Type u) [CommRing k] (G : Type v) [Group G] (ι : Type) [Fintype ι]
    [DecidableEq ι] : HalfBraiding (trivObj k G ι) where
  β U := trivSwap ι U
  monoidal U U' := trivSwap_tensor U U'
  naturality f := trivSwap_natural_right f

/-! ### The degree derivation -/

section Derivation

variable (χ : G → k)

/-- The endomorphism of an object that multiplies each basis vector of degree `g` by `χ g`. -/
def degreeHom (U : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) : U ⟶ U :=
  mono (Equiv.refl U.ι) (Obj.DegPreserving.refl U) (fun u => χ (U.deg u))

theorem mat_degreeHom (U : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) (i j : U.ι) :
    mat (degreeHom χ U) i j = if i = j then χ (U.deg i) else 0 := rfl

theorem mat_degreeHom_tensor (U U' : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))
    (p q : U.ι × U'.ι) :
    mat (degreeHom χ (U ⊗ U')) p q = if p = q then χ (U.deg p.1 * U'.deg p.2) else 0 := rfl

/-- The degree endomorphisms commute with all morphisms. -/
theorem degreeHom_natural {U U' : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)}
    (f : U ⟶ U') : f ≫ degreeHom χ U' = degreeHom χ U ≫ f := by
  apply hom_ext
  intro i l
  rw [degreeHom, degreeHom, mat_comp_mono, mat_mono_comp]
  simp only [Equiv.refl_symm, Equiv.refl_apply]
  by_cases h : U.deg i = U'.deg l
  · rw [h, mul_comm]
  · rw [mat_eq_zero f h, zero_mul, mul_zero]

/-- For an additive `χ` the degree endomorphism of a tensor product is the sum of the degree
endomorphisms of the factors. -/
theorem degreeHom_tensor (hχ : ∀ g h, χ (g * h) = χ g + χ h)
    (U U' : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) :
    degreeHom χ (U ⊗ U') = degreeHom χ U ▷ U' + U ◁ degreeHom χ U' := by
  apply hom_ext
  rintro ⟨u, u'⟩ ⟨v, v'⟩
  rw [mat_degreeHom_tensor, mat_add, Matrix.add_apply, mat_whiskerRight, mat_whiskerLeft,
    mat_degreeHom, mat_degreeHom, hχ]
  by_cases h1 : u = v <;> by_cases h2 : u' = v' <;> simp [h1, h2]

end Derivation

/-! ### The nilpotent endomorphism of the plane -/

/-- The endomorphism of the trivially graded plane with matrix `[[0, 1], [0, 0]]`. -/
def nilpotentHom (k : Type u) [CommRing k] (G : Type v) [Group G] :
    trivObj k G (Fin 2) ⟶ trivObj k G (Fin 2) :=
  ofMat !![0, 1; 0, 0] (fun _ _ h => absurd rfl h)

theorem mat_nilpotentHom : mat (nilpotentHom k G) = !![0, 1; 0, 0] := rfl

/-- The matrix `[[0, 1], [0, 0]]` has square zero. -/
theorem nilpotentMatrix_mul_self :
    (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k) * !![0, 1; 0, 0] = 0 := by
  rw [Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- A `2 × 2` matrix that commutes with `[[0, 1], [0, 0]]` is upper triangular with equal
diagonal entries. -/
theorem matrix_of_mul_nilpotentMatrix (M : Matrix (Fin 2) (Fin 2) k)
    (hc : M * !![0, 1; 0, 0] = !![0, 1; 0, 0] * M) : M 1 0 = 0 ∧ M 1 1 = M 0 0 := by
  have e01 := congrFun (congrFun hc 0) 1
  have e11 := congrFun (congrFun hc 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e01 e11
  exact ⟨e11, e01.symm⟩

/-- Over a domain, an idempotent `2 × 2` matrix that commutes with `[[0, 1], [0, 0]]` is zero
or the identity. -/
theorem matrix_eq_zero_or_eq_one_of_idempotent [IsDomain k] (M : Matrix (Fin 2) (Fin 2) k)
    (hc : M * !![0, 1; 0, 0] = !![0, 1; 0, 0] * M) (hi : M * M = M) : M = 0 ∨ M = 1 := by
  obtain ⟨h10, h11⟩ := matrix_of_mul_nilpotentMatrix M hc
  have e00 := congrFun (congrFun hi 0) 0
  have e01 := congrFun (congrFun hi 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, h10, h11, mul_zero, add_zero] at e00 e01
  have ha : M 0 0 = 0 ∨ M 0 0 = 1 := by
    have h0 : M 0 0 * (M 0 0 - 1) = 0 := by linear_combination e00
    rcases mul_eq_zero.mp h0 with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h0)
  rcases ha with ha | ha
  · left
    rw [ha] at e01 h11
    have hb : M 0 1 = 0 := by linear_combination -e01
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hb, h10, h11]
  · right
    rw [ha] at e01 h11
    have hb : M 0 1 = 0 := by linear_combination e01
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hb, h10, h11]

theorem nilpotentHom_comp_self : nilpotentHom k G ≫ nilpotentHom k G = 0 :=
  mat_injective nilpotentMatrix_mul_self

theorem nilpotentHom_ne_zero [Nontrivial k] : nilpotentHom k G ≠ 0 := by
  intro h
  have e : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k) 0 1 = 0 :=
    congrFun (congrFun (congrArg mat h) 0) 1
  simp at e

/-- Over a domain, an idempotent endomorphism of the plane that commutes with the nilpotent
endomorphism is zero or the identity. -/
theorem eq_zero_or_eq_id_of_idempotent [IsDomain k]
    (h : trivObj k G (Fin 2) ⟶ trivObj k G (Fin 2))
    (hc : h ≫ nilpotentHom k G = nilpotentHom k G ≫ h) (hi : h ≫ h = h) :
    h = 0 ∨ h = 𝟙 (trivObj k G (Fin 2)) := by
  rcases matrix_eq_zero_or_eq_one_of_idempotent (mat h) (congrArg mat hc) (congrArg mat hi)
    with h0 | h1
  · exact Or.inl (mat_injective h0)
  · exact Or.inr (mat_injective h1)

/-! ### The invariant line -/

/-- The inclusion of the second basis vector into the trivially graded plane. -/
def lineIncl (k : Type u) [CommRing k] (G : Type v) [Group G] :
    trivObj k G (Fin 1) ⟶ trivObj k G (Fin 2) :=
  ofMat (Matrix.of fun _ j => if j = 1 then 1 else 0) (fun _ _ h => absurd rfl h)

theorem mat_lineIncl (i : Fin 1) (j : Fin 2) :
    mat (lineIncl k G) i j = if j = 1 then 1 else 0 := rfl

/-- The coordinate of the trivially graded plane along the second basis vector. -/
def lineProj (k : Type u) [CommRing k] (G : Type v) [Group G] :
    trivObj k G (Fin 2) ⟶ trivObj k G (Fin 1) :=
  ofMat (Matrix.of fun i _ => if i = 1 then 1 else 0) (fun _ _ h => absurd rfl h)

theorem mat_lineProj (i : Fin 2) (j : Fin 1) :
    mat (lineProj k G) i j = if i = 1 then 1 else 0 := rfl

theorem lineIncl_comp_lineProj : lineIncl k G ≫ lineProj k G = 𝟙 (trivObj k G (Fin 1)) := by
  apply hom_ext
  intro i j
  rw [mat_comp_apply, Fin.sum_univ_two, mat_lineIncl, mat_lineIncl, mat_lineProj,
    mat_lineProj, mat_id, Subsingleton.elim i j]
  simp

theorem lineIncl_comp_nilpotentHom : lineIncl k G ≫ nilpotentHom k G = 0 := by
  apply hom_ext
  intro i j
  rw [mat_comp_apply, Fin.sum_univ_two, mat_nilpotentHom, mat_lineIncl, mat_lineIncl, mat_zero]
  fin_cases j <;> simp

/-! ### The unipotent half-braiding and its object of the centre -/

section Unipotent

variable (χ : G → k) (hχ : ∀ g h, χ (g * h) = χ g + χ h)

/-- The half-braiding of the trivially graded plane attached to an additive `χ : G → k`: the
exchange of factors followed by `1 + d ⊗ N`; on the basis vectors over a basis vector of
degree `g` of the other object it is the matrix `[[1, χ g], [0, 1]]`. -/
def unipotentHalfBraiding : HalfBraiding (trivObj k G (Fin 2)) :=
  CenterTwist.twist (nilpotentHom k G) (trivHalfBraiding k G (Fin 2)) (degreeHom χ)
    nilpotentHom_comp_self (fun U => trivSwap_natural_left (nilpotentHom k G) U)
    (fun f => degreeHom_natural χ f) (degreeHom_tensor χ hχ)

theorem unipotentHalfBraiding_hom (U : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) :
    ((unipotentHalfBraiding χ hχ).β U).hom =
      (trivSwap (Fin 2) U).hom ≫
        (𝟙 (U ⊗ trivObj k G (Fin 2)) + degreeHom χ U ⊗ₘ nilpotentHom k G) := rfl

/-- When some `χ g₀` is invertible, an endomorphism of the plane that commutes with the
unipotent half-braiding commutes with the nilpotent endomorphism. -/
theorem comp_nilpotentHom_of_central {g₀ : G} (hg₀ : IsUnit (χ g₀))
    (h : trivObj k G (Fin 2) ⟶ trivObj k G (Fin 2))
    (hc : ∀ U, h ▷ U ≫ ((unipotentHalfBraiding χ hχ).β U).hom =
      ((unipotentHalfBraiding χ hχ).β U).hom ≫ U ◁ h) :
    h ≫ nilpotentHom k G = nilpotentHom k G ≫ h := by
  have e := hc (single k 1 g₀)
  rw [unipotentHalfBraiding_hom, trivSwap_natural_left_assoc, Category.assoc, cancel_epi,
    Preadditive.comp_add, Preadditive.add_comp, Category.comp_id, Category.id_comp,
    add_right_inj, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    Category.id_comp, Category.comp_id] at e
  apply hom_ext
  intro i j
  have e' : mat (degreeHom χ (single k 1 g₀) ⊗ₘ (h ≫ nilpotentHom k G)) (PUnit.unit, i)
        (PUnit.unit, j) =
      mat (degreeHom χ (single k 1 g₀) ⊗ₘ (nilpotentHom k G ≫ h)) (PUnit.unit, i)
        (PUnit.unit, j) := by
    rw [e]
  rw [mat_tensorHom, mat_tensorHom, mat_degreeHom, if_pos rfl] at e'
  exact hg₀.mul_left_cancel e'

/-- The object of the Drinfeld centre of `VecG k 1` attached to an additive `χ : G → k`: the
trivially graded plane with its unipotent half-braiding. -/
def unipotentObj : DrinfeldCenter (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) :=
  DrinfeldCenter.mk (trivObj k G (Fin 2)) (unipotentHalfBraiding χ hχ)

/-- Over a domain, when some `χ g₀` is invertible, the only idempotent endomorphisms of the
unipotent object of the centre are zero and the identity. -/
theorem unipotentObj_idempotent [IsDomain k] {g₀ : G} (hg₀ : IsUnit (χ g₀))
    (f : unipotentObj χ hχ ⟶ unipotentObj χ hχ) (hf : f ≫ f = f) :
    f = 0 ∨ f = 𝟙 (unipotentObj χ hχ) := by
  have hc := comp_nilpotentHom_of_central χ hχ hg₀ ((DrinfeldCenter.forget _).map f)
    (fun U => DrinfeldCenter.halfBraiding_comm f U)
  have hi : (DrinfeldCenter.forget _).map f ≫ (DrinfeldCenter.forget _).map f =
      (DrinfeldCenter.forget _).map f := by
    rw [← Functor.map_comp, hf]
  rcases eq_zero_or_eq_id_of_idempotent _ hc hi with h0 | h1
  · left
    exact DrinfeldCenter.hom_ext (f := f) (g := 0)
      (h0.trans (DrinfeldCenter.forget_map_zero (unipotentObj χ hχ) (unipotentObj χ hχ)).symm)
  · right
    exact DrinfeldCenter.hom_ext (f := f) (g := 𝟙 (unipotentObj χ hχ)) h1

theorem id_unipotentObj_ne_zero [Nontrivial k] : 𝟙 (unipotentObj χ hχ) ≠ 0 := by
  intro h
  have e : 𝟙 (trivObj k G (Fin 2)) = 0 := (congrArg
    (fun t => (DrinfeldCenter.forget (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))).map t)
    h).trans (DrinfeldCenter.forget_map_zero _ _)
  have e' := congrFun (congrFun (congrArg mat e) 0) 0
  rw [mat_id, Matrix.one_apply_eq, mat_zero] at e'
  exact one_ne_zero e'

/-- The trivially graded line with the exchange of factors as half-braiding, an object of the
Drinfeld centre isomorphic to its unit object. -/
def lineObj (k : Type u) [CommRing k] (G : Type v) [Group G] :
    DrinfeldCenter (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) :=
  DrinfeldCenter.mk (trivObj k G (Fin 1)) (trivHalfBraiding k G (Fin 1))

/-- The inclusion of the invariant line into the unipotent object, a morphism of the Drinfeld
centre. -/
def lineHom : lineObj k G ⟶ unipotentObj χ hχ :=
  DrinfeldCenter.homMk (lineIncl k G) (fun U => by
    show lineIncl k G ▷ U ≫ (trivSwap (Fin 2) U).hom ≫
        (𝟙 (U ⊗ trivObj k G (Fin 2)) + degreeHom χ U ⊗ₘ nilpotentHom k G) =
      (trivSwap (Fin 1) U).hom ≫ U ◁ lineIncl k G
    rw [trivSwap_natural_left_assoc, Preadditive.comp_add, Category.comp_id, ← id_tensorHom,
      tensorHom_comp_tensorHom, lineIncl_comp_nilpotentHom, MonoidalPreadditive.tensor_zero,
      add_zero, id_tensorHom])

/-- The unipotent object of the centre is not simple: the invariant line is a non-zero proper
subobject. -/
theorem not_simple_unipotentObj [Nontrivial k] : ¬ Simple (unipotentObj χ hχ) := by
  intro hS
  have hmono : Mono (lineHom χ hχ) := by
    apply (DrinfeldCenter.forget
      (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))).mono_of_mono_map
    show Mono (lineIncl k G)
    have hs : IsSplitMono (lineIncl k G) :=
      IsSplitMono.mk' ⟨lineProj k G, lineIncl_comp_lineProj⟩
    infer_instance
  have hne : lineHom χ hχ ≠ 0 := by
    intro h
    have e : lineIncl k G = 0 := (congrArg
      (fun t => (DrinfeldCenter.forget (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))).map t)
      h).trans (DrinfeldCenter.forget_map_zero _ _)
    have e' := congrFun (congrFun (congrArg mat e) 0) 1
    rw [mat_lineIncl, if_pos rfl, mat_zero] at e'
    exact one_ne_zero e'
  have hiso : IsIso (lineHom χ hχ) := (Simple.mono_isIso_iff_nonzero (lineHom χ hχ)).mpr hne
  have hiso' : IsIso (lineIncl k G) := inferInstanceAs (IsIso
    ((DrinfeldCenter.forget (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))).map
      (lineHom χ hχ)))
  exact nilpotentHom_ne_zero
    ((cancel_epi (lineIncl k G)).mp (by rw [lineIncl_comp_nilpotentHom, Limits.comp_zero]))

/-- Over a domain, when some `χ g₀` is invertible, the unipotent object of the centre is not a
direct sum of simple objects. -/
theorem not_isSemisimpleObject_unipotentObj [IsDomain k] {g₀ : G} (hg₀ : IsUnit (χ g₀)) :
    ¬ IsSemisimpleObject (unipotentObj χ hχ) := fun hss =>
  not_simple_unipotentObj χ hχ (simple_of_isSemisimpleObject_of_idempotents hss
    (id_unipotentObj_ne_zero χ hχ) (unipotentObj_idempotent χ hχ hg₀))

include hχ in
/-- Over a domain `k`, if an additive map `χ : G → k` takes an invertible value, the Drinfeld
centre of the category of `G`-graded vector spaces with trivial associator is not
semisimple. -/
theorem not_isSemisimple_drinfeldCenter [IsDomain k] {g₀ : G} (hg₀ : IsUnit (χ g₀)) :
    ¬ IsSemisimple (DrinfeldCenter (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))) :=
  fun h => not_isSemisimpleObject_unipotentObj χ hχ hg₀ (h.isSemisimpleObject _)

end Unipotent

/-! ### Semisimplicity of the centre when the order of the group is invertible -/

section Fusion

open CategoryTheory.Limits

variable {k : Type u} [Field k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- There are no non-zero morphisms between one-dimensional objects of distinct degrees. -/
theorem homOrthogonal_single : HomOrthogonal (fun g : G => single k ω g) := by
  intro g h hgh
  exact ⟨fun f f' => (single_hom_eq_zero hgh f).trans (single_hom_eq_zero hgh f').symm⟩

/-- Every object is the direct sum of the one-dimensional objects of the degrees of its basis
vectors, as a decomposition over the family `δ_g`. -/
noncomputable def decompositionSingle (X : VecG k ω) :
    CategoryTheory.Semisimple.Decomposition (fun g : G => single k ω g) X where
  n := Fintype.card X.ι
  idx j := X.deg ((Fintype.equivFin X.ι).symm j)
  ι j := incl X ((Fintype.equivFin X.ι).symm j)
  π j := proj X ((Fintype.equivFin X.ι).symm j)
  ι_π j := incl_proj X _
  ι_π_ne j j' h := incl_proj_of_ne X (fun e => h ((Fintype.equivFin X.ι).symm.injective e))
  total := by
    rw [← proj_incl_total X]
    exact Fintype.sum_equiv (Fintype.equivFin X.ι).symm _ _ (fun _ => rfl)

/-- The one-dimensional objects `δ_g` form a split semisimple family. -/
theorem isSplitSemisimple_single :
    CenterInduction.IsSplitSemisimple k (fun g : G => single k ω g) where
  orth := homOrthogonal_single
  scalar _ f := ⟨_, single_hom_eq_smul_id f⟩
  decomp Z := ⟨decompositionSingle Z⟩

/-- The left trace of the identity of `δ_g`, for the two dualities of the rigid structure. -/
theorem leftTrace_single (g : G) :
    @Pivotal.leftTrace _ _ _ (single k ω g) (dual (single k ω g)) (instExactPairing _)
        (exactPairingLeft _) (𝟙 _) =
      (evScalar ω g : k) • 𝟙 (𝟙_ (VecG k ω)) := by
  change coevL (single k ω g) ≫ dual (single k ω g) ◁ 𝟙 (single k ω g) ≫ ev (single k ω g) = _
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]
  apply hom_ext
  intro i j
  cases i
  cases j
  rw [mat_comp_apply]
  change ∑ p : PUnit × PUnit, mat (coevL (single k ω g)) PUnit.unit p *
    mat (ev (single k ω g)) p PUnit.unit = _
  rw [Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton, Finset.sum_singleton,
    mat_coevL, mat_ev, if_pos rfl, if_pos rfl, one_mul]
  exact (mat_smul_id_single (ω := ω) 1 _).symm

/-- The right trace of the identity of `δ_g`, for the two dualities of the rigid structure. -/
theorem rightTrace_single (g : G) :
    @Pivotal.rightTrace _ _ _ (single k ω g) (dual (single k ω g)) (instExactPairing _)
        (exactPairingLeft _) (𝟙 _) =
      (evLScalar ω g : k) • 𝟙 (𝟙_ (VecG k ω)) := by
  change coev (single k ω g) ≫ 𝟙 (single k ω g) ▷ dual (single k ω g) ≫ evL (single k ω g) = _
  rw [MonoidalCategory.id_whiskerRight, Category.id_comp]
  apply hom_ext
  intro i j
  cases i
  cases j
  rw [mat_comp_apply]
  change ∑ p : PUnit × PUnit, mat (coev (single k ω g)) PUnit.unit p *
    mat (evL (single k ω g)) p PUnit.unit = _
  rw [Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton, Finset.sum_singleton,
    mat_coev, mat_evL, if_pos rfl, if_pos rfl, one_mul]
  exact (mat_smul_id_single (ω := ω) 1 _).symm

/-- The left and the right dimension of `δ_g` are inverse to each other. -/
theorem evScalar_mul_evLScalar (g : G) : evScalar ω g * evLScalar ω g = 1 := by
  have h := inv_mul_evLScalar (ω := ω) g
  have e : evScalar ω g * evLScalar ω g =
      ((ω.1 1 1 g)⁻¹ * (ω.1 g 1 1)⁻¹) * ((ω.1 g g⁻¹ g)⁻¹ * evLScalar ω g) := by
    unfold evScalar
    ac_rfl
  rw [e, h, mul_assoc, inv_mul_cancel_left, inv_mul_cancel]

/-- Idempotents split in `Vec_G^ω` for a finite group `G`. -/
theorem isIdempotentComplete [Finite G] : IsIdempotentComplete (VecG k ω) := by
  obtain ⟨a, -⟩ := (isFusion (k := k) (ω := ω)).abelian
  infer_instance

/-- For a finite group `G` whose order is not zero in the field `k`, the Drinfeld centre of
`Vec_G^ω` is a fusion category, for every 3-cocycle `ω`. -/
theorem isFusion_drinfeldCenter [Fintype G] (hG : (Fintype.card G : k) ≠ 0) :
    IsFusion k (DrinfeldCenter (VecG k ω)) := by
  have hIC : IsIdempotentComplete (VecG k ω) := isIdempotentComplete
  let X : G → VecG k ω := fun g => single k ω g
  let X' : G → VecG k ω := fun g => dual (single k ω g)
  let e1 : ∀ g, ExactPairing (X g) (X' g) := fun g => instExactPairing _
  let e2 : ∀ g, ExactPairing (X' g) (X g) := fun g => exactPairingLeft _
  refine DrinfeldCenter.isFusion_of_dim_ne_zero (X := X) X' isSplitSemisimple_single
    (fun g => id_single_ne_zero g) ⟨1, ⟨Iso.refl _⟩⟩ (fun g => (evScalar ω g : k))
    (fun g => (evLScalar ω g : k)) (fun g => leftTrace_single g) (fun g => rightTrace_single g)
    ?_ (fun A B => finite_hom A B) unit_end
  have h1 : ∀ g : G, (evScalar ω g : k) * (evLScalar ω g : k) = 1 := fun g => by
    rw [← Units.val_mul, evScalar_mul_evLScalar, Units.val_one]
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact hG

end Fusion

end VecG

/-- The vector spaces graded by a finite group `G` over a field `k`, with associator twisted
by a 3-cocycle `ω`, as a finite tensor category: they form a fusion category, and the tensor
product of a rigid category is right exact in each variable. -/
noncomputable def FinTensorCat.vecG (k : Type u) [Field k] {G : Type v} [Group G] [Finite G]
    (ω : groupCohomology.mulCocycles₃ G kˣ) : FinTensorCat.{u, u, max 1 v} k where
  carrier := VecG k ω
  isFiniteAbelian := inferInstance
  tensor_bilinear :=
    isRightExactBilinear_curriedTensor_of_rigid k _ (VecG.isFusion (k := k) (ω := ω)).rigid
  rigid := (VecG.isFusion (k := k) (ω := ω)).rigid

end TensorCat
