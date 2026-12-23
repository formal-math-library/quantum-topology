/-
Vector fields on the charts of a blow-up.
-/
import Canon.Lemmas.StatementNotions.GenusOne.ChartRing
import Mathlib.Algebra.BigOperators.Field
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Vector fields on charts

Lemmas only.  A vector field that keeps the functions on the base and moves homogeneous coordinates
by a matrix of constants, up to a factor, acts on the functions near each point of a chart.

## Main result

* `StatementNotions.GenusOne.exists_derivation_atPrime`
-/

/-- A derivation that keeps a subring restricts to it. -/
theorem Derivation.exists_restrict {k A L : Type*} [CommRing k] [CommRing A] [CommRing L]
    [Algebra k A] [Algebra k L] [Algebra A L] [IsScalarTower k A L] [FaithfulSMul A L]
    (ξ : Derivation k L L) (h : ∀ a : A, ∃ b : A, ξ (algebraMap A L a) = algebraMap A L b) :
    ∃ ξ' : Derivation k A A, ∀ a, algebraMap A L (ξ' a) = ξ (algebraMap A L a) := by
  choose f hf using h
  have hinj := FaithfulSMul.algebraMap_injective A L
  refine ⟨Derivation.mk'
    { toFun := f
      map_add' a b := hinj (by simp only [map_add, ← hf])
      map_smul' c a := hinj ?_ } fun a b => hinj ?_, fun a => (hf a).symm⟩
  · have hs (c : k) (a : A) : algebraMap A L (c • a) = c • algebraMap A L a :=
      _root_.map_smul (IsScalarTower.toAlgHom k A L) c a
    rw [← hf, RingHom.id_apply, hs, hs, map_smul, hf]
  · change algebraMap A L (f (a * b)) = algebraMap A L (a * f b + b * f a)
    rw [← hf, map_mul, leibniz, hf, hf, map_add, map_mul, map_mul, smul_eq_mul, smul_eq_mul]

namespace StatementNotions.GenusOne

variable {R L ι : Type*} [CommRing R] [Field L] [Algebra R L] {x : ι → L} {i : ι}

/-- The functions near a point of a chart are functions at the general point. -/
theorem faithfulSMul_atPrime (P : Ideal (chartRing R x i)) [P.IsPrime] (O : Type*) [CommRing O]
    [Algebra (chartRing R x i) O] [IsLocalization.AtPrime O P] [Algebra O L]
    [IsScalarTower (chartRing R x i) O L] : FaithfulSMul O L :=
  (faithfulSMul_iff_algebraMap_injective O L).2 <|
    IsLocalization.injective_of_map_algebraMap_zero (M := P.primeCompl) O _ fun f hf => by
      rw [← IsScalarTower.algebraMap_apply] at hf
      rw [show f = 0 from Subtype.ext hf, map_zero]

variable {k : Type*} [CommRing k] [Algebra k R] [Algebra k L] [IsScalarTower k R L] [Fintype ι]
  {ξ : Derivation k L L} (hR : ∀ f : R, ∃ f' : R, ξ (algebraMap R L f) = algebraMap R L f')
  {A : Matrix ι ι k} {θ : L} (hx : ∀ j, ξ (x j) = ∑ l, A j l • x l + θ * x j) (hi : x i ≠ 0)

include hR hx hi

/-- A vector field that moves the coordinates by a matrix keeps the functions on a chart. -/
theorem derivation_mem_chartRing {f : L} (hf : f ∈ chartRing R x i) : ξ f ∈ chartRing R x i := by
  have hmem (j : ι) : x j / x i ∈ chartRing R x i := Algebra.subset_adjoin ⟨j, rfl⟩
  have hsum (j : ι) : ∑ l, A j l • (x l / x i) ∈ chartRing R x i := sum_mem fun l _ => by
    rw [← algebraMap_smul R (A j l)]
    exact Subalgebra.smul_mem _ (hmem l) _
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨j, rfl⟩ := hf
    have h : ξ (x j / x i) = ∑ l, A j l • (x l / x i) - x j / x i * ∑ l, A i l • (x l / x i) := by
      have h1 (j : ι) : ∑ l, A j l • (x l / x i) = (∑ l, A j l • x l) / x i := by
        simp only [Finset.sum_div, smul_div_assoc]
      rw [h1, h1, ξ.leibniz_div, hx, hx, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      field_simp
      ring
    exact h ▸ sub_mem (hsum j) (mul_mem (hmem j) (hsum i))
  | algebraMap f =>
    obtain ⟨f', hf'⟩ := hR f
    exact hf' ▸ Subalgebra.algebraMap_mem _ f'
  | add f g _ _ hf hg => exact map_add ξ f g ▸ add_mem hf hg
  | mul f g hf' hg' hf hg =>
    rw [Derivation.leibniz]
    exact add_mem (mul_mem hf' hg) (mul_mem hg' hf)

/-- A vector field that moves the coordinates by a matrix acts on the functions near a point of a
chart. -/
theorem exists_derivation_atPrime (P : Ideal (chartRing R x i)) [P.IsPrime] {O : Type*} [CommRing O]
    [Algebra k O] [Algebra (chartRing R x i) O] [IsLocalization.AtPrime O P] [Algebra O L]
    [IsScalarTower k O L] [IsScalarTower (chartRing R x i) O L] :
    ∃ ξ' : Derivation k O O, ∀ f, algebraMap O L (ξ' f) = ξ (algebraMap O L f) := by
  have hP (f : chartRing R x i) : algebraMap O L (algebraMap _ O f) = f :=
    (IsScalarTower.algebraMap_apply (chartRing R x i) O L f).symm
  have := faithfulSMul_atPrime P O
  have hg (g : P.primeCompl) : (g.1 : L) ≠ 0 := fun h =>
    g.2 ((show g.1 = 0 from Subtype.ext h) ▸ P.zero_mem)
  have h1 (f : chartRing R x i) (g : P.primeCompl) :
      algebraMap O L (IsLocalization.mk' O f g) = f / g.1 := by
    rw [eq_div_iff (hg g), ← hP f, ← hP g, ← map_mul, IsLocalization.mk'_spec]
  refine ξ.exists_restrict fun a => ?_
  obtain ⟨f, g, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl a
  refine ⟨IsLocalization.mk' O (g.1 * ⟨_, derivation_mem_chartRing hR hx hi f.2⟩ -
    f * ⟨_, derivation_mem_chartRing hR hx hi g.1.2⟩) (g * g), ?_⟩
  have := hg g
  rw [h1, h1, ξ.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, eq_div_iff (hg _)]
  push_cast
  field_simp

end StatementNotions.GenusOne
