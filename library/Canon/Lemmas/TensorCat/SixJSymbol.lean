/-
The 6j-symbols of a semisimple monoidal category: the equation that determines them, the symbols
with the unit object among the labels, and the symbol of the semion.
-/
import Canon.TensorCat.SixJSymbol
import Canon.Lemmas.TensorCat.MultiplicityDecomposition
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.Recoupling
import Canon.Lemmas.TensorCat.VecG.Semion
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The 6j-symbols: recoupling equation, unit labels, the semion

`TensorCat.sixJSymbol k C i₁ i₂ i₃ i₄ j l` is the block
`H^j_{i₁i₂} ⊗ H^{i₄}_{j i₃} ⟶ H^{i₄}_{i₁l} ⊗ H^l_{i₂i₃}` of the map that the associator induces
on the multiplicity spaces of `X_{i₄}`.

* `TensorCat.bijective_rightBracketing`, `TensorCat.rightBracketing_associatorOnMultiplicities`:
  in a semisimple locally finite category over an algebraically closed field the composites
  through the simple objects give all morphisms into the triple product, and the map on the
  multiplicity spaces is the associator read through them.
* `TensorCat.comp_whiskerRight_comp_associator_hom_sum`,
  `TensorCat.sixJSymbol_tmul_of_comp_eq`: the equation
  `g ≫ (f ▷ X_{i₃}) ≫ α = ∑_l ∑_r a_r ≫ (X_{i₁} ◁ b_r)` holds for the values of the symbols
  and determines them.
* `TensorCat.sixJSymbol_unit_middle`: the symbol with the unit object in the second place.
* `TensorCat.sixJSymbol_semion`: the symbol of the semion with the unit object in the two upper
  places is `-1`.
-/

namespace TensorCat

universe w v u

open CategoryTheory MonoidalCategory TensorProduct DirectSum

/-! ### The two identifications and the blocks -/

section Formulas

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [DecidableEq (SimpleClass C)]

/-- The first identification sends `f ⊗ g`, in the summand of `j`, to `g ≫ (f ▷ X_{i₃})`. -/
theorem leftBracketing_lof_tmul (i₁ i₂ i₃ i₄ j : SimpleClass C) (f : j.out ⟶ i₁.out ⊗ i₂.out)
    (g : i₄.out ⟶ j.out ⊗ i₃.out) :
    leftBracketing k C i₁ i₂ i₃ i₄ (DirectSum.lof k (SimpleClass C)
      (fun j => fusionSpace k C i₁ i₂ j ⊗[k] fusionSpace k C j i₃ i₄) j (f ⊗ₜ[k] g)) =
      g ≫ f ▷ i₃.out := by
  rw [leftBracketing, DirectSum.toModule_lof]
  rfl

/-- The second identification sends `a ⊗ b`, in the summand of `l`, to `a ≫ (X_{i₁} ◁ b)`. -/
theorem rightBracketing_lof_tmul (i₁ i₂ i₃ i₄ l : SimpleClass C) (a : i₄.out ⟶ i₁.out ⊗ l.out)
    (b : l.out ⟶ i₂.out ⊗ i₃.out) :
    rightBracketing k C i₁ i₂ i₃ i₄ (DirectSum.lof k (SimpleClass C)
      (fun l => fusionSpace k C i₁ l i₄ ⊗[k] fusionSpace k C i₂ i₃ l) l (a ⊗ₜ[k] b)) =
      a ≫ i₁.out ◁ b := by
  rw [rightBracketing, DirectSum.toModule_lof]
  rfl

/-- The default: where the second identification is not bijective, the symbols are zero. -/
theorem sixJSymbol_eq_zero_of_not_bijective (i₁ i₂ i₃ i₄ j l : SimpleClass C)
    (h : ¬ Function.Bijective (rightBracketing k C i₁ i₂ i₃ i₄)) :
    sixJSymbol k C i₁ i₂ i₃ i₄ j l = 0 := by
  rw [sixJSymbol, associatorOnMultiplicities, dif_neg h, LinearMap.zero_comp, LinearMap.comp_zero]

end Formulas

/-! ### Semisimple categories over an algebraically closed field -/

section Semisimple

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsLocallyFinite k C] [IsSemisimple C] [DecidableEq (SimpleClass C)]

/-- The second identification of the source: every morphism from `X_{i₄}` to
`X_{i₁} ⊗ (X_{i₂} ⊗ X_{i₃})` is in a unique way a sum of composites `a ≫ (X_{i₁} ◁ b)` through
the simple objects `X_l`. -/
theorem bijective_rightBracketing (i₁ i₂ i₃ i₄ : SimpleClass C) :
    Function.Bijective (rightBracketing k C i₁ i₂ i₃ i₄) :=
  bijective_of_apply_lof_tmul_comp_whiskerLeft i₄.out i₁.out (i₂.out ⊗ i₃.out) _
    (rightBracketing_lof_tmul k i₁ i₂ i₃ i₄)

/-- Under the two identifications the map `Φ^{i₄}_{i₁i₂i₃}` is the composition with the
associator. -/
theorem rightBracketing_associatorOnMultiplicities (i₁ i₂ i₃ i₄ : SimpleClass C)
    (x : ⨁ j : SimpleClass C, fusionSpace k C i₁ i₂ j ⊗[k] fusionSpace k C j i₃ i₄) :
    rightBracketing k C i₁ i₂ i₃ i₄ (associatorOnMultiplicities k C i₁ i₂ i₃ i₄ x) =
      leftBracketing k C i₁ i₂ i₃ i₄ x ≫ (α_ i₁.out i₂.out i₃.out).hom := by
  rw [associatorOnMultiplicities, dif_pos (bijective_rightBracketing k i₁ i₂ i₃ i₄)]
  exact (LinearEquiv.ofBijective (rightBracketing k C i₁ i₂ i₃ i₄)
    (bijective_rightBracketing k i₁ i₂ i₃ i₄)).apply_symm_apply _

/-- The equation that defines the 6j-symbols: the associator turns the composite
`g ≫ (f ▷ X_{i₃})` through `X_j` into the sum over `l` of the composites through `X_l` given
by the values at `f ⊗ g` of the symbols with indices `j`, `l`. Here `c l` is the linear map
that sends `a ⊗ b` to `a ≫ (X_{i₁} ◁ b)`. -/
theorem comp_whiskerRight_comp_associator_hom (i₁ i₂ i₃ i₄ j : SimpleClass C)
    (c : ∀ l : SimpleClass C, fusionSpace k C i₁ l i₄ ⊗[k] fusionSpace k C i₂ i₃ l →ₗ[k]
      (i₄.out ⟶ i₁.out ⊗ (i₂.out ⊗ i₃.out)))
    (hc : ∀ (l : SimpleClass C) (a : i₄.out ⟶ i₁.out ⊗ l.out) (b : l.out ⟶ i₂.out ⊗ i₃.out),
      c l (a ⊗ₜ[k] b) = a ≫ i₁.out ◁ b)
    (f : j.out ⟶ i₁.out ⊗ i₂.out) (g : i₄.out ⟶ j.out ⊗ i₃.out) :
    g ≫ f ▷ i₃.out ≫ (α_ i₁.out i₂.out i₃.out).hom =
      ∑ᶠ l, c l (sixJSymbol k C i₁ i₂ i₃ i₄ j l (f ⊗ₜ[k] g)) := by
  have hR : ∀ l, rightBracketing k C i₁ i₂ i₃ i₄ ∘ₗ DirectSum.lof k (SimpleClass C)
      (fun l => fusionSpace k C i₁ l i₄ ⊗[k] fusionSpace k C i₂ i₃ l) l = c l := fun l =>
    TensorProduct.ext' fun a b => (rightBracketing_lof_tmul k i₁ i₂ i₃ i₄ l a b).trans
      (hc l a b).symm
  rw [← Category.assoc, ← leftBracketing_lof_tmul k i₁ i₂ i₃ i₄ j f g,
    ← rightBracketing_associatorOnMultiplicities, apply_eq_finsum_lof]
  exact finsum_congr fun l => LinearMap.congr_fun (hR l) _

/-- The same equation in a category with finitely many classes of simple objects, such as a
fusion category, as a finite sum. -/
theorem comp_whiskerRight_comp_associator_hom_sum [Fintype (SimpleClass C)]
    (i₁ i₂ i₃ i₄ j : SimpleClass C)
    (c : ∀ l : SimpleClass C, fusionSpace k C i₁ l i₄ ⊗[k] fusionSpace k C i₂ i₃ l →ₗ[k]
      (i₄.out ⟶ i₁.out ⊗ (i₂.out ⊗ i₃.out)))
    (hc : ∀ (l : SimpleClass C) (a : i₄.out ⟶ i₁.out ⊗ l.out) (b : l.out ⟶ i₂.out ⊗ i₃.out),
      c l (a ⊗ₜ[k] b) = a ≫ i₁.out ◁ b)
    (f : j.out ⟶ i₁.out ⊗ i₂.out) (g : i₄.out ⟶ j.out ⊗ i₃.out) :
    g ≫ f ▷ i₃.out ≫ (α_ i₁.out i₂.out i₃.out).hom =
      ∑ l, c l (sixJSymbol k C i₁ i₂ i₃ i₄ j l (f ⊗ₜ[k] g)) := by
  rw [comp_whiskerRight_comp_associator_hom k i₁ i₂ i₃ i₄ j c hc f g, finsum_eq_sum_of_fintype]

/-- If the associator turns `g ≫ (f ▷ X_{i₃})` into one composite `a ≫ (X_{i₁} ◁ b)` through
`X_l`, then the symbol with indices `j`, `l` sends `f ⊗ g` to `a ⊗ b`, and the symbols with the
other upper indices vanish on `f ⊗ g`. -/
theorem sixJSymbol_tmul_of_comp_eq (i₁ i₂ i₃ i₄ j l : SimpleClass C)
    (f : j.out ⟶ i₁.out ⊗ i₂.out) (g : i₄.out ⟶ j.out ⊗ i₃.out)
    (a : i₄.out ⟶ i₁.out ⊗ l.out) (b : l.out ⟶ i₂.out ⊗ i₃.out)
    (h : g ≫ f ▷ i₃.out ≫ (α_ i₁.out i₂.out i₃.out).hom = a ≫ i₁.out ◁ b) :
    sixJSymbol k C i₁ i₂ i₃ i₄ j l (f ⊗ₜ[k] g) = a ⊗ₜ[k] b ∧
      ∀ l' : SimpleClass C, l' ≠ l → sixJSymbol k C i₁ i₂ i₃ i₄ j l' (f ⊗ₜ[k] g) = 0 := by
  have h2 : associatorOnMultiplicities k C i₁ i₂ i₃ i₄ (DirectSum.lof k (SimpleClass C)
      (fun j => fusionSpace k C i₁ i₂ j ⊗[k] fusionSpace k C j i₃ i₄) j (f ⊗ₜ[k] g)) =
      DirectSum.lof k (SimpleClass C)
        (fun l => fusionSpace k C i₁ l i₄ ⊗[k] fusionSpace k C i₂ i₃ l) l (a ⊗ₜ[k] b) := by
    apply (bijective_rightBracketing k i₁ i₂ i₃ i₄).1
    rw [rightBracketing_associatorOnMultiplicities, leftBracketing_lof_tmul,
      rightBracketing_lof_tmul, Category.assoc, h]
  refine ⟨?_, fun l' hl' => ?_⟩
  · exact (congrArg (fun z => z l) h2).trans (DirectSum.lof_apply k l _)
  · exact (congrArg (fun z => z l') h2).trans (DFinsupp.single_eq_of_ne hl')

/-! ### Symbols with the class of the unit object among the indices -/

/-- Normalisation in the middle, the triangle axiom: the symbol with `i₂ = o` and indices
`j = i₁`, `l = i₃` sends `r_{i₁} ⊗ g` to `g ⊗ u_{i₃}`, where `r_p = ρ_p⁻¹ ≫ (X_p ◁ e)` is the
vector of `H^p_{po}` given by the right unit constraint and `u_p = λ_p⁻¹ ≫ (e ▷ X_p)`. -/
theorem sixJSymbol_unit_middle (o i₁ i₃ i₄ : SimpleClass C) (e : 𝟙_ C ≅ o.out)
    (g : i₄.out ⟶ i₁.out ⊗ i₃.out) :
    sixJSymbol k C i₁ o i₃ i₄ i₁ i₃ (((ρ_ i₁.out).inv ≫ i₁.out ◁ e.hom) ⊗ₜ[k] g) =
      g ⊗ₜ[k] ((λ_ i₃.out).inv ≫ e.hom ▷ i₃.out) :=
  (sixJSymbol_tmul_of_comp_eq k i₁ o i₃ i₄ i₁ i₃ _ g g _
    (middleUnit_comp_associator_hom e.hom g)).1

end Semisimple

/-! ### Graded vector spaces with a 3-cocycle -/

section VecG

open groupCohomology

universe u' v'

variable (k : Type u') [Field k] [IsAlgClosed k] {G : Type v'} [Group G] [Finite G]
  (ω : mulCocycles₃ G kˣ) [DecidableEq (SimpleClass (VecG k ω))]

/-- A value that depends on no choice of vectors: for the class `s` of the one-dimensional
object of degree `x` and a class `o` of the unit object, the symbol with all four lower
indices `s` and both upper indices `o` sends `f ⊗ u` to
`ω(1, 1, x) ω(x, x, x) ω(x, 1, 1) • r ⊗ f`, for every `f : X_o ⟶ X_s ⊗ X_s` and the vectors
`u = λ⁻¹ ≫ (e ▷ X_s)` and `r = ρ⁻¹ ≫ (X_s ◁ e)` given by the unit constraints. -/
theorem sixJSymbol_vecG_self (x : G) (o : SimpleClass (VecG k ω)) (e : 𝟙_ (VecG k ω) ≅ o.out)
    (f : o.out ⟶ (VecG.simpleClassEquiv k ω x).out ⊗ (VecG.simpleClassEquiv k ω x).out) :
    sixJSymbol k (VecG k ω) (VecG.simpleClassEquiv k ω x) (VecG.simpleClassEquiv k ω x)
        (VecG.simpleClassEquiv k ω x) (VecG.simpleClassEquiv k ω x) o o
        (f ⊗ₜ[k] ((λ_ (VecG.simpleClassEquiv k ω x).out).inv ≫
          e.hom ▷ (VecG.simpleClassEquiv k ω x).out)) =
      ((ω.1 1 1 x * ω.1 x x x * ω.1 x 1 1 : kˣ) : k) •
        (((ρ_ (VecG.simpleClassEquiv k ω x).out).inv ≫
          (VecG.simpleClassEquiv k ω x).out ◁ e.hom) ⊗ₜ[k] f) := by
  have h := VecG.leftUnitor_inv_comp_whiskerRight_comp_associator_of_iso_single x
    (VecG.nonempty_out_simpleClassEquiv_iso k ω x).some (e.hom ≫ f)
  rw [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc] at h
  refine ((sixJSymbol_tmul_of_comp_eq k (VecG.simpleClassEquiv k ω x)
    (VecG.simpleClassEquiv k ω x) (VecG.simpleClassEquiv k ω x) (VecG.simpleClassEquiv k ω x)
    o o f _ (((ω.1 1 1 x * ω.1 x x x * ω.1 x 1 1 : kˣ) : k) •
      ((ρ_ (VecG.simpleClassEquiv k ω x).out).inv ≫
        (VecG.simpleClassEquiv k ω x).out ◁ e.hom)) f ?_).1).trans
    (TensorProduct.smul_tmul' _ _ _)
  rw [Category.assoc, h, Linear.smul_comp, Category.assoc]

end VecG

/-! ### The semion -/

section Semion

open VecG groupCohomology

/-- In the semion category, graded vector spaces of the group with two elements whose
associator is `-1` on the triple of generators, the symbol with all four lower indices the
semion `s` and both upper indices the class `1` of the unit object sends `f ⊗ u` to
`-(r ⊗ f)`: the sign is the Frobenius–Schur indicator of the semion. With the trivial
associator the sign would be `+1`. -/
theorem sixJSymbol_semion [DecidableEq SemionClass]
    (e : 𝟙_ (VecG ℂ (mulAbelianCocycles₃.toCocycle semion)) ≅ (semionClass 1).out)
    (f : (semionClass 1).out ⟶ (semionClass genTwo).out ⊗ (semionClass genTwo).out) :
    sixJSymbol ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle semion)) (semionClass genTwo)
        (semionClass genTwo) (semionClass genTwo) (semionClass genTwo) (semionClass 1)
        (semionClass 1)
        (f ⊗ₜ[ℂ] ((λ_ (semionClass genTwo).out).inv ≫ e.hom ▷ (semionClass genTwo).out)) =
      -(((ρ_ (semionClass genTwo).out).inv ≫ (semionClass genTwo).out ◁ e.hom) ⊗ₜ[ℂ] f) := by
  have h := sixJSymbol_vecG_self ℂ (mulAbelianCocycles₃.toCocycle semion) genTwo
    (semionClass 1) e f
  have hc : (mulAbelianCocycles₃.toCocycle semion).1 1 1 genTwo *
      (mulAbelianCocycles₃.toCocycle semion).1 genTwo genTwo genTwo *
      (mulAbelianCocycles₃.toCocycle semion).1 genTwo 1 1 = -1 := by
    simp [mulAbelianCocycles₃.toCocycle_apply, semion, one_ne_genTwo]
  rw [hc, Units.val_neg, Units.val_one, neg_smul, one_smul] at h
  exact h

/-- In the semion category the unit object is the chosen simple object of its class up to
isomorphism, and there is a non-zero morphism from it to the tensor square of the semion. -/
theorem exists_semion_fusion_ne_zero :
    Nonempty (𝟙_ (VecG ℂ (mulAbelianCocycles₃.toCocycle semion)) ≅ (semionClass 1).out) ∧
      ∃ f : (semionClass 1).out ⟶ (semionClass genTwo).out ⊗ (semionClass genTwo).out,
        f ≠ 0 := by
  obtain ⟨φ, hφ0, -⟩ := VecG.exists_fusion_family
    (fun x => (semionClass x).out)
    (fun x => (VecG.nonempty_out_simpleClassEquiv_iso ℂ
      (mulAbelianCocycles₃.toCocycle semion) x).some)
  obtain ⟨e₁⟩ := VecG.nonempty_unit_iso_single (k := ℂ)
    (ω := mulAbelianCocycles₃.toCocycle semion)
  obtain ⟨e₂⟩ := VecG.nonempty_out_simpleClassEquiv_iso ℂ
    (mulAbelianCocycles₃.toCocycle semion) 1
  exact ⟨⟨e₁ ≪≫ e₂.symm⟩, φ genTwo genTwo 1 genTwo_mul_genTwo.symm,
    hφ0 genTwo genTwo 1 genTwo_mul_genTwo.symm⟩

end Semion

end TensorCat
