import Canon.Lemmas.Pivotal.Haar
import Canon.Lemmas.Semisimple.SplitDimension

/-!
# The sliding lemma over a family of split simple objects

This file restates the results of `Canon.Lemmas.Pivotal.Haar` with hypotheses on the family
`s : ι → C` alone, in the vocabulary of `Canon.Lemmas.Semisimple.Completeness`: the family is
Hom-orthogonal, its members are non-zero with scalar endomorphisms, one of them is isomorphic
to the unit object, and the objects that occur (the duals `s' i`, the products `s' i ⊗ s i`,
`U ⊗ s j` and `s' i ⊗ U`) are finite direct sums of members
(`CategoryTheory.Semisimple.Decomposition`). The facts about the dual family and the
non-vanishing of the dimensions that the sliding lemma uses are derived here. The family need
not exhaust the simple objects of `C`: it may consist of the simple objects of a subcategory
closed under tensor products and duals, with `U` in that subcategory.

## Main results

* `Pivotal.dim_ne_zero_of_decomposition`: the left dimensions of the members are non-zero.
* `Pivotal.sum_rightPartialTrace_natural_of_decomposition`: the sliding lemma.
* `Pivotal.sum_encircle_whiskerRight_comp_monodromy_of_decomposition`: the killing identity.
-/

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple

universe v u

namespace Pivotal

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
variable {ι : Type*} (s s' : ι → C) [∀ i, ExactPairing (s i) (s' i)]
  [∀ i, ExactPairing (s' i) (s i)]

/-- The left dimension `d i` of a member of a Hom-orthogonal family of non-zero objects with
scalar endomorphisms is a non-zero scalar, when the family contains the unit object up to
isomorphism and `s' i ⊗ s i` is a finite direct sum of members. -/
theorem dim_ne_zero_of_decomposition (d : ι → k)
    (hd : ∀ i, leftTrace (s i) (s' i) (𝟙 _) = d i • 𝟙 _) (o : HomOrthogonal s)
    (hend : ∀ i (f : s i ⟶ s i), ∃ c : k, f = c • 𝟙 _) (h0 : ∀ i, 𝟙 (s i) ≠ 0)
    (hu : ∃ u, Nonempty (s u ≅ 𝟙_ C)) (i : ι)
    (hdec : Nonempty (Decomposition s (s' i ⊗ s i))) : d i ≠ 0 := by
  obtain ⟨u, ⟨eu⟩⟩ := hu
  intro hi
  apply leftTrace_id_ne_zero o hend h0 eu (s i) (s' i) (hend i) (h0 i) hdec.some
  rw [hd i, hi, zero_smul]

variable [Fintype ι]

/-- The sliding lemma for a finite Hom-orthogonal family `s` of non-zero objects with scalar
endomorphisms and two-sided duals `s'`, containing the unit object up to isomorphism, such
that the objects `s' i`, `s' i ⊗ s i`, `U ⊗ s j` and `s' i ⊗ U` are finite direct sums of
members of the family: for every family `β W : V ⊗ W ⟶ V' ⊗ W` natural in `W`, the sum of the
partial traces of `β (U ⊗ s j)` weighted by the left dimensions `d j` is the weighted sum of
the partial traces of the `β (s i)`, tensored with `U`. -/
theorem sum_rightPartialTrace_natural_of_decomposition (d : ι → k)
    (hd : ∀ i, leftTrace (s i) (s' i) (𝟙 _) = d i • 𝟙 _) (o : HomOrthogonal s)
    (hend : ∀ i (f : s i ⟶ s i), ∃ c : k, f = c • 𝟙 _) (h0 : ∀ i, 𝟙 (s i) ≠ 0)
    (hu : ∃ u, Nonempty (s u ≅ 𝟙_ C))
    (hdual : ∀ i, Nonempty (Decomposition s (s' i)))
    (hdim : ∀ i, Nonempty (Decomposition s (s' i ⊗ s i)))
    (U : C) (hU : ∀ j, Nonempty (Decomposition s (U ⊗ s j)))
    (hU' : ∀ i, Nonempty (Decomposition s (s' i ⊗ U)))
    (V : C) {V' : C} (β : ∀ W : C, V ⊗ W ⟶ V' ⊗ W)
    (hβ : ∀ {W W' : C} (f : W ⟶ W'), V ◁ f ≫ β W' = β W ≫ V' ◁ f) :
    ∑ j, d j • rightPartialTrace (s j) (s' j)
        ((α_ V U (s j)).hom ≫ β (U ⊗ s j) ≫ (α_ V' U (s j)).inv) =
      (∑ i, d i • rightPartialTrace (s i) (s' i) (β (s i))) ▷ U := by
  classical
  have hd0 : ∀ i, d i ≠ 0 := fun i =>
    dim_ne_zero_of_decomposition s s' d hd o hend h0 hu i (hdim i)
  have hunit : (𝟙 (𝟙_ C) : 𝟙_ C ⟶ 𝟙_ C) ≠ 0 := by
    obtain ⟨u, ⟨eu⟩⟩ := hu
    intro h
    apply h0 u
    rw [← eu.hom_inv_id, ← Category.comp_id eu.hom, h, Limits.comp_zero, Limits.zero_comp]
  let D : ∀ j, Decomposition s (U ⊗ s j) := fun j => (hU j).some
  let D' : ∀ i, Decomposition s' (s' i ⊗ U) := fun i =>
    ((hU' i).some.nonempty_dual o hend h0 hdual).some
  exact sum_rightPartialTrace_natural s s' hunit d hd hd0 hend (fun i j hij f => o.eq_zero hij f)
    (fun i => scalarEnd_dual (s i) (s' i) (hend i))
    (fun i j hij f => (homOrthogonal_dual o).eq_zero hij f) U
    (fun j i => (D j).incl i) (fun j i => (D j).proj i) (fun j => (D j).sum_proj_incl)
    (fun i j => (D' i).incl j) (fun i j => (D' i).proj j) (fun i => (D' i).sum_proj_incl) V β hβ

section braided

variable [BraidedCategory C]

/-- The killing identity for a finite Hom-orthogonal family `s` of non-zero objects with scalar
endomorphisms and two-sided duals, containing the unit object up to isomorphism, in a braided
category: if the objects `s' i`, `s' i ⊗ s i`, `U ⊗ s j` and `s' i ⊗ U` are finite direct sums
of members of the family, then the sum `Ω` of the loops coloured by the family around `V`,
weighted by the left dimensions, absorbs the double braiding of `V` with `U`. -/
theorem sum_encircle_whiskerRight_comp_monodromy_of_decomposition (d : ι → k)
    (hd : ∀ i, leftTrace (s i) (s' i) (𝟙 _) = d i • 𝟙 _) (o : HomOrthogonal s)
    (hend : ∀ i (f : s i ⟶ s i), ∃ c : k, f = c • 𝟙 _) (h0 : ∀ i, 𝟙 (s i) ≠ 0)
    (hu : ∃ u, Nonempty (s u ≅ 𝟙_ C))
    (hdual : ∀ i, Nonempty (Decomposition s (s' i)))
    (hdim : ∀ i, Nonempty (Decomposition s (s' i ⊗ s i)))
    (U : C) (hU : ∀ j, Nonempty (Decomposition s (U ⊗ s j)))
    (hU' : ∀ i, Nonempty (Decomposition s (s' i ⊗ U))) (V : C) :
    (∑ i, d i • encircle (s i) (s' i) V) ▷ U ≫ monodromy V U =
      (∑ i, d i • encircle (s i) (s' i) V) ▷ U := by
  have h := sum_rightPartialTrace_natural_of_decomposition s s' d hd o hend h0 hu hdual hdim U
    hU hU' V (fun W => monodromy V W) (fun f => monodromy_naturality_right V f)
  simp only [rightPartialTrace_monodromy_tensor] at h
  calc (∑ i, d i • encircle (s i) (s' i) V) ▷ U ≫ monodromy V U
      = ∑ i, d i • (encircle (s i) (s' i) V ▷ U ≫ monodromy V U) := by
        simp [sum_whiskerRight, Preadditive.sum_comp]
    _ = _ := h

end braided

end Pivotal
