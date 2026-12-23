import Canon.Lemmas.Pivotal.Braided
import Canon.Lemmas.Semisimple.SchurMultiplicity
import Canon.Lemmas.TensorCat.ModularRelations
import Canon.Lemmas.TensorCat.PremodularFamily
import Mathlib.LinearAlgebra.Trace

/-!
# Traces through the multiplicity spaces

An endomorphism `h` of an object `Z` acts on each space of morphisms `A ⟶ Z` by `f ↦ f ≫ h`
(`CategoryTheory.Linear.rightComp`); write `Tr (h | A ⟶ Z)` for the trace of this linear map.
This file computes these traces when `Z` is a finite direct sum of simple objects, in three
layers.

## A Hom-orthogonal family with scalar endomorphisms

Let `C` be a linear category over a field `k`, `X : I → C` a Hom-orthogonal family of nonzero
objects all of whose endomorphisms are scalars, and `D` a finite direct sum decomposition of `Z`
into members of the family.

* `CategoryTheory.Semisimple.trace_rightComp_eq_of_iso`: `Tr (h | A ⟶ Z)` only depends on the
  isomorphism class of `A`.
* `CategoryTheory.Semisimple.Decomposition.inclEquiv_symm_apply`: the coordinates of
  `f : X i ⟶ Z` in the basis of inclusions are the scalars of its components.
* `CategoryTheory.Semisimple.Decomposition.trace_rightComp`: `Tr (h | X i ⟶ Z)` is the sum of
  the scalars of the diagonal blocks of `h` at the summands of type `i`.
* `CategoryTheory.Semisimple.Decomposition.trace_comp_eq_sum_trace_rightComp`: for a cyclic
  family `tr` of linear forms on the endomorphism spaces and a natural family `w` of
  endomorphisms, `tr Z (w Z ≫ h) = ∑ i, tr (X i) (w (X i)) * Tr (h | X i ⟶ Z)`.
* `CategoryTheory.Semisimple.Decomposition.trace_eq_sum_trace_rightComp`: the case `w = 𝟙`.

## Loops in a braided category

* `Pivotal.trace_encircle_comp_eq_sum_trace_rightComp`: for an object `Y` with a two-sided dual
  over which `tr` is compatible with the partial trace,
  `tr Z (Ω_Y ≫ h) = ∑ c, s_{c,Y} * Tr (h | X c ⟶ Z)`, where `Ω_Y = Pivotal.encircle Y Y' Z` is
  the loop coloured `Y` around `Z` and `s_{c,Y}` is the trace of the double braiding of `X c`
  and `Y`.

## Pre-modular and modular categories

Let `C` be a pre-modular category over an algebraically closed field `k`, with ribbon structure
`θ`, and `a` the classes of simple objects.

* `TensorCat.IsPremodular.endScalar_ribbonTrace_comp_encircle_eq_sum`:
  `tr (g ≫ Ω_Y) = ∑ a, s_{a,Y} * Tr (g | Hom(a, Z))`.
* `TensorCat.IsRibbon.sum_ribbonScalarDim_mul_sMatrix`: the killing identity
  `∑ x, d(x) s_{x,w} = dim C` for the unit class `w` and `0` otherwise, for an invertible
  S-matrix.
* `TensorCat.IsModular.premodularDim_mul_trace_rightComp`: in a modular category,
  `dim C * Tr (g | Hom(𝟙, Z)) = ∑ a, d(a) * tr (g ≫ Ω_a)`: the sum of the loops coloured by the
  simple objects, weighted by their dimensions, projects to the invariants of `Z`.

The loops are `Pivotal.encircle Y Yᘁ Z`, taken with the right dual `Yᘁ` and the pairing twisted
by `θ` (`TensorCat.twistedPairing`).
-/

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple

universe w v u

namespace CategoryTheory.Semisimple

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- The trace of post-composition with an endomorphism `h` of `Z` on the morphisms `A ⟶ Z` only
depends on the isomorphism class of `A`. -/
theorem trace_rightComp_eq_of_iso {A B : C} (e : A ≅ B) {Z : C} (h : Z ⟶ Z) :
    LinearMap.trace k (A ⟶ Z) (Linear.rightComp k A h) =
      LinearMap.trace k (B ⟶ Z) (Linear.rightComp k B h) := by
  rw [← LinearMap.trace_conj' (Linear.rightComp k A h) (Linear.homCongr k e (Iso.refl Z))]
  congr 1
  ext f
  simp [Linear.homCongr]

variable {I : Type w} {X : I → C} {Z : C}

namespace Decomposition

/-- The coordinates of a morphism `f : X i ⟶ Z` in the basis of inclusions of the summands of
type `i` are the scalars of its components `f ≫ D.proj i t`. -/
theorem inclEquiv_symm_apply [DecidableEq I] (D : Decomposition X Z) (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (h0 : ∀ i, 𝟙 (X i) ≠ 0) (i : I)
    (f : X i ⟶ Z) (t : {j : Fin D.n // D.idx j = i}) :
    (D.inclEquiv o hs h0 i).symm f t = scalar hs i (f ≫ D.proj i t) := by
  refine (scalar_eq hs (h0 i) ?_).symm
  rw [← D.inclCombination_comp_proj i ((D.inclEquiv o hs h0 i).symm f) t]
  congr 1
  exact ((D.inclEquiv o hs h0 i).apply_symm_apply f).symm

/-- The inclusion of a summand of type `i` is the combination of the inclusions with
coefficient `1` at that summand and `0` elsewhere. -/
theorem inclEquiv_single [DecidableEq I] (D : Decomposition X Z) (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (h0 : ∀ i, 𝟙 (X i) ≠ 0) (i : I)
    (t : {j : Fin D.n // D.idx j = i}) :
    D.inclEquiv o hs h0 i (Pi.single t 1) = D.incl i t := by
  change ∑ s, (Pi.single t (1 : k) : _ → k) s • D.incl i s = D.incl i t
  rw [Finset.sum_eq_single t]
  · rw [Pi.single_eq_same, one_smul]
  · intro s _ hs'
    rw [Pi.single_eq_of_ne hs', zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The trace of post-composition on a multiplicity space.** Let `Z` be a finite direct sum of
members of a Hom-orthogonal family `X` of nonzero objects with scalar endomorphisms. For an
endomorphism `h` of `Z`, the trace of the linear map `f ↦ f ≫ h` on `X i ⟶ Z` is the sum, over
the summands of type `i`, of the scalars of the diagonal blocks of `h`. -/
theorem trace_rightComp [DecidableEq I] (D : Decomposition X Z) (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (h0 : ∀ i, 𝟙 (X i) ≠ 0) (i : I)
    (h : Z ⟶ Z) :
    LinearMap.trace k (X i ⟶ Z) (Linear.rightComp k (X i) h) =
      ∑ t : {j : Fin D.n // D.idx j = i}, scalar hs i (D.incl i t ≫ h ≫ D.proj i t) := by
  rw [LinearMap.trace_eq_matrix_trace k (Module.Basis.ofEquivFun (D.inclEquiv o hs h0 i).symm),
    Matrix.trace]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.Basis.ofEquivFun_repr_apply,
    Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
  beta_reduce
  rw [D.inclEquiv_single o hs h0 i t, D.inclEquiv_symm_apply o hs h0 i]
  congr 1
  exact Category.assoc _ _ _

/-- **The trace of an endomorphism through its multiplicity spaces.** Let `Z` be a finite direct
sum of members of a Hom-orthogonal family `X` of nonzero objects with scalar endomorphisms, let
`tr` be a cyclic family of linear forms on the endomorphism spaces, and let `w` be a natural
family of endomorphisms. Then for every endomorphism `h` of `Z`, the trace of `w Z ≫ h` is the
sum over `i` of the trace of `w (X i)` times the trace of the linear map `f ↦ f ≫ h` on
`X i ⟶ Z`. -/
theorem trace_comp_eq_sum_trace_rightComp [Fintype I] (D : Decomposition X Z)
    (o : HomOrthogonal X) (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (h0 : ∀ i, 𝟙 (X i) ≠ 0) (tr : ∀ A : C, (A ⟶ A) →ₗ[k] k)
    (hcyc : ∀ (A B : C) (f : A ⟶ B) (g : B ⟶ A), tr A (f ≫ g) = tr B (g ≫ f))
    (w : ∀ A : C, A ⟶ A) (hw : ∀ (A B : C) (f : A ⟶ B), f ≫ w B = w A ≫ f) (h : Z ⟶ Z) :
    tr Z (w Z ≫ h) =
      ∑ i, tr (X i) (w (X i)) * LinearMap.trace k (X i ⟶ Z) (Linear.rightComp k (X i) h) := by
  classical
  have key : ∀ j, tr (X (D.idx j)) (D.ι j ≫ (w Z ≫ h) ≫ D.π j) =
      tr (X (D.idx j)) (w (X (D.idx j))) * scalar hs (D.idx j) (D.ι j ≫ h ≫ D.π j) := by
    intro j
    rw [← Category.assoc (D.ι j), ← Category.assoc (D.ι j), hw, Category.assoc, Category.assoc]
    conv_lhs => rw [← scalar_smul_id hs (D.idx j) (D.ι j ≫ h ≫ D.π j)]
    rw [Linear.comp_smul, Category.comp_id, map_smul, smul_eq_mul, mul_comm]
  rw [D.cyclic_eq_sum (fun A f => tr A f) (fun A => map_zero _) (fun A f g => map_add _ _ _) hcyc,
    Finset.sum_congr rfl fun j _ => key j, ← Finset.sum_fiberwise Finset.univ D.idx]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D.trace_rightComp o hs h0 i h, Finset.mul_sum,
    Finset.sum_subtype (Finset.univ.filter fun j => D.idx j = i) (p := fun j => D.idx j = i)
      (by simp) _]
  refine Finset.sum_congr rfl fun t _ => ?_
  obtain ⟨j, rfl⟩ := t
  simp [incl, proj]

/-- The trace of an endomorphism `h` of a finite direct sum `Z` of members of the family `X`,
for a cyclic family `tr` of linear forms, is the sum over `i` of the trace of the identity of
`X i` times the trace of the linear map `f ↦ f ≫ h` on `X i ⟶ Z`. -/
theorem trace_eq_sum_trace_rightComp [Fintype I] (D : Decomposition X Z)
    (o : HomOrthogonal X) (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (h0 : ∀ i, 𝟙 (X i) ≠ 0) (tr : ∀ A : C, (A ⟶ A) →ₗ[k] k)
    (hcyc : ∀ (A B : C) (f : A ⟶ B) (g : B ⟶ A), tr A (f ≫ g) = tr B (g ≫ f)) (h : Z ⟶ Z) :
    tr Z h =
      ∑ i, tr (X i) (𝟙 (X i)) * LinearMap.trace k (X i ⟶ Z) (Linear.rightComp k (X i) h) := by
  have key := D.trace_comp_eq_sum_trace_rightComp o hs h0 tr hcyc (fun A => 𝟙 A)
    (fun A B f => (Category.comp_id f).trans (Category.id_comp f).symm) h
  rwa [Category.id_comp] at key

end Decomposition

end CategoryTheory.Semisimple

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  {k : Type*} [Field k] [Linear k C] [BraidedCategory C] {I : Type*} [Fintype I] (X : I → C)
  (tr : ∀ A : C, (A ⟶ A) →ₗ[k] k)

/-- **The trace of an encircled endomorphism.** Let `Z` be a finite direct sum of members of a
Hom-orthogonal family `X` of nonzero objects with scalar endomorphisms, `tr` a cyclic family of
linear forms on the endomorphism spaces, and `Y` an object with a two-sided dual `Y'` such that
`tr` is compatible with the partial trace over `Y`. Then the trace of an endomorphism `h` of `Z`
preceded by the loop coloured `Y` around `Z` is the sum over `c` of the trace of the double
braiding of `X c` and `Y` times the trace of the linear map `f ↦ f ≫ h` on `X c ⟶ Z`. -/
theorem trace_encircle_comp_eq_sum_trace_rightComp
    (hcyc : ∀ (A B : C) (f : A ⟶ B) (g : B ⟶ A), tr A (f ≫ g) = tr B (g ≫ f))
    (o : HomOrthogonal X) (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (hX : ∀ i, 𝟙 (X i) ≠ 0) {Z : C} (D : Decomposition X Z) (Y Y' : C) [ExactPairing Y Y']
    [ExactPairing Y' Y]
    (hptr : ∀ (V : C) (h : V ⊗ Y ⟶ V ⊗ Y), tr (V ⊗ Y) h = tr V (rightPartialTrace Y Y' h))
    (h : Z ⟶ Z) :
    tr Z (encircle Y Y' Z ≫ h) =
      ∑ c, tr (X c ⊗ Y) (monodromy (X c) Y) *
        LinearMap.trace k (X c ⟶ Z) (Linear.rightComp k (X c) h) := by
  rw [D.trace_comp_eq_sum_trace_rightComp o hs hX tr hcyc (encircle Y Y')
    (fun A B f => encircle_naturality Y Y' f) h]
  exact Finset.sum_congr rfl fun c _ => by rw [hptr (X c) (monodromy (X c) Y), encircle]

end Pivotal

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [Fintype (SimpleClass C)]

/-- **The trace of an encircled endomorphism.** In a pre-modular category over an algebraically
closed field, the trace of an endomorphism `g` of `Z` followed by the loop coloured `Y` around
`Z` is the sum, over the classes `a` of simple objects, of `s_{a,Y}` times the trace of the
linear map `f ↦ f ≫ g` on `Hom(a, Z)`. -/
theorem IsPremodular.endScalar_ribbonTrace_comp_encircle_eq_sum {θ : 𝟭 C ≅ 𝟭 C}
    (hC : IsPremodular k θ) (Y : C) {Z : C} (g : Z ⟶ Z) :
    endScalar k (ribbonTrace θ
        (g ≫ @Pivotal.encircle C _ _ _ Y Yᘁ _ (twistedPairing θ Y) Z)) =
      ∑ a : SimpleClass C, endScalar k (sPairing θ a.out Y) *
        LinearMap.trace k (a.out ⟶ Z) (Linear.rightComp k a.out g) := by
  obtain ⟨tr, htr, hcyc, hptr, -, -⟩ := exists_cyclicTrace_of_isPremodular k θ hC
  have := hC.1
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  obtain ⟨D⟩ := nonempty_decomposition_out k (C := C) Z
  let _ := twistedPairing θ Y
  have key := Pivotal.trace_encircle_comp_eq_sum_trace_rightComp (fun a : SimpleClass C => a.out)
    tr hcyc SimpleClass.homOrthogonal_out
    (fun a f => (exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end k a.out) f).imp
      fun _ h => h.symm) SimpleClass.id_out_ne_zero D Y Yᘁ (hptr Y) g
  rw [htr, ← Pivotal.encircle_naturality] at key
  rw [key]
  exact Finset.sum_congr rfl fun a _ => by rw [htr]; rfl

section Killing

variable [DecidableEq (SimpleClass C)]

/-- **The killing identity** (EGNO Corollary 8.14.4 in the form used for the Kirby colour): for
a ribbon structure on a braided fusion category over an algebraically closed field with
invertible S-matrix, the sum over the classes `x` of simple objects of `d(x) s_{x,w}` is the
dimension of the category when `w` is the unit class, and `0` otherwise. -/
theorem IsRibbon.sum_ribbonScalarDim_mul_sMatrix [IsFusion k C] {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsRibbon θ) (hdet : IsUnit (sMatrix k θ).det) (w : SimpleClass C) :
    ∑ x : SimpleClass C, ribbonScalarDim k θ x.out * sMatrix k θ x w =
      if w = SimpleClass.unit k C then premodularDim k θ else 0 := by
  rw [IsPremodular.premodularDim_eq_sum k ⟨inferInstance, h⟩]
  exact ModularData.sum_dim_mul_S (N := fun x y z : SimpleClass C =>
      fusionCoeff k x.out y.out z.out) (dual := SimpleClass.dual k) (one := SimpleClass.unit k C)
    (d := fun x => ribbonScalarDim k θ x.out) hdet
    (SimpleClass.dual_involutive k) (SimpleClass.fusionCoeff_dual_frobenius k)
    (fun x y z => fusionCoeff_comm k x.out y.out z.out) (sMatrix_mul_sMatrix k θ h.1)
    (sMatrix_symm k θ) (sMatrix_unit_right k θ) (fun x => ribbonScalarDim_ne_zero k θ x.out)
    (h.ribbonScalarDim_dual_out k) (ribbonScalarDim_unit_out k θ h.1) w

end Killing

/-- **The Kirby colour projects to the invariants.** In a modular category over an
algebraically closed field, for every endomorphism `g` of an object `Z`, the dimension of the
category times the trace of the linear map `f ↦ f ≫ g` on `Hom(𝟙, Z)` is the sum, over the
classes `a` of simple objects, of the dimension of `a` times the trace of `g` followed by the
loop coloured `a` around `Z`. -/
theorem IsModular.premodularDim_mul_trace_rightComp {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) {Z : C}
    (g : Z ⟶ Z) :
    premodularDim k θ * LinearMap.trace k (𝟙_ C ⟶ Z) (Linear.rightComp k (𝟙_ C) g) =
      ∑ a : SimpleClass C, ribbonScalarDim k θ a.out * endScalar k (ribbonTrace θ
        (g ≫ @Pivotal.encircle C _ _ _ a.out (a.out)ᘁ _ (twistedPairing θ a.out) Z)) := by
  classical
  have := h.1.1
  obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
  have hkill : ∀ c : SimpleClass C,
      ∑ x : SimpleClass C, ribbonScalarDim k θ x.out * endScalar k (sPairing θ c.out x.out) =
        if c = SimpleClass.unit k C then premodularDim k θ else 0 := fun c =>
    (Finset.sum_congr rfl fun x _ => by rw [sMatrix_symm]; rfl).trans
      (h.1.2.sum_ribbonScalarDim_mul_sMatrix k (h.isUnit_det_sMatrix k) c)
  rw [← trace_rightComp_eq_of_iso e g]
  simp_rw [h.1.endScalar_ribbonTrace_comp_encircle_eq_sum k, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  rw [Finset.sum_eq_single (SimpleClass.unit k C)]
  · rw [hkill, if_pos rfl]
  · intro c _ hc
    rw [hkill, if_neg hc, zero_mul]
  · intro h'
    exact absurd (Finset.mem_univ _) h'

end TensorCat
