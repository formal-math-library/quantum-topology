/-
The modularity criterion for a family of simple objects with two-sided duals and a cyclic trace.
-/
import Canon.Lemmas.ModularData.Nondegenerate
import Canon.Lemmas.Pivotal.CyclicTrace
import Canon.Lemmas.Semisimple.SplitDual

/-!
# The modularity criterion for a family of simple objects

Let `C` be a braided linear monoidal category over a field `k`, and let `X : I → C` be a finite
family of objects with two-sided duals `X' : I → C`, standing for representatives of the simple
objects of a pre-modular category:

* `o : HomOrthogonal X`, `hs`: every endomorphism of `X i` is a scalar, `hX`: no `X i` is zero;
* `hdec`: the tensor product of two members is a finite direct sum of members;
* `e1 : X one ≅ 𝟙_ C` and `hdual i : Nonempty (X' i ≅ X (dual i))`.

Let `tr` be a cyclic trace as in `Canon.Lemmas.Pivotal.CyclicTrace`.  The numbers
`tr (X i ⊗ X j) (monodromy (X i) (X j))` form the S-matrix and `tr (X i) (𝟙 (X i))` are the
dimensions.  This file proves

* `Pivotal.trace_monodromy_mul_eq_sum`: formula (8.49) of Etingof–Gelaki–Nikshych–Ostrik, that
  the rows of the S-matrix, suitably normalised, are characters of the fusion rules;
* `Pivotal.isUnit_det_trace_monodromy_iff`: the S-matrix is invertible if and only if the sum of
  the squares of the dimensions is nonzero and the unit is the only member of the family whose
  double braiding with every object is trivial (Müger, *From subfactors to categories and
  topology II*, Corollary 7.11), given the sliding identity for the sum of the loops coloured by
  the members of the family (Etingof–Gelaki–Nikshych–Ostrik, Lemma 8.20.3 and formula (8.77)).

The ground field is arbitrary: algebraic closedness is replaced by the hypothesis `hs`.
-/

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple

universe v u

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  {k : Type*} [Field k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] {I : Type*} (X X' : I → C) (tr : ∀ A : C, (A ⟶ A) →ₗ[k] k)

omit [MonoidalLinear k C] in
/-- The trace of the double braiding of `V` with a decomposed object is the sum of the traces
of the double braidings of `V` with the summands. -/
theorem trace_monodromy_eq_sum_of_decomposition
    (hcyc : ∀ (A B : C) (f : A ⟶ B) (g : B ⟶ A), tr A (f ≫ g) = tr B (g ≫ f))
    {Z : C} (D : Decomposition X Z) (V : C) :
    tr (V ⊗ Z) (monodromy V Z) =
      ∑ j, tr (V ⊗ X (D.idx j)) (monodromy V (X (D.idx j))) := by
  calc tr (V ⊗ Z) (monodromy V Z)
      = tr (V ⊗ Z) (∑ j, (monodromy V Z ≫ V ◁ D.π j) ≫ V ◁ D.ι j) := by
        congr 1
        simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
        rw [← Preadditive.comp_sum, ← whiskerLeft_sum, D.total, MonoidalCategory.whiskerLeft_id,
          Category.comp_id]
    _ = ∑ j, tr (V ⊗ X (D.idx j)) (V ◁ D.ι j ≫ monodromy V Z ≫ V ◁ D.π j) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun j _ => hcyc _ _ _ _
    _ = ∑ j, tr (V ⊗ X (D.idx j)) (monodromy V (X (D.idx j))) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Category.assoc, monodromy_naturality_right, Category.assoc,
          ← MonoidalCategory.whiskerLeft_comp, D.ι_π, MonoidalCategory.whiskerLeft_id,
          Category.comp_id]

variable [∀ i, ExactPairing (X i) (X' i)] [∀ i, ExactPairing (X' i) (X i)] [Fintype I]
  [DecidableEq I]

omit [MonoidalLinear k C] [DecidableEq I] in
/-- **Formula (8.49) of Etingof–Gelaki–Nikshych–Ostrik for a family of objects.**  For a
Hom-orthogonal family `X` of nonzero objects with scalar endomorphisms and a cyclic trace
compatible with the partial traces over the members of the family,
`s x y * s x z = d x * ∑ w, N y z w * s x w`, where `s x y` is the trace of the double braiding
of `X x` and `X y`, `d x` is the trace of the identity of `X x`, and `N y z w` is the dimension
of the space of morphisms `X w ⟶ X y ⊗ X z`. -/
theorem trace_monodromy_mul_eq_sum
    (hcyc : ∀ (A B : C) (f : A ⟶ B) (g : B ⟶ A), tr A (f ≫ g) = tr B (g ≫ f))
    (hptr : ∀ (i : I) (V : C) (h : V ⊗ X i ⟶ V ⊗ X i),
      tr (V ⊗ X i) h = tr V (rightPartialTrace (X i) (X' i) h))
    (o : HomOrthogonal X) (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (hX : ∀ i, 𝟙 (X i) ≠ 0) (x y z : I) (D : Decomposition X (X y ⊗ X z)) :
    tr (X x ⊗ X y) (monodromy (X x) (X y)) * tr (X x ⊗ X z) (monodromy (X x) (X z)) =
      tr (X x) (𝟙 (X x)) * ∑ w, (Module.finrank k (X w ⟶ X y ⊗ X z) : k) *
        tr (X x ⊗ X w) (monodromy (X x) (X w)) := by
  rw [trace_monodromy_mul tr (X y) (X' y) (X z) (X' z) hcyc (hptr y) (hptr z) (X x) (hs x),
    trace_monodromy_eq_sum_of_decomposition X tr hcyc D (X x)]
  congr 1
  rw [D.sum_idx o hs hX fun w => tr (X x ⊗ X w) (monodromy (X x) (X w))]
  exact Finset.sum_congr rfl fun w _ => nsmul_eq_mul _ _

/-- **Modularity criterion for a family of simple objects** (Müger; Etingof–Gelaki–Nikshych–
Ostrik, Proposition 8.20.12).  Let `X` be a finite Hom-orthogonal family of nonzero objects with
scalar endomorphisms and two-sided duals `X'` in a braided linear monoidal category, containing
the unit object and the duals of its members up to isomorphism, and such that the tensor product
of two members is a finite direct sum of members.  Let `tr` be a cyclic trace, compatible with
the partial traces over the members of the family, for which the endomorphisms of the unit object
are scalars.  Assume the sliding identity `hhaar` for the sum of the loops coloured by the
members of the family, weighted by their dimensions.  Then the matrix of traces of double
braidings is invertible if and only if the sum of the squares of the dimensions is nonzero and
the unit is the only member of the family whose double braiding with every object is trivial. -/
theorem isUnit_det_trace_monodromy_iff
    (hcyc : ∀ (A B : C) (f : A ⟶ B) (g : B ⟶ A), tr A (f ≫ g) = tr B (g ≫ f))
    (hptr : ∀ (i : I) (V : C) (h : V ⊗ X i ⟶ V ⊗ X i),
      tr (V ⊗ X i) h = tr V (rightPartialTrace (X i) (X' i) h))
    (hunit : ∀ g : 𝟙_ C ⟶ 𝟙_ C, g = tr (𝟙_ C) g • 𝟙 (𝟙_ C))
    (o : HomOrthogonal X) (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (hX : ∀ i, 𝟙 (X i) ≠ 0) (hdec : ∀ y z, Nonempty (Decomposition X (X y ⊗ X z)))
    (one : I) (e1 : X one ≅ 𝟙_ C) (dual : I → I) (hdual : ∀ i, Nonempty (X' i ≅ X (dual i)))
    (hhaar : ∀ (w : I) (U : C),
      (∑ i, tr (X i) (𝟙 (X i)) • encircle (X i) (X' i) (X w)) ▷ U ≫ monodromy (X w) U =
        (∑ i, tr (X i) (𝟙 (X i)) • encircle (X i) (X' i) (X w)) ▷ U) :
    IsUnit (Matrix.of fun i j => tr (X i ⊗ X j) (monodromy (X i) (X j))).det ↔
      ∑ i, tr (X i) (𝟙 (X i)) ^ 2 ≠ 0 ∧
        ∀ w, (∀ U : C, monodromy (X w) U = 𝟙 (X w ⊗ U)) → w = one := by
  have h1 : 𝟙 (𝟙_ C) ≠ 0 := by
    intro h
    apply hX one
    rw [← e1.hom_inv_id, ← Category.comp_id e1.hom, h]
    simp
  have hd1 : tr (X one) (𝟙 (X one)) = 1 := by
    rw [trace_id_of_iso tr hcyc e1]
    exact trace_unit_id tr hunit h1
  have hmono1 : ∀ x, monodromy (X x) (X one) = 𝟙 (X x ⊗ X one) := fun x =>
    monodromy_eq_id_of_iso_right _ e1 (monodromy_unit_right _)
  refine ModularData.isUnit_det_iff_sum_dim_sq_ne_zero_and_transparent_eq_one
    (N := fun y z w => Module.finrank k (X w ⟶ X y ⊗ X z)) (dual := dual) (one := one)
    (S := Matrix.of fun i j => tr (X i ⊗ X j) (monodromy (X i) (X j)))
    (d := fun i => tr (X i) (𝟙 (X i)))
    (fun w => ∀ U : C, monodromy (X w) U = 𝟙 (X w ⊗ U))
    (dualIndex_involutive o hX dual hdual)
    (fun y z => by
      rw [← finrank_unit_hom_tensor_family o hs hX dual hdual y z]
      exact (Linear.homCongr k e1 (Iso.refl (X y ⊗ X z))).finrank_eq)
    (fun x y z => trace_monodromy_mul_eq_sum X X' tr hcyc hptr o hs hX x y z (hdec y z).some)
    (fun x y => trace_monodromy_symm tr hcyc _ _)
    (fun x => ?_) hd1 (fun w hw x => ?_) (fun w hw => ?_)
  · simp only [Matrix.of_apply]
    rw [trace_monodromy_of_monodromy_eq_id tr (X one) (X' one) hcyc (hptr one) hunit (X x)
      (hmono1 x), hd1, mul_one]
  · simp only [Matrix.of_apply]
    exact trace_monodromy_of_monodromy_eq_id tr (X w) (X' w) hcyc (hptr w) hunit (X x)
      (monodromy_eq_id_symm _ _ (hw (X x)))
  · obtain ⟨U, hU⟩ := not_forall.mp hw
    obtain ⟨κ, hκ⟩ := hs w (∑ i, tr (X i) (𝟙 (X i)) • encircle (X i) (X' i) (X w))
    have hK := hhaar w U
    rw [hκ] at hK
    have hκ0 : κ = 0 := by
      by_contra hne
      apply hU
      have h2 : κ • monodromy (X w) U = κ • 𝟙 (X w ⊗ U) := by
        simpa using hK
      exact smul_right_injective _ hne h2
    have hsum : ∑ x, tr (X x) (𝟙 (X x)) * tr (X x ⊗ X w) (monodromy (X x) (X w)) =
        tr (X w) (∑ i, tr (X i) (𝟙 (X i)) • encircle (X i) (X' i) (X w)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_smul, smul_eq_mul, trace_monodromy_symm tr hcyc, hptr]
      rfl
    simp only [Matrix.of_apply]
    rw [hsum, hκ, hκ0, zero_smul, map_zero]

end Pivotal
