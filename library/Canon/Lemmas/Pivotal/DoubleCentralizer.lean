/-
The double centralizer theorem for a family of simple objects with two-sided duals and a cyclic
trace.
-/
import Canon.Lemmas.ModularData.DoubleCentralizer
import Canon.Lemmas.Pivotal.HaarDecomposition
import Canon.Lemmas.Pivotal.ModularityCriterion
import Canon.Lemmas.TensorCat.Centralizer

/-!
# The double centralizer theorem for a family of simple objects

Let `C` be a braided linear monoidal category over a field `k`, let `X : I → C` be a finite
family of objects with two-sided duals `X' : I → C`, standing for representatives of the simple
objects of a pre-modular category, and let `tr` be a cyclic trace, as in
`Canon.Lemmas.Pivotal.ModularityCriterion`.  A subcategory closed under tensor products, duals
and direct summands is represented by the finite set `K` of the indices of its simple objects:

* `hone : one ∈ K`, `hKdual : ∀ i ∈ K, dual i ∈ K`;
* `hKdec`: for `y`, `z` in `K` the object `X y ⊗ X z` is a finite direct sum of members of the
  family with indices in `K`.

The centralizer of `K` is the set `K'` of the indices `w` such that the double braiding of `X w`
with `X i` is trivial for every `i` in `K`.

## Main results

* `Pivotal.sum_encircle_whiskerRight_comp_monodromy_of_finset`: the killing identity for the sum
  of the loops coloured by the members of `K` (Etingof–Gelaki–Nikshych–Ostrik, formula (8.77),
  for the subcategory).
* `Pivotal.sum_trace_mul_trace_monodromy`: Müger, *On the structure of modular categories*,
  Lemma 2.13: `∑ i ∈ K, d i * s w i` is `d w * ∑ i ∈ K, d i ^ 2` if `w` lies in the centralizer
  of `K`, and `0` otherwise.
* `Pivotal.centralizer_centralizer_eq`: the double centralizer theorem (Müger, Theorem 3.2),
  when the matrix of traces of double braidings of the whole family is invertible: `K'' = K` and
  `dim K * dim K' = dim C`.
* `Pivotal.eq_univ_of_forall_monodromy_eq_id_imp_eq`: a closed set of indices that is
  centralized by the unit only is everything (the generation step of Müger's Theorem 4.2).
* `Pivotal.isUnit_det_trace_monodromy_finset_iff`: the modularity criterion for the subcategory
  given by `K`.

The ground field is arbitrary, and nothing is divided by a dimension.
-/

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple

universe v u

namespace Pivotal

section decomposition

variable {C : Type u} [Category.{v} C] [Preadditive C] {I : Type*} {X : I → C}

/-- An object isomorphic to a member of the family is a direct sum with one summand. -/
private def decompositionOfIso {Z : C} (i : I) (e : Z ≅ X i) : Decomposition X Z where
  n := 1
  idx _ := i
  ι _ := e.inv
  π _ := e.hom
  ι_π _ := e.inv_hom_id
  ι_π_ne j j' h := absurd (Subsingleton.elim j j') h
  total := by simp

/-- Transport of a decomposition along an isomorphism of the decomposed object. -/
private def decompositionCongr {Z Z' : C} (D : Decomposition X Z) (e : Z ≅ Z') :
    Decomposition X Z' where
  n := D.n
  idx := D.idx
  ι j := D.ι j ≫ e.hom
  π j := e.inv ≫ D.π j
  ι_π j := by simp [D.ι_π]
  ι_π_ne j j' h := by simp [D.ι_π_ne j j' h]
  total := by
    have h : ∑ j, (e.inv ≫ D.π j) ≫ D.ι j ≫ e.hom = e.inv ≫ (∑ j, D.π j ≫ D.ι j) ≫ e.hom := by
      simp [Preadditive.sum_comp, Preadditive.comp_sum]
    rw [h, D.total]
    simp

/-- A decomposition all of whose summands have their index in the finite set `K` is a
decomposition over the family restricted to `K`. -/
private def decompositionRestrict {Z : C} (D : Decomposition X Z) (K : Finset I)
    (h : ∀ j, D.idx j ∈ K) : Decomposition (fun i : K => X i) Z where
  n := D.n
  idx j := ⟨D.idx j, h j⟩
  ι := D.ι
  π := D.π
  ι_π := D.ι_π
  ι_π_ne := D.ι_π_ne
  total := D.total

end decomposition

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  {k : Type*} [Field k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] {I : Type*} (X X' : I → C) (tr : ∀ A : C, (A ⟶ A) →ₗ[k] k)
  [∀ i, ExactPairing (X i) (X' i)] [∀ i, ExactPairing (X' i) (X i)]

omit [Preadditive C] [BraidedCategory C] [∀ i, ExactPairing (X' i) (X i)] in
/-- The dual of the unit member of a Hom-orthogonal family of nonzero objects is the unit
member. -/
theorem dualIndex_one [Preadditive C] (o : HomOrthogonal X) (hX : ∀ i, 𝟙 (X i) ≠ 0) (one : I)
    (e1 : X one ≅ 𝟙_ C) (dual : I → I) (hdual : ∀ i, Nonempty (X' i ≅ X (dual i))) :
    dual one = one := by
  obtain ⟨e⟩ := hdual one
  let p : ExactPairing (𝟙_ C) (X' one) := exactPairingCongrLeft e1.symm
  exact eq_of_iso o hX ⟨e.symm ≪≫ rightDualIso p exactPairingUnit ≪≫ e1.symm⟩

omit [BraidedCategory C] in
/-- The trace of the identity of a member of the family is nonzero, when the left dimension of
each member is given by the trace. -/
theorem trace_id_ne_zero
    (hleft : ∀ i, leftTrace (X i) (X' i) (𝟙 (X i)) = tr (X i) (𝟙 (X i)) • 𝟙 (𝟙_ C))
    (o : HomOrthogonal X) (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (hX : ∀ i, 𝟙 (X i) ≠ 0) (one : I) (e1 : X one ≅ 𝟙_ C) (dual : I → I)
    (hdual : ∀ i, Nonempty (X' i ≅ X (dual i))) (i : I)
    (D : Decomposition X (X (dual i) ⊗ X i)) : tr (X i) (𝟙 (X i)) ≠ 0 :=
  dim_ne_zero_of_decomposition X X' (fun i => tr (X i) (𝟙 (X i))) hleft o hs hX ⟨one, ⟨e1⟩⟩ i
    ⟨decompositionCongr D (whiskerRightIso (hdual i).some (X i)).symm⟩

/-- The killing identity for a subcategory, for arbitrary two-sided duals: let `K` be a finite
set of indices containing the unit, closed under duals, and such that the tensor product of two
members with index in `K` is a finite direct sum of members with index in `K`.  Then the sum of
the loops around `V` coloured by the members with index in `K`, weighted by their left
dimensions `d i`, absorbs the double braiding of `V` with `X u` for `u` in `K`.  No trace on
the category is involved. -/
theorem sum_smul_encircle_whiskerRight_comp_monodromy_of_finset (d : I → k)
    (hd : ∀ i, leftTrace (X i) (X' i) (𝟙 (X i)) = d i • 𝟙 (𝟙_ C))
    (o : HomOrthogonal X) (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (hX : ∀ i, 𝟙 (X i) ≠ 0) (one : I) (e1 : X one ≅ 𝟙_ C) (dual : I → I)
    (hdual : ∀ i, Nonempty (X' i ≅ X (dual i)))
    (K : Finset I) (hone : one ∈ K) (hKdual : ∀ i ∈ K, dual i ∈ K)
    (hKdec : ∀ y ∈ K, ∀ z ∈ K, ∃ D : Decomposition X (X y ⊗ X z), ∀ j, D.idx j ∈ K)
    (V : C) (u : I) (hu : u ∈ K) :
    (∑ i ∈ K, d i • encircle (X i) (X' i) V) ▷ X u ≫ monodromy V (X u) =
      (∑ i ∈ K, d i • encircle (X i) (X' i) V) ▷ X u := by
  have hdecK : ∀ y ∈ K, ∀ z ∈ K, Nonempty (Decomposition (fun i : K => X i) (X y ⊗ X z)) :=
    fun y hy z hz => by
      obtain ⟨D, hD⟩ := hKdec y hy z hz
      exact ⟨decompositionRestrict D K hD⟩
  have h := sum_encircle_whiskerRight_comp_monodromy_of_decomposition
    (fun i : K => X i) (fun i : K => X' i) (fun i : K => d i)
    (fun i => hd i) (fun i j hij => o fun h => hij (Subtype.ext h))
    (fun i => hs i) (fun i => hX i) ⟨⟨one, hone⟩, ⟨e1⟩⟩
    (fun i => ⟨decompositionOfIso (⟨dual i, hKdual i i.2⟩ : K) (hdual i).some⟩)
    (fun i => ⟨decompositionCongr (hdecK (dual i) (hKdual i i.2) i i.2).some
      (whiskerRightIso (hdual i).some (X i)).symm⟩)
    (X u) (fun j => hdecK u hu j j.2)
    (fun i => ⟨decompositionCongr (hdecK (dual i) (hKdual i i.2) u hu).some
      (whiskerRightIso (hdual i).some (X u)).symm⟩) V
  rw [Finset.sum_coe_sort K fun i => d i • encircle (X i) (X' i) V] at h
  exact h

/-- The killing identity for a subcategory: let `K` be a finite set of indices containing the
unit, closed under duals, and such that the tensor product of two members with index in `K` is a
finite direct sum of members with index in `K`.  Then the sum of the loops around `V` coloured by
the members with index in `K`, weighted by their dimensions, absorbs the double braiding of `V`
with `X u` for `u` in `K`. -/
theorem sum_encircle_whiskerRight_comp_monodromy_of_finset
    (hleft : ∀ i, leftTrace (X i) (X' i) (𝟙 (X i)) = tr (X i) (𝟙 (X i)) • 𝟙 (𝟙_ C))
    (o : HomOrthogonal X) (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (hX : ∀ i, 𝟙 (X i) ≠ 0) (one : I) (e1 : X one ≅ 𝟙_ C) (dual : I → I)
    (hdual : ∀ i, Nonempty (X' i ≅ X (dual i)))
    (K : Finset I) (hone : one ∈ K) (hKdual : ∀ i ∈ K, dual i ∈ K)
    (hKdec : ∀ y ∈ K, ∀ z ∈ K, ∃ D : Decomposition X (X y ⊗ X z), ∀ j, D.idx j ∈ K)
    (V : C) (u : I) (hu : u ∈ K) :
    (∑ i ∈ K, tr (X i) (𝟙 (X i)) • encircle (X i) (X' i) V) ▷ X u ≫ monodromy V (X u) =
      (∑ i ∈ K, tr (X i) (𝟙 (X i)) • encircle (X i) (X' i) V) ▷ X u :=
  sum_smul_encircle_whiskerRight_comp_monodromy_of_finset X X' (fun i => tr (X i) (𝟙 (X i)))
    hleft o hs hX one e1 dual hdual K hone hKdual hKdec V u hu

omit [MonoidalPreadditive C] [MonoidalLinear k C] [∀ i, ExactPairing (X i) (X' i)]
  [∀ i, ExactPairing (X' i) (X i)] in
/-- The sum over `K` of the traces of the double braidings of `V` with the members, weighted by
the dimensions, is the trace of the weighted sum of the loops around `V`. -/
theorem sum_trace_mul_trace_monodromy_eq_trace_sum_encircle
    [∀ i, ExactPairing (X i) (X' i)] [∀ i, ExactPairing (X' i) (X i)]
    (hptr : ∀ (i : I) (V : C) (h : V ⊗ X i ⟶ V ⊗ X i),
      tr (V ⊗ X i) h = tr V (rightPartialTrace (X i) (X' i) h))
    (K : Finset I) (V : C) :
    ∑ i ∈ K, tr (X i) (𝟙 (X i)) * tr (V ⊗ X i) (monodromy V (X i)) =
      tr V (∑ i ∈ K, tr (X i) (𝟙 (X i)) • encircle (X i) (X' i) V) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, hptr]
  rfl

/-- **Müger's Lemma 2.13 for a family of simple objects.**  Let `K` be a finite set of indices
containing the unit, closed under duals and under the decomposition of tensor products, and let
`K'` be its centralizer: the set of the indices `w` such that the double braiding of `X w` with
`X i` is trivial for all `i` in `K`.  Then `∑ i ∈ K, d i * s w i` is `d w * ∑ i ∈ K, d i ^ 2`
if `w` lies in `K'`, and `0` otherwise, where `d i` is the trace of the identity of `X i` and
`s w i` the trace of the double braiding of `X w` and `X i`. -/
theorem sum_trace_mul_trace_monodromy [DecidableEq I]
    (hcyc : ∀ (A B : C) (f : A ⟶ B) (g : B ⟶ A), tr A (f ≫ g) = tr B (g ≫ f))
    (hptr : ∀ (i : I) (V : C) (h : V ⊗ X i ⟶ V ⊗ X i),
      tr (V ⊗ X i) h = tr V (rightPartialTrace (X i) (X' i) h))
    (hunit : ∀ g : 𝟙_ C ⟶ 𝟙_ C, g = tr (𝟙_ C) g • 𝟙 (𝟙_ C))
    (hleft : ∀ i, leftTrace (X i) (X' i) (𝟙 (X i)) = tr (X i) (𝟙 (X i)) • 𝟙 (𝟙_ C))
    (o : HomOrthogonal X) (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (hX : ∀ i, 𝟙 (X i) ≠ 0) (one : I) (e1 : X one ≅ 𝟙_ C) (dual : I → I)
    (hdual : ∀ i, Nonempty (X' i ≅ X (dual i)))
    (K K' : Finset I) (hone : one ∈ K) (hKdual : ∀ i ∈ K, dual i ∈ K)
    (hKdec : ∀ y ∈ K, ∀ z ∈ K, ∃ D : Decomposition X (X y ⊗ X z), ∀ j, D.idx j ∈ K)
    (hK' : ∀ w, w ∈ K' ↔ ∀ i ∈ K, monodromy (X w) (X i) = 𝟙 (X w ⊗ X i)) (w : I) :
    ∑ i ∈ K, tr (X i) (𝟙 (X i)) * tr (X w ⊗ X i) (monodromy (X w) (X i)) =
      if w ∈ K' then tr (X w) (𝟙 (X w)) * ∑ i ∈ K, tr (X i) (𝟙 (X i)) ^ 2 else 0 := by
  split_ifs with hw
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [trace_monodromy_of_monodromy_eq_id tr (X i) (X' i) hcyc (hptr i) hunit (X w)
      ((hK' w).mp hw i hi)]
    ring
  · rw [hK' w] at hw
    obtain ⟨u, hu⟩ := not_forall.mp hw
    obtain ⟨huK, hu⟩ := Classical.not_imp.mp hu
    rw [sum_trace_mul_trace_monodromy_eq_trace_sum_encircle X X' tr hptr K (X w)]
    obtain ⟨κ, hκ⟩ := hs w (∑ i ∈ K, tr (X i) (𝟙 (X i)) • encircle (X i) (X' i) (X w))
    have hkill := sum_encircle_whiskerRight_comp_monodromy_of_finset X X' tr hleft o hs hX one e1
      dual hdual K hone hKdual hKdec (X w) u huK
    rw [hκ] at hkill
    have hκ0 : κ = 0 := by
      by_contra hne
      apply hu
      have h2 : κ • monodromy (X w) (X u) = κ • 𝟙 (X w ⊗ X u) := by
        simpa using hkill
      exact smul_right_injective _ hne h2
    rw [hκ, hκ0, zero_smul, map_zero]


section closure

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ i, ExactPairing (X' i) (X i)] in
/-- The centralizer of a set of indices is closed under duals. -/
theorem dual_mem_of_forall_monodromy_eq_id (dual : I → I)
    (hdual : ∀ i, Nonempty (X' i ≅ X (dual i))) (K : Finset I) (w : I)
    (hw : ∀ i ∈ K, monodromy (X w) (X i) = 𝟙 (X w ⊗ X i)) (i : I) (hi : i ∈ K) :
    monodromy (X (dual w)) (X i) = 𝟙 (X (dual w) ⊗ X i) :=
  TensorCat.Centralize.of_iso_left (hdual w).some
    (TensorCat.Centralize.of_exactPairing (X := X w) (X' := X' w) (hw i hi))

omit [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [∀ i, ExactPairing (X i) (X' i)]
  [∀ i, ExactPairing (X' i) (X i)] in
/-- The centralizer of a set of indices is closed under the decomposition of tensor products. -/
theorem idx_mem_of_forall_monodromy_eq_id (K : Finset I) (y z : I)
    (hy : ∀ i ∈ K, monodromy (X y) (X i) = 𝟙 (X y ⊗ X i))
    (hz : ∀ i ∈ K, monodromy (X z) (X i) = 𝟙 (X z ⊗ X i))
    (D : Decomposition X (X y ⊗ X z)) (j : Fin D.n) (i : I) (hi : i ∈ K) :
    monodromy (X (D.idx j)) (X i) = 𝟙 (X (D.idx j) ⊗ X i) :=
  TensorCat.Centralize.of_retract ⟨D.ι j, D.π j, D.ι_π j⟩
    (TensorCat.Centralize.tensor_left (hy i hi) (hz i hi))

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ i, ExactPairing (X i) (X' i)] [∀ i, ExactPairing (X' i) (X i)] in
/-- The unit member of the family centralizes every object, and is centralized by every
object. -/
theorem monodromy_one_eq_id (one : I) (e1 : X one ≅ 𝟙_ C) (V : C) :
    monodromy (X one) V = 𝟙 (X one ⊗ V) ∧ monodromy V (X one) = 𝟙 (V ⊗ X one) := by
  have h : monodromy V (X one) = 𝟙 (V ⊗ X one) :=
    monodromy_eq_id_of_iso_right _ e1 (monodromy_unit_right _)
  exact ⟨monodromy_eq_id_symm _ _ h, h⟩

end closure

section modular

variable [Fintype I] [DecidableEq I]

/-- **Modularity criterion for a subcategory.**  Let `K` be a finite set of indices containing
the unit, closed under duals and under the decomposition of tensor products.  The matrix of
traces of double braidings of the members with index in `K` is invertible if and only if the sum
of the squares of their dimensions is nonzero and the unit is the only index in `K` whose member
centralizes all members with index in `K`. -/
theorem isUnit_det_trace_monodromy_finset_iff
    (hcyc : ∀ (A B : C) (f : A ⟶ B) (g : B ⟶ A), tr A (f ≫ g) = tr B (g ≫ f))
    (hptr : ∀ (i : I) (V : C) (h : V ⊗ X i ⟶ V ⊗ X i),
      tr (V ⊗ X i) h = tr V (rightPartialTrace (X i) (X' i) h))
    (hunit : ∀ g : 𝟙_ C ⟶ 𝟙_ C, g = tr (𝟙_ C) g • 𝟙 (𝟙_ C))
    (hleft : ∀ i, leftTrace (X i) (X' i) (𝟙 (X i)) = tr (X i) (𝟙 (X i)) • 𝟙 (𝟙_ C))
    (o : HomOrthogonal X) (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (hX : ∀ i, 𝟙 (X i) ≠ 0) (one : I) (e1 : X one ≅ 𝟙_ C) (dual : I → I)
    (hdual : ∀ i, Nonempty (X' i ≅ X (dual i)))
    (K : Finset I) (hone : one ∈ K) (hKdual : ∀ i ∈ K, dual i ∈ K)
    (hKdec : ∀ y ∈ K, ∀ z ∈ K, ∃ D : Decomposition X (X y ⊗ X z), ∀ j, D.idx j ∈ K) :
    IsUnit (Matrix.of fun i j : K => tr (X i ⊗ X j) (monodromy (X i) (X j))).det ↔
      ∑ i ∈ K, tr (X i) (𝟙 (X i)) ^ 2 ≠ 0 ∧
        ∀ w ∈ K, (∀ u ∈ K, monodromy (X w) (X u) = 𝟙 (X w ⊗ X u)) → w = one := by
  classical
  have h1 : 𝟙 (𝟙_ C) ≠ 0 := by
    intro h
    apply hX one
    rw [← e1.hom_inv_id, ← Category.comp_id e1.hom, h]
    simp
  have hd1 : tr (X one) (𝟙 (X one)) = 1 := by
    rw [trace_id_of_iso tr hcyc e1]
    exact trace_unit_id tr hunit h1
  have hinv := dualIndex_involutive o hX dual hdual
  let K' : Finset I := Finset.univ.filter fun w => ∀ i ∈ K, monodromy (X w) (X i) = 𝟙 (X w ⊗ X i)
  have hK' : ∀ w, w ∈ K' ↔ ∀ i ∈ K, monodromy (X w) (X i) = 𝟙 (X w ⊗ X i) := fun w => by
    simp [K']
  have key := ModularData.isUnit_det_iff_sum_dim_sq_ne_zero_and_transparent_eq_one
    (N := fun y z w : K => Module.finrank k (X w ⟶ X y ⊗ X z))
    (dual := fun i : K => (⟨dual i, hKdual i i.2⟩ : K)) (one := (⟨one, hone⟩ : K))
    (S := Matrix.of fun i j : K => tr (X i ⊗ X j) (monodromy (X i) (X j)))
    (d := fun i : K => tr (X i) (𝟙 (X i)))
    (fun w : K => ∀ u ∈ K, monodromy (X w) (X u) = 𝟙 (X w ⊗ X u))
    (fun i => Subtype.ext (hinv i))
    (fun y z => by
      have h := finrank_unit_hom_tensor_family o hs hX dual hdual (y : I) (z : I)
      rw [← (Linear.homCongr k e1 (Iso.refl (X (y : I) ⊗ X (z : I)))).finrank_eq] at h
      rw [h]
      exact if_congr ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩ rfl rfl)
    (fun x y z => by
      obtain ⟨D, hD⟩ := hKdec y y.2 z z.2
      exact trace_monodromy_mul_eq_sum (fun i : K => X i) (fun i : K => X' i) tr hcyc
        (fun i => hptr i) (fun i j hij => o fun h => hij (Subtype.ext h)) (fun i => hs i)
        (fun i => hX i) x y z (decompositionRestrict D K hD))
    (fun x y => trace_monodromy_symm tr hcyc _ _)
    (fun x => ?_) hd1 (fun w hw x => ?_) (fun w hw => ?_)
  · rw [key]
    refine and_congr (by rw [Finset.sum_coe_sort K fun i => tr (X i) (𝟙 (X i)) ^ 2]) ?_
    exact ⟨fun h w hw hu => congrArg Subtype.val (h ⟨w, hw⟩ hu),
      fun h w hu => Subtype.ext (h w w.2 hu)⟩
  · simp only [Matrix.of_apply]
    rw [trace_monodromy_of_monodromy_eq_id tr (X one) (X' one) hcyc (hptr one) hunit (X x)
      (monodromy_one_eq_id X one e1 (X x)).2, hd1, mul_one]
  · simp only [Matrix.of_apply]
    exact trace_monodromy_of_monodromy_eq_id tr (X w) (X' w) hcyc (hptr w) hunit (X x)
      (monodromy_eq_id_symm _ _ (hw x x.2))
  · have h := sum_trace_mul_trace_monodromy X X' tr hcyc hptr hunit hleft o hs hX one e1 dual
      hdual K K' hone hKdual hKdec hK' w
    rw [if_neg (fun hw' => hw ((hK' w).mp hw'))] at h
    simp only [Matrix.of_apply]
    rw [Finset.sum_coe_sort K fun x =>
      tr (X x) (𝟙 (X x)) * tr (X x ⊗ X w) (monodromy (X x) (X w)), ← h]
    exact Finset.sum_congr rfl fun x _ => by rw [trace_monodromy_symm tr hcyc]

/-- In a family whose matrix of traces of double braidings is invertible, the sum of the squares
of the dimensions is nonzero, the unit is the only member that centralizes all members, and the
square of the matrix is the sum of the squares of the dimensions times the permutation matrix of
the duality. -/
theorem modular_family
    (hcyc : ∀ (A B : C) (f : A ⟶ B) (g : B ⟶ A), tr A (f ≫ g) = tr B (g ≫ f))
    (hptr : ∀ (i : I) (V : C) (h : V ⊗ X i ⟶ V ⊗ X i),
      tr (V ⊗ X i) h = tr V (rightPartialTrace (X i) (X' i) h))
    (hunit : ∀ g : 𝟙_ C ⟶ 𝟙_ C, g = tr (𝟙_ C) g • 𝟙 (𝟙_ C))
    (hleft : ∀ i, leftTrace (X i) (X' i) (𝟙 (X i)) = tr (X i) (𝟙 (X i)) • 𝟙 (𝟙_ C))
    (o : HomOrthogonal X) (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (hX : ∀ i, 𝟙 (X i) ≠ 0) (hdec : ∀ y z, Nonempty (Decomposition X (X y ⊗ X z)))
    (one : I) (e1 : X one ≅ 𝟙_ C) (dual : I → I) (hdual : ∀ i, Nonempty (X' i ≅ X (dual i)))
    (hdet : IsUnit (Matrix.of fun i j => tr (X i ⊗ X j) (monodromy (X i) (X j))).det) :
    ∑ i, tr (X i) (𝟙 (X i)) ^ 2 ≠ 0 ∧
      (∀ w, (∀ i, monodromy (X w) (X i) = 𝟙 (X w ⊗ X i)) → w = one) ∧
      ∀ y z, ((Matrix.of fun i j => tr (X i ⊗ X j) (monodromy (X i) (X j))) *
        (Matrix.of fun i j => tr (X i ⊗ X j) (monodromy (X i) (X j)))) y z =
          if z = dual y then ∑ i, tr (X i) (𝟙 (X i)) ^ 2 else 0 := by
  classical
  have h1 : 𝟙 (𝟙_ C) ≠ 0 := by
    intro h
    apply hX one
    rw [← e1.hom_inv_id, ← Category.comp_id e1.hom, h]
    simp
  have hd1 : tr (X one) (𝟙 (X one)) = 1 := by
    rw [trace_id_of_iso tr hcyc e1]
    exact trace_unit_id tr hunit h1
  have hinv := dualIndex_involutive o hX dual hdual
  let T : Finset I := Finset.univ.filter fun w => ∀ i, monodromy (X w) (X i) = 𝟙 (X w ⊗ X i)
  have hT : ∀ w, w ∈ T ↔ ∀ i ∈ Finset.univ, monodromy (X w) (X i) = 𝟙 (X w ⊗ X i) := fun w => by
    simp [T]
  have hT' : ∀ w, w ∈ T ↔ ∀ i, monodromy (X w) (X i) = 𝟙 (X w ⊗ X i) := fun w => by
    simp [T]
  have h213 := sum_trace_mul_trace_monodromy X X' tr hcyc hptr hunit hleft o hs hX one e1 dual
    hdual Finset.univ T (Finset.mem_univ _) (fun i _ => Finset.mem_univ _)
    (fun y _ z _ => ⟨(hdec y z).some, fun j => Finset.mem_univ _⟩) hT
  have hN1 : ∀ y z, Module.finrank k (X one ⟶ X y ⊗ X z) = if z = dual y then 1 else 0 :=
    fun y z => by
      rw [← finrank_unit_hom_tensor_family o hs hX dual hdual y z]
      exact (Linear.homCongr k e1 (Iso.refl (X y ⊗ X z))).finrank_eq
  have hS : ∀ x y z, tr (X x ⊗ X y) (monodromy (X x) (X y)) *
      tr (X x ⊗ X z) (monodromy (X x) (X z)) =
      tr (X x) (𝟙 (X x)) * ∑ w, (Module.finrank k (X w ⟶ X y ⊗ X z) : k) *
        tr (X x ⊗ X w) (monodromy (X x) (X w)) := fun x y z =>
    trace_monodromy_mul_eq_sum X X' tr hcyc hptr o hs hX x y z (hdec y z).some
  have hsum : ∀ w, ∑ x, tr (X x) (𝟙 (X x)) * tr (X x ⊗ X w) (monodromy (X x) (X w)) =
      if w ∈ T then tr (X w) (𝟙 (X w)) * ∑ i, tr (X i) (𝟙 (X i)) ^ 2 else 0 := fun w => by
    rw [← h213 w]
    exact Finset.sum_congr rfl fun x _ => by rw [trace_monodromy_symm tr hcyc]
  have key := (ModularData.isUnit_det_iff_sum_dim_sq_ne_zero_and_transparent_eq_one
    (N := fun y z w => Module.finrank k (X w ⟶ X y ⊗ X z)) (dual := dual) (one := one)
    (S := Matrix.of fun i j => tr (X i ⊗ X j) (monodromy (X i) (X j)))
    (d := fun i => tr (X i) (𝟙 (X i))) (fun w => w ∈ T) hinv hN1 hS
    (fun x y => trace_monodromy_symm tr hcyc _ _)
    (fun x => by
      simp only [Matrix.of_apply]
      rw [trace_monodromy_of_monodromy_eq_id tr (X one) (X' one) hcyc (hptr one) hunit (X x)
        (monodromy_one_eq_id X one e1 (X x)).2, hd1, mul_one])
    hd1
    (fun w hw x => by
      simp only [Matrix.of_apply]
      exact trace_monodromy_of_monodromy_eq_id tr (X w) (X' w) hcyc (hptr w) hunit (X x)
        (monodromy_eq_id_symm _ _ ((hT' w).mp hw x)))
    (fun w hw => by
      simp only [Matrix.of_apply]
      rw [hsum w, if_neg hw])).mp hdet
  refine ⟨key.1, fun w hw => key.2 w ((hT' w).mpr hw), ?_⟩
  refine ModularData.S_mul_S_apply_of_sum_dim_mul_S (N := fun y z w =>
    Module.finrank k (X w ⟶ X y ⊗ X z)) (d := fun i => tr (X i) (𝟙 (X i))) hN1 hS
    (fun x y => trace_monodromy_symm tr hcyc _ _) fun w => ?_
  simp only [Matrix.of_apply]
  rw [hsum w]
  by_cases hw : w = one
  · subst hw
    rw [if_pos ((hT' w).mpr fun i => (monodromy_one_eq_id X w e1 (X i)).1), if_pos rfl, hd1,
      one_mul]
  · rw [if_neg fun h => hw (key.2 w h), if_neg hw]

/-- **The double centralizer theorem for a family of simple objects** (Müger, *On the structure
of modular categories*, Theorem 3.2).  Let the matrix of traces of double braidings of the family
be invertible.  Let `K` be a set of indices containing the unit, closed under duals and under the
decomposition of tensor products, let `K'` be its centralizer and `K''` the centralizer of `K'`.
Then `K'' = K`, and the product of the sums of the squares of the dimensions over `K` and over
`K'` is the sum over the whole family. -/
theorem centralizer_centralizer_eq
    (hcyc : ∀ (A B : C) (f : A ⟶ B) (g : B ⟶ A), tr A (f ≫ g) = tr B (g ≫ f))
    (hptr : ∀ (i : I) (V : C) (h : V ⊗ X i ⟶ V ⊗ X i),
      tr (V ⊗ X i) h = tr V (rightPartialTrace (X i) (X' i) h))
    (hunit : ∀ g : 𝟙_ C ⟶ 𝟙_ C, g = tr (𝟙_ C) g • 𝟙 (𝟙_ C))
    (hleft : ∀ i, leftTrace (X i) (X' i) (𝟙 (X i)) = tr (X i) (𝟙 (X i)) • 𝟙 (𝟙_ C))
    (o : HomOrthogonal X) (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (hX : ∀ i, 𝟙 (X i) ≠ 0) (hdec : ∀ y z, Nonempty (Decomposition X (X y ⊗ X z)))
    (one : I) (e1 : X one ≅ 𝟙_ C) (dual : I → I) (hdual : ∀ i, Nonempty (X' i ≅ X (dual i)))
    (hdet : IsUnit (Matrix.of fun i j => tr (X i ⊗ X j) (monodromy (X i) (X j))).det)
    (K K' K'' : Finset I) (hone : one ∈ K) (hKdual : ∀ i ∈ K, dual i ∈ K)
    (hKdec : ∀ y ∈ K, ∀ z ∈ K, ∃ D : Decomposition X (X y ⊗ X z), ∀ j, D.idx j ∈ K)
    (hK' : ∀ w, w ∈ K' ↔ ∀ i ∈ K, monodromy (X w) (X i) = 𝟙 (X w ⊗ X i))
    (hK'' : ∀ w, w ∈ K'' ↔ ∀ i ∈ K', monodromy (X w) (X i) = 𝟙 (X w ⊗ X i)) :
    K'' = K ∧ (∑ i ∈ K, tr (X i) (𝟙 (X i)) ^ 2) * ∑ i ∈ K', tr (X i) (𝟙 (X i)) ^ 2 =
      ∑ i, tr (X i) (𝟙 (X i)) ^ 2 := by
  obtain ⟨hD, -, hSS⟩ := modular_family X X' tr hcyc hptr hunit hleft o hs hX hdec one e1 dual
    hdual hdet
  have hinv := dualIndex_involutive o hX dual hdual
  have hdone := dualIndex_one X X' o hX one e1 dual hdual
  have hd : ∀ i, tr (X i) (𝟙 (X i)) ≠ 0 := fun i =>
    trace_id_ne_zero X X' tr hleft o hs hX one e1 dual hdual i (hdec (dual i) i).some
  have hone' : one ∈ K' := (hK' one).mpr fun i _ => (monodromy_one_eq_id X one e1 (X i)).1
  have hK'dual : ∀ i ∈ K', dual i ∈ K' := fun w hw =>
    (hK' (dual w)).mpr (dual_mem_of_forall_monodromy_eq_id X X' dual hdual K w ((hK' w).mp hw))
  have hK'dec : ∀ y ∈ K', ∀ z ∈ K', ∃ D : Decomposition X (X y ⊗ X z), ∀ j, D.idx j ∈ K' :=
    fun y hy z hz => ⟨(hdec y z).some, fun j => (hK' _).mpr
      (idx_mem_of_forall_monodromy_eq_id X K y z ((hK' y).mp hy) ((hK' z).mp hz) _ j)⟩
  have h1 := sum_trace_mul_trace_monodromy X X' tr hcyc hptr hunit hleft o hs hX one e1 dual
    hdual K K' hone hKdual hKdec hK'
  have h2 := sum_trace_mul_trace_monodromy X X' tr hcyc hptr hunit hleft o hs hX one e1 dual
    hdual K' K'' hone' hK'dual hK'dec hK''
  exact ⟨ModularData.double_centralizer_eq (one := one)
      (S := Matrix.of fun i j => tr (X i ⊗ X j) (monodromy (X i) (X j)))
      (d := fun i => tr (X i) (𝟙 (X i))) hinv hSS hd hKdual h1 h2 hdone hD hone,
    ModularData.sum_dim_sq_mul_sum_dim_sq (one := one)
      (S := Matrix.of fun i j => tr (X i ⊗ X j) (monodromy (X i) (X j)))
      (d := fun i => tr (X i) (𝟙 (X i))) hinv hSS hKdual h1 h2 hdone (hd one) hD hone⟩

/-- **A subcategory with trivial centralizer is everything** (the generation step in the proof
of Müger's Theorem 4.2).  Let the matrix of traces of double braidings of the family be
invertible, and let `M` be a set of indices containing the unit, closed under duals and under the
decomposition of tensor products.  If the unit is the only member of the family that centralizes
all members with index in `M`, then `M` contains every index. -/
theorem eq_univ_of_forall_monodromy_eq_id_imp_eq
    (hcyc : ∀ (A B : C) (f : A ⟶ B) (g : B ⟶ A), tr A (f ≫ g) = tr B (g ≫ f))
    (hptr : ∀ (i : I) (V : C) (h : V ⊗ X i ⟶ V ⊗ X i),
      tr (V ⊗ X i) h = tr V (rightPartialTrace (X i) (X' i) h))
    (hunit : ∀ g : 𝟙_ C ⟶ 𝟙_ C, g = tr (𝟙_ C) g • 𝟙 (𝟙_ C))
    (hleft : ∀ i, leftTrace (X i) (X' i) (𝟙 (X i)) = tr (X i) (𝟙 (X i)) • 𝟙 (𝟙_ C))
    (o : HomOrthogonal X) (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (hX : ∀ i, 𝟙 (X i) ≠ 0) (hdec : ∀ y z, Nonempty (Decomposition X (X y ⊗ X z)))
    (one : I) (e1 : X one ≅ 𝟙_ C) (dual : I → I) (hdual : ∀ i, Nonempty (X' i ≅ X (dual i)))
    (hdet : IsUnit (Matrix.of fun i j => tr (X i ⊗ X j) (monodromy (X i) (X j))).det)
    (M : Finset I) (hone : one ∈ M) (hMdual : ∀ i ∈ M, dual i ∈ M)
    (hMdec : ∀ y ∈ M, ∀ z ∈ M, ∃ D : Decomposition X (X y ⊗ X z), ∀ j, D.idx j ∈ M)
    (hM : ∀ w, (∀ i ∈ M, monodromy (X w) (X i) = 𝟙 (X w ⊗ X i)) → w = one) :
    M = Finset.univ := by
  refine (centralizer_centralizer_eq X X' tr hcyc hptr hunit hleft o hs hX hdec one e1 dual hdual
    hdet M {one} Finset.univ hone hMdual hMdec (fun w => ?_) fun w => ?_).1.symm
  · rw [Finset.mem_singleton]
    refine ⟨fun h i _ => ?_, hM w⟩
    subst h
    exact (monodromy_one_eq_id X w e1 (X i)).1
  · simp only [Finset.mem_univ, Finset.mem_singleton, forall_eq, true_iff]
    exact (monodromy_one_eq_id X one e1 (X w)).2

/-- **The centralizer of a modular subcategory of a modular category is modular** (Müger,
Corollary 3.5), for a family of simple objects.  Let the matrix of traces of double braidings of
the family be invertible, let `K` be a set of indices containing the unit, closed under duals and
under the decomposition of tensor products, and let `K'` be its centralizer.  If the matrix of
traces of double braidings of the members with index in `K` is invertible, then so is that of the
members with index in `K'`. -/
theorem isUnit_det_trace_monodromy_centralizer
    (hcyc : ∀ (A B : C) (f : A ⟶ B) (g : B ⟶ A), tr A (f ≫ g) = tr B (g ≫ f))
    (hptr : ∀ (i : I) (V : C) (h : V ⊗ X i ⟶ V ⊗ X i),
      tr (V ⊗ X i) h = tr V (rightPartialTrace (X i) (X' i) h))
    (hunit : ∀ g : 𝟙_ C ⟶ 𝟙_ C, g = tr (𝟙_ C) g • 𝟙 (𝟙_ C))
    (hleft : ∀ i, leftTrace (X i) (X' i) (𝟙 (X i)) = tr (X i) (𝟙 (X i)) • 𝟙 (𝟙_ C))
    (o : HomOrthogonal X) (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (hX : ∀ i, 𝟙 (X i) ≠ 0) (hdec : ∀ y z, Nonempty (Decomposition X (X y ⊗ X z)))
    (one : I) (e1 : X one ≅ 𝟙_ C) (dual : I → I) (hdual : ∀ i, Nonempty (X' i ≅ X (dual i)))
    (hdet : IsUnit (Matrix.of fun i j => tr (X i ⊗ X j) (monodromy (X i) (X j))).det)
    (K K' : Finset I) (hone : one ∈ K) (hKdual : ∀ i ∈ K, dual i ∈ K)
    (hKdec : ∀ y ∈ K, ∀ z ∈ K, ∃ D : Decomposition X (X y ⊗ X z), ∀ j, D.idx j ∈ K)
    (hK' : ∀ w, w ∈ K' ↔ ∀ i ∈ K, monodromy (X w) (X i) = 𝟙 (X w ⊗ X i))
    (hKdet : IsUnit (Matrix.of fun i j : K => tr (X i ⊗ X j) (monodromy (X i) (X j))).det) :
    IsUnit (Matrix.of fun i j : K' => tr (X i ⊗ X j) (monodromy (X i) (X j))).det := by
  classical
  let K'' : Finset I :=
    Finset.univ.filter fun w => ∀ i ∈ K', monodromy (X w) (X i) = 𝟙 (X w ⊗ X i)
  have hK'' : ∀ w, w ∈ K'' ↔ ∀ i ∈ K', monodromy (X w) (X i) = 𝟙 (X w ⊗ X i) := fun w => by
    simp [K'']
  obtain ⟨hKK, hprod⟩ := centralizer_centralizer_eq X X' tr hcyc hptr hunit hleft o hs hX hdec
    one e1 dual hdual hdet K K' K'' hone hKdual hKdec hK' hK''
  obtain ⟨hD, -, -⟩ := modular_family X X' tr hcyc hptr hunit hleft o hs hX hdec one e1 dual
    hdual hdet
  have hone' : one ∈ K' := (hK' one).mpr fun i _ => (monodromy_one_eq_id X one e1 (X i)).1
  have hK'dual : ∀ i ∈ K', dual i ∈ K' := fun w hw =>
    (hK' (dual w)).mpr (dual_mem_of_forall_monodromy_eq_id X X' dual hdual K w ((hK' w).mp hw))
  have hK'dec : ∀ y ∈ K', ∀ z ∈ K', ∃ D : Decomposition X (X y ⊗ X z), ∀ j, D.idx j ∈ K' :=
    fun y hy z hz => ⟨(hdec y z).some, fun j => (hK' _).mpr
      (idx_mem_of_forall_monodromy_eq_id X K y z ((hK' y).mp hy) ((hK' z).mp hz) _ j)⟩
  have hZ := ((isUnit_det_trace_monodromy_finset_iff X X' tr hcyc hptr hunit hleft o hs hX one
    e1 dual hdual K hone hKdual hKdec).mp hKdet).2
  refine (isUnit_det_trace_monodromy_finset_iff X X' tr hcyc hptr hunit hleft o hs hX one e1
    dual hdual K' hone' hK'dual hK'dec).mpr ⟨fun h0 => hD ?_, fun w hw hw' => ?_⟩
  · rw [← hprod, h0, mul_zero]
  · have hwK : w ∈ K := by
      rw [← hKK]
      exact (hK'' w).mpr hw'
    exact hZ w hwK ((hK' w).mp hw)

end modular

end Pivotal
