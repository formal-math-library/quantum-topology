import Canon.Lemmas.Semisimple.Completeness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Multiplicities over a family with scalar endomorphisms

Let `C` be a linear category over a field `k` and `X : I → C` a Hom-orthogonal family of
nonzero objects all of whose endomorphisms are scalars (split simple objects; the ground field
need not be algebraically closed). For an object `Z` with a finite direct sum decomposition `D`
into members of the family:

* `Decomposition.inclEquiv`: the inclusions of the summands of type `i` form a basis of
  `X i ⟶ Z`;
* `Decomposition.finrank_hom`: the dimension of `X i ⟶ Z` is the number of summands of type `i`;
* `Decomposition.sum_idx`: a sum over the summands of a function of their types is the sum over
  the types weighted by the dimensions of `X i ⟶ Z`;
* `Decomposition.cyclic_eq_sum`: a cyclic additive function on endomorphisms is the sum of its
  values on the diagonal blocks.

Also `finrank_hom_family`: the dimension of `X i ⟶ X j` is `1` for `i = j` and `0` otherwise,
and `eq_of_iso`: isomorphic members of the family have the same index.
-/

namespace CategoryTheory.Semisimple

universe v u w

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
variable {I : Type w} {X : I → C} {Z : C}

namespace Decomposition

/-- The linear map from coefficient families to `X i ⟶ Z` taking the combination of the
inclusions of the summands of type `i`. -/
def inclCombination [DecidableEq I] (D : Decomposition X Z) (i : I) :
    ({j : Fin D.n // D.idx j = i} → k) →ₗ[k] (X i ⟶ Z) where
  toFun c := ∑ t, c t • D.incl i t
  map_add' c c' := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a c := by simp [mul_smul, Finset.smul_sum]

/-- Composing a combination of inclusions with a projection reads off a coefficient. -/
theorem inclCombination_comp_proj [DecidableEq I] (D : Decomposition X Z) (i : I)
    (c : {j : Fin D.n // D.idx j = i} → k) (t : {j : Fin D.n // D.idx j = i}) :
    D.inclCombination i c ≫ D.proj i t = c t • 𝟙 (X i) := by
  change (∑ s, c s • D.incl i s) ≫ D.proj i t = c t • 𝟙 (X i)
  rw [Preadditive.sum_comp, Finset.sum_eq_single t]
  · rw [Linear.smul_comp, D.incl_proj, if_pos rfl]
  · intro s _ hs
    rw [Linear.smul_comp, D.incl_proj, if_neg hs, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The inclusions of the summands of type `i` form a basis of `X i ⟶ Z`: the combination map
is a linear equivalence. -/
noncomputable def inclEquiv [DecidableEq I] (D : Decomposition X Z) (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (h0 : ∀ i, 𝟙 (X i) ≠ 0) (i : I) :
    ({j : Fin D.n // D.idx j = i} → k) ≃ₗ[k] (X i ⟶ Z) :=
  LinearEquiv.ofBijective (D.inclCombination i) <| by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro c hc
      funext t
      have h := D.inclCombination_comp_proj i c t
      rw [hc, Limits.zero_comp] at h
      exact (smul_eq_zero.mp h.symm).resolve_right (h0 i)
    · intro f
      obtain ⟨c, hc⟩ := D.exists_eq_sum_smul_incl o hs f
      exact ⟨c, hc.symm⟩

/-- The space of morphisms from a member of the family to a decomposed object is finite
dimensional. -/
theorem finite_hom (D : Decomposition X Z) (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (h0 : ∀ i, 𝟙 (X i) ≠ 0) (i : I) :
    Module.Finite k (X i ⟶ Z) := by
  classical
  exact Module.Finite.equiv (D.inclEquiv o hs h0 i)

/-- The dimension of `X i ⟶ Z` is the number of summands of type `i` in a decomposition
of `Z`. -/
theorem finrank_hom [DecidableEq I] (D : Decomposition X Z) (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (h0 : ∀ i, 𝟙 (X i) ≠ 0) (i : I) :
    Module.finrank k (X i ⟶ Z) = Fintype.card {j : Fin D.n // D.idx j = i} := by
  rw [← (D.inclEquiv o hs h0 i).finrank_eq, Module.finrank_fintype_fun_eq_card]

/-- A sum over the summands of a decomposition of a function of their types is the sum over the
types weighted by the multiplicities `dim (X i ⟶ Z)`. -/
theorem sum_idx [Fintype I] (D : Decomposition X Z) (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (h0 : ∀ i, 𝟙 (X i) ≠ 0)
    {M : Type*} [AddCommMonoid M] (F : I → M) :
    ∑ j, F (D.idx j) = ∑ i, Module.finrank k (X i ⟶ Z) • F i := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ D.idx fun j => F (D.idx j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D.finrank_hom o hs h0 i, Fintype.card_subtype, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]

/-- A family of additive maps on endomorphisms that is cyclic (`τ (f ≫ g) = τ (g ≫ f)`) takes
an endomorphism of a decomposed object to the sum of its values on the diagonal blocks. -/
theorem cyclic_eq_sum (D : Decomposition X Z) {M : Type*} [AddCommMonoid M]
    (τ : ∀ A : C, (A ⟶ A) → M) (hzero : ∀ A : C, τ A 0 = 0)
    (hadd : ∀ (A : C) (f g : A ⟶ A), τ A (f + g) = τ A f + τ A g)
    (hcyc : ∀ (A B : C) (f : A ⟶ B) (g : B ⟶ A), τ A (f ≫ g) = τ B (g ≫ f)) (f : Z ⟶ Z) :
    τ Z f = ∑ j, τ (X (D.idx j)) (D.ι j ≫ f ≫ D.π j) := by
  have hsum : ∀ (s : Finset (Fin D.n)) (g : Fin D.n → (Z ⟶ Z)),
      τ Z (∑ j ∈ s, g j) = ∑ j ∈ s, τ Z (g j) := by
    classical
    intro s g
    induction s using Finset.induction_on with
    | empty => simp [hzero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]
  calc τ Z f = τ Z (∑ j, (f ≫ D.π j) ≫ D.ι j) := by rw [D.comp_total]
    _ = ∑ j, τ Z ((f ≫ D.π j) ≫ D.ι j) := hsum _ _
    _ = ∑ j, τ (X (D.idx j)) (D.ι j ≫ f ≫ D.π j) :=
      Finset.sum_congr rfl fun j _ => hcyc _ _ _ _

end Decomposition

/-- In a Hom-orthogonal family of nonzero objects with scalar endomorphisms, the space of
morphisms `X i ⟶ X j` has dimension `1` for `i = j` and `0` otherwise. -/
theorem finrank_hom_family [DecidableEq I] (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (h0 : ∀ i, 𝟙 (X i) ≠ 0) (i j : I) :
    Module.finrank k (X i ⟶ X j) = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h
    exact _root_.finrank_eq_one (𝟙 (X i)) (h0 i) fun f => by
      obtain ⟨c, hc⟩ := hs i f
      exact ⟨c, hc.symm⟩
  · have := o h
    exact Module.finrank_zero_of_subsingleton

/-- Isomorphic members of a Hom-orthogonal family of nonzero objects have the same index. -/
theorem eq_of_iso (o : HomOrthogonal X) (h0 : ∀ i, 𝟙 (X i) ≠ 0) {i j : I}
    (e : Nonempty (X i ≅ X j)) : i = j := by
  by_contra hne
  obtain ⟨e⟩ := e
  apply h0 i
  rw [← e.hom_inv_id, o.eq_zero hne e.hom, Limits.zero_comp]

end CategoryTheory.Semisimple
