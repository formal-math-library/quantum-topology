import Canon.Lemmas.Semisimple.MorphismFormula
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Multiplicities in finite direct sums of objects with scalar endomorphisms

Let `X : I → C` be a Hom-orthogonal family of nonzero objects with scalar endomorphisms in a
category that is linear over a field `k`, and let `Z` be a finite direct sum of members of the
family (`CategoryTheory.Semisimple.Decomposition`). The number of summands of type `i` is the
dimension of `X i ⟶ Z` (`Decomposition.finrank_hom`); this file follows these multiplicities
through an additive functor and recognises the multiplicity-free case.

## Main results

* `scalar`: the scalar by which an endomorphism of `X i` acts, with its algebraic rules.
* `Decomposition.comp_eq_sum_proj_incl`: a composite through a decomposed object, starting at
  `X i`, is the sum of its components through the summands of type `i`.
* `finrank_hom_of_sum_comp_eq_id`: dimensions of morphism spaces into a finite direct sum add up.
* `Decomposition.finrank_hom_map`: multiplicities under an additive functor.
* `Decomposition.exists_bicone_of_finrank`: a multiplicity-free decomposition is a bilimit bicone
  over the types that occur.
-/

namespace CategoryTheory.Semisimple

open Limits

universe v u w

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
variable {I : Type w} {X : I → C}

/-- The scalar by which an endomorphism of a member of a family with scalar endomorphisms
acts. -/
noncomputable def scalar (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (i : I)
    (f : X i ⟶ X i) : k :=
  Classical.choose (hs i f)

/-- An endomorphism of `X i` is its scalar times the identity. -/
theorem scalar_smul_id (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (i : I)
    (f : X i ⟶ X i) : scalar hs i f • 𝟙 (X i) = f :=
  (Classical.choose_spec (hs i f)).symm

/-- The scalar of `c • 𝟙` is `c`, when the identity of `X i` is not zero. -/
theorem scalar_eq (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) {i : I}
    (hX : 𝟙 (X i) ≠ 0) {f : X i ⟶ X i} {c : k} (h : f = c • 𝟙 (X i)) : scalar hs i f = c := by
  have h1 : (scalar hs i f - c) • 𝟙 (X i) = 0 := by
    rw [sub_smul, scalar_smul_id, ← h, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hX)

/-- The scalar of the zero endomorphism is `0`. -/
theorem scalar_zero (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) {i : I}
    (hX : 𝟙 (X i) ≠ 0) : scalar hs i (0 : X i ⟶ X i) = 0 :=
  scalar_eq hs hX (zero_smul _ _).symm

/-- The scalar of the identity is `1`. -/
theorem scalar_id (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) {i : I}
    (hX : 𝟙 (X i) ≠ 0) : scalar hs i (𝟙 (X i)) = 1 :=
  scalar_eq hs hX (one_smul _ _).symm

/-- The scalar is additive. -/
theorem scalar_add (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) {i : I}
    (hX : 𝟙 (X i) ≠ 0) (f g : X i ⟶ X i) :
    scalar hs i (f + g) = scalar hs i f + scalar hs i g :=
  scalar_eq hs hX (by rw [add_smul, scalar_smul_id, scalar_smul_id])

/-- The scalar is homogeneous. -/
theorem scalar_smul (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) {i : I}
    (hX : 𝟙 (X i) ≠ 0) (c : k) (f : X i ⟶ X i) :
    scalar hs i (c • f) = c * scalar hs i f :=
  scalar_eq hs hX (by rw [mul_smul, scalar_smul_id])

/-- The scalar of a composite is the product of the scalars. -/
theorem scalar_comp (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) {i : I}
    (hX : 𝟙 (X i) ≠ 0) (f g : X i ⟶ X i) :
    scalar hs i (f ≫ g) = scalar hs i f * scalar hs i g :=
  scalar_eq hs hX (by
    conv_lhs => rw [← scalar_smul_id hs i f, ← scalar_smul_id hs i g]
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul])

/-- The scalar of a finite sum is the sum of the scalars. -/
theorem scalar_sum (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) {i : I}
    (hX : 𝟙 (X i) ≠ 0) {T : Type*} (s : Finset T) (f : T → (X i ⟶ X i)) :
    scalar hs i (∑ t ∈ s, f t) = ∑ t ∈ s, scalar hs i (f t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [scalar_zero hs hX]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, scalar_add hs hX, ih]

namespace Decomposition

variable {Z : C}

/-- A morphism from a member `X i` of a Hom-orthogonal family to a decomposed object is the sum
of its components along the summands of type `i`. -/
theorem sum_comp_proj_comp_incl [DecidableEq I] (D : Decomposition X Z) (o : HomOrthogonal X)
    (i : I) (g : X i ⟶ Z) :
    ∑ t : {j : Fin D.n // D.idx j = i}, (g ≫ D.proj i t) ≫ D.incl i t = g := by
  have h1 : ∀ t : {j : Fin D.n // D.idx j = i},
      (g ≫ D.proj i t) ≫ D.incl i t = (g ≫ D.π t.1) ≫ D.ι t.1 := by
    intro t
    rw [Category.assoc, D.proj_incl, Category.assoc]
  rw [Finset.sum_congr rfl fun t _ => h1 t]
  rw [← Finset.sum_subtype (Finset.univ.filter fun j => D.idx j = i) (p := fun j => D.idx j = i)
    (by simp) fun j => (g ≫ D.π j) ≫ D.ι j]
  rw [Finset.sum_filter]
  conv_rhs => rw [← D.comp_total g]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rfl
  · rw [o.eq_zero (Ne.symm h) (g ≫ D.π j), Limits.zero_comp]

/-- A composite through a decomposed object that starts at a member `X i` of a Hom-orthogonal
family is the sum of its components through the summands of type `i`. -/
theorem comp_eq_sum_proj_incl [DecidableEq I] (D : Decomposition X Z)
    (o : HomOrthogonal X) {W : C} (i : I) (f : X i ⟶ Z) (g : Z ⟶ W) :
    f ≫ g = ∑ t : {j : Fin D.n // D.idx j = i}, (f ≫ D.proj i t) ≫ D.incl i t ≫ g := by
  conv_lhs => rw [← D.sum_comp_proj_comp_incl o i f]
  rw [Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun t _ => Category.assoc _ _ _

end Decomposition

/-- Morphisms into a finite direct sum: if `Y` is the direct sum of the objects `W a`, with
inclusions `i a` and projections `p a`, then the dimension of `V ⟶ Y` is the sum of the
dimensions of the spaces `V ⟶ W a`. -/
theorem finrank_hom_of_sum_comp_eq_id {A : Type*} [Fintype A] {Y : C} (W : A → C)
    (i : ∀ a, W a ⟶ Y) (p : ∀ a, Y ⟶ W a) (hip : ∀ a, i a ≫ p a = 𝟙 (W a))
    (hip' : ∀ a a', a ≠ a' → i a ≫ p a' = 0) (hsum : ∑ a, p a ≫ i a = 𝟙 Y) (V : C)
    [∀ a, Module.Finite k (V ⟶ W a)] :
    Module.finrank k (V ⟶ Y) = ∑ a, Module.finrank k (V ⟶ W a) := by
  classical
  let e : (V ⟶ Y) ≃ₗ[k] (∀ a, V ⟶ W a) :=
    { toFun := fun f a => f ≫ p a
      map_add' := fun f g => by
        funext a
        simp only [Preadditive.add_comp, Pi.add_apply]
      map_smul' := fun c f => by
        funext a
        simp only [Linear.smul_comp, Pi.smul_apply, RingHom.id_apply]
      invFun := fun g => ∑ a, g a ≫ i a
      left_inv := fun f => by
        simp only [Category.assoc]
        rw [← Preadditive.comp_sum, hsum, Category.comp_id]
      right_inv := fun g => by
        funext a
        simp only
        rw [Preadditive.sum_comp, Finset.sum_eq_single a]
        · rw [Category.assoc, hip, Category.comp_id]
        · intro a' _ ha'
          rw [Category.assoc, hip' a' a ha', comp_zero]
        · intro h; exact absurd (Finset.mem_univ a) h }
  rw [e.finrank_eq, Module.finrank_pi_fintype]

namespace Decomposition

variable {Z : C}

/-- **Multiplicities under an additive functor.** Let `T` be an additive functor and `Z` a
finite direct sum of members of a Hom-orthogonal family `X` with scalar endomorphisms. Then the
dimension of `V ⟶ T Z` is the sum over `i` of the multiplicity of `X i` in `Z` times the
dimension of `V ⟶ T (X i)`. -/
theorem finrank_hom_map {E : Type*} [Category E] [Preadditive E] [Linear k E] [Fintype I]
    (T : C ⥤ E) [T.Additive] (D : Decomposition X Z) (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (hX : ∀ i, 𝟙 (X i) ≠ 0) (V : E)
    [∀ i, Module.Finite k (V ⟶ T.obj (X i))] :
    Module.finrank k (V ⟶ T.obj Z) =
      ∑ i, Module.finrank k (X i ⟶ Z) * Module.finrank k (V ⟶ T.obj (X i)) := by
  classical
  rw [finrank_hom_of_sum_comp_eq_id (fun j => T.obj (X (D.idx j))) (fun j => T.map (D.ι j))
    (fun j => T.map (D.π j)) (fun j => by rw [← T.map_comp, D.ι_π, T.map_id])
    (fun j j' h => by rw [← T.map_comp, D.ι_π_ne j j' h, T.map_zero])
    (by
      rw [← T.map_id, ← D.total, T.map_sum]
      exact Finset.sum_congr rfl fun j _ => (T.map_comp _ _).symm) V,
    D.sum_idx o hs hX fun i => Module.finrank k (V ⟶ T.obj (X i))]
  exact Finset.sum_congr rfl fun i _ => smul_eq_mul _ _

/-- **Multiplicity-free decompositions as bicones.** If `Z` is a finite direct sum of members of
a Hom-orthogonal family `X` with scalar endomorphisms and the dimension of `X i ⟶ Z` is `1` for
the indices `i` with `P i` and `0` for the others, then `Z` is the vertex of a bilimit bicone
over the members `X i` with `P i`, each taken once. -/
theorem exists_bicone_of_finrank [DecidableEq I] (D : Decomposition X Z) (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (hX : ∀ i, 𝟙 (X i) ≠ 0)
    (P : I → Prop) [DecidablePred P] [Fintype {i // P i}]
    (h : ∀ i, Module.finrank k (X i ⟶ Z) = if P i then 1 else 0) :
    ∃ b : Bicone (fun c : {i // P i} => X c.1), b.pt = Z ∧ Nonempty b.IsBilimit := by
  have hcard : ∀ c : {i // P i}, Fintype.card {j : Fin D.n // D.idx j = c.1} = 1 := fun c => by
    rw [← D.finrank_hom o hs hX c.1, h, if_pos c.2]
  choose t ht using fun c => Fintype.card_eq_one_iff.mp (hcard c)
  have hbij : Function.Bijective fun c : {i // P i} => (t c).1 := by
    constructor
    · intro c c' hcc'
      apply Subtype.ext
      have h1 : (t c).1 = (t c').1 := hcc'
      rw [← (t c).2, ← (t c').2, h1]
    · intro j
      have hP : P (D.idx j) := by
        by_contra hP
        have h0 : Fintype.card {j' : Fin D.n // D.idx j' = D.idx j} = 0 := by
          rw [← D.finrank_hom o hs hX (D.idx j), h, if_neg hP]
        exact (Fintype.card_eq_zero_iff.mp h0).false ⟨j, rfl⟩
      exact ⟨⟨D.idx j, hP⟩, congrArg Subtype.val (ht ⟨D.idx j, hP⟩ ⟨j, rfl⟩).symm⟩
  refine ⟨⟨Z, fun c => D.proj c.1 (t c), fun c => D.incl c.1 (t c), fun c c' => ?_⟩, rfl,
    ⟨isBilimitOfTotal _ ?_⟩⟩
  · by_cases hcc' : c = c'
    · subst hcc'
      rw [dif_pos rfl, D.incl_proj, if_pos rfl]
      rfl
    · rw [dif_neg hcc']
      exact o.eq_zero (fun h' => hcc' (Subtype.ext h')) _
  · change ∑ c : {i // P i}, D.proj c.1 (t c) ≫ D.incl c.1 (t c) = 𝟙 Z
    rw [← D.total]
    exact Fintype.sum_bijective _ hbij _ _ fun c => D.proj_incl c.1 (t c)

end Decomposition

end CategoryTheory.Semisimple
