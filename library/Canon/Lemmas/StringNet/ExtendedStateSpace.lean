import Canon.Lemmas.StringNet.ExtendedLabelledStateSpace
import Canon.StringNet.ExtendedStateSpace

/-!
# The state space of an extended surface: dimensions

This file computes the dimension of `StringNet.extendedStateSpace`, the state space of a
combinatorial map some of whose faces are embedded discs coloured by objects of the Drinfeld
centre, for the pointed category `TensorCat.Pointed b` of a bicharacter `b` on a finite
commutative group `G`.

## Main results

* `DirectSum.exists_linearEquiv_lof`: a bijection of the indices and isomorphisms of the
  summands give an isomorphism of direct sums.
* `StringNet.finrank_extendedStateSpace`: the dimension is the sum, over the classes of
  labellings, of the dimensions of the state spaces of the labelled surface.
* `StringNet.finrank_extendedStateSpace_pointed`: in a pointed category the dimension is the
  number of labellings of the edges by elements of `G` for which the labels around every
  face, with the degree of the colour of an embedded disc, add up to zero.
-/

universe w v u t

open scoped DirectSum in
/-- A bijection of the index sets and linear isomorphisms of the summands give a linear
isomorphism of the direct sums that carries every summand to the corresponding summand. -/
theorem DirectSum.exists_linearEquiv_lof {R : Type*} [Ring R] {ι ι' : Type*} [DecidableEq ι]
    [DecidableEq ι'] (A : ι → Type*) (B : ι' → Type*) [∀ i, AddCommGroup (A i)]
    [∀ i, Module R (A i)] [∀ j, AddCommGroup (B j)] [∀ j, Module R (B j)] (σ : ι ≃ ι')
    (e : ∀ i, A i ≃ₗ[R] B (σ i)) :
    ∃ T : (⨁ i, A i) ≃ₗ[R] ⨁ j, B j,
      ∀ i x, T (DirectSum.lof R ι A i x) = DirectSum.lof R ι' B (σ i) (e i x) := by
  let f : (⨁ i, A i) →ₗ[R] ⨁ j, B j :=
    DirectSum.toModule R ι _ fun i => DirectSum.lof R ι' B (σ i) ∘ₗ (e i).toLinearMap
  have hf : ∀ i x, f (DirectSum.lof R ι A i x) = DirectSum.lof R ι' B (σ i) (e i x) :=
    fun i x => DirectSum.toModule_lof R i x
  have key : ∀ i, DirectSum.component R ι' B (σ i) ∘ₗ f =
      (e i).toLinearMap ∘ₗ DirectSum.component R ι A i := by
    intro i
    refine DirectSum.linearMap_ext R fun i₁ => LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, hf, LinearEquiv.coe_coe]
    by_cases h : i₁ = i
    · subst h
      rw [DirectSum.component.lof_self, DirectSum.component.lof_self]
    · rw [(DirectSum.component.of R (σ i) (σ i₁) (e i₁ x)).trans
          (dif_neg fun h' => h (σ.injective h')),
        (DirectSum.component.of R i i₁ x).trans (dif_neg h), map_zero]
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    refine DirectSum.ext_component R fun i => ?_
    have h := LinearMap.congr_fun (key i) x
    rw [LinearMap.comp_apply, hx, map_zero, LinearMap.comp_apply, LinearEquiv.coe_coe] at h
    rw [map_zero]
    exact (e i).map_eq_zero_iff.1 h.symm
  have hsurj : Function.Surjective f := by
    intro y
    induction y using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero f⟩
    | of j y =>
      obtain ⟨i, rfl⟩ := σ.surjective j
      exact ⟨DirectSum.lof R ι A i ((e i).symm y), by
        rw [hf, LinearEquiv.apply_symm_apply]
        rfl⟩
    | add y y' hy hy' =>
      obtain ⟨x, rfl⟩ := hy
      obtain ⟨x', rfl⟩ := hy'
      exact ⟨x + x', map_add f x x'⟩
  exact ⟨LinearEquiv.ofBijective f ⟨hinj, hsurj⟩, hf⟩

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat CombinatorialMapB
open scoped TensorProduct DirectSum

section General

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f}) (Y : F → Option (Center C))

/-- The dimension of the state space of a coloured extended surface is the sum, over the
classes of labellings by simple objects, of the dimensions of the state spaces of the
labelled surface. -/
theorem finrank_extendedStateSpace [Fintype (E → SimpleClass C)]
    [∀ X Y : C, Module.Finite k (X ⟶ Y)] :
    Module.finrank k (extendedStateSpace k C M o base Y) =
      ∑ l : E → SimpleClass C,
        Module.finrank k (extendedLabelledStateSpace k M o base Y fun e => (l e).out) := by
  classical
  exact Module.finrank_directSum k
    (fun l : E → SimpleClass C => extendedLabelledStateSpace k M o base Y fun e => (l e).out)

end General

section Pointed

open TensorCat.Pointed

variable {k : Type v} [Field k] {G : Type u} [AddCommGroup G] {b : Bicharacter G k}
  [PivotalCategoryB (Pointed b)]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f}) (Y : F → Option (Center (Pointed b)))

/-- In a pointed category of a finite group `G`, the dimension of the state space of a
coloured extended surface is the number of labellings of the edges by elements of `G` such
that for every face the labels of its sides, negated on the sides that are not positive, and
the degree of the colour of the face if it is an embedded disc, add up to zero. -/
theorem finrank_extendedStateSpace_pointed [Finite G] :
    Module.finrank k (extendedStateSpace k (Pointed b) M o base Y) =
      Nat.card {c : E → G // ∀ f, ((Y f).elim 0 fun y => y.1.deg) +
        ((walk M (base.1 f)).map fun d =>
          if o.1 d = true then c (M.edge d) else -c (M.edge d)).sum = 0} := by
  classical
  have : Finite E := Finite.of_surjective _ M.edge_surjective
  have := Fintype.ofFinite G
  have := Fintype.ofFinite E
  have := fun x y : Pointed b => finite_hom x y
  rw [finrank_extendedStateSpace]
  simp_rw [finrank_extendedLabelledStateSpace_pointed, deg_out]
  rw [Finset.sum_boole, Nat.cast_id, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquiv
    (Equiv.arrowCongr (Equiv.refl E) (simpleClassEquiv (b := b))) fun l => Iff.rfl)

end Pointed

end StringNet
