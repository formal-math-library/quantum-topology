import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Multiplicities in semisimple objects

Let `C` be a linear category over a field `k`. An object `A` is treated as semisimple by giving
an isomorphism `e : A ≅ ⨁ S` with a finite family `S` of simple objects; no class of semisimple
categories is introduced here, so that the lemmas apply to any definition of one.

## Main results

* `CategoryTheory.Semisimple.finrank_hom_of_iso_biproduct`: over an algebraically closed field
  the dimension of `W ⟶ A`, `W` simple, is the number of summands isomorphic to `W`.
* `CategoryTheory.Semisimple.finrank_hom_comm_of_iso_biproduct`: `dim (W ⟶ A) = dim (A ⟶ W)`.
* `CategoryTheory.Semisimple.cyclic_biproduct`, `cyclic_id_eq_sum_finrank`: a family of additive
  maps `τ A : End A → M` with `τ (f ≫ g) = τ (g ≫ f)` satisfies
  `τ A (𝟙 A) = ∑ w, dim (rep w ⟶ A) • τ (rep w) (𝟙 (rep w))`, the sum over representatives of
  the simple objects.
* `CategoryTheory.Semisimple.simple_of_finrank_end_eq_one`: a semisimple object with
  one-dimensional endomorphism space is simple.
-/

open CategoryTheory CategoryTheory.Limits Module

universe v u

namespace CategoryTheory.Semisimple

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

section Biproduct

variable {ι : Type} [Fintype ι] (S : ι → C) [HasBiproduct S]

/-- Morphisms into a finite biproduct are families of morphisms into the summands,
as a linear equivalence. -/
noncomputable def homBiproductEquiv (W : C) : (W ⟶ ⨁ S) ≃ₗ[k] (∀ i, W ⟶ S i) where
  toFun f i := f ≫ biproduct.π S i
  map_add' f g := by ext i; simp
  map_smul' r f := by ext i; simp
  invFun g := ∑ i, g i ≫ biproduct.ι S i
  left_inv f := by
    simp only [Category.assoc]
    rw [← Preadditive.comp_sum, biproduct.total, Category.comp_id]
  right_inv g := by
    classical
    ext i
    simp [Preadditive.sum_comp, biproduct.ι_π, comp_dite]

/-- Morphisms out of a finite biproduct are families of morphisms out of the summands,
as a linear equivalence. -/
noncomputable def biproductHomEquiv (W : C) : (⨁ S ⟶ W) ≃ₗ[k] (∀ i, S i ⟶ W) where
  toFun f i := biproduct.ι S i ≫ f
  map_add' f g := by ext i; simp
  map_smul' r f := by ext i; simp
  invFun g := ∑ i, biproduct.π S i ≫ g i
  left_inv f := by
    simp only [← Category.assoc]
    rw [← Preadditive.sum_comp, biproduct.total, Category.id_comp]
  right_inv g := by
    classical
    ext i
    simp [Preadditive.comp_sum, biproduct.ι_π_assoc, dite_comp]

/-- A family of maps on endomorphisms that is additive and cyclic (`τ (f ≫ g) = τ (g ≫ f)` for
`f : A ⟶ B`, `g : B ⟶ A`) is additive over a finite biproduct: its value on an endomorphism is
the sum of its values on the diagonal blocks. -/
theorem cyclic_biproduct {M : Type*} [AddCommMonoid M] (τ : ∀ A : C, (A ⟶ A) → M)
    (hzero : ∀ A : C, τ A 0 = 0)
    (hadd : ∀ (A : C) (f g : A ⟶ A), τ A (f + g) = τ A f + τ A g)
    (hcyc : ∀ (A B : C) (f : A ⟶ B) (g : B ⟶ A), τ A (f ≫ g) = τ B (g ≫ f))
    (f : ⨁ S ⟶ ⨁ S) :
    τ (⨁ S) f = ∑ i, τ (S i) (biproduct.ι S i ≫ f ≫ biproduct.π S i) := by
  have hsum : ∀ (s : Finset ι) (g : ι → (⨁ S ⟶ ⨁ S)),
      τ (⨁ S) (∑ i ∈ s, g i) = ∑ i ∈ s, τ (⨁ S) (g i) := by
    classical
    intro s g
    induction s using Finset.induction_on with
    | empty => simp [hzero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]
  calc τ (⨁ S) f = τ (⨁ S) (∑ i, (f ≫ biproduct.π S i) ≫ biproduct.ι S i) := by
        simp only [Category.assoc]
        rw [← Preadditive.comp_sum, biproduct.total, Category.comp_id]
    _ = ∑ i, τ (⨁ S) ((f ≫ biproduct.π S i) ≫ biproduct.ι S i) := hsum _ _
    _ = ∑ i, τ (S i) (biproduct.ι S i ≫ f ≫ biproduct.π S i) :=
        Finset.sum_congr rfl fun i _ => hcyc _ _ _ _

variable [IsAlgClosed k] [HasKernels C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]

open scoped Classical in
/-- Over an algebraically closed field, the dimension of the space of morphisms from a simple
object `W` to a finite biproduct of simple objects is the number of summands isomorphic
to `W`. -/
theorem finrank_hom_biproduct (W : C) [Simple W] [∀ i, Simple (S i)] :
    finrank k (W ⟶ ⨁ S) = (Finset.univ.filter fun i => Nonempty (W ≅ S i)).card := by
  rw [(homBiproductEquiv (k := k) S W).finrank_eq, finrank_pi_fintype, Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ => finrank_hom_simple_simple k W (S i)

open scoped Classical in
/-- Over an algebraically closed field, the dimension of the space of morphisms from a finite
biproduct of simple objects to a simple object `W` is the number of summands isomorphic
to `W`. -/
theorem finrank_biproduct_hom (W : C) [Simple W] [∀ i, Simple (S i)] :
    finrank k (⨁ S ⟶ W) = (Finset.univ.filter fun i => Nonempty (W ≅ S i)).card := by
  rw [(biproductHomEquiv (k := k) S W).finrank_eq, finrank_pi_fintype, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [finrank_hom_simple_simple k (S i) W]
  exact if_congr ⟨fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ => ⟨e.symm⟩⟩ rfl rfl

end Biproduct

section Decomposition

variable [IsAlgClosed k] [HasKernels C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
variable {ι : Type} [Fintype ι] {S : ι → C} [HasBiproduct S] [∀ i, Simple (S i)] {A : C}

open scoped Classical in
/-- The multiplicity of a simple object `W` in an object `A` isomorphic to a finite biproduct of
simple objects, counted with morphisms into `A`. -/
theorem finrank_hom_of_iso_biproduct (e : A ≅ ⨁ S) (W : C) [Simple W] :
    finrank k (W ⟶ A) = (Finset.univ.filter fun i => Nonempty (W ≅ S i)).card := by
  rw [(Linear.homCongr k (Iso.refl W) e).finrank_eq, finrank_hom_biproduct]

open scoped Classical in
/-- The multiplicity of a simple object `W` in an object `A` isomorphic to a finite biproduct of
simple objects, counted with morphisms out of `A`. -/
theorem finrank_hom_of_iso_biproduct' (e : A ≅ ⨁ S) (W : C) [Simple W] :
    finrank k (A ⟶ W) = (Finset.univ.filter fun i => Nonempty (W ≅ S i)).card := by
  rw [(Linear.homCongr k e (Iso.refl W)).finrank_eq, finrank_biproduct_hom]

/-- For an object `A` isomorphic to a finite biproduct of simple objects and a simple object
`W`, the spaces of morphisms `W ⟶ A` and `A ⟶ W` have the same dimension. -/
theorem finrank_hom_comm_of_iso_biproduct (e : A ≅ ⨁ S) (W : C) [Simple W] :
    finrank k (W ⟶ A) = finrank k (A ⟶ W) := by
  classical
  rw [finrank_hom_of_iso_biproduct e, finrank_hom_of_iso_biproduct' e]

/-- If a simple object `W` occurs exactly once in an object `A` isomorphic to a finite biproduct
of simple objects, then the composite of nonzero morphisms `W ⟶ A` and `A ⟶ W` is nonzero. -/
theorem comp_ne_zero_of_finrank_eq_one (e : A ≅ ⨁ S) (W : C) [Simple W]
    (h : finrank k (W ⟶ A) = 1) {f : W ⟶ A} {g : A ⟶ W} (hf : f ≠ 0) (hg : g ≠ 0) :
    f ≫ g ≠ 0 := by
  classical
  have h' : finrank k (A ⟶ W) = 1 := (finrank_hom_comm_of_iso_biproduct e W).symm.trans h
  have h'' : finrank k (W ⟶ A) = 1 := h
  rw [finrank_hom_of_iso_biproduct e] at h
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (h ▸ Nat.one_pos)
  obtain ⟨j⟩ := (Finset.mem_filter.mp hi).2
  -- a split inclusion and projection through the summand `S i ≅ W`
  set f₀ : W ⟶ A := j.hom ≫ biproduct.ι S i ≫ e.inv with hf₀
  set g₀ : A ⟶ W := e.hom ≫ biproduct.π S i ≫ j.inv with hg₀
  have h₀ : f₀ ≫ g₀ = 𝟙 W := by simp [hf₀, hg₀]
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' (K := k) f hf).mp h'' f₀
  obtain ⟨b, hb⟩ := (finrank_eq_one_iff_of_nonzero' (K := k) g hg).mp h' g₀
  intro hfg
  have : (𝟙 W : W ⟶ W) = 0 := by
    rw [← h₀, ← ha, ← hb]
    simp [hfg]
  exact id_nonzero W this

/-- An object isomorphic to a finite biproduct of simple objects whose endomorphism space is
one-dimensional is simple. -/
theorem simple_of_finrank_end_eq_one (e : A ≅ ⨁ S) (h : finrank k (A ⟶ A) = 1) : Simple A := by
  classical
  have h₁ : finrank k (⨁ S ⟶ ⨁ S) = 1 := by
    rw [← h]; exact (Linear.homCongr k e e).finrank_eq.symm
  have h₂ : finrank k (⨁ S ⟶ ⨁ S) = ∑ i, finrank k (⨁ S ⟶ S i) := by
    rw [(homBiproductEquiv (k := k) S (⨁ S)).finrank_eq, finrank_pi_fintype]
  have h₃ : ∀ i, 1 ≤ finrank k (⨁ S ⟶ S i) := by
    intro i
    rw [← finrank_hom_comm_of_iso_biproduct (Iso.refl _) (S i),
      finrank_hom_of_iso_biproduct (Iso.refl _) (S i)]
    exact Finset.card_pos.mpr ⟨i, by simpa using ⟨Iso.refl (S i)⟩⟩
  have h₄ : Fintype.card ι ≤ 1 := by
    calc Fintype.card ι = ∑ _i : ι, 1 := by simp
      _ ≤ ∑ i, finrank k (⨁ S ⟶ S i) := Finset.sum_le_sum fun i _ => h₃ i
      _ = 1 := by rw [← h₂, h₁]
  have h₅ : Fintype.card ι ≠ 0 := by
    intro h0
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
    rw [h₂, Finset.univ_eq_empty, Finset.sum_empty] at h₁
    exact zero_ne_one h₁
  obtain ⟨u⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp (by omega : Fintype.card ι = 1)
  exact Simple.of_iso (e ≪≫ biproductUniqueIso S)

/-- **Additivity of a cyclic trace over simple classes.** Let `τ` be an additive cyclic family
of maps on endomorphisms, let `rep` be a family of pairwise non-isomorphic simple objects such
that every simple object is isomorphic to a member, and let `A` be isomorphic to a finite
biproduct of simple objects. Then `τ A (𝟙 A)` is the sum over the family of the multiplicity
`dim Hom(rep w, A)` times `τ (rep w) (𝟙 (rep w))`. -/
theorem cyclic_id_eq_sum_finrank {M : Type*} [AddCommMonoid M] (τ : ∀ A : C, (A ⟶ A) → M)
    (hzero : ∀ A : C, τ A 0 = 0)
    (hadd : ∀ (A : C) (f g : A ⟶ A), τ A (f + g) = τ A f + τ A g)
    (hcyc : ∀ (A B : C) (f : A ⟶ B) (g : B ⟶ A), τ A (f ≫ g) = τ B (g ≫ f))
    {I : Type*} [Fintype I] (rep : I → C) [∀ w, Simple (rep w)]
    (hcomplete : ∀ X : C, Simple X → ∃ w, Nonempty (X ≅ rep w))
    (hirred : ∀ w w', Nonempty (rep w ≅ rep w') → w = w')
    (e : A ≅ ⨁ S) :
    τ A (𝟙 A) = ∑ w, finrank k (rep w ⟶ A) • τ (rep w) (𝟙 (rep w)) := by
  classical
  choose w hw using fun i => hcomplete (S i) inferInstance
  have hiso : ∀ (X Y : C), Nonempty (X ≅ Y) → τ X (𝟙 X) = τ Y (𝟙 Y) := by
    rintro X Y ⟨j⟩
    rw [← j.hom_inv_id, hcyc, j.inv_hom_id]
  have hmult : ∀ v, finrank k (rep v ⟶ A) = (Finset.univ.filter fun i => w i = v).card := by
    intro v
    rw [finrank_hom_of_iso_biproduct e]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j⟩
      exact hirred _ _ ⟨(hw i).some.symm ≪≫ j.symm⟩
    · rintro rfl
      exact ⟨(hw i).some.symm⟩
  calc τ A (𝟙 A) = τ (⨁ S) (𝟙 _) := hiso _ _ ⟨e⟩
    _ = ∑ i, τ (S i) (𝟙 _) := by
        rw [cyclic_biproduct S τ hzero hadd hcyc]
        simp
    _ = ∑ i, τ (rep (w i)) (𝟙 _) := Finset.sum_congr rfl fun i _ => hiso _ _ (hw i)
    _ = ∑ v, ∑ i ∈ Finset.univ.filter (fun i => w i = v), τ (rep v) (𝟙 _) :=
        (Finset.sum_fiberwise' Finset.univ w fun v => τ (rep v) (𝟙 (rep v))).symm
    _ = ∑ v, finrank k (rep v ⟶ A) • τ (rep v) (𝟙 (rep v)) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_const, hmult]

end Decomposition

end CategoryTheory.Semisimple
