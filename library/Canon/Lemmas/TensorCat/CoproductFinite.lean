/-
Coproducts of nonzero objects in a linear category with finite-dimensional endomorphisms.
-/
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Simple
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Coproducts of families of nonzero objects

Let `c` be a colimit cofan over a family `S : ι → C` of objects of a category with zero
morphisms, preadditive where sums of morphisms occur.

* `TensorCat.cofanProj`: the projection of `c.pt` to the summand `S i`.
* `TensorCat.cofanIdem`: the endomorphism of `c.pt` that projects to `S i` and includes back;
  these are pairwise orthogonal idempotents.
* `TensorCat.cofanIdem_injective`: when no `S i` is a zero object these idempotents are
  pairwise distinct.
* `TensorCat.linearIndependent_cofanIdem`: over a field `k`, when no `S i` is a zero object
  these idempotents are linearly independent.
* `TensorCat.finite_of_isColimit_cofan`: hence `ι` is finite as soon as the endomorphisms of
  `c.pt` are finite dimensional over `k`.
* `TensorCat.exists_bicone_of_isColimit_cofan`: a coproduct of a family of objects with a
  property `P`, none of them zero, whose endomorphisms are finite dimensional, is the point of
  a bilimit bicone over a family indexed by some `Fin n` of objects with `P`.
* `TensorCat.exists_cofan_of_bicone`: conversely the point of a bilimit bicone over a finite
  family is a coproduct of the family.
* `TensorCat.exists_cofan_sum_of_binaryBicone`: a binary coproduct of two coproducts is a
  coproduct of the two families taken together.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe w w' v u

variable {C : Type u} [Category.{v} C]

section Idempotents

variable [HasZeroMorphisms C] {ι : Type w} {S : ι → C} {c : Cofan S}

open Classical in
/-- The projection of a coproduct to one of its summands: it restricts to the identity on the
summand `S i` and to zero on every other summand. -/
noncomputable def cofanProj (hc : IsColimit c) (i : ι) : c.pt ⟶ S i :=
  Cofan.IsColimit.desc hc fun j => if h : j = i then eqToHom (congrArg S h) else 0

open Classical in
/-- An inclusion of a coproduct followed by a projection is an identity or zero. -/
theorem cofan_inj_cofanProj (hc : IsColimit c) (i j : ι) :
    c.inj j ≫ cofanProj hc i = if h : j = i then eqToHom (congrArg S h) else 0 := by
  simp [cofanProj]

/-- The inclusion of a summand followed by the projection to it is the identity. -/
@[simp]
theorem cofan_inj_cofanProj_self (hc : IsColimit c) (i : ι) :
    c.inj i ≫ cofanProj hc i = 𝟙 (S i) := by
  simp [cofan_inj_cofanProj]

/-- The inclusion of a summand followed by the projection to another summand is zero. -/
theorem cofan_inj_cofanProj_of_ne (hc : IsColimit c) {i j : ι} (h : j ≠ i) :
    c.inj j ≫ cofanProj hc i = 0 := by
  simp [cofan_inj_cofanProj, h]

/-- The idempotent endomorphism of a coproduct attached to the summand `S i`: project to
`S i`, then include. -/
noncomputable def cofanIdem (hc : IsColimit c) (i : ι) : c.pt ⟶ c.pt :=
  cofanProj hc i ≫ c.inj i

/-- Cutting the idempotent of the summand `S i` down to the summand `S j` gives the identity
when `i = j`. -/
theorem cofan_inj_cofanIdem_cofanProj_self (hc : IsColimit c) (i : ι) :
    c.inj i ≫ cofanIdem hc i ≫ cofanProj hc i = 𝟙 (S i) := by
  simp [cofanIdem]

/-- Cutting the idempotent of the summand `S i` down to another summand `S j` gives zero. -/
theorem cofan_inj_cofanIdem_cofanProj_of_ne (hc : IsColimit c) {i j : ι} (h : j ≠ i) :
    c.inj j ≫ cofanIdem hc i ≫ cofanProj hc j = 0 := by
  rw [cofanIdem, ← Category.assoc, ← Category.assoc, cofan_inj_cofanProj_of_ne hc h, zero_comp,
    zero_comp]

/-- The idempotents attached to the summands of a coproduct of objects that are not zero
objects are pairwise distinct. -/
theorem cofanIdem_injective (hc : IsColimit c) (hS : ∀ i, ¬ IsZero (S i)) :
    Function.Injective (cofanIdem hc) := by
  intro i j hij
  by_contra hne
  have h1 := cofan_inj_cofanIdem_cofanProj_self hc i
  rw [hij, cofan_inj_cofanIdem_cofanProj_of_ne hc hne] at h1
  exact hS i ((IsZero.iff_id_eq_zero _).2 h1.symm)

end Idempotents

section Preadditive

variable [Preadditive C] {ι : Type w} {S : ι → C} {c : Cofan S}

/-- Over a field `k`, the idempotents attached to the summands of a coproduct of objects that
are not zero objects are linearly independent endomorphisms of the coproduct. -/
theorem linearIndependent_cofanIdem (k : Type w') [Field k] [Linear k C] (hc : IsColimit c)
    (hS : ∀ i, ¬ IsZero (S i)) : LinearIndependent k (cofanIdem hc) := by
  classical
  rw [linearIndependent_iff']
  intro s a ha j hj
  have h1 : c.inj j ≫ (∑ i ∈ s, a i • cofanIdem hc i) ≫ cofanProj hc j = a j • 𝟙 (S j) := by
    rw [Preadditive.sum_comp, Preadditive.comp_sum, Finset.sum_eq_single j]
    · rw [Linear.smul_comp, Linear.comp_smul, cofan_inj_cofanIdem_cofanProj_self]
    · intro i _ hij
      rw [Linear.smul_comp, Linear.comp_smul,
        cofan_inj_cofanIdem_cofanProj_of_ne hc (Ne.symm hij), smul_zero]
    · intro hj'
      exact absurd hj hj'
  rw [ha, zero_comp, comp_zero] at h1
  by_contra haj
  have h2 : 𝟙 (S j) = 0 := by
    have := congrArg (fun f => (a j)⁻¹ • f) h1
    simpa [smul_smul, inv_mul_cancel₀ haj] using this.symm
  exact hS j ((IsZero.iff_id_eq_zero _).2 h2)

/-- A family of objects, none of them a zero object, that has a coproduct whose endomorphisms
are finite dimensional over a field is a finite family. -/
theorem finite_of_isColimit_cofan (k : Type w') [Field k] [Linear k C] (hc : IsColimit c)
    (hS : ∀ i, ¬ IsZero (S i)) [Module.Finite k (c.pt ⟶ c.pt)] : Finite ι :=
  (linearIndependent_cofanIdem k hc hS).finite_of_isNoetherian

/-- A coproduct of a family of objects with a property `P`, none of them a zero object, whose
endomorphisms are finite dimensional over a field, is the point of a bilimit bicone over a
family of objects with `P` indexed by some `Fin n`. -/
theorem exists_bicone_of_isColimit_cofan (k : Type w') [Field k] [Linear k C] (P : C → Prop)
    (hc : IsColimit c) (hP : ∀ i, P (S i)) (hS : ∀ i, ¬ IsZero (S i))
    [Module.Finite k (c.pt ⟶ c.pt)] :
    ∃ (n : ℕ) (T : Fin n → C) (b : Bicone T),
      (∀ i, P (T i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (c.pt ≅ b.pt) := by
  have : Finite ι := finite_of_isColimit_cofan k hc hS
  cases nonempty_fintype ι
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let b : Bicone S := Bicone.ofColimitCocone hc
  have hb : b.IsBilimit := biconeIsBilimitOfColimitCoconeOfIsColimit hc
  exact ⟨Fintype.card ι, S ∘ e, b.whisker e, fun i => hP (e i),
    ⟨(b.whiskerIsBilimitIff e).symm hb⟩, ⟨Iso.refl _⟩⟩

end Preadditive

section ZeroMorphisms

variable [HasZeroMorphisms C]

/-- The point of a bilimit bicone over a finite family is a coproduct of the family, here
indexed by a lift of `Fin n` to any universe. -/
theorem exists_cofan_of_bicone {n : ℕ} {T : Fin n → C} (b : Bicone T) (hb : b.IsBilimit) :
    ∃ c : Cofan (fun i : ULift.{w} (Fin n) => T i.down), Nonempty (IsColimit c) ∧
      Nonempty (b.pt ≅ c.pt) := by
  let e : ULift.{w} (Fin n) ≃ Fin n := Equiv.ulift
  have h := (b.whiskerIsBilimitIff e).symm hb
  exact ⟨(b.whisker e).toCocone, ⟨h.isColimit⟩, ⟨Iso.refl _⟩⟩

/-- A binary coproduct of the points of two colimit cofans is a coproduct of the two families
taken together, indexed by the disjoint union of the two index types. -/
theorem exists_cofan_sum_of_binaryBicone {ι₁ ι₂ : Type w} {S₁ : ι₁ → C} {S₂ : ι₂ → C}
    {c₁ : Cofan S₁} {c₂ : Cofan S₂} (h₁ : IsColimit c₁) (h₂ : IsColimit c₂)
    (b : BinaryBicone c₁.pt c₂.pt) (hb : b.IsBilimit) :
    ∃ c : Cofan (Sum.elim S₁ S₂), Nonempty (IsColimit c) ∧ c.pt = b.pt := by
  let inj : ∀ x : ι₁ ⊕ ι₂, Sum.elim S₁ S₂ x ⟶ b.pt :=
    fun x => Sum.rec (motive := fun x => Sum.elim S₁ S₂ x ⟶ b.pt) (fun i => c₁.inj i ≫ b.inl)
      (fun j => c₂.inj j ≫ b.inr) x
  let f₁ : ∀ t : Cofan (Sum.elim S₁ S₂), ∀ i, S₁ i ⟶ t.pt := fun t i => t.inj (Sum.inl i)
  let f₂ : ∀ t : Cofan (Sum.elim S₁ S₂), ∀ j, S₂ j ⟶ t.pt := fun t j => t.inj (Sum.inr j)
  let d : ∀ t : Cofan (Sum.elim S₁ S₂), b.pt ⟶ t.pt := fun t =>
    hb.isColimit.desc (BinaryCofan.mk (Cofan.IsColimit.desc h₁ (f₁ t))
      (Cofan.IsColimit.desc h₂ (f₂ t)))
  have hl : ∀ t : Cofan (Sum.elim S₁ S₂), b.inl ≫ d t = Cofan.IsColimit.desc h₁ (f₁ t) :=
    fun t => hb.isColimit.fac (BinaryCofan.mk _ _) ⟨WalkingPair.left⟩
  have hr : ∀ t : Cofan (Sum.elim S₁ S₂), b.inr ≫ d t = Cofan.IsColimit.desc h₂ (f₂ t) :=
    fun t => hb.isColimit.fac (BinaryCofan.mk _ _) ⟨WalkingPair.right⟩
  refine ⟨Cofan.mk b.pt inj, ⟨Cofan.IsColimit.mk _ d ?_ ?_⟩, rfl⟩
  · intro t x
    cases x with
    | inl i =>
      show (c₁.inj i ≫ b.inl) ≫ d t = f₁ t i
      rw [Category.assoc, hl, Cofan.IsColimit.fac]
    | inr j =>
      show (c₂.inj j ≫ b.inr) ≫ d t = f₂ t j
      rw [Category.assoc, hr, Cofan.IsColimit.fac]
  · intro t m hm
    refine BinaryCofan.IsColimit.hom_ext hb.isColimit ?_ ?_
    · show b.inl ≫ m = b.inl ≫ d t
      rw [hl]
      refine Cofan.IsColimit.hom_ext h₁ _ _ fun i => ?_
      have h : (c₁.inj i ≫ b.inl) ≫ m = f₁ t i := hm (Sum.inl i)
      rw [Cofan.IsColimit.fac, ← Category.assoc, h]
    · show b.inr ≫ m = b.inr ≫ d t
      rw [hr]
      refine Cofan.IsColimit.hom_ext h₂ _ _ fun j => ?_
      have h : (c₂.inj j ≫ b.inr) ≫ m = f₂ t j := hm (Sum.inr j)
      rw [Cofan.IsColimit.fac, ← Category.assoc, h]

end ZeroMorphisms

end TensorCat
