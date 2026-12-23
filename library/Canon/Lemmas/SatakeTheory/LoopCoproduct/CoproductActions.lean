/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.LoopCoproduct.CoproductAlong
import Canon.Lemmas.SatakeTheory.LoopCoproduct.Retractions

/-!
# Coproducts and the actions of classes

On a closed subset let the inverse images of `y`, `xᵢ` and `xᵢ'` act on a family `w` of classes of a
module. If `m^* y = ∑ π^* xᵢ ∪ π'^* xᵢ'`, the first acts as the sum of the composites of the others;
conversely, if it does on families that detect classes, the identity holds.

## Main definitions

* `SatakeTheory.IsActedOn`

## Main results

* `SatakeTheory.IsCoproductAlong.action_eq`
* `SatakeTheory.isCoproductAlong_of_detect`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement LanglandsSatake
  DerivedCategory TopologicalSpace

noncomputable section

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard
  preservesFiniteLimits_transferPullback preservesFiniteColimits_transferPullback

variable {k : Type u} [Field k] [CharZero k] {X X' R : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [IsProper X.hom] [Smooth X'.hom] [IsProper X'.hom] {S : Set X.left}
  {hS : IsClosed S} {S' : Set X'.left} {hS' : IsClosed S'} {m π : R ⟶ X} {π' : R ⟶ X'}
  [Smooth m.left] [Smooth π.left] [Smooth π'.left] [Smooth R.hom]
  {y : ∀ a, closedCohomology X hS a} {r : ℕ} {p q : Fin r → ℕ}
  {x : ∀ i, closedCohomology X hS (p i)} {x' : ∀ i, closedCohomology X' hS' (q i)}
  {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf R))}
  {t : (singleFunctor _ 0).obj (structureModule R) ⟶ K} {Z : Closeds R.left}

variable (m π π' y x x' t) in
/-- The inverse images of `y`, `xᵢ'` and `xᵢ` act on the families `w`, `w` and `w₁ i` of classes of
a module, with results `wy`, `w₁` and `w₂`. -/
structure IsActedOn {M : SheafOfModules.{u} (differentialOperatorSheaf R)}
    (w : ∀ n, Ext (structureModule R) M n) (wy : ℕ → ∀ n, Ext (structureModule R) M n)
    (w₁ w₂ : Fin r → ∀ n, Ext (structureModule R) M n) : Prop where
  inverse : ∀ a z, IsInverseImage m (y a) t z → IsFamilyCup t z w (wy a)
  second : ∀ i z, IsInverseImage π' (x' i) t z → IsFamilyCup t z w (w₁ i)
  first : ∀ i z, IsInverseImage π (x i) t z → IsFamilyCup t z (w₁ i) (w₂ i)

variable {M : SheafOfModules.{u} (differentialOperatorSheaf R)}
  {w : ∀ n, Ext (structureModule R) M n} {wy : ℕ → ∀ n, Ext (structureModule R) M n}
  {w₁ w₂ : Fin r → ∀ n, Ext (structureModule R) M n}

/-- Sums of products of inverse images act as the sums of the composites of the actions. -/
theorem IsActedOn.isFamilyCup_sum (hw : IsActedOn m π π' y x x' t w wy w₁ w₂)
    (ht : IsConstantComplex Z t) (hM : IsHolonomicDModule M)
    (hZ : ∀ V : R.left.Opens, Disjoint (V : Set R.left) Z → IsZeroOn M V)
    {z : ∀ i, ShiftedHom ((singleFunctor _ 0).obj (structureModule R)) K ((p i + q i : ℕ) : ℤ)}
    (hz : ∀ i, IsCupOfInverseImages π π' (x i) (x' i) t (z i)) (a : ℕ) :
    IsFamilyCup t (∑ i, Pi.single (M := fun a : ℕ => ShiftedHom _ K (a : ℤ)) (p i + q i) (z i) a) w
      (∑ i with p i + q i = a, w₂ i) := by
  refine IsFamilyCup.sum_single (fun i => ?_) (fun n =>
    (ht.2 _ (holonomicOn_single hM hZ n) _).exists) (ht.injective_comp hM hZ) a
  obtain ⟨y₁, y₂, h₁, h₂, h₃⟩ := hz i
  exact IsFamilyCup.comp_class h₃ (hw.second i _ h₂) (hw.first i _ h₁) (ht.injective_comp hM hZ)

/-- **If `m^* y = ∑ π^* xᵢ ∪ π'^* xᵢ'`, the actions agree.** -/
theorem IsCoproductAlong.action_eq (h : IsCoproductAlong π π' m y x x' t)
    (hw : IsActedOn m π π' y x x' t w wy w₁ w₂) (ht : IsConstantComplex Z t)
    (hM : IsHolonomicDModule M)
    (hZ : ∀ V : R.left.Opens, Disjoint (V : Set R.left) Z → IsZeroOn M V) (a : ℕ) :
    wy a = ∑ i with p i + q i = a, w₂ i := by
  obtain ⟨z, hz, hy⟩ := h
  exact (hw.inverse a _ (hy a)).eq (hw.isFamilyCup_sum ht hM hZ hz a) (ht.injective_comp hM hZ)

variable [IsAlgClosed k] (hR : smoothSeparated k R) (hX : smoothSeparated k X)
  (hX' : smoothSeparated k X')

include hR hX hX' in
/-- Cup products of inverse images exist. -/
theorem exists_isCupOfInverseImages (ht : IsConstantComplex Z t) (hπ : ∀ p ∈ Z, π.left p ∈ S)
    (hπ' : ∀ p ∈ Z, π'.left p ∈ S') {p q : ℕ} (x : closedCohomology X hS p)
    (x' : closedCohomology X' hS' q) : ∃ z, IsCupOfInverseImages π π' x x' t z := by
  obtain ⟨_, _⟩ := isTriangulated_holonomicOn R Z
  obtain ⟨y₁, h₁, -⟩ := existsUnique_isInverseImage hR hX ht hπ x
  obtain ⟨y₂, h₂, -⟩ := existsUnique_isInverseImage hR hX' ht hπ' x'
  obtain ⟨g, hg, -⟩ := ht.2 _ ((holonomicOn R Z).le_shift (q : ℤ) _ ht.1) y₂
  exact ⟨_, y₁, y₂, h₁, h₂, g, hg, rfl⟩

include hR hX hX' in
set_option maxHeartbeats 400000 in
-- the classes of a closed subset are compared by unfolding
/-- **If the actions agree on classes of modules that detect classes,
`m^* y = ∑ π^* xᵢ ∪ π'^* xᵢ'`** on a smaller closed subset. -/
theorem isCoproductAlong_of_detect (ht : IsConstantComplex Z t) (hm : ∀ p ∈ Z, m.left p ∈ S)
    (hπ : ∀ p ∈ Z, π.left p ∈ S) (hπ' : ∀ p ∈ Z, π'.left p ∈ S') {W : Closeds R.left} (hW : W ≤ Z)
    {K' : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf R))} {f : K ⟶ K'}
    (ht' : IsConstantComplex W (t ≫ f))
    (hdetect : ∀ (a : ℕ) (δ : ShiftedHom ((singleFunctor _ 0).obj (structureModule R)) K (a : ℤ)),
      (∀ {M : SheafOfModules.{u} (differentialOperatorSheaf R)}, IsHolonomicDModule M →
        (∀ V : R.left.Opens, Disjoint (V : Set R.left) Z → IsZeroOn M V) →
        ∀ {w : ∀ n, Ext (structureModule R) M n} {wy : ℕ → ∀ n, Ext (structureModule R) M n}
          {w₁ w₂ : Fin r → ∀ n, Ext (structureModule R) M n},
          IsActedOn m π π' y x x' t w wy w₁ w₂ → (∀ a, wy a = ∑ i with p i + q i = a, w₂ i) →
          IsFamilyCup t δ w 0) →
      δ ≫ f⟦(a : ℤ)⟧' = 0) :
    IsCoproductAlong π π' m y x x' (t ≫ f) := by
  choose z hz using fun i => exists_isCupOfInverseImages hR hX hX' ht hπ hπ' (x i) (x' i)
  refine ⟨fun i => restrictClass f _ (z i), fun i => (hz i).restrict ht hW ht', fun a => ?_⟩
  rw [← map_sum_single (restrictClass f)]
  obtain ⟨ya, hy, -⟩ := existsUnique_isInverseImage hR hX ht hm (y a)
  have hs {M : SheafOfModules.{u} (differentialOperatorSheaf R)} (hM : IsHolonomicDModule M)
      (hZ : ∀ V : R.left.Opens, Disjoint (V : Set R.left) Z → IsZeroOn M V)
      {w : ∀ n, Ext (structureModule R) M n} {wy : ℕ → ∀ n, Ext (structureModule R) M n}
      {w₁ w₂ : Fin r → ∀ n, Ext (structureModule R) M n}
      (hw : IsActedOn m π π' y x x' t w wy w₁ w₂) (h : ∀ a, wy a = ∑ i with p i + q i = a, w₂ i) :
      IsFamilyCup t _ w (wy a) := (h a).symm ▸ hw.isFamilyCup_sum ht hM hZ hz a
  generalize (∑ i, Pi.single (M := fun a : ℕ => ShiftedHom _ K (a : ℤ)) (p i + q i) (z i) a) = s
    at hs ⊢
  have hd := hdetect a (ya - s) fun hM hZ _ _ _ _ hw h =>
    (hw.inverse a _ hy).sub_class (hs hM hZ hw h) (ht.injective_comp hM hZ)
  have he : ya ≫ f⟦(a : ℤ)⟧' = s ≫ f⟦(a : ℤ)⟧' :=
    sub_eq_zero.1 ((Preadditive.sub_comp ..).symm.trans hd)
  change IsInverseImage m (y a) (t ≫ f) (s ≫ f⟦(a : ℤ)⟧' )
  exact he ▸ hy.comp_map f

end SatakeTheory

end
