/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.LoopCoproduct.ClassProducts
import Canon.Lemmas.SatakeTheory.LoopCoproduct.InverseUnique

/-!
# Sums of products of inverse images of classes

Let `m`, `π` and `π'` be smooth maps out of a variety. An identity `m^* y = ∑ π^* xᵢ ∪ π'^* xᵢ'` of
classes on a closed subset has an inverse image along every smooth map.

## Main results

* `SatakeTheory.IsCoproductAlong.inverseImage`, `SatakeTheory.IsCupOfInverseImages.restrict`
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison LanglandsStatement LanglandsSatake DerivedCategory
  TopologicalSpace

noncomputable section

namespace SatakeTheory

attribute [local instance] HasDerivedCategory.standard preservesFiniteLimits_transferPullback
  preservesFiniteColimits_transferPullback

variable {k : Type u} [Field k] [CharZero k] {X X' Q R : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [IsProper X.hom] [Smooth X'.hom] [IsProper X'.hom] {S : Set X.left}
  {hS : IsClosed S} {S' : Set X'.left} {hS' : IsClosed S'}

variable {m π : R ⟶ X} {π' : R ⟶ X'} [Smooth m.left] [Smooth π.left] [Smooth π'.left]
  {y : ∀ a, closedCohomology X hS a} {r : ℕ} {p q : Fin r → ℕ}
  {x : ∀ i, closedCohomology X hS (p i)} {x' : ∀ i, closedCohomology X' hS' (q i)}
  {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf R))}
  {t : (singleFunctor _ 0).obj (structureModule R) ⟶ K} {Z : Closeds R.left}

/-- Additive maps of classes take sums of classes of different degrees to such sums. -/
theorem map_sum_single {D E : Type*} [Category* D] [HasShift D ℤ] [Preadditive D] [Category* E]
    [HasShift E ℤ] [Preadditive E] {O K : D} {O' K' : E}
    (F : ∀ a : ℤ, ShiftedHom O K a →+ ShiftedHom O' K' a) {n : Fin r → ℕ}
    (z : ∀ i, ShiftedHom O K (n i : ℤ)) (a : ℕ) :
    F a (∑ i, Pi.single (M := fun a : ℕ => ShiftedHom O K (a : ℤ)) (n i) (z i) a) =
      ∑ i, Pi.single (M := fun a : ℕ => ShiftedHom O' K' (a : ℤ)) (n i) (F (n i) (z i)) a := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    Pi.apply_single (fun a : ℕ => F a) (fun _ => map_zero _) _ _ _

/-- Additive maps of classes that respect inverse images and cup products respect the identity. -/
theorem IsCoproductAlong.map (h : IsCoproductAlong π π' m y x x' t) {m₁ π₁ : Q ⟶ X} {π₁' : Q ⟶ X'}
    [Smooth m₁.left] [Smooth π₁.left] [Smooth π₁'.left]
    {K' : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Q))}
    {t' : (singleFunctor _ 0).obj (structureModule Q) ⟶ K'}
    (F : ∀ a : ℤ, ShiftedHom ((singleFunctor _ 0).obj (structureModule R)) K a →+
      ShiftedHom ((singleFunctor _ 0).obj (structureModule Q)) K' a)
    (hm : ∀ {a : ℕ} {x : closedCohomology X hS a} {z}, IsInverseImage m x t z →
      IsInverseImage m₁ x t' (F a z))
    (hπ : ∀ {a : ℕ} {x : closedCohomology X hS a} {z}, IsInverseImage π x t z →
      IsInverseImage π₁ x t' (F a z))
    (hπ' : ∀ {a : ℕ} {x : closedCohomology X' hS' a} {z}, IsInverseImage π' x t z →
      IsInverseImage π₁' x t' (F a z))
    (hF : ∀ {a b c : ℤ} {h : b + a = c} {y y' z}, IsClassCup t y y' z h →
      IsClassCup t' (F a y) (F b y') (F c z) h) : IsCoproductAlong π₁ π₁' m₁ y x x' t' := by
  obtain ⟨z, hz, hy⟩ := h
  refine ⟨fun i => F _ (z i), fun i => ?_, fun a => ?_⟩
  · obtain ⟨y₁, y₂, h₁, h₂, h₃⟩ := hz i
    exact ⟨_, _, hπ h₁, hπ' h₂, hF h₃⟩
  · rw [← map_sum_single F]
    exact hm (hy a)

variable [Smooth R.hom]

section Restrict

variable {W : Closeds R.left}
  {K' : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf R))}
  {f : K ⟶ K'}

/-- Restriction of classes to a smaller closed subset. -/
abbrev restrictClass (f : K ⟶ K') (a : ℤ) :
    ShiftedHom ((singleFunctor _ 0).obj (structureModule R)) K a →+
      ShiftedHom ((singleFunctor _ 0).obj (structureModule R)) K' a :=
  AddMonoidHom.mk' (fun z => z ≫ f⟦a⟧' ) fun _ _ => Preadditive.add_comp ..

/-- Cup products of inverse images restrict to smaller closed subsets. -/
theorem IsCupOfInverseImages.restrict {p q : ℕ} {x : closedCohomology X hS p}
    {x' : closedCohomology X' hS' q} {z} (h : IsCupOfInverseImages π π' x x' t z)
    (ht : IsConstantComplex Z t) (hW : W ≤ Z) (ht' : IsConstantComplex W (t ≫ f)) :
    IsCupOfInverseImages π π' x x' (t ≫ f) (restrictClass f _ z) := by
  have hK' : ∀ n : ℤ, holonomicOn R W (K'⟦n⟧) := fun n => by
    obtain ⟨_, _⟩ := isTriangulated_holonomicOn R W
    exact (holonomicOn R W).le_shift n _ ht'.1
  obtain ⟨y₁, y₂, h₁, h₂, h₃⟩ := h
  exact ⟨_, _, h₁.comp_map f, h₂.comp_map f, h₃.restrict f
    (fun z => (ht'.2 _ (hK' _) z).exists) fun _ _ hg =>
      (ht.2 _ (holonomicOn_mono hW _ (hK' _)) _).unique hg rfl⟩

end Restrict

/-- **The identity has inverse images** along smooth maps. -/
theorem IsCoproductAlong.inverseImage (h : IsCoproductAlong π π' m y x x' t) (φ : Q ⟶ R)
    [Smooth φ.left] [Smooth (φ ≫ m).left] [Smooth (φ ≫ π).left] [Smooth (φ ≫ π').left] :
    IsCoproductAlong (φ ≫ π) (φ ≫ π') (φ ≫ m) y x x'
      (pullbackClass (modulePullback φ) (transferPullbackEvalIso φ).inv t) := by
  refine h.map (fun a => AddMonoidHom.mk' (fun z =>
      pullbackClass (modulePullback φ) (transferPullbackEvalIso φ).inv z ≫
        ((modulePullback φ).mapDerivedCategory.commShiftIso a).hom.app K) fun _ _ => ?_)
    (fun h => h.comp_modulePullback (isPullbackClass_self _ _ _))
    (fun h => h.comp_modulePullback (isPullbackClass_self _ _ _))
    (fun h => h.comp_modulePullback (isPullbackClass_self _ _ _)) fun h => ?_
  · simp [pullbackClass]
  · have h' := h.map_class (modulePullback φ).mapDerivedCategory
      ((singleFunctor _ 0).map (transferPullbackEvalIso φ).inv ≫
        ((modulePullback φ).mapDerivedCategorySingleFunctor 0).inv.app _)
    simpa [pullbackClass, ShiftedHom.map] using h'

end SatakeTheory

end
