/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.LoopCoproduct.DeltaCup
import Canon.Lemmas.SatakeTheory.LoopCoproduct.WindowActions

/-!
# Cup products on the loops, read on products with delta

A class of the affine Grassmannian acts on the classes of a module on the loops through the lattices
of the loops. On the products of the module with the delta module, this action is the one through
the multiplication of loops and lattices.

## Main results

* `SatakeTheory.exists_isPullbackClass`, `SatakeTheory.exists_isPointCup`: inverse images of classes and
  cup products exist.
* `SatakeTheory.boxClasses_eq_of_delta`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement LanglandsSatake
  DerivedCategory TopologicalSpace LanglandsSatake.SmoothSpace

noncomputable section

namespace SatakeTheory

/-- Families read along an isomorphism. -/
theorem bijective_gradedPre_inv {C : Type*} [Category* C] [Abelian C] [HasExt C] {A B D : C}
    (e : A ≅ B) : Function.Bijective (gradedPre (D := D) e.inv) :=
  Function.bijective_iff_has_inverse.2 ⟨gradedPre e.hom,
    fun x => by rw [gradedPre_gradedPre, Iso.hom_inv_id, gradedPre_id],
    fun x => by rw [gradedPre_gradedPre, Iso.inv_hom_id, gradedPre_id]⟩

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard
  preservesFiniteLimits_transferPullback preservesFiniteColimits_transferPullback

variable {k : Type u} [Field k] [CharZero k]

section Exists

variable {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom] {f : Y ⟶ X}
  [Smooth f.left] {a : ℤ} {Z : Closeds X.left} {W : Closeds Y.left}
  {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
  {t : (singleFunctor _ 0).obj (structureModule X) ⟶ K}
  {L : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y))}

/-- Classes on closed subsets have inverse images along smooth maps. -/
theorem exists_isPullbackClass [IsAlgClosed k] (ht : IsConstantComplex Z t)
    (hY : smoothSeparated k Y) (hX : smoothSeparated k X)
    (hW : W ≤ Z.preimage f.left.continuous) (hL : holonomicOn Y W L)
    (y : ShiftedHom ((singleFunctor _ 0).obj (structureModule X)) K a)
    (u : (singleFunctor _ 0).obj (structureModule Y) ⟶ L) :
    ∃ x, IsPullbackClass (modulePullback f) (transferPullbackEvalIso f).inv t y u x := by
  obtain ⟨r, hr, -⟩ := (ht.inverseImage hY hX f).2 _ (holonomicOn_mono hW _ hL) u
  exact ⟨_, r, hr, rfl⟩

end Exists

section Classes

variable {R : SmoothSpace k} {Z : Closeds R.toOver.left}
  {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf R.toOver))}
  {t : (singleFunctor _ 0).obj (structureModule R.toOver) ⟶ K} {a : ℕ}
  {y : ShiftedHom ((singleFunctor _ 0).obj (structureModule R.toOver)) K (a : ℤ)} {M : R.Modules}

/-- Classes of a holonomic module on a closed subset have cup products with those of the subset. -/
theorem exists_isPointCup (ht : IsConstantComplex Z t) (hM : IsHolonomicDModule M)
    (hZ : ∀ V : R.toOver.left.Opens, Disjoint (V : Set R.toOver.left) Z → IsZeroOn M V)
    (z : PointClasses R M) : ∃ z', IsPointCup t y z z' := by
  obtain ⟨z', hz'⟩ := exists_isFamilyCup ht hM hZ y
    (gradedPre (transferPullbackEvalIso ((systemPoints k).terminal.from R).map).inv z)
  obtain ⟨z'', rfl⟩ :=
    (bijective_gradedPre_inv (transferPullbackEvalIso ((systemPoints k).terminal.from R).map)).2 z'
  exact ⟨z'', hz'⟩

/-- Cup products are unique. -/
theorem IsPointCup.eq {z z' z'' : PointClasses R M} (h : IsPointCup t y z z')
    (h' : IsPointCup t y z z'') (ht : IsConstantComplex Z t) (hM : IsHolonomicDModule M)
    (hZ : ∀ V : R.toOver.left.Opens, Disjoint (V : Set R.toOver.left) Z → IsZeroOn M V) :
    z' = z'' :=
  (bijective_gradedPre_inv (transferPullbackEvalIso ((systemPoints k).terminal.from R).map)).1
    (IsFamilyCup.eq h h' (ht.injective_comp hM hZ))

end Classes

attribute [local instance] ClassicalLanglands.smooth_rationalPoint smooth_graphAmbient
  isIso_graphLattice_zero isIso_rationalPoint_hom smooth_prod
  MatrixRealisation.smooth_latticeAmbient smooth_graphLattice smooth_graphComp smooth_prod_fst smooth_comp_left

variable [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {b c m : ℕ} {Z : Closeds (ρ.latticeAmbient c k).left}
  {M : (windowSpace ρ b c).Modules}
  {D : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
  {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k)))}
  {t : (singleFunctor _ 0).obj (structureModule (ρ.latticeAmbient c k)) ⟶ K}
  {y : ShiftedHom ((singleFunctor _ 0).obj (structureModule (ρ.latticeAmbient c k))) K (m : ℤ)}
  {L₁ : DerivedCategory (SheafOfModules.{u}
    (differentialOperatorSheaf (windowSpace ρ b c).toOver))}
  {t₁ : (singleFunctor _ 0).obj (structureModule (windowSpace ρ b c).toOver) ⟶ L₁}
  {y₁ : ShiftedHom ((singleFunctor _ 0).obj (structureModule (windowSpace ρ b c).toOver)) L₁
    (m : ℤ)}
  {T : Closeds ((windowSpace ρ b c).prod (windowSpace ρ 0 b)).toOver.left}
  {L : DerivedCategory (SheafOfModules.{u}
    (differentialOperatorSheaf ((windowSpace ρ b c).prod (windowSpace ρ 0 b)).toOver))}
  {u : (singleFunctor _ 0).obj
    (structureModule ((windowSpace ρ b c).prod (windowSpace ρ 0 b)).toOver) ⟶ L}
  {x : ShiftedHom ((singleFunctor _ 0).obj
    (structureModule ((windowSpace ρ b c).prod (windowSpace ρ 0 b)).toOver)) L (m : ℤ)}

/-- **Cup products with classes of the graphs of loops are read on products with the delta
module**, along the multiplication. -/
theorem boxClasses_eq_of_delta (ht : IsConstantComplex Z t)
    (ht₁ : IsConstantComplex (Z.preimage (graphLattice ρ b c).left.continuous) t₁)
    (hy₁ : IsPullbackClass (modulePullback (graphLattice ρ b c)) (transferPullbackEvalIso _).inv
      t y t₁ y₁)
    (hu : IsConstantComplex T u)
    (hx : IsPullbackClass (modulePullback (graphComp ρ 0 b c ≫ graphLattice ρ 0 c))
      (transferPullbackEvalIso _).inv t y u x)
    (hT : T ≤ Z.preimage (graphComp ρ 0 b c ≫ graphLattice ρ 0 c).left.continuous)
    (hT' : T ≤ (Z.preimage (graphLattice ρ b c).left.continuous).preimage
      (fstHom (windowSpace ρ b c) (windowSpace ρ 0 b)).map.left.continuous)
    (hM : IsHolonomicDModule M) (hD' : IsHolonomicDModule D)
    (hD : Nonempty (D ≅ (pushforwardDModule (ρ.loopPoint (K := k) b 1)).obj
      (DModule.structureSheaf (baseOver k k)).obj))
    (hMT : ∀ V : ((windowSpace ρ b c).prod (windowSpace ρ 0 b)).toOver.left.Opens,
      Disjoint (V : Set ((windowSpace ρ b c).prod (windowSpace ρ 0 b)).toOver.left) T →
        IsZeroOn (((externalProduct _ _).obj M).obj ((graphLift ρ 0 b).obj D)) V)
    {l l' l₁ : PointClasses (windowSpace ρ b c) M}
    {v : PointClasses (windowSpace ρ 0 b) ((graphLift ρ 0 b).obj D)} (hl : IsPointCup t₁ y₁ l l')
    (h : IsPointCup u x (boxClasses l v) (boxClasses l₁ v)) :
    boxClasses l' v = boxClasses l₁ v := by
  obtain ⟨x₂, hx₂⟩ := exists_isPullbackClass ht₁
    (smoothSeparated_prod (smoothSeparated_graphAmbient ρ b c) (smoothSeparated_graphAmbient ρ 0 b))
    (smoothSeparated_graphAmbient ρ b c) hT' hu.1 y₁ u
  have hp : IsPointCup u x₂ (boxClasses l v) (boxClasses l' v) :=
    isPointCup_boxClasses_left (fstUnitAlong_fstHom _ _) (smoothSeparated_graphAmbient ρ b c)
      (smoothSeparated_graphAmbient ρ 0 b) hT' hu ht₁ hx₂
      (isHolonomicDModule_externalProduct inferInstance hM (isHolonomicDModule_graphLift ρ hD'))
      hMT hl v
  have hq : IsPointCup u x₂ (boxClasses l v) (boxClasses l₁ v) :=
    IsFamilyCup.of_delta ρ hD ht hu hx (hy₁.comp_modulePullback hx₂) hT hT' hM hMT h
  exact hp.eq hq hu
    (isHolonomicDModule_externalProduct inferInstance hM (isHolonomicDModule_graphLift ρ hD')) hMT

end SatakeTheory

end
