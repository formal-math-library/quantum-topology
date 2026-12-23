import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus
import Canon.Lemmas.MicrolocalSheaf.Derived.SheafFunctors
import Canon.MicrolocalSheaf.SheafQuantization
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Locally bounded objects

Locally bounded objects are stable under isomorphisms, shifts, the middle of triangles and inverse
images; sheaves placed in one degree, such as `k_Δ`, are locally bounded.

## Main results

* `MicrolocalSheaf.IsLocallyBounded.derivedInverseImage`, `MicrolocalSheaf.IsLocallyBounded.obj₂`.
* `MicrolocalSheaf.isLocallyBounded_single`.
-/

universe w w' u

open CategoryTheory Limits Pretriangulated TopologicalSpace
open TopCat.Sheaf.Microlocal

noncomputable section

namespace MicrolocalSheaf

variable {k : Type u} [Ring k] {X Y : TopCat.{u}}
  [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]
  [HasDerivedCategory.{w'} (TopCat.Sheaf (ModuleCat.{u} k) Y)]

/-- Local boundedness only depends on the isomorphism class. -/
theorem IsLocallyBounded.of_iso {F G : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) X)}
    (e : F ≅ G) (h : IsLocallyBounded F) : IsLocallyBounded G := fun x => by
  obtain ⟨U, hU, a, b, hab⟩ := h x
  exact ⟨U, hU, a, b, fun y hy i hi => (hab y hy i hi).of_iso
    ((moduleStalk k y).mapIso ((DerivedCategory.homologyFunctor _ i).mapIso e.symm))⟩

/-- A shift of a locally bounded object is locally bounded. -/
theorem IsLocallyBounded.shift {F : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) X)}
    (h : IsLocallyBounded F) (n : ℤ) : IsLocallyBounded (F⟦n⟧) := fun x => by
  obtain ⟨U, hU, a, b, hab⟩ := h x
  exact ⟨U, hU, a - n, b - n, fun y hy i hi => (hab y hy (n + i) (by omega)).of_iso
    ((moduleStalk k y).mapIso
      (((DerivedCategory.homologyFunctor _ 0).shiftIso n i (n + i) rfl).app F))⟩

/-- The middle of a distinguished triangle is locally bounded when the outer objects are. -/
theorem IsLocallyBounded.obj₂
    {T : Triangle (DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) X))} (hT : T ∈ distTriang _)
    (h₁ : IsLocallyBounded T.obj₁) (h₃ : IsLocallyBounded T.obj₃) : IsLocallyBounded T.obj₂ :=
  fun x => by
  obtain ⟨U₁, hU₁, a₁, b₁, h₁⟩ := h₁ x
  obtain ⟨U₃, hU₃, a₃, b₃, h₃⟩ := h₃ x
  refine ⟨U₁ ∩ U₃, Filter.inter_mem hU₁ hU₃, min a₁ a₃, max b₁ b₃, fun y hy i hi => ?_⟩
  have he := (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).1
    ((DerivedCategory.homologyFunctor _ i).map_distinguished_exact T hT) y
  exact he.isZero_of_both_zeros ((h₁ y hy.1 i (by omega)).eq_of_src _ _)
    ((h₃ y hy.2 i (by omega)).eq_of_tgt _ _)

/-- A sheaf placed in one degree is locally bounded. -/
theorem isLocallyBounded_single (G : TopCat.Sheaf (ModuleCat.{u} k) X) (n : ℤ) :
    IsLocallyBounded ((DerivedCategory.singleFunctor _ n).obj G) := fun _ =>
  ⟨Set.univ, Filter.univ_mem, n, n, fun y _ i hi => (moduleStalk k y).map_isZero (by
    rcases hi with h | h
    · exact DerivedCategory.isZero_of_isGE _ n i h
    · exact DerivedCategory.isZero_of_isLE _ n i h)⟩

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

/-- An inverse image of a locally bounded object is locally bounded. -/
theorem IsLocallyBounded.derivedInverseImage (f : X ⟶ Y)
    {F : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) Y)} (h : IsLocallyBounded F) :
    IsLocallyBounded ((MicrolocalSheaf.derivedInverseImage k f).obj F) := fun x => by
  obtain ⟨U, hU, a, b, hab⟩ := h (f x)
  exact ⟨f ⁻¹' U, f.hom.continuous.continuousAt.preimage_mem_nhds hU, a, b, fun y hy i hi =>
    (hab (f y) hy i hi).of_iso ((moduleStalk k y).mapIso
      (((TopCat.Sheaf.pullback (ModuleCat.{u} k) f).mapDerivedHomologyIso i).app F) ≪≫
        (pullbackStalkIso f y).app _)⟩

/-- The kernel of the identity is locally bounded. -/
theorem isLocallyBounded_diagonalConstantSheaf (k : Type u) [Ring k] (M : Type u)
    [TopologicalSpace M]
    [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of (M × M)))] :
    IsLocallyBounded (diagonalConstantSheaf k M) :=
  isLocallyBounded_single _ 0

end MicrolocalSheaf
