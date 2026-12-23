import Canon.Lemmas.StatementNotions.EtaleCohomology.ExtMap

/-!
# Extensions and exact functors that kill a quotient

An exact functor may kill the quotient in a short exact sequence, and be bijective on the extensions
of the subobject. Then the extensions of the middle term that it kills are those that come from the
quotient.

## Main results

* `EtaleCohomology.mapExactFunctor_eq_zero_iff`: the extensions that the functor kills.
* `EtaleCohomology.injective_precomp_of_surjective`: the extensions of the quotient inject, if the
  functor is surjective on extensions.
-/

universe w w' w'' v v' v'' u u' u''

open CategoryTheory Abelian Limits

noncomputable section

namespace StatementNotions.EtaleCohomology

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A] {B : Type u'} [Category.{v'} B]
  [Abelian B] [HasExt.{w'} B]

section Comp

variable {R : Type*} [CommRing R] [Linear R A] [Linear R B] {C : Type u''} [Category.{v''} C]
  [Abelian C] [HasExt.{w''} C] [Linear R C] {V : A ⥤ B} {W : B ⥤ C} {Q : A ⥤ C} [V.Additive]
  [V.Linear R] [W.Additive] [Q.Additive] [PreservesFiniteLimits V] [PreservesFiniteColimits V]
  [PreservesFiniteLimits W] [PreservesFiniteColimits W] [PreservesFiniteLimits Q]
  [PreservesFiniteColimits Q] [EnoughInjectives A]

/-- The action of a composite of exact functors on extensions. -/
theorem exists_mapExactFunctor_extMap (h : V ⋙ W = Q) {X Y : A} {X' Y' : B} (e : V.obj X ≅ X')
    (f : V.obj Y ≅ Y') (n : ℕ) :
    ∃ E : Ext (Q.obj X) (Q.obj Y) n ≃+ Ext (W.obj X') (W.obj Y') n, ∀ x : Ext X Y n,
      (extMap R V e f n x).mapExactFunctor W = E (x.mapExactFunctor Q) := by
  subst h
  refine ⟨(extCongr R (W.mapIso e) (W.mapIso f) n).toAddEquiv, fun x ↦ ?_⟩
  rw [extMap_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.mapExactFunctor_mk₀, ← mapExactFunctor_functor_comp]
  rfl

end Comp

section Localisation

variable (U : A ⥤ B) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
  {S : ShortComplex A} (hS : S.ShortExact) (h : IsZero (U.obj S.X₃)) {Y : A} {n : ℕ}

theorem mapExactFunctor_mk₀_comp {X X' : A} (f : X ⟶ X') (x : Ext X' Y n) :
    ((Ext.mk₀ f).comp x (zero_add n)).mapExactFunctor U =
      (Ext.mk₀ (U.map f)).comp (x.mapExactFunctor U) (zero_add n) := by
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]

include hS h

/-- The extensions of the middle term that an exact functor kills come from the quotient. -/
theorem mapExactFunctor_eq_zero_iff (h' : Function.Injective (U.mapExtAddHom S.X₁ Y n))
    (x : Ext S.X₂ Y n) :
    x.mapExactFunctor U = 0 ↔ ∃ z : Ext S.X₃ Y n, (Ext.mk₀ S.g).comp z (zero_add n) = x := by
  constructor
  · intro hx
    refine Ext.contravariant_sequence_exact₂ hS Y x (h' ?_)
    change ((Ext.mk₀ S.f).comp x (zero_add n)).mapExactFunctor U = Ext.mapExactFunctor U 0
    rw [mapExactFunctor_mk₀_comp, hx, Ext.comp_zero, Ext.mapExactFunctor_zero]
  · rintro ⟨z, rfl⟩
    rw [mapExactFunctor_mk₀_comp, h.eq_of_tgt (U.map S.g) 0, Ext.mk₀_zero, Ext.zero_comp]

/-- If an exact functor is surjective on the extensions of the middle term, then those of the
quotient inject. -/
theorem injective_precomp_of_surjective (h' : Function.Injective (U.mapExtAddHom S.X₁ Y n))
    (hs : Function.Surjective (U.mapExtAddHom S.X₂ Y n)) :
    Function.Injective ((Ext.mk₀ S.g).precomp Y (zero_add (n + 1))) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
  obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₃ hS Y z hz (add_comm 1 n)
  have hS' := hS.map_of_exact U
  have : Mono (U.map S.f) := hS'.mono_f
  have : Epi (U.map S.f) := hS'.exact.epi_f (h.eq_of_tgt _ _)
  have : IsIso (U.map S.f) := isIso_of_mono_of_epi _
  obtain ⟨x, hx⟩ := hs ((Ext.mk₀ (inv (U.map S.f))).comp (y.mapExactFunctor U) (zero_add n))
  obtain rfl : (Ext.mk₀ S.f).comp x (zero_add n) = y := h' <| by
    change ((Ext.mk₀ S.f).comp x (zero_add n)).mapExactFunctor U = y.mapExactFunctor U
    refine (mapExactFunctor_mk₀_comp U S.f x).trans ((congrArg (Ext.comp _ · _) hx).trans ?_)
    rw [Ext.mk₀_comp_mk₀_assoc, IsIso.hom_inv_id, Ext.mk₀_id_comp]
  exact hS.extClass_comp_assoc _

end Localisation

end StatementNotions.EtaleCohomology
