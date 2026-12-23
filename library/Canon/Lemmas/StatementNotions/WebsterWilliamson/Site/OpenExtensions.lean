import Canon.Lemmas.StatementNotions.EtaleCohomology.ExtLocalisation
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenImmersion
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenQuotient

/-!
# Extensions of the quotients that vanish on an open part of a quotient stack

Let `Y` be the quotient of a sheaf `X` by the sections that vanish off an open part. Then the
extensions of `Y`, of `X` and of the restriction of `X` to the open part form a long exact sequence.

## Main results

* `WebsterWilliamson.QuotientStack.mapExactFunctor_eq_zero_iff_of_isOpenQuotient`: the extensions
  that vanish on the open part come from the quotient.
* `WebsterWilliamson.QuotientStack.injective_precomp_iff_of_isOpenQuotient`: the extensions of the
  quotient inject if and only if those on the open part extend.
-/

universe w w' v v' u u'

open CategoryTheory Limits Abelian Opposite

noncomputable section

namespace StatementNotions.EtaleCohomology

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A] {B : Type u'} [Category.{v'} B]
  [Abelian B] [HasExt.{w'} B] (U : A ⥤ B) [U.Additive] [PreservesFiniteLimits U]
  [PreservesFiniteColimits U] {S : ShortComplex A} (hS : S.ShortExact) (h : IsZero (U.obj S.X₃))
  {Y : A} {n : ℕ}

include hS h

/-- If the extensions of the quotient inject, then an exact functor that kills it is surjective on
the extensions of the middle term. -/
theorem surjective_of_injective_precomp (h' : Function.Bijective (U.mapExtAddHom S.X₁ Y n))
    (hi : Function.Injective ((Ext.mk₀ S.g).precomp Y (zero_add (n + 1)))) :
    Function.Surjective (U.mapExtAddHom S.X₂ Y n) := by
  intro y
  have hS' := hS.map_of_exact U
  have : Mono (U.map S.f) := hS'.mono_f
  have : Epi (U.map S.f) := hS'.exact.epi_f (h.eq_of_tgt _ _)
  have : IsIso (U.map S.f) := isIso_of_mono_of_epi _
  obtain ⟨z, hz⟩ := h'.2 ((Ext.mk₀ (U.map S.f)).comp y (zero_add n))
  have h₀ : hS.extClass.comp z (add_comm 1 n) = 0 :=
    hi ((hS.comp_extClass_assoc z _).trans (map_zero _).symm)
  obtain ⟨x, rfl⟩ := Ext.contravariant_sequence_exact₁ hS Y z (add_comm 1 n) h₀
  refine ⟨x, ?_⟩
  have key := congrArg (fun y ↦ (Ext.mk₀ (inv (U.map S.f))).comp y (zero_add n))
    ((mapExactFunctor_mk₀_comp U S.f x).symm.trans hz)
  simpa using! key

omit hS h

variable {X Z : A} {s : X ⟶ Z} [Epi s] (hZ : IsZero (U.obj Z))

include hZ

/-- The extensions that an exact functor kills, for an epimorphism to an object that it kills. -/
theorem mapExactFunctor_eq_zero_iff_of_epi
    (h : Function.Injective (U.mapExtAddHom (kernel s) Y n)) (x : Ext X Y n) :
    x.mapExactFunctor U = 0 ↔ ∃ z : Ext Z Y n, (Ext.mk₀ s).comp z (zero_add n) = x :=
  mapExactFunctor_eq_zero_iff U (S := .mk _ _ (kernel.condition s))
    { exact := ShortComplex.exact_kernel _ } hZ h x

/-- The extensions of an object that an exact functor kills inject along an epimorphism to it, if
and only if the functor is surjective on those of the source. -/
theorem injective_precomp_iff_of_epi
    (h : ∀ n, Function.Bijective (U.mapExtAddHom (kernel s) Y n)) :
    Function.Injective ((Ext.mk₀ s).precomp Y (zero_add (n + 1))) ↔
      Function.Surjective (U.mapExtAddHom X Y n) :=
  have hS : (ShortComplex.mk _ _ (kernel.condition s)).ShortExact :=
    { exact := ShortComplex.exact_kernel _ }
  ⟨surjective_of_injective_precomp U hS hZ (h n), injective_precomp_of_surjective U hS hZ (h n).1⟩

end StatementNotions.EtaleCohomology

namespace WebsterWilliamson.QuotientStack

open Chart

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {φ : Map S T} (hφ : φ.IsSmooth) {R : Type} [CommRing R]
  {X Y : Sheaf (etaleTopology T F) (ModuleCat.{0} R)} {s : X ⟶ Y}

section InverseImage

variable {P : ObjectProperty (Chart T F)} {hP : ∀ ⦃p q : Chart T F⦄, (p ⟶ q) → P q → P p}

/-- The inverse image of the quotient by the sections that vanish off an open part. -/
theorem _root_.WebsterWilliamson.IsOpenQuotient.inverseImage (hs : IsOpenQuotient hP s) :
    IsOpenQuotient (P := P.inverseImage (chartMap hφ)) (fun _ _ f ↦ hP ((chartMap hφ).map f))
      ((inverseImage hφ R).map s) where
  epi := have := hs.epi; (QuotientStack.inverseImage (F := F) hφ R).map_epi s
  app_eq_zero_iff {q} x := by
    refine (hs.app_eq_zero_iff (q := (chartMap hφ).obj q) x).trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · exact (chartMap hφ).cover_lift (etaleTopology S F) (etaleTopology T F) h
    · refine (etaleTopology T F).superset_covering ?_
        ((coverPreserving_chartMap hφ).cover_preserve h)
      rintro q' _ ⟨r, g, e, hg, rfl⟩
      exact (supportSieve hP x).downward_closed hg e

end InverseImage

omit hφ in
/-- If the map is bijective on the groups, then a chart factors through it when its point is in the
image. -/
theorem imagePart_iff_of_bijective
    (h : ∀ (A : Type) [CommRing A] [Algebra k A], Function.Bijective (φ.onGroup A))
    {q : Chart T F} : imagePart F φ q ↔ q.point ∈ Set.range φ.onPoints := by
  refine ⟨fun ⟨g, y, hy⟩ ↦ ?_, fun h ↦ ⟨1, by rwa [one_smul]⟩⟩
  obtain ⟨g, rfl⟩ := (h _).2 g
  exact ⟨g⁻¹ • y, by rw [φ.onPoints_smul, hy, map_inv, inv_smul_smul]⟩

variable (hs : IsOpenQuotient (imagePart_of_hom (F := F) (φ := φ)) s)

include hs

/-- The quotient vanishes on the open part. -/
theorem isZero_inverseImage_of_isOpenQuotient : IsZero ((inverseImage hφ R).obj Y) := by
  have := hs.epi
  have := (inverseImage (F := F) hφ R).map_epi s
  refine IsZero.of_epi_eq_zero ((inverseImage hφ R).map s) (ObjectProperty.hom_ext _ ?_)
  ext q x
  exact hs.app_eq_zero ⟨1, _, (one_smul _ _).symm⟩ x

variable (h₁ : ∀ (A : Type) [CommRing A] [Algebra k A], Function.Bijective (φ.onGroup A))

include h₁

/-- The sections that vanish off the open part form a sheaf supported there. -/
theorem isSupportedOn_kernel : IsSupportedOn φ (kernel s) := fun q x P ↦ by
  let i := kernel.ι s
  obtain ⟨q', f, h, hf, hP⟩ := (hs.app_eq_zero_iff (i.hom.app (op q) x)).1
    (ConcreteCategory.congr_hom (congr(($(kernel.condition s)).hom.app (op q))) x) P
  refine ⟨q', f, hf, hP, h.imp (imagePart_iff_of_bijective h₁).1 fun h ↦ ?_⟩
  have := (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op q')).map_mono i
  refine (ModuleCat.mono_iff_injective (i.hom.app (op q'))).1 this ?_
  exact (ConcreteCategory.congr_hom (i.hom.naturality f.op) x).trans (h.trans (map_zero _).symm)

variable (h₂ : ∀ (A : Type) [CommRing A] [Algebra k A],
    Function.Injective (φ.onPoints : S.Points A → T.Points A))
  [HasExt.{w} (Sheaf (etaleTopology T F) (ModuleCat.{0} R))]
  [HasExt.{w'} (Sheaf (etaleTopology S F) (ModuleCat.{0} R))]
  {N : Sheaf (etaleTopology T F) (ModuleCat.{0} R)} {n : ℕ}

include h₂

/-- The extensions that vanish on the open part come from the quotient. -/
theorem mapExactFunctor_eq_zero_iff_of_isOpenQuotient (x : Ext X N n) :
    x.mapExactFunctor (inverseImage hφ R) = 0 ↔
      ∃ z : Ext Y N n, (Ext.mk₀ s).comp z (zero_add n) = x := by
  have := hs.epi
  exact StatementNotions.EtaleCohomology.mapExactFunctor_eq_zero_iff_of_epi _
    (isZero_inverseImage_of_isOpenQuotient hφ hs)
    (bijective_mapExtAddHom_of_isSupportedOn hφ h₁ h₂ (isSupportedOn_kernel hs h₁) N n).1 x

/-- The extensions of the quotient inject if and only if those on the open part extend. -/
theorem injective_precomp_iff_of_isOpenQuotient :
    Function.Injective ((Ext.mk₀ s).precomp N (zero_add (n + 1))) ↔
      Function.Surjective ((inverseImage hφ R).mapExtAddHom X N n) := by
  have := hs.epi
  exact StatementNotions.EtaleCohomology.injective_precomp_iff_of_epi _
    (isZero_inverseImage_of_isOpenQuotient hφ hs)
    fun n ↦ bijective_mapExtAddHom_of_isSupportedOn hφ h₁ h₂ (isSupportedOn_kernel hs h₁) N n

end WebsterWilliamson.QuotientStack
