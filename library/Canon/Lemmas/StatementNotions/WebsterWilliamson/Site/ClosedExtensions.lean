import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.EtaleCovers
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenExtensions

/-!
# Extensions by a sheaf on a closed part of a quotient stack

Let a sheaf vanish on an open part of a quotient stack. Then the extensions by this sheaf of another
sheaf are those of its quotient on the complement. They do not change under the restriction to an
open part that contains the complement.

## Main results

* `WebsterWilliamson.QuotientStack.bijective_comp_of_isOpenQuotient`: the extensions of the
  quotient.
* `WebsterWilliamson.QuotientStack.bijective_mapExtAddHom_of_isZero`: the restriction.
-/

universe w w' w''

open CategoryTheory Limits Abelian Opposite

noncomputable section

namespace StatementNotions.EtaleCohomology

universe v v' u u'

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A]

theorem ext_eq_zero_of_isZero {X Y : A} (hY : IsZero Y) {n : ℕ} (x : Ext X Y n) : x = 0 := by
  rw [← x.comp_mk₀_id, hY.eq_of_tgt (𝟙 Y) 0, Ext.mk₀_zero, Ext.comp_zero]

variable {X X' Y : A} (s : X ⟶ X') [Epi s]

/-- If the kernel of an epimorphism has no extensions, then the extensions of the target are those
of the source. -/
theorem bijective_comp_of_ext_kernel_eq_zero (h : ∀ (n : ℕ) (x : Ext (kernel s) Y n), x = 0)
    (n : ℕ) : Function.Bijective fun x : Ext X' Y n ↦ (Ext.mk₀ s).comp x (zero_add n) := by
  have hS : (ShortComplex.mk _ _ (kernel.condition s)).ShortExact :=
    { exact := ShortComplex.exact_kernel _ }
  constructor
  · cases n with
    | zero => exact Ext.precomp_mk₀_injective_of_epi _ s
    | succ n =>
      refine (injective_iff_map_eq_zero ((Ext.mk₀ s).precomp Y (zero_add _))).2 fun z hz ↦ ?_
      obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₃ hS Y z hz (add_comm 1 n)
      rw [h n y, Ext.comp_zero]
  · exact fun x ↦ Ext.contravariant_sequence_exact₂ hS Y x (h n _)

/-- Let an exact functor kill the target of an epimorphism, and let the target have no extensions.
If the functor is bijective on the extensions of the kernel, then it is on those of the source. -/
theorem bijective_mapExtAddHom_of_ext_eq_zero {B : Type u'} [Category.{v'} B] [Abelian B]
    [HasExt.{w'} B] (U : A ⥤ B) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    (h : IsZero (U.obj X')) (h₀ : ∀ (n : ℕ) (z : Ext X' Y n), z = 0) {n : ℕ}
    (h' : Function.Bijective (U.mapExtAddHom (kernel s) Y n)) :
    Function.Bijective (U.mapExtAddHom X Y n) := by
  have hS : (ShortComplex.mk _ _ (kernel.condition s)).ShortExact :=
    { exact := ShortComplex.exact_kernel _ }
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    obtain ⟨z, rfl⟩ := (mapExactFunctor_eq_zero_iff U hS h h'.1 x).1 hx
    rw [h₀ n z, Ext.comp_zero]
  · exact surjective_of_injective_precomp U hS h h' fun z z' _ ↦ (h₀ _ z).trans (h₀ _ z').symm

end StatementNotions.EtaleCohomology

namespace WebsterWilliamson.QuotientStack

open Chart

variable {k : Type} [Field k] [Fintype k] {S T U : QuotientStack k} {F : Type} [Field F]
  [Algebra k F] [Algebra.IsAlgebraic k F] {φ : Map S T} (hφ : φ.IsSmooth) {R : Type} [CommRing R]
  (h₁ : ∀ (A : Type) [CommRing A] [Algebra k A], Function.Bijective (φ.onGroup A))
  (h₂ : ∀ (A : Type) [CommRing A] [Algebra k A],
    Function.Injective (φ.onPoints : S.Points A → T.Points A))
  [HasExt.{w} (Sheaf (etaleTopology T F) (ModuleCat.{0} R))]
  [HasExt.{w'} (Sheaf (etaleTopology S F) (ModuleCat.{0} R))]

include h₁ h₂ in
/-- The extensions by a sheaf that vanishes on an open part are those of the quotient by the
sections that vanish off this part. -/
theorem bijective_comp_of_isOpenQuotient {X Y N : Sheaf (etaleTopology T F) (ModuleCat.{0} R)}
    {s : X ⟶ Y} (hs : IsOpenQuotient (imagePart_of_hom (F := F) (φ := φ)) s)
    (hN : IsZero ((inverseImage hφ R).obj N)) (n : ℕ) :
    Function.Bijective fun x : Ext Y N n ↦ (Ext.mk₀ s).comp x (zero_add n) := by
  have := hs.epi
  exact StatementNotions.EtaleCohomology.bijective_comp_of_ext_kernel_eq_zero s (fun n x ↦
    (bijective_mapExtAddHom_of_isSupportedOn hφ h₁ h₂ (isSupportedOn_kernel hs h₁) N n).1
      ((StatementNotions.EtaleCohomology.ext_eq_zero_of_isZero hN _).trans
        (Ext.mapExactFunctor_zero ..).symm)) n

variable {ψ : Map U T} (hψ : ψ.IsSmooth)
  (h₁' : ∀ (A : Type) [CommRing A] [Algebra k A], Function.Bijective (ψ.onGroup A))
  (h₂' : ∀ (A : Type) [CommRing A] [Algebra k A],
    Function.Injective (ψ.onPoints : U.Points A → T.Points A))
  (h : ∀ (q : Chart T F) (P : PrimeSpectrum q.ring), ∃ (q' : Chart T F) (f : q' ⟶ q), IsEtale f ∧
    P ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ∧
      (q'.point ∈ Set.range φ.onPoints ∨ q'.point ∈ Set.range ψ.onPoints))
  [HasExt.{w''} (Sheaf (etaleTopology U F) (ModuleCat.{0} R))]
  {Y : Sheaf (etaleTopology T F) (ModuleCat.{0} R)} (hY : IsZero ((inverseImage hψ R).obj Y))

include h₁ h₂ h₁' h₂' h hY

/-- Let two open parts cover a quotient stack, and let a sheaf vanish on the second one. Then the
extensions by this sheaf are those of the restrictions to the first one. -/
theorem bijective_mapExtAddHom_of_isZero (X : Sheaf (etaleTopology T F) (ModuleCat.{0} R))
    (n : ℕ) : Function.Bijective ((inverseImage hφ R).mapExtAddHom X Y n) := by
  obtain ⟨X', s, hs⟩ := exists_isOpenQuotient (imagePart_of_hom (F := F) (φ := φ)) X
  have := hs.epi
  have hX' : IsSupportedOn ψ X' := fun q x P ↦ by
    obtain ⟨q', f, hf, ⟨P, rfl⟩, h | h⟩ := h q P
    · obtain ⟨ι, -, q'', g, hg, hP, hy⟩ := exists_etale_app_eq s (X'.obj.map f.op x)
      obtain ⟨i, P, rfl⟩ := hP P
      obtain ⟨y, hy⟩ := hy i
      refine ⟨q'' i, g i ≫ f, (hg i).comp hf, ⟨P, rfl⟩, .inr ?_⟩
      refine (ConcreteCategory.congr_hom (X'.obj.map_comp f.op (g i).op) x).trans (hy.symm.trans ?_)
      exact hs.app_eq_zero (imagePart_of_hom (g i) ((imagePart_iff_of_bijective h₁).2 h)) y
    · exact ⟨q', f, hf, ⟨P, rfl⟩, .inl h⟩
  refine StatementNotions.EtaleCohomology.bijective_mapExtAddHom_of_ext_eq_zero s (inverseImage hφ R)
    (isZero_inverseImage_of_isOpenQuotient hφ hs) (fun n z ↦ ?_)
      (bijective_mapExtAddHom_of_isSupportedOn hφ h₁ h₂ (isSupportedOn_kernel hs h₁) Y n)
  exact (bijective_mapExtAddHom_of_isSupportedOn hψ h₁' h₂' hX' Y n).1
    ((StatementNotions.EtaleCohomology.ext_eq_zero_of_isZero hY _).trans (map_zero _).symm)

end WebsterWilliamson.QuotientStack
