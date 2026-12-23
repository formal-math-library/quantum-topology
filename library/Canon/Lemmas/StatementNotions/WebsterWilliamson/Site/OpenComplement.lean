import Canon.Lemmas.StatementNotions.EtaleCohomology.ExtLocalisation
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenImmersion
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenLoci

/-!
# The zeros of a semi-invariant function and their complement

Let a map of quotient stacks be the inclusion of the part where a semi-invariant function is
invertible. The functions on a closed substack that vanish on the zeros of this function are
supported on this part. So the extensions of all functions that vanish on this part come from the
functions on the zeros.

## Main results

* `WebsterWilliamson.QuotientStack.isSupportedOn_of_mono`: the support of the functions that vanish
  on the zeros.
* `WebsterWilliamson.QuotientStack.mapExactFunctor_inverseImage_eq_zero_iff`: the extensions that
  vanish where the function is invertible.
* `WebsterWilliamson.QuotientStack.injective_precomp_locallyConstantFunctor_map`: the extensions of
  the functions on the zeros inject, if all extensions extend from the complement.
-/

universe w w' v v' u u'

open CategoryTheory Abelian Limits

noncomputable section

/-- If an exact functor is surjective on the extensions of `X` and kills a quotient of `X`, then the
extensions of the quotient inject. -/
theorem StatementNotions.EtaleCohomology.injective_precomp_of_epi {A : Type u} [Category.{v} A]
    [Abelian A] [HasExt.{w} A] {B : Type u'} [Category.{v'} B] [Abelian B] [HasExt.{w'} B]
    (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] {X X' Y : A}
    {n : ℕ} (g : X ⟶ X') [Epi g] (h : IsZero (G.obj X'))
    (h' : Function.Injective (G.mapExtAddHom (kernel g) Y n))
    (hs : Function.Surjective (G.mapExtAddHom X Y n)) :
    Function.Injective ((Ext.mk₀ g).precomp Y (zero_add (n + 1))) :=
  injective_precomp_of_surjective G (S := .mk _ _ (kernel.condition g))
    { exact := ShortComplex.exact_kernel g } h h' hs

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k] [Fintype k] {S U : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {φ : Map U S} (hφ : φ.IsSmooth) {c : SemiInvariant S} {R : Type}
  [CommRing R] (M : ℕᵒᵖ ⥤ ModuleCat.{0} R) (θ : Aut M) {Z Z' : Set (SemiInvariant S)}

/-- The functions on a closed substack vanish where a semi-invariant function is invertible, if this
function vanishes on the substack. -/
theorem isZero_inverseImage (hc : ∀ (A : Type) [CommRing A] [Algebra k A] (x : U.Points A),
    IsUnit (c.value (φ.onPoints x))) (hZ : c ∈ Z) :
    IsZero ((inverseImage hφ R).obj (locallyConstantSheaf F M θ Z)) := by
  refine (IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦
    ModuleCat.hom_ext (LinearMap.ext fun s ↦ LocallyConstant.ext fun P ↦ (P.1.2.ne_top ?_).elim))))
  exact Ideal.eq_top_of_isUnit_mem _ (P.2 c hZ) (hc _ p.unop.point)

/-- The functions on a closed substack that vanish on the zeros of a semi-invariant function are
supported where this function is invertible. -/
theorem isSupportedOn_of_mono (hc : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
    IsUnit (c.value x) → x ∈ Set.range φ.onPoints) (h : Z ⟶ Z') (hZ : Z' ⊆ insert c Z)
    {X : Sheaf (etaleTopology S F) (ModuleCat.{0} R)}
    (f : X ⟶ (locallyConstantFunctor F M θ).obj Z) [Mono f]
    (w : f ≫ (locallyConstantFunctor F M θ).map h = 0) : IsSupportedOn φ X := by
  intro q x P
  by_cases hP : c.value q.point ∈ P.asIdeal
  · let y : LocallyConstant (q.locus Z) (M.obj (.op q.level)) := f.hom.app (.op q) x
    have hy (hP' : P ∈ q.locus Z) : y ⟨P, hP'⟩ = 0 :=
      DFunLike.congr_fun (F := LocallyConstant (q.locus Z') (M.obj (.op q.level)))
        (ConcreteCategory.congr_hom (congr(($w).hom.app (.op q))) x)
        ⟨P, fun d hd ↦ (hZ hd).elim (fun h ↦ h ▸ hP) (hP' d)⟩
    obtain ⟨q', g, hg, hP, hg'⟩ := exists_map_eq_const M θ y hy
    refine ⟨q', g, hg, hP, .inr ?_⟩
    have := (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (.op q')).map_mono f
    refine (ModuleCat.mono_iff_injective (f.hom.app (.op q'))).1 this ?_
    refine (ConcreteCategory.congr_hom (f.hom.naturality g.op) x).trans (hg'.trans ?_)
    rw [map_zero, map_zero]
    rfl
  · obtain ⟨q', g, hg, hP, hU⟩ := Chart.exists_isEtale_of_isOpen
      (PrimeSpectrum.basicOpen (c.value q.point)).isOpen hP
    refine ⟨q', g, hg, hP, .inl (hc _ _ ((Chart.associated_value c g).isUnit ?_))⟩
    by_contra h
    obtain ⟨I, hI, h⟩ := exists_max_ideal_of_mem_nonunits h
    exact hU ⟨⟨I, hI.isPrime⟩, rfl⟩ h

variable (h₁ : ∀ (A : Type) [CommRing A] [Algebra k A], Function.Bijective (φ.onGroup A))
  (h₂ : ∀ (A : Type) [CommRing A] [Algebra k A],
    Function.Injective (φ.onPoints : U.Points A → S.Points A))
  (hc : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
    x ∈ Set.range φ.onPoints ↔ IsUnit (c.value x))
  [HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} R))]
  [HasExt.{w'} (Sheaf (etaleTopology U F) (ModuleCat.{0} R))] (h : Z ⟶ Z') (hcZ : c ∈ Z')
  (hZ : Z' ⊆ insert c Z) {Y : Sheaf (etaleTopology S F) (ModuleCat.{0} R)} {n : ℕ}

include h₁ h₂ hc hcZ hZ

/-- The extensions that vanish where the function `c` is invertible come from the zeros of `c`. -/
theorem mapExactFunctor_inverseImage_eq_zero_iff
    (x : Ext ((locallyConstantFunctor F M θ).obj Z) Y n) :
    x.mapExactFunctor (inverseImage hφ R) = 0 ↔
      ∃ z : Ext ((locallyConstantFunctor F M θ).obj Z') Y n,
        (Ext.mk₀ ((locallyConstantFunctor F M θ).map h)).comp z (zero_add n) = x := by
  have := epi_locallyConstantFunctor_map (F := F) M θ h
  let T := ShortComplex.mk _ _ (kernel.condition ((locallyConstantFunctor F M θ).map h))
  have hT : T.ShortExact := { exact := ShortComplex.exact_kernel _ }
  exact StatementNotions.EtaleCohomology.mapExactFunctor_eq_zero_iff (inverseImage hφ R) hT
    (isZero_inverseImage hφ M θ (fun A _ _ x ↦ (hc A _).1 ⟨x, rfl⟩) hcZ)
    (bijective_mapExtAddHom_of_isSupportedOn hφ h₁ h₂ (isSupportedOn_of_mono M θ
      (fun A _ _ x ↦ (hc A x).2) h hZ (kernel.ι _) (kernel.condition _)) Y n).1 x

/-- If all extensions extend from the part where the function `c` is invertible, then those of the
functions on the zeros of `c` inject. -/
theorem injective_precomp_locallyConstantFunctor_map
    (hs : Function.Surjective
      ((inverseImage hφ R).mapExtAddHom ((locallyConstantFunctor F M θ).obj Z) Y n)) :
    Function.Injective ((Ext.mk₀ ((locallyConstantFunctor F M θ).map h)).precomp Y
      (zero_add (n + 1))) := by
  have := epi_locallyConstantFunctor_map (F := F) M θ h
  exact StatementNotions.EtaleCohomology.injective_precomp_of_epi (inverseImage hφ R) _
    (isZero_inverseImage hφ M θ (fun A _ _ x ↦ (hc A _).1 ⟨x, rfl⟩) hcZ)
    (bijective_mapExtAddHom_of_isSupportedOn hφ h₁ h₂ (isSupportedOn_of_mono M θ
      (fun A _ _ x ↦ (hc A x).2) h hZ (kernel.ι _) (kernel.condition _)) Y n).1 hs

end WebsterWilliamson.QuotientStack
