import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.ZeroSection

/-!
# The restriction of sheaves to common zeros

Semi-invariant functions on a quotient stack have common zeros. A sheaf has a quotient that is
supported there: the quotient by the sections that vanish where the functions have no common zero.

## Main definitions

* `WebsterWilliamson.QuotientStack.noCommonZero`: the charts where the functions have no common
  zero.

## Main results

* `WebsterWilliamson.IsOpenQuotient.exists_comp_eq`: the quotients are functorial.
-/

universe w v u

open CategoryTheory Limits Opposite

noncomputable section

namespace WebsterWilliamson

namespace IsOpenQuotient

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Type w} [Ring R]
  {P Q : ObjectProperty C} {hP : ∀ ⦃X Y : C⦄, (X ⟶ Y) → P Y → P X}
  {hQ : ∀ ⦃X Y : C⦄, (X ⟶ Y) → Q Y → Q X} {X X' Y Y' : Sheaf J (ModuleCat.{w} R)} {s : X ⟶ Y}

theorem congr (hs : IsOpenQuotient hP s) (h : ∀ q, P q ↔ Q q) : IsOpenQuotient hQ s where
  epi := hs.epi
  app_eq_zero_iff {q} x := by
    refine (hs.app_eq_zero_iff x).trans ⟨J.superset_covering ?_, J.superset_covering ?_⟩
    exacts [fun q' _ ↦ .imp_left (h q').1, fun q' _ ↦ .imp_left (h q').2]

variable [HasSheafify J (ModuleCat.{w} R)]

/-- The quotients by the sections that vanish off an open part are functorial. -/
theorem exists_comp_eq (hs : IsOpenQuotient hP s) {t : X' ⟶ Y'} (ht : IsOpenQuotient hQ t)
    (h : P ≤ Q) (f : X ⟶ X') : ∃ g : Y ⟶ Y', s ≫ g = f ≫ t := by
  have := hs.epi
  refine ⟨Abelian.epiDesc s (f ≫ t) (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun q ↦
    ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)))), Abelian.comp_epiDesc ..⟩
  let i := kernel.ι s
  refine (ht.app_eq_zero_iff (q := q.unop) (f.hom.app q (i.hom.app q x))).2 (J.superset_covering ?_
    ((hs.app_eq_zero_iff (i.hom.app q x)).1
      (ConcreteCategory.congr_hom (congr(($(kernel.condition s)).hom.app q)) x)))
  exact fun q' g hg ↦ hg.imp (h q') fun hg ↦ (ConcreteCategory.congr_hom (f.hom.naturality g.op)
    (i.hom.app q x)).symm.trans ((congrArg (f.hom.app (op q')) hg).trans (map_zero _))

end IsOpenQuotient

namespace QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ι : Type} (t : ι → SemiInvariant S) (I : Finset ι)

/-- The charts where some semi-invariant functions have no common zero. -/
def noCommonZero : ObjectProperty (Chart S F) :=
  fun q ↦ Ideal.span ((fun i ↦ (t i).value q.point) '' I) = ⊤

variable {F t I}

theorem noCommonZero_mono {I' : Finset ι} (h : I ⊆ I') : noCommonZero F t I ≤ noCommonZero F t I' :=
  fun _ hq ↦ top_le_iff.1 (hq.ge.trans (Ideal.span_mono (Set.image_mono h)))

theorem noCommonZero_of_hom ⦃p q : Chart S F⦄ (f : p ⟶ q) (h : noCommonZero F t I q) :
    noCommonZero F t I p := by
  have h' : (Ideal.span ((fun i ↦ (t i).value q.point) '' I)).map f.algHom = ⊤ :=
    (congrArg (Ideal.map f.algHom) h).trans (Ideal.map_top _)
  rw [Ideal.map_span, Set.image_image] at h'
  refine top_le_iff.1 (h'.ge.trans (Ideal.span_le.2 ?_))
  rintro _ ⟨i, hi, rfl⟩
  exact Ideal.mem_of_dvd _ (Chart.associated_value (t i) f).dvd' (Ideal.subset_span ⟨i, hi, rfl⟩)

/-- The charts of the source of a smooth map where the inverse images of semi-invariant functions
have no common zero. -/
theorem noCommonZero_chartMap_iff {T : QuotientStack k} {φ : Map S T} (hφ : φ.IsSmooth)
    {t' : ι → SemiInvariant T} (h : ∀ i (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
      (t' i).value (φ.onPoints x) = (t i).value x) (q : Chart S F) :
    noCommonZero F t' I ((chartMap hφ).obj q) ↔ noCommonZero F t I q := by
  have key : (fun i ↦ (t' i).value ((chartMap hφ).obj q).point) = fun i ↦ (t i).value q.point :=
    funext fun i ↦ h i q.ring q.point
  exact iff_of_eq (congrArg (fun f : ι → q.ring ↦ Ideal.span (f '' I) = ⊤) key)

end QuotientStack

end WebsterWilliamson
