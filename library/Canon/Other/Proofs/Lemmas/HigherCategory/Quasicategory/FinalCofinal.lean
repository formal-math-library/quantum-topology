import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalFactorisation
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Basic

/-!
# Homotopy final functors have cofinal nerves

Restriction of sections of right fibrations along a right anodyne map is a trivial fibration, so a
right anodyne map followed by a projection with a right anodyne section is cofinal. In particular a
functor all whose categories of structured arrows have contractible nerves has a cofinal nerve.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Limits Opposite

universe u

namespace SSet

variable {S S' T X : SSet.{u}}

/-- The pushout product of a right anodyne inclusion with any inclusion is right anodyne. -/
theorem rightAnodyne_unionProd {Y Z : SSet.{u}} {A : Y.Subcomplex} (hA : rightAnodyne A.ι)
    (B : Z.Subcomplex) : rightAnodyne (A.unionProd B).ι := by
  have key : rightAnodyne (B.unionProd A).ι := by
    intro X' T' q hq
    let sq₁₃ := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom B.ι q
    have h := internalHomAdjunction₂.hasLiftingProperty_iff
      (Subcomplex.unionProd.pushoutObjObj B A) sq₁₃
    rw [Subcomplex.unionProd.pushoutObjObj_ι] at h
    refine h.2 (hA _ fun n i hi ↦ ?_)
    have h' := internalHomAdjunction₂.hasLiftingProperty_iff
      (Subcomplex.unionProd.pushoutObjObj B Λ[n + 1, i]) sq₁₃
    rw [Subcomplex.unionProd.pushoutObjObj_ι] at h'
    exact h'.1 (rightAnodyne_unionProd_horn B hi q hq)
  refine (rightAnodyne.arrow_mk_iso_iff ?_).1 key
  exact Arrow.isoMk (Subcomplex.unionProd.symmIso _ _) (β_ _ _) rfl

/-- Restriction of sections of a right fibration along a right anodyne map is a trivial
fibration. -/
theorem rlp_restrict_of_rightAnodyne {p : S ⟶ T} {q : X ⟶ T} (hq : IsRightFibration_o q)
    {i : S' ⟶ S} (hi : rightAnodyne i) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (sectionSpace_o.restrict i p q) := by
  have : Mono i := rightAnodyne_le_monomorphisms _ hi
  refine rlp_restrict_of_unionProd hq i fun n ↦ rightAnodyne_unionProd ?_ _
  rw [← Subfunctor.toRange_ι i] at hi
  exact (rightAnodyne.cancel_left_of_respectsIso _ _).1 hi

/-- Restrictions of sections compose. -/
theorem sectionSpace_o.isWeakEquivalence_restrict_comp_iff {S'' : SSet.{u}} {i : S'' ⟶ S'}
    {j : S' ⟶ S} {φ : S'' ⟶ S} (h : i ≫ j = φ) (p : S ⟶ T) (q : X ⟶ T) :
    Canon.IsWeakEquivalence (restrict j p q ≫ restrict i (j ≫ p) q) ↔
      Canon.IsWeakEquivalence (restrict φ p q) := by
  subst h
  exact Iff.rfl

/-- A right anodyne map followed by one with a right anodyne section is cofinal. -/
theorem isCofinal_of_factorisation {E Z : SSet.{u}} {i : E ⟶ Z} {q : Z ⟶ T} {t : T ⟶ Z}
    (hi : rightAnodyne i) (ht : rightAnodyne t) (htq : t ≫ q = 𝟙 T) {v : E ⟶ T}
    (hv : i ≫ q = v) : IsCofinal v := by
  intro X r hr
  have hid : Canon.IsWeakEquivalence (sectionSpace_o.restrict (𝟙 T) (𝟙 T) r) :=
    .of_rlp (rlp_restrict_of_rightAnodyne hr
      (rightAnodyne.id_mem T))
  have hq : Canon.IsWeakEquivalence (sectionSpace_o.restrict q (𝟙 T) r) :=
    (Canon.IsWeakEquivalence.comp_iff_left
      (.of_rlp (rlp_restrict_of_rightAnodyne hr ht))).1
      ((sectionSpace_o.isWeakEquivalence_restrict_comp_iff htq (𝟙 T) r).2 hid)
  exact (sectionSpace_o.isWeakEquivalence_restrict_comp_iff hv (𝟙 T) r).1
    (hq.comp (.of_rlp (rlp_restrict_of_rightAnodyne hr hi)))

/-- A functor with contractible categories of structured arrows has a cofinal nerve, also when its
target is seen through an isomorphism. -/
theorem isCofinal_nerveMap_comp {K L : Type} [SmallCategory K] [SmallCategory L] (Φ : K ⥤ L)
    (hΦ : ∀ l : L, Canon.IsWeakEquivalence (terminal.from (nerve (StructuredArrow l Φ))))
    {T : SSet.{0}} (e : nerve L ≅ T) : IsCofinal (nerveMap Φ ≫ e.hom) := by
  obtain ⟨Z, i, p, s, hi, hs, hip, hsp⟩ := exists_finalFactorisation Φ hΦ
  exact isCofinal_of_factorisation (q := p ≫ e.hom) (t := e.inv ≫ s) hi
    ((rightAnodyne.cancel_left_of_respectsIso _ _).2 hs) (by simp [reassoc_of% hsp])
    (by simp [reassoc_of% hip])

end SSet
