import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Comonadic.Proofs.DegreePieceSide
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Component.Proofs.ChartComponent
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.Proofs.LaumonTransform
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.SkyscraperSimple

/-!
# The functor of a kernel on one component

Let `P` have the D-modules of `W × B𝔾ₘ` and let `K` be a line bundle on `(U × O) × P_dR`, `O` a
derived point, whose restriction to `(U × O) × W_dR` along a map `α` corresponding to the atlas is
pulled back from a bundle on `U × W_dR` with an equivalence as its functor.  Then the functor of
`K` is an equivalence as soon as its skyscrapers do not split: on both sides it lies over the
sheaves on `U` by comonadic functors with split comonads.

See more: Lurie, *Higher algebra*, Theorem 4.7.3.5; Ben-Zvi, Francis and Nadler, Proposition 3.10.

## Main results

* `LanglandsSpectral.RK1.areNaturallyEquivalent_cancel`: cancelling equivalences on both sides.
* `LanglandsSpectral.RK1.isEquivalence_kernel_component`: the component.
-/

universe w u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial Opposite
open MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry InfinityCat InfinityFoundations
open InfinityCat.SymmetricMonoidalInfinityCategory
open DerivedGeometry DerivedGeometry.Prestack SatakeTheory.RankOne.DerivedGeometry.Prestack
  DerivedGeometry.PerfectStacks SatakeTheory.RankOne.DerivedGeometry.PerfectStacks ClassicalLanglands
open LanglandsStatement LanglandsStatement.RankOne SatakeTheory.RankOne.LanglandsStatement.RankOne
open SSet.Truncated.HomotopyCategory (mk)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

attribute [local instance] InfinityCat.TwoCells.homCategoryQCat DivisionRing.toRatAlgebra

/-- Equivalences on both sides cancel. -/
theorem areNaturallyEquivalent_cancel {A B C D : SSet.{u}} [Quasicategory B] [Quasicategory C]
    {e : A ⟶ B} (he : InfinityCat.IsEquivalence e) {f g : B ⟶ C} {l : C ⟶ D}
    (hl : InfinityCat.IsEquivalence l)
    (h : AreNaturallyEquivalent (e ≫ f ≫ l) (e ≫ g ≫ l)) : AreNaturallyEquivalent f g := by
  obtain ⟨-, hB, e', -, h₂⟩ := he
  obtain ⟨-, hD, l', h₁, -⟩ := hl
  have : ∀ φ : B ⟶ C, AreNaturallyEquivalent φ (e' ≫ (e ≫ φ ≫ l) ≫ l') := fun φ => by
    have a := (h₂.comp_right φ).symm
    have b := h₁.comp_left (e' ≫ e ≫ φ)
    simp only [Category.assoc, Category.id_comp, Category.comp_id] at a b ⊢
    exact a.trans b
  exact (this f).trans (((h.comp_right l').comp_left e').trans (this g).symm)

/-- An equivalence in front cancels. -/
theorem areNaturallyEquivalent_cancel_left {A B C : SSet.{u}} [Quasicategory B] [Quasicategory C]
    {e : A ⟶ B} (he : InfinityCat.IsEquivalence e) {f g : B ⟶ C} {h : A ⟶ C}
    (hf : AreNaturallyEquivalent (e ≫ f) h) (hg : AreNaturallyEquivalent (e ≫ g) h) :
    AreNaturallyEquivalent f g :=
  areNaturallyEquivalent_cancel he (isEquivalence_of_isIso (𝟙 C)) (by
    simpa only [Category.comp_id] using hf.trans hg.symm)

/-- Two sides of a square of functors are isomorphic if they are after an equivalence. -/
theorem nonempty_iso_of_comp_isEquivalence {C D E Y : SSet.QCat.{u}} {l : D ⟶ E} {f : E ⟶ C}
    {G : D ⟶ C} {l₀ : C ⟶ Y} (hl : InfinityCat.IsEquivalence l₀.hom) {r : E.obj ⟶ Y.obj}
    (h₀ : AreNaturallyEquivalent (f.hom ≫ l₀.hom) r)
    (h₁ : AreNaturallyEquivalent (l.hom ≫ r) (G.hom ≫ l₀.hom)) :
    Nonempty (l ≫ f ≅ G ≫ 𝟙 C) := by
  have := D.property
  have := C.property
  have := Y.property
  have hid : InfinityCat.IsEquivalence (𝟙 D.obj) := isEquivalence_of_isIso _
  obtain ⟨h, h₀, h₁, hh⟩ : AreNaturallyEquivalent (l ≫ f).hom (G ≫ 𝟙 C).hom := by
    refine areNaturallyEquivalent_cancel hid hl ?_
    rw [Category.id_comp, Category.id_comp]
    exact (h₀.comp_left l.hom).trans h₁
  exact ⟨(InfinityCat.TwoCells.exists_iso_twoCell h h₀ h₁ hh).choose⟩

/-- **The forgetful square of kernels of one class.** -/
theorem areNaturallyEquivalent_kernel_of_class {k : Type u} [Field k] [CharZero k]
    [Quasicategory (DGAlgebra k)] (hq : IsCoCartesianFamily (moduleFamilyProj k))
    {W V A D : Prestack k} (hW : IsPerfectArtinStack W) (hV : IsPerfectArtinStack V) {u : A ⟶ D}
    {π : W ⟶ V}
    {S : underlyingQCat (qcohMonoidal hq (Prestack.prod W D)) ⟶ underlyingQCat (qcohMonoidal hq D)}
    (adjS : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq D)
      (D := qcohMonoidal hq (Prestack.prod W D)) (isSymMonFunctor_pullback hq (prod.snd W D))) S)
    {S₀ : underlyingQCat (qcohMonoidal hq (Prestack.prod V A)) ⟶ underlyingQCat (qcohMonoidal hq A)}
    (adjS₀ : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq A)
      (D := qcohMonoidal hq (Prestack.prod V A)) (isSymMonFunctor_pullback hq (prod.snd V A))) S₀)
    {P : underlyingQCat (qcohMonoidal hq W) ⟶ underlyingQCat (qcohMonoidal hq V)}
    (adjP : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq V)
      (D := qcohMonoidal hq W) (isSymMonFunctor_pullback hq π)) P)
    {T : (QCoh (Prestack.prod W D) : SSet.{u + 1}) ⊗ (QCoh (Prestack.prod W D) : SSet.{u + 1}) ⟶
      (QCoh (Prestack.prod W D) : SSet.{u + 1})}
    (hT : (qcohMonoidal hq (Prestack.prod W D)).IsTensorProduct T)
    {T₀ : (QCoh (Prestack.prod V A) : SSet.{u + 1}) ⊗ (QCoh (Prestack.prod V A) : SSet.{u + 1}) ⟶
      (QCoh (Prestack.prod V A) : SSet.{u + 1})}
    (hT₀ : (qcohMonoidal hq (Prestack.prod V A)).IsTensorProduct T₀)
    {K : (QCoh (Prestack.prod W D) : SSet.{u + 1}) _⦋0⦌}
    {K₀ : (QCoh (Prestack.prod V A) : SSet.{u + 1}) _⦋0⦌} (hK₀ : IsLineBundle _ K₀)
    (hK : pullbackClass (prod.map (𝟙 W) u) (sheafClass K) =
      pullbackClass (prod.map π (𝟙 A)) (sheafClass K₀)) :
    AreNaturallyEquivalent
      ((underlyingPullback (prod.fst W D) ≫ (lift (𝟙 _) (SSet.const K) ≫ T) ≫ S.hom) ≫
        underlyingPullback u)
      (P.hom ≫ underlyingPullback (prod.fst V A) ≫
        (lift (𝟙 _) (SSet.const K₀) ≫ T₀) ≫ S₀.hom) := by
  rw [pullbackClass_sheafClass, pullbackClass_sheafClass] at hK
  obtain ⟨e, he⟩ := exists_edge_of_sheafClass_eq hq hK
  exact areNaturallyEquivalent_kernel_forgetful hq hW hV u π adjS adjS₀ adjP hT hT₀ K
    (IsLineBundle.isDualisable (isSymmetricMonoidal_qcoh _) hK₀) e he

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Quasicategory (DGAlgebra k)]

/-- **The functor of a kernel on one component is an equivalence.** -/
theorem isEquivalence_kernel_component (hq : IsCoCartesianFamily (moduleFamilyProj k))
    (W : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) [LocallyOfFiniteType W.hom]
    [IsSeparated W.hom]
    (hW : ∃ h : Quasicategory (QCoh (schemeTimesGm W).deRham : SSet.{u + 1}),
      @InfinityCat.IsPresentable.{u} (QCoh (schemeTimesGm W).deRham : SSet.{u + 1}) h)
    {N : ClassicalPrestack k} {Γ : N.toBasedCategory ⥤ᵇ (schemeTimesGm W).toBasedCategory}
    (hΓ : InfinityCat.IsEquivalence (ClassicalPrestack.dmodPullback Γ))
    (hN : ∃ h : Quasicategory (QCoh N.deRham : SSet.{u + 1}),
      @InfinityCat.IsPresentable.{u} (QCoh N.deRham : SSet.{u + 1}) h)
    (α : (schemePrestack W).deRham ⟶ N.deRham)
    (hα : AreNaturallyEquivalent (ClassicalPrestack.dmodPullback Γ ≫ underlyingPullback α)
      (ClassicalPrestack.dmodPullback (schemeToTimesGm W)))
    {U O : Prestack k} (hU : IsPerfectArtinStack U)
    (hUO : IsPerfectArtinStack (pointProduct U O)) (hdiagU : HasAffineDiagonal U.proj)
    {κ : Type w} [Finite κ] {y : κ → (dgPoints U : SSet.{u + 1}) _⦋0⦌}
    (hy : ∀ i, IsAffineOpenPoint U (y i).1.1)
    (hyU : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) U.proj x) →
      ∃ i, Nonempty (Edge (y i).1.1 x))
    (hft : ∀ i, Algebra.FiniteType k (schemeRing (y i)))
    (haff : IsAffineMorphism O.proj) (hO : UnitPushforwardSplits hq O)
    -- the kernel
    {S : underlyingQCat (qcohMonoidal hq (Prestack.prod (pointProduct U O) N.deRham)) ⟶
      underlyingQCat (qcohMonoidal hq N.deRham)}
    (adjS : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq N.deRham)
      (D := qcohMonoidal hq (Prestack.prod (pointProduct U O) N.deRham))
      (isSymMonFunctor_pullback hq (Prestack.prod.snd (pointProduct U O) N.deRham))) S)
    (hS : SSet.PreservesSmallColimits.{u} S.hom)
    {T : (QCoh (Prestack.prod (pointProduct U O) N.deRham) : SSet.{u + 1}) ⊗
        (QCoh (Prestack.prod (pointProduct U O) N.deRham) : SSet.{u + 1}) ⟶
      (QCoh (Prestack.prod (pointProduct U O) N.deRham) : SSet.{u + 1})}
    (hT : (qcohMonoidal hq (Prestack.prod (pointProduct U O) N.deRham)).IsTensorProduct T)
    {K : (QCoh (Prestack.prod (pointProduct U O) N.deRham) : SSet.{u + 1}) _⦋0⦌}
    {K₀ : (QCoh (Prestack.prod U (schemePrestack W).deRham) : SSet.{u + 1}) _⦋0⦌}
    (hK₀ : IsLineBundle _ K₀)
    (hK : pullbackClass (Prestack.prod.map (𝟙 (pointProduct U O)) α) (sheafClass K) =
      pullbackClass (Prestack.prod.map (strictPullback.fst (toPoint U) (toPoint O) O.2) (𝟙 _))
        (sheafClass K₀))
    {S₀ : underlyingQCat (qcohMonoidal hq (Prestack.prod U (schemePrestack W).deRham)) ⟶
      underlyingQCat (qcohMonoidal hq (schemePrestack W).deRham)}
    (adjS₀ : InfinityCat.Adjunction (underlyingFunctor
      (C := qcohMonoidal hq (schemePrestack W).deRham)
      (D := qcohMonoidal hq (Prestack.prod U (schemePrestack W).deRham))
      (isSymMonFunctor_pullback hq (Prestack.prod.snd U (schemePrestack W).deRham))) S₀)
    {T₀ : (QCoh (Prestack.prod U (schemePrestack W).deRham) : SSet.{u + 1}) ⊗
        (QCoh (Prestack.prod U (schemePrestack W).deRham) : SSet.{u + 1}) ⟶
      (QCoh (Prestack.prod U (schemePrestack W).deRham) : SSet.{u + 1})}
    (hT₀ : (qcohMonoidal hq (Prestack.prod U (schemePrestack W).deRham)).IsTensorProduct T₀)
    (hl : InfinityCat.IsEquivalence (X := (QCoh U : SSet.{u + 1}))
      (Y := (QCoh (schemePrestack W).deRham : SSet.{u + 1}))
      (underlyingPullback (Prestack.prod.fst U (schemePrestack W).deRham) ≫
        (lift (𝟙 _) (SSet.const K₀) ≫ T₀) ≫ S₀.hom))
    (hns : ∀ {G : underlyingQCat (qcohMonoidal hq (pointProduct U O)) ⟶
        underlyingQCat (qcohMonoidal hq U)}
      {R : underlyingQCat (qcohMonoidal hq U) ⟶ underlyingQCat (qcohMonoidal hq (pointProduct U O))}
      (_ : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq U)
        (D := qcohMonoidal hq (pointProduct U O))
        (isSymMonFunctor_pullback hq (strictPullback.fst (toPoint U) (toPoint O) O.2))) G)
      (adj₁ : Bicategory.Adjunction G R) (σ : Prestack.point k ⟶ U) s, IsSkyscraper σ s →
      ∀ (m : ℤ) (z : (QCoh U : SSet.{u + 1}) _⦋0⦌), IsShift (QCoh U : SSet.{u + 1}) m s z →
        ∃ d : (QCoh (pointProduct U O) : SSet.{u + 1}) _⦋0⦌,
          Nonempty (hoObj (G.hom.app _ d) ≅ hoObj z) ∧
          ¬IsSplitMono
            ((hoFunctor.map (underlyingPullback (Prestack.prod.fst (pointProduct U O) N.deRham) ≫
            (lift (𝟙 _) (SSet.const K) ≫ T) ≫ S.hom)).toFunctor.map
              ((TwoCells.toHo.map adj₁.unit).app (Truncated.HomotopyCategory.mk d)))) :
    InfinityCat.IsEquivalence (X := (QCoh (pointProduct U O) : SSet.{u + 1}))
      (Y := (QCoh N.deRham : SSet.{u + 1}))
      (underlyingPullback (Prestack.prod.fst (pointProduct U O) N.deRham) ≫
        (lift (𝟙 _) (SSet.const K) ≫ T) ≫ S.hom) := by
  obtain ⟨hE₀, hNp⟩ := hN
  obtain ⟨hC₀, hUp⟩ := RankOne.exists_isPresentable_qcoh_of_isPerfectArtinStack hU
  obtain ⟨hD₀, hDp⟩ := RankOne.exists_isPresentable_qcoh_of_isPerfectArtinStack hUO
  let A := (schemePrestack W).deRham
  have hY₀ : Quasicategory (QCoh A : SSet.{u + 1}) := (isStableCategory_qcoh A).quasicategory
  let C : SSet.QCat.{u + 1} := ⟨_, hC₀⟩
  let D : SSet.QCat.{u + 1} := ⟨_, hD₀⟩
  let E : SSet.QCat.{u + 1} := ⟨_, hE₀⟩
  let l₀ : C ⟶ ⟨_, hY₀⟩ := ObjectProperty.homMk
    (underlyingPullback (Prestack.prod.fst U A) ≫ (lift (𝟙 _) (SSet.const K₀) ≫ T₀) ≫ S₀.hom)
  obtain ⟨f', g', adj₂, hsq, hf'c, hcons, htot, hright⟩ :=
    exists_splitComonadic_timesGm hq W hW hΓ (hE₀ := hE₀) (hC₀ := hC₀) (hY₀ := hY₀) (l := l₀) hl
  -- pushforward to `U`
  let j := strictPullback.fst (toPoint U) (toPoint O) O.2
  obtain ⟨G, ⟨adjG⟩⟩ := exists_adjunction_underlyingPullback hq
    exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
    exists_adjunction_baseChange j hD₀ hC₀ hUO hU
  obtain ⟨adj₀⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).1 ⟨adjG⟩
  -- the functor and its right adjoint
  obtain ⟨r, ⟨adjl⟩⟩ := RankOne.exists_kernel_rightAdjoint hq hUO hNp hS hT K
  obtain ⟨adjl'⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).1 ⟨adjl⟩
  let l : D ⟶ E := ObjectProperty.homMk
    (underlyingPullback (Prestack.prod.fst (pointProduct U O) N.deRham) ≫
      (lift (𝟙 _) (SSet.const K) ≫ T) ≫ S.hom)
  -- the square
  have hsq₀ : AreNaturallyEquivalent (f'.hom ≫ l₀.hom) (underlyingPullback α) :=
    areNaturallyEquivalent_cancel_left hΓ hsq hα
  have h₁ := areNaturallyEquivalent_kernel_of_class hq hUO hU adjS adjS₀ adjG hT hT₀ hK₀ hK
  obtain ⟨β⟩ := nonempty_iso_of_comp_isEquivalence (l := l) (f := f') (G := G) (l₀ := l₀) hl hsq₀ h₁
  exact isEquivalence_of_derivedPoint_charts hq hdiagU hy hyU hft haff hO (hC₀ := hC₀) (hD₀ := hD₀)
      hUp (hasSmallFillers_of_locallySmall hDp.2.1)
    adj₀ (E := E) (isStableCategory_qcoh N.deRham) (isCocomplete_qcoh N.deRham) adj₂ hf'c hcons
    htot (l := l) adjl' β.hom (Iso.isIso_hom β) hright
    (fun σ s hs θ hθ =>
      letI := hoPreadditive (isStableCategory_qcoh U)
      IsSkyscraper.isIso_of_ne_zero hy hyU hdiagU hs θ hθ)
    (fun σ s hs n hn z hz => IsSkyscraper.subsingleton_hom_isShift hy hyU hdiagU hs hn hz)
    (fun R adj₁ σ s hs m z hz => hns adjG adj₁ σ s hs m z hz)

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
