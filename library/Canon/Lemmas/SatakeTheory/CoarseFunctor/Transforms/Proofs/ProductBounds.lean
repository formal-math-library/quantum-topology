import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.CovectorExtensions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.MetCovectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ProductFibres
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SchemeCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SchemePoints

/-!
# Characteristic covectors of direct images along a product of two proper factors

The upper and lower bounds for the characteristic covectors of direct images along `Q` and along `R`
give those along `Q × R`.

## Main results

* `SatakeTheory.Transforms.HasUpperBound.prod`, `SatakeTheory.Transforms.HasLowerBound.prod`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory SSet InfinityCat DerivedGeometry
  DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor
open AlgebraicGeometry (Spec Scheme IsSeparated)
open DerivedGeometry.ClosedSupport (pointRange_subset)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k]

section Covectors

variable {E E' X Y P Z : ClassicalPrestack k}

/-- The character at a point over a point over a third one. -/
theorem pointCharacter_comp {a : E.toBasedCategory ⥤ᵇ E'.toBasedCategory}
    {s : E'.toBasedCategory ⥤ᵇ X.toBasedCategory} {A : Type u} [CommRing A] [Algebra k A]
    {x : X.obj} (χ : A →ₐ[k] X.p.obj x) {e' : E'.obj} (m : x ⟶ s.obj e') {e : E.obj}
    (m' : e' ⟶ a.obj e) :
    pointCharacter a (pointCharacter s χ m) m' = pointCharacter (a.comp s) χ (m ≫ s.map m') := by
  refine AlgHom.ext fun c => Eq.trans ?_ (Covector.algebraIso_comp a s _).symm
  refine congrArg (algebraIso a e) ((algebraIso_map s m' _).symm.trans (congrArg _ ?_))
  exact (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom (X.p.map_comp m (s.map m'))) _).symm

/-- Covectors pull back alike along equal maps. -/
theorem exists_pullback_eq {F G : E.toBasedCategory ⥤ᵇ Y.toBasedCategory} (h : F = G) {e : E.obj}
    (η : Covector (F.obj e)) : ∃ η' : Covector (G.obj e), η'.pullback G = η.pullback F := by
  subst h
  exact ⟨η, rfl⟩

theorem isField_map (s : E.toBasedCategory ⥤ᵇ X.toBasedCategory) {e : E.obj}
    (h : IsField (E.p.obj e)) : IsField (X.p.obj (s.obj e)) :=
  (algebraIso s e).toMulEquiv.isField h

theorem Crystals.HasChartAt.of_hom {x x' : X.obj} (h : Crystals.HasChartAt x) (m : x ⟶ x') :
    Crystals.HasChartAt x' :=
  h.imp fun _ h => ⟨h.1, h.2.1, h.2.2.map (· ≫ m)⟩

end Covectors

/-- Products with a product are products of products. -/
theorem IsProduct.of_comp {E E' X Y P Z : ClassicalPrestack k}
    {a : E.toBasedCategory ⥤ᵇ E'.toBasedCategory} {s : E'.toBasedCategory ⥤ᵇ X.toBasedCategory}
    {t' : E'.toBasedCategory ⥤ᵇ Y.toBasedCategory} {t : E.toBasedCategory ⥤ᵇ P.toBasedCategory}
    {q : P.toBasedCategory ⥤ᵇ Y.toBasedCategory} {r : P.toBasedCategory ⥤ᵇ Z.toBasedCategory}
    (h : IsProduct (a.comp s) t) (h' : IsProduct s t') (hq : a.comp t' = t.comp q)
    (hr : IsProduct q r) : IsProduct a (t.comp r) := by
  have h1 := (h'.isCartesian h rfl hq).paste_vert hr
  rwa [pointsMap_pointsProjection] at h1

section Schemes

variable {Q R : Scheme.{u}} (q : Q ⟶ Spec (.of k)) (r : R ⟶ Spec (.of k))

/-- The first projection of the product of two schemes. -/
abbrev prodFst : Over.mk (pullback.fst q r ≫ q) ⟶ Over.mk q := Over.homMk (pullback.fst q r)

/-- The second projection of the product of two schemes. -/
abbrev prodSnd : Over.mk (pullback.fst q r ≫ q) ⟶ Over.mk r :=
  Over.homMk (pullback.snd q r) pullback.condition.symm

/-- The points of the product of two schemes. -/
theorem isProduct_prodFst_prodSnd :
    IsProduct (schemeMap (prodFst q r)) (schemeMap (prodSnd q r)) :=
  isProduct_schemeMap (IsPullback.of_hasPullback q r)

end Schemes

/-- Points with values in fields have the same image over larger fields. -/
theorem support_subset {Q : Over (Spec (.of k))} {q q' : (schemePoints Q).obj} (f : q ⟶ q')
    (hq : IsField ((schemePoints Q).p.obj q)) (hq' : IsField ((schemePoints Q).p.obj q')) :
    support q ⊆ support q' := by
  rintro _ ⟨z, rfl⟩
  have : Nontrivial q'.1 := hq'.nontrivial
  obtain ⟨v⟩ : Nonempty (PrimeSpectrum q'.1) := inferInstance
  let : Field q.1 := hq.toField
  obtain ⟨w, hw⟩ := pointRange_subset f ⟨v, rfl⟩
  exact ⟨v, hw.symm.trans (congrArg _ (Subsingleton.elim (α := PrimeSpectrum q.1) w z))⟩

variable [CharZero k]

/-- Projections of products with proper factors have direct images. -/
theorem IsProduct.hasDirectImages {E X Y : ClassicalPrestack k}
    {s : E.toBasedCategory ⥤ᵇ X.toBasedCategory} {t : E.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    (h : IsProduct s t) (hY : HasDirectImages Y.toFinal) : HasDirectImages s :=
  hY.of_isCartesian (t := t) (s := X.toFinal) h.flip

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

section Met

variable {E E' X Y P Z : ClassicalPrestack k} {a : E.toBasedCategory ⥤ᵇ E'.toBasedCategory}
  {s : E'.toBasedCategory ⥤ᵇ X.toBasedCategory} {t' : E'.toBasedCategory ⥤ᵇ Y.toBasedCategory}
  {t : E.toBasedCategory ⥤ᵇ P.toBasedCategory} {q : P.toBasedCategory ⥤ᵇ Y.toBasedCategory}
  {r : P.toBasedCategory ⥤ᵇ Z.toBasedCategory} (hq : a.comp t' = t.comp q) (hs : IsProduct s t')
  (hX : X.HasFibreProducts) (hY : Y.HasFibreProducts) {A : Type u} [CommRing A] [Algebra k A]
  {G : Crystals E} {α : A →ₐ[k] End G} {x : X.obj} {χ : A →ₐ[k] X.p.obj x} {ξ : Covector x}

include hq hs hX hY

/-- Covectors of a product with a product that are met. -/
theorem IsMet.comp (hx : Crystals.HasChartAt x) {e' : E'.obj} (he' : IsField (E'.p.obj e'))
    (hy : Crystals.HasChartAt (t'.obj e')) {m : x ⟶ s.obj e'} {ξ' : Covector (s.obj e')}
    (hξ' : ξ.IsExtension m ξ') (η : Covector (t'.obj e')) {e : E.obj}
    (h : IsMet a (t.comp r) α (pointCharacter s χ m) (ξ'.pullback s + η.pullback t') e) :
    IsMet (a.comp s) t α χ ξ e := by
  obtain ⟨m', he, he₁, ζ, η', hζ, h⟩ := h
  obtain ⟨w, hw, _, ⟨g⟩⟩ := hx.of_hom m
  obtain ⟨v, hv, _, ⟨g'⟩⟩ := hy
  obtain ⟨ξ'', hξ''⟩ := Covector.exists_isExtension hX hw g (isField_map s he') (s.map m') ξ'
  obtain ⟨η'', hη''⟩ := Covector.exists_isExtension hY hv g' (isField_map t' he') (t'.map m') η
  obtain ⟨z, hz, _, ⟨j⟩⟩ := hs.hasChartAt (hx.of_hom m) ⟨v, hv, ‹_›, ⟨g'⟩⟩
  obtain rfl := hζ.unique (hs.hasFibreProducts hX hY) hz j he'
    ((hξ''.pullback s).add (hη''.pullback t'))
  obtain ⟨η₁, hη₁⟩ := exists_pullback_eq hq (e := e) η''
  refine ⟨m ≫ s.map m', he, he₁, ξ'', η₁.pullback q + η'.pullback r, hξ'.comp hξ'', ?_⟩
  have key : (ξ''.pullback s + η''.pullback t').pullback a + η'.pullback (t.comp r) =
      ξ''.pullback (a.comp s) + (η₁.pullback q + η'.pullback r).pullback t := by
    rw [Covector.pullback_add, Covector.add_assoc, Covector.pullback_add]
    refine congrArg₂ (· + ·) (Covector.pullback_comp a s ξ'').symm (congrArg₂ (· + ·) ?_
      (Covector.pullback_comp t r η'))
    exact (Covector.pullback_comp a t' η'').symm.trans
      (hη₁.symm.trans (Covector.pullback_comp t q η₁))
  rw [← pointCharacter_comp, ← key]
  exact h

end Met

/-- Covectors of the first factor that are hit are met. -/
theorem IsHit.isMet {E X Y : ClassicalPrestack k} {s : E.toBasedCategory ⥤ᵇ X.toBasedCategory}
    {t : E.toBasedCategory ⥤ᵇ Y.toBasedCategory} {A : Type u} [CommRing A] [Algebra k A]
    {G : Crystals E} {α : A →ₐ[k] End G} {x : X.obj} {χ : A →ₐ[k] X.p.obj x} {ξ : Covector x}
    {e : E.obj} (h : IsHit s α χ ξ e) : IsMet s t α χ ξ e := by
  obtain ⟨m, he, he', ξ', hξ, h⟩ := h
  obtain ⟨η, hη⟩ := Covector.exists_add_pullback_eq t (x := e)
  exact ⟨m, he, he', ξ', η, hξ, (hη (ξ'.pullback s)).symm ▸ h⟩

/-- A characteristic covector has a smooth chart. -/
theorem Crystals.IsCharacteristic.hasChartAt {X : ClassicalPrestack k} {A : Type u} [CommRing A]
    [Algebra k A] {M : Crystals X} {α : A →ₐ[k] End M} {x : X.obj} [IsDomain (X.p.obj x)]
    {χ : A →ₐ[k] X.p.obj x} {ξ : Covector x} (h : Crystals.IsCharacteristic α χ ξ) :
    Crystals.HasChartAt x :=
  let ⟨w, hw, _, _, g, hw', _⟩ := h
  ⟨w, hw, hw', ⟨g⟩⟩

/-- Covectors of a tensor product with two pulled back crystals that are met. -/
theorem IsMet.tensor {E X P : ClassicalPrestack k} {s : E.toBasedCategory ⥤ᵇ X.toBasedCategory}
    {t : E.toBasedCategory ⥤ᵇ P.toBasedCategory} {A : Type u} [CommRing A] [Algebra k A]
    [IsNoetherianRing A] {G : Crystals E} {α : A →ₐ[k] End G} {x : X.obj} {χ : A →ₐ[k] X.p.obj x}
    {ξ : Covector x} {e : E.obj} (K K' : Crystals P)
    (h : IsMet s t (tensorAction ((Crystals.pull t).obj K)
      (tensorAction ((Crystals.pull t).obj K') α)) χ ξ e) :
    IsMet s t (tensorAction ((Crystals.pull t).obj (K ⊗ K')) α) χ ξ e := by
  obtain ⟨m, he, he', ξ', η, hξ, h⟩ := h
  refine ⟨m, he, he', ξ', η, hξ, (Crystals.isCharacteristic_congr ((α_ _ _ _).symm ≪≫
    whiskerRightIso (Functor.Monoidal.μIso (Crystals.pull t) K K') G) fun a => ?_).1 h⟩
  change _ ◁ _ ◁ α a ≫ (α_ _ _ _).inv ≫ _ ▷ G = ((α_ _ _ _).inv ≫ _ ▷ G) ≫ _ ◁ α a
  rw [Category.assoc, ← whisker_exchange, associator_inv_naturality_right_assoc]

section Products

variable {Q R : Scheme.{u}} {q : Q ⟶ Spec (.of k)} {r : R ⟶ Spec (.of k)}
  (hr : HasDirectImages (schemePoints (Over.mk r)).toFinal)
  [AlgebraicGeometry.Smooth q] [IsSeparated q]

include hr

/-- **Covectors that a product with a factor meets** come from the product with both factors. -/
theorem HasUpperBound.exists_isMet (h : HasUpperBound k (Over.mk r)) {E E' X : ClassicalPrestack k}
    {s : E.toBasedCategory ⥤ᵇ X.toBasedCategory}
    {t : E.toBasedCategory ⥤ᵇ (schemePoints (Over.mk (pullback.fst q r ≫ q))).toBasedCategory}
    (hE : IsProduct s t) {s' : E'.toBasedCategory ⥤ᵇ X.toBasedCategory}
    {t' : E'.toBasedCategory ⥤ᵇ (schemePoints (Over.mk q)).toBasedCategory}
    (hE' : IsProduct s' t') (hX : X.HasFibreProducts)
    {f : E.toBasedCategory ⥤ᵇ E'.toBasedCategory} (hf : f.comp s' = s)
    (hf' : f.comp t' = t.comp (schemeMap (prodFst q r))) {A : Type u}
    [CommRing A] [Algebra k A] [IsNoetherianRing A] {G : Crystals E} {α : A →ₐ[k] End G}
    {V : Crystals E'} {β : A →ₐ[k] End V} (hβ : IsPushed f α β) {x : X.obj}
    (hx : Crystals.HasChartAt x) {χ : A →ₐ[k] X.p.obj x} {ξ : Covector x}
    {K : Crystals (schemePoints (Over.mk q))} {e : E'.obj}
    (he : IsMet s' t' (tensorAction ((Crystals.pull t').obj K) β) χ ξ e) :
    ∃ (K' : Crystals _) (e' : E.obj) (_ : e ⟶ f.obj e'),
      IsMet s t (tensorAction ((Crystals.pull t).obj K') α) χ ξ e' := by
  subst hf
  have : IsSeparated (Over.mk q).hom := ‹_›
  have : AlgebraicGeometry.Smooth (Over.mk q).hom := ‹_›
  have hQ := hasFibreProducts_schemePoints (Over.mk q)
  have ha := hE.of_comp hE' hf' (isProduct_prodFst_prodSnd q r)
  obtain ⟨m, he, _, ξ', η, hξ', h1⟩ := he
  obtain ⟨K', e', h2⟩ := h _ _ ha (hE'.hasFibreProducts hX hQ)
    (hβ.tensor (ha.hasDirectImages hr) _) he h1
  have h3 := h2.comp hf' hE' hX hQ hx he (hasChartAt_schemePoints (isField_map t' he)) hξ' η
  have h4 : (Crystals.pull f).obj ((Crystals.pull t').obj K) = (Crystals.pull t).obj
      ((Crystals.pull (schemeMap (prodFst q r))).obj K) :=
    Functor.congr_obj ((Crystals.pull_comp _ _).symm.trans ((congrArg Crystals.pull hf').trans
      (Crystals.pull_comp _ _))) K
  rw [h4, show (Crystals.pull _).obj K' = (Crystals.pull t).obj _ from
    Functor.congr_obj (Crystals.pull_comp _ _) K'] at h3
  exact ⟨_, e', h2.choose, h3.tensor _ _⟩

/-- **Upper bounds for products.** -/
theorem HasUpperBound.prod (h : HasUpperBound k (Over.mk q)) (h' : HasUpperBound k (Over.mk r)) :
    HasUpperBound k (Over.mk (Limits.pullback.fst q r ≫ q)) := by
  intro E X s t hst hX A _ _ _ G α V β hβ x _ χ ξ hx hξ
  have hE := isProduct_prod X (schemePoints (Over.mk q))
  obtain ⟨a, rfl, hat⟩ := hE.exists_lift s (t.comp (schemeMap (prodFst q r)))
  have ha := (hst.of_comp hE hat (isProduct_prodFst_prodSnd q r)).hasDirectImages hr
  obtain ⟨V', β', hβ'⟩ := ha.exists_isPushed α
  obtain ⟨K, e, he⟩ := h _ _ hE hX (hβ'.of_comp hβ) hx hξ
  obtain ⟨K', e', -, he'⟩ := h'.exists_isMet hr hst hE hX rfl hat hβ' hξ.hasChartAt he
  exact ⟨K', e', he'⟩

/-- **Lower bounds for products.** -/
theorem HasLowerBound.prod (h : HasUpperBound k (Over.mk r)) (hl : HasLowerBound k (Over.mk q))
    (hl' : HasLowerBound k (Over.mk r)) :
    HasLowerBound k (Over.mk (Limits.pullback.fst q r ≫ q)) := by
  intro E X s t hst hX A _ _ _ G α V β hβ x _ χ ξ hx hx' S hS hfin ⟨e, hit⟩
  have : IsSeparated (Over.mk q).hom := ‹_›
  have : AlgebraicGeometry.Smooth (Over.mk q).hom := ‹_›
  let s' := fiberProductFst X.toFinal (schemePoints (Over.mk q)).toFinal
  let t' := fiberProductSnd X.toFinal (schemePoints (Over.mk q)).toFinal
  have hE : IsProduct s' t' := isProduct_prod X (schemePoints (Over.mk q))
  obtain ⟨a, rfl, hat⟩ := hE.exists_lift s (t.comp (schemeMap (prodFst q r)))
  have ha := hst.of_comp hE hat (isProduct_prodFst_prodSnd q r)
  obtain ⟨V', β', hβ'⟩ := (ha.hasDirectImages hr).exists_isPushed α
  refine hl _ _ hE hX (hβ'.of_comp hβ) hx hx' ((prodFst q r).left '' S) (hS.image _)
    (fun K e' he' => ?_) ⟨a.obj e, ?_⟩
  · obtain ⟨K', e₁, m, h₁⟩ := h.exists_isMet hr hst hE hX rfl hat hβ' hx' he'
    obtain ⟨-, he', -⟩ := he'
    obtain ⟨-, he₁, -⟩ := id h₁
    refine (support_subset (t'.map m) (isField_map t' he')
      (isField_map t' (isField_map a he₁))).trans ?_
    rw [show t'.obj (a.obj e₁) = (schemeMap (prodFst q r)).obj (t.obj e₁) from
      Functor.congr_obj (congrArg BasedFunctor.toFunctor hat) e₁]
    rintro _ ⟨z, rfl⟩
    exact ⟨_, hfin _ e₁ h₁ ⟨z, rfl⟩, rfl⟩
  · obtain ⟨m, he, _, ξ', hξ', h1⟩ := hit
    change x ⟶ s'.obj (a.obj e) at m
    change Covector (s'.obj (a.obj e)) at ξ'
    have hae := isField_map a he
    have := hae.isDomain
    have hch := hasChartAt_schemePoints (isField_map t' hae)
    have hQ := hasFibreProducts_schemePoints (Over.mk q)
    refine ⟨m, hae, ‹_›, ξ', hξ', hl' _ _ ha (hE.hasFibreProducts hX hQ) hβ' hae
      (hE.hasChartAt (hx'.of_hom m) hch) ((prodSnd q r).left '' S) (hS.image _)
        (fun K' e₁ h2 => ?_) ⟨e, 𝟙 _, he, ‹_›, ξ'.pullback s', Covector.isExtension_id _, ?_⟩⟩
    · obtain ⟨η, hη⟩ := Covector.exists_add_pullback_eq t' (x := a.obj e)
      rw [← hη (ξ'.pullback s'), show (Crystals.pull _).obj K' = (Crystals.pull t).obj _ from
        Functor.congr_obj (Crystals.pull_comp _ _) K'] at h2
      rintro _ ⟨z, rfl⟩
      exact ⟨_, hfin _ e₁ (h2.comp hat hE hX hQ hx' hae hch hξ' η) ⟨z, rfl⟩, rfl⟩
    · have h2 : pointCharacter a (pointCharacter s' χ m) (𝟙 _) = pointCharacter (a.comp s') χ m :=
        (pointCharacter_comp χ m (𝟙 _)).trans (congrArg (pointCharacter (a.comp s') χ)
          ((congrArg (m ≫ ·) (s'.map_id _)).trans (Category.comp_id m)))
      rw [h2]
      exact Covector.pullback_comp a s' ξ' ▸ h1

end Products

end SatakeTheory.Transforms

end
