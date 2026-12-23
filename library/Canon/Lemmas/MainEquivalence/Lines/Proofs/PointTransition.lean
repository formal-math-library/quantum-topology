import Canon.Lemmas.MainEquivalence.Lines.Proofs.LineTransition
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.ChartScheme

/-!
# Lines on a prestack with a class that is not zero

Let a line on a prestack in groupoids have generators at two points, which both map to a third one.
If the logarithmic differential of the transition between the generators there is no sum of forms of
the two points and an exact one, the class of the line is not zero.

Original citation: Bott, Tu, Differential Forms in Algebraic Topology.
See more: Stacks Project, Tag 0FLE; Freed, Bordism: old and new, Definition 7.18.

## Main results

* `LanglandsSpectral.FrameTorsor.exists_transgression_points`: transgression between two points.
* `LanglandsStatement.StackLine.lineClass_ne_zero_of_points`: the class is not zero.
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open InfinityCat InfinityFoundations AlgebraicGeometry
open DerivedGeometry DerivedGeometry.ClassicalPrestack DerivedGeometry.Prestack
open LanglandsSpectral.RK1 LanglandsSpectral.CurveClasses
open LanglandsStatement.RankOne (gmSpec gmPointsEquiv)
open DerivedGeometry.ReductionPoint (schemeDeRhamPrestackMap)
open KaehlerDifferential (D)
open SatakeTheory.CoarseFunctor (chartToScheme isEquivalence_sheafPullback_chartToScheme)

noncomputable section

namespace LanglandsSpectral.FrameTorsor

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_hoSheaves
  preadditive_hoSheaves hasShift_hoSheaves hasZeroObject_hoSheaves
  additive_shift_hoSheaves pretriangulated_hoSheaves

variable {k : Type u} [Field k]

section

variable {Z : ClassicalPrestack k}

/-- The maps out of the end of a morphism, as maps out of its start. -/
def sliceAlong {a b : Z.obj} (m : a ⟶ b) :
    (sliceBase b).toBasedCategory ⥤ᵇ (sliceBase a).toBasedCategory where
  toFunctor := CategoryOfElements.map (coyoneda.map m.op)
  w := rfl

/-- A map out of a point, as a point of its spectrum. -/
theorem valueAt_chartToScheme (a : Z.obj) (u : (sliceBase a).obj) :
    valueAt (chartToScheme Z a) u = (algSpec (CommRingCat.of k)).map (Z.p.map u.2).op :=
  (Functor.map_id_apply ((Scheme.schemePoints (CommRingCat.of k)).obj (pointSpec a)) _ _).trans
    (Category.comp_id _)

/-- The element of a point under a map of functors. -/
private theorem valueAt_comp_ofFunctorMap {W : ClassicalPrestack k}
    {Φ Ψ : CommAlgCat.{u} k ⥤ Type u} (π : W.toBasedCategory ⥤ᵇ (ofFunctor Φ).toBasedCategory)
    (θ : Φ ⟶ Ψ) (w : W.obj) :
    valueAt (π.comp (ofFunctorMap θ)) w = θ.app _ (valueAt π w) :=
  (NatTrans.naturality_apply θ (eqToHom (π.w_obj w)) (π.obj w).2).symm

/-- Maps out of the end of a morphism go to the spectrum of its start. -/
theorem sliceAlong_comp_chartToScheme {a b : Z.obj} (m : a ⟶ b) :
    (sliceAlong m).comp (chartToScheme Z a) = (chartToScheme Z b).comp (ofFunctorMap
      ((Scheme.schemePoints (CommRingCat.of k)).map
        ((algSpec (CommRingCat.of k)).map (Z.p.map m).op))) := by
  have key (F : CommAlgCat.{u} k ⥤ Type u) {c : CommAlgCat.{u} k} (h : c = c) (x : F.obj c) :
      F.map (eqToHom h) x = x := Functor.map_id_apply F c x
  refine ext_of_valueAt fun u => ?_
  have h₁ : valueAt ((sliceAlong m).comp (chartToScheme Z a)) u =
      (algSpec (CommRingCat.of k)).map (Z.p.map (m ≫ u.2)).op :=
    (valueAt_comp (sliceAlong m) (chartToScheme Z a) u).trans
      ((key _ _ _).trans (valueAt_chartToScheme a ((sliceAlong m).obj u)))
  rw [h₁, valueAt_comp_ofFunctorMap, valueAt_chartToScheme, Z.p.map_comp]
  exact (algSpec (CommRingCat.of k)).map_comp _ _

/-- Transitions between images of frames, over the algebras of the points. -/
theorem map_frameTransition {X : ClassicalPrestack k}
    (G : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ X.toBasedCategory)
    {A : CommAlgCat.{u} k ⥤ Type u}
    (e : ∀ R : (ClassicalPrestack.base k).obj, {g : G.obj R ⟶ G.obj R // X.p.map g = 𝟙 _} ≃
      A.obj ((ClassicalPrestack.base k).p.obj R))
    (he : ∀ {R R' : (ClassicalPrestack.base k).obj} (m : R ⟶ R') (g : G.obj R ⟶ G.obj R)
      (hg : X.p.map g = 𝟙 _) (g' : G.obj R' ⟶ G.obj R') (hg' : X.p.map g' = 𝟙 _),
      G.map m ≫ g' = g ≫ G.map m →
        e R' ⟨g', hg'⟩ = A.map ((ClassicalPrestack.base k).p.map m) (e R ⟨g, hg⟩))
    (f : Z.toBasedCategory ⥤ᵇ X.toBasedCategory) {a b : Z.obj} (m : a ⟶ b)
    (φ ψ : Frame G X.toFinal (f.obj a)) :
    A.map (eqToHom (f.w_obj b)) (frameTransition G e he (f.obj b)
        ((frames G X.toFinal).map (f.map m) φ) ((frames G X.toFinal).map (f.map m) ψ)) =
      A.map (Z.p.map m)
        (A.map (eqToHom (f.w_obj a)) (frameTransition G e he (f.obj a) φ ψ)) := by
  have h : X.p.map (f.map m) ≫ eqToHom (f.w_obj b) = eqToHom (f.w_obj a) ≫ Z.p.map m := by
    have := Functor.congr_hom f.w m
    simp only [Functor.comp_map] at this
    rw [this]
    simp
  rw [← frameTransition_map]
  refine (Functor.map_comp_apply A _ _ _).symm.trans (Eq.trans ?_ (Functor.map_comp_apply A _ _ _))
  rw [h]

end

variable [CharZero k]

/-- Pullback along an equivalence is bijective on classes. -/
theorem bijective_pointClassPullback {W V : Prestack k}
    {L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})} (f : W ⟶ V) [(hoPullback f).IsEquivalence] :
    Function.Bijective (pointClassPullback (L := L) f) :=
  ⟨fun _ _ h => (hoPullback f).map_injective ((cancel_mono _).1 ((cancel_epi _).1 h)), fun b =>
    ⟨(hoPullback f).preimage (eqToHom (hoPullback_obj_unitSheaf f) ≫ b ≫
      eqToHom (hoPullback_obj_base (toPoint_ext (f ≫ toPoint V) (toPoint W)) L).symm), by
      simp [pointClassPullback, pullClass]⟩⟩

/-- The maps out of a point on de Rham prestacks, over its spectrum. -/
def sliceToSpec {Z : ClassicalPrestack k} (a : Z.obj) :
    (sliceBase a).deRham ⟶ LanglandsStatement.schemeDeRham (pointSpec a) :=
  ClassicalPrestack.deRhamMap (chartToScheme Z a)

instance {Z : ClassicalPrestack k} (a : Z.obj) : (hoPullback (sliceToSpec a)).IsEquivalence :=
  isEquivalence_sheafPullback_chartToScheme Z a

omit [CharZero k] in
/-- Maps out of the ends of a morphism, over the spectra. -/
theorem sliceToSpec_comp {Z : ClassicalPrestack k} {a b : Z.obj} (m : a ⟶ b) :
    sliceToSpec b ≫ schemeDeRhamPrestackMap ((algSpec (CommRingCat.of k)).map (Z.p.map m).op) =
      ClassicalPrestack.deRhamMap (sliceAlong m) ≫ sliceToSpec a :=
  (deRhamMap_comp' (chartToScheme Z b) _).symm.trans ((congrArg ClassicalPrestack.deRhamMap
    (sliceAlong_comp_chartToScheme m).symm).trans (deRhamMap_comp' _ _))

/-- **Differences of classes are seen along equivalences.** -/
theorem exists_pointClassPullback_eq_sub {W W₁ W₂ V V₁ V₂ T : Prestack k}
    {L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})} (s : W ⟶ V) (s₁ : W₁ ⟶ V₁) (s₂ : W₂ ⟶ V₂)
    [(hoPullback s).IsEquivalence] [(hoPullback s₁).IsEquivalence] [(hoPullback s₂).IsEquivalence]
    {r₁ : W ⟶ W₁} {r₂ : W ⟶ W₂} {p₁ : V ⟶ V₁} {p₂ : V ⟶ V₂} (h₁ : s ≫ p₁ = r₁ ≫ s₁)
    (h₂ : s ≫ p₂ = r₂ ≫ s₂) (v : V ⟶ T) (t : unitSheaf T ⟶ (hoPullback (toPoint T)).obj L)
    {ω₁ : unitSheaf W₁ ⟶ (hoPullback (toPoint W₁)).obj L}
    {ω₂ : unitSheaf W₂ ⟶ (hoPullback (toPoint W₂)).obj L}
    (h : pointClassPullback (s ≫ v) t = pointClassPullback r₂ ω₂ - pointClassPullback r₁ ω₁) :
    ∃ ω₁ ω₂, pointClassPullback v t = pointClassPullback p₂ ω₂ - pointClassPullback p₁ ω₁ := by
  obtain ⟨ω₁, rfl⟩ := (bijective_pointClassPullback s₁).2 ω₁
  obtain ⟨ω₂, rfl⟩ := (bijective_pointClassPullback s₂).2 ω₂
  refine ⟨ω₁, ω₂, (bijective_pointClassPullback s).1 ?_⟩
  rw [pointClassPullback_sub, pointClassPullback_comp, pointClassPullback_comp,
    pointClassPullback_comp, h₁, h₂, h, pointClassPullback_comp, pointClassPullback_comp]

variable {X : ClassicalPrestack k}
  (G : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ X.toBasedCategory)
  (e : ∀ R : (ClassicalPrestack.base k).obj, {g : G.obj R ⟶ G.obj R // X.p.map g = 𝟙 _} ≃
    ((Scheme.schemePoints (CommRingCat.of k)).obj (gmSpec (CommRingCat.of k))).obj
      ((ClassicalPrestack.base k).p.obj R))
  (he : ∀ {R R' : (ClassicalPrestack.base k).obj} (m : R ⟶ R') (g : G.obj R ⟶ G.obj R)
    (hg : X.p.map g = 𝟙 _) (g' : G.obj R' ⟶ G.obj R') (hg' : X.p.map g' = 𝟙 _),
    G.map m ≫ g' = g ≫ G.map m →
      e R' ⟨g', hg'⟩ = ((Scheme.schemePoints (CommRingCat.of k)).obj
        (gmSpec (CommRingCat.of k))).map
          ((ClassicalPrestack.base k).p.map m) (e R ⟨g, hg⟩))
  (hG : ∀ (x : X.obj) (p : PrimeSpectrum (X.p.obj x)),
    ∃ (z : (ClassicalPrestack.base k).obj) (b : X.obj) (m : x ⟶ b), Nonempty (G.obj z ⟶ b) ∧
      (X.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))

include e he hG in
/-- **Transgression between two points.** -/
theorem exists_transgression_points {L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})}
    (iL : L ≅ (unitSheaf (point k))⟦(2 : ℤ)⟧)
    (c : unitSheaf X.deRham ⟶ (hoPullback (toPoint X.deRham)).obj L) (hc : c ≠ 0) :
    ∃ tG : unitSheaf (LanglandsStatement.schemeDeRham (gmSpec (CommRingCat.of k))) ⟶
        (hoPullback (toPoint (LanglandsStatement.schemeDeRham (gmSpec (CommRingCat.of k))))).obj
          ((unitSheaf (point k))⟦(1 : ℤ)⟧),
      tG ≠ 0 ∧ ∀ {Z : ClassicalPrestack k} (f : Z.toBasedCategory ⥤ᵇ X.toBasedCategory),
        pointClassPullback (ClassicalPrestack.deRhamMap f) c = 0 →
        ∀ {z₁ z₂ z : Z.obj} (m₁ : z₁ ⟶ z) (m₂ : z₂ ⟶ z)
          (φ₁ : Frame G X.toFinal (f.obj z₁)) (φ₂ : Frame G X.toFinal (f.obj z₂))
          (v : ((Scheme.schemePoints (CommRingCat.of k)).obj (gmSpec (CommRingCat.of k))).obj
            (Z.p.obj z)),
          ((Scheme.schemePoints (CommRingCat.of k)).obj (gmSpec (CommRingCat.of k))).map
              (eqToHom (f.w_obj z)) (frameTransition G e he (f.obj z)
                ((frames G X.toFinal).map (f.map m₁) φ₁)
                ((frames G X.toFinal).map (f.map m₂) φ₂)) = v →
          ∃ ω₁ ω₂, pointClassPullback (schemeDeRhamPrestackMap v) tG =
            pointClassPullback (schemeDeRhamPrestackMap
                ((algSpec (CommRingCat.of k)).map (Z.p.map m₂).op)) ω₂ -
              pointClassPullback (schemeDeRhamPrestackMap
                ((algSpec (CommRingCat.of k)).map (Z.p.map m₁).op)) ω₁ := by
  obtain ⟨tG, htG, key⟩ := exists_transgression G e he hG iL c hc
  refine ⟨tG, htG, fun {Z} f hf {z₁ z₂ z} m₁ m₂ φ₁ φ₂ v hv => ?_⟩
  let S (a : Z.obj) := elementsProj Z (coyoneda.obj (op a))
  let fr (a : Z.obj) (φ : Frame G X.toFinal (f.obj a)) (u : (sliceBase a).obj) :
      Frame G X.toFinal (((S a).comp f).obj u) := (frames G X.toFinal).map (f.map u.2) φ
  have hfr (a : Z.obj) (φ : Frame G X.toFinal (f.obj a)) {u u' : (sliceBase a).obj} (m : u ⟶ u') :
      (frames G X.toFinal).map (((S a).comp f).map m) (fr a φ u) = fr a φ u' := by
    refine (Functor.map_comp_apply (frames G X.toFinal) _ _ φ).symm.trans ?_
    refine congrArg (fun t => (frames G X.toFinal).map t φ) ?_
    exact (f.map_comp _ _).symm.trans (congrArg f.map m.2)
  let g (a : Z.obj) (φ : Frame G X.toFinal (f.obj a)) :=
    frameLift G ((S a).comp f) (fr a φ) (hfr a φ)
  have hres {a b : Z.obj} (m : a ⟶ b) (φ : Frame G X.toFinal (f.obj a)) :
      (g b ((frames G X.toFinal).map (f.map m) φ)).toFunctor =
        ((sliceAlong m).comp (g a φ)).toFunctor := by
    have h : fr b ((frames G X.toFinal).map (f.map m) φ) =
        fun u => fr a φ ((sliceAlong m).obj u) := funext fun u =>
      (Functor.map_comp_apply (frames G X.toFinal) _ _ φ).symm.trans
        (congrArg (fun t => (frames G X.toFinal).map t φ) (f.map_comp m u.2).symm)
    have key : ∀ (φ' : ∀ u, Frame G X.toFinal (((S b).comp f).obj u)) (hφ' : ∀ {u u'} (m : u ⟶ u'),
        (frames G X.toFinal).map (((S b).comp f).map m) (φ' u) = φ' u'),
        fr b ((frames G X.toFinal).map (f.map m) φ) = φ' →
          (g b ((frames G X.toFinal).map (f.map m) φ)).toFunctor =
            (frameLift G ((S b).comp f) φ' hφ').toFunctor := by
      rintro _ _ rfl
      rfl
    exact key _ (fun m' => hfr a φ ((sliceAlong m).map m')) h
  let ψ₁ := (frames G X.toFinal).map (f.map m₁) φ₁
  let ψ₂ := (frames G X.toFinal).map (f.map m₂) φ₂
  let q := pairLift G e he ((S z).comp f) (fr z ψ₁) (hfr z ψ₁) (fr z ψ₂) (hfr z ψ₂)
  obtain ⟨ω₁, ω₂, hω⟩ := key (ClassicalPrestack.deRhamMap f) hf
    (ClassicalPrestack.deRhamMap (g z₁ φ₁)) (ClassicalPrestack.deRhamMap (g z₂ φ₂))
    (ClassicalPrestack.deRhamMap (S z₁)) (ClassicalPrestack.deRhamMap (S z₂))
    (ClassicalPrestack.deRhamMap (sliceAlong m₁)) (ClassicalPrestack.deRhamMap (sliceAlong m₂))
    (ClassicalPrestack.deRhamMap q) rfl rfl rfl (deRhamMap_congr (f := q.comp (pairFst G))
      (g := (sliceAlong m₁).comp (g z₁ φ₁)) (hres m₁ φ₁))
    (deRhamMap_congr (f := q.comp (pairSnd G e he)) (g := (sliceAlong m₂).comp (g z₂ φ₂))
      ((pairLift_comp_pairSnd G e he _ _ _ _ _).trans (hres m₂ φ₂)))
  have hq : q.comp (pairElement G) = (chartToScheme Z z).comp
      (ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map v)) := by
    refine ext_of_valueAt fun u => ?_
    have h₁ : valueAt (q.comp (pairElement G)) u =
        ((Scheme.schemePoints (CommRingCat.of k)).obj (gmSpec (CommRingCat.of k))).map
          (eqToHom (f.w_obj u.1)) (frameTransition G e he (f.obj u.1) (fr z ψ₁ u) (fr z ψ₂ u)) :=
      rfl
    have h₂ : valueAt ((chartToScheme Z z).comp
        (ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map v))) u =
        ((Scheme.schemePoints (CommRingCat.of k)).obj (gmSpec (CommRingCat.of k))).map
          (Z.p.map u.2) v :=
      (valueAt_comp_ofFunctorMap _ _ u).trans (congrArg
        (((Scheme.schemePoints (CommRingCat.of k)).map v).app _) (valueAt_chartToScheme z u))
    exact h₁.trans ((map_frameTransition G e he f u.2 ψ₁ ψ₂).trans
      ((congrArg _ hv).trans h₂.symm))
  exact exists_pointClassPullback_eq_sub (sliceToSpec z) (sliceToSpec z₁) (sliceToSpec z₂)
    (sliceToSpec_comp m₁) (sliceToSpec_comp m₂) _ tG
    ((congrArg (fun F => pointClassPullback (ClassicalPrestack.deRhamMap F) tG) hq.symm).trans hω)

end LanglandsSpectral.FrameTorsor

namespace LanglandsStatement.StackLine

open LanglandsSpectral LanglandsSpectral.FrameTorsor

attribute [local instance] DivisionRing.toRatAlgebra preadditive_hoSheaves hasShift_hoSheaves

variable {k : Type u} [Field k] [CharZero k] {L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})}
  (c : unitSheaf (linePrestack k).deRham ⟶ (hoPullback (toPoint (linePrestack k).deRham)).obj L)

/-- **The class of a line on a prestack is not zero** if the logarithmic differential of the
transition between generators at two points is no sum of forms of the two points and an exact
one. -/
theorem lineClass_ne_zero_of_points [IsAlgClosed k] {Z : ClassicalPrestack k}
    (i : L ≅ (unitSheaf (point k))⟦(2 : ℤ)⟧) (hc : c ≠ 0) (M : StackLine Z) {z₁ z₂ z : Z.obj}
    [Algebra.Smooth k (Z.p.obj z₁)] [Algebra.Smooth k (Z.p.obj z₂)] [Algebra.Smooth k (Z.p.obj z)]
    [IsDomain (Z.p.obj z)] (d₁ : CoordinateSystem k (Z.p.obj z₁) (Fin 1))
    (d₂ : CoordinateSystem k (Z.p.obj z₂) (Fin 1)) (d : CoordinateSystem k (Z.p.obj z) (Fin 1))
    (m₁ : z₁ ⟶ z) (m₂ : z₂ ⟶ z) {e₁ : M.module z₁} {e₂ : M.module z₂}
    (h₁ : Submodule.span (Z.p.obj z₁) {e₁} = ⊤) (h₂ : Submodule.span (Z.p.obj z₂) {e₂} = ⊤)
    (v : (Z.p.obj z)ˣ) (hv : M.map m₂ e₂ = (v : Z.p.obj z) • M.map m₁ e₁)
    (hne : letI := (Z.p.map m₁).hom.toRingHom.toAlgebra
      letI := (Z.p.map m₂).hom.toRingHom.toAlgebra
      ∀ (η₁ : Ω[Z.p.obj z₁⁄k]) (η₂ : Ω[Z.p.obj z₂⁄k]) (q : Z.p.obj z),
        (↑v⁻¹ : Z.p.obj z) • D k (Z.p.obj z) v ≠
          KaehlerDifferential.map k k (Z.p.obj z₁) (Z.p.obj z) η₁ +
            KaehlerDifferential.map k k (Z.p.obj z₂) (Z.p.obj z) η₂ + D k (Z.p.obj z) q) :
    M.lineClass c ≠ 0 := by
  intro h0
  obtain ⟨tG, htG, key⟩ := exists_transgression_points (freeLine (CommRingCat.of k))
    (autFreeLineEquiv (k := CommRingCat.of k)) (autFreeLineEquiv_natural (k := CommRingCat.of k))
    (exists_smooth_reach_freeLine (k := CommRingCat.of k)) i c hc
  let G := freeLine (CommRingCat.of k)
  have hm {a : Z.obj} (m : a ⟶ z) {e : M.module a} (h : Submodule.span (Z.p.obj a) {e} = ⊤) :
      (frames G (linePrestack k).toFinal).map (M.toLines.map m)
          (frameOfMap G (M.toLines.w_obj a) (generatorHom h) rfl) =
        frameOfMap G (M.toLines.w_obj z) (generatorHom (M.span_map_eq_top h m)) rfl :=
    frames_map_frameOfMap G _ _ _ _ _ _ _ (Z.p.map m)
      ((Category.id_comp _).trans (Category.comp_id _)).symm (map_comp_generatorHom h m)
  obtain ⟨ω₁, ω₂, hω⟩ := key M.toLines h0 m₁ m₂
    (frameOfMap G (M.toLines.w_obj z₁) (generatorHom h₁) rfl)
    (frameOfMap G (M.toLines.w_obj z₂) (generatorHom h₂) rfl)
    ((gmPointsEquiv (k := CommRingCat.of k) (Z.p.obj z)).symm v) (by
      rw [hm m₁ h₁, hm m₂ h₂]
      refine (frameTransition_frameOfMap G _ _ _ _ _ _ _ (LinePoint.unitHom _ v)
        (unitHom_comp_generatorHom _ _ v hv)).trans ?_
      exact congrArg (gmPointsEquiv (k := CommRingCat.of k) _).symm
        (LinePoint.unitEquiv_unitHom (Z.p.obj z) v))
  let _ := (Z.p.map m₁).hom.toRingHom.toAlgebra
  let _ := (Z.p.map m₂).hom.toRingHom.toAlgebra
  have : IsScalarTower k (Z.p.obj z₁) (Z.p.obj z) :=
    .of_algebraMap_eq fun r => ((Z.p.map m₁).hom.commutes r).symm
  have : IsScalarTower k (Z.p.obj z₂) (Z.p.obj z) :=
    .of_algebraMap_eq fun r => ((Z.p.map m₂).hom.commutes r).symm
  obtain ⟨η₁, η₂, q, hq⟩ := exists_dlog_eq_add d₁ d₂ d v htG hω
  exact hne η₁ η₂ q hq

end LanglandsStatement.StackLine

end
