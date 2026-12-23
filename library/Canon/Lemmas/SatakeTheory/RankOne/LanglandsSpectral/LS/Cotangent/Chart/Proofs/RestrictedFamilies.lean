import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.RestrictTriangle
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Cotangent.Chart.InverseTorsors
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Cotangent.Chart.Proofs.FamilySpaces

/-!
# Families of bundles with connection on the opens of a curve with a given point

A point of local systems on a curve `X` with a class of paths from its sections to the torsors of a
bundle with connection `A` gives on each curve `U` over `X` maps from the bundles on `U` to local
systems that send the inverse image of `A` to the restriction of the point, with the restricted
class there.  For a map `U' ⟶ U` over `X` two such maps commute up to a homotopy over the base that
is constant at the inverse image of `A`, once the restriction of bundles is changed at that one
object to take it to the inverse image of `A`.

## Main definitions

* `LanglandsSpectral.restrictAlong`: the torsors of inverse images of bundles.
* `LanglandsSpectral.restrictAtObject`: the torsors of the inverse image of a bundle.
* `LanglandsSpectral.IsChartFamily`: maps with the restricted point and class.

## Main results

* `LanglandsSpectral.exists_changed_functor`
* `LanglandsSpectral.exists_isChartFamily`, `LanglandsSpectral.exists_restriction_chartFamily`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry ClassicalLanglands DerivedGeometry SatakeTheory.RankOne.DerivedGeometry
  InfinityCat
open InfinityCat.mappingFibration LanglandsStatement SatakeTheory.RankOne.LanglandsStatement
open InfinityCat.LeftLocalization SSet.ArrowRetraction
open HigherCat (hoMap hoVertex edgeHom)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

section

variable {C D E : Type*} [Category C] [Category D] [Category E]

/-- A functor over a category changed at one object along an isomorphism over an equality. -/
theorem exists_changed_functor (F : C ⥤ D) (r : D ⥤ E) (c₀ : C) {d₀ : D} (n : F.obj c₀ ≅ d₀)
    (hn : r.obj (F.obj c₀) = r.obj d₀) (hn' : r.map n.hom = eqToHom hn) :
    ∃ (L : C ⥤ D) (θ : F ≅ L) (hL : L.obj c₀ = d₀),
      θ.hom.app c₀ = n.hom ≫ eqToHom hL.symm ∧ L ⋙ r = F ⋙ r ∧
        ∀ c, ∃ h, r.map (θ.hom.app c) = eqToHom h := by
  classical
  let s : ∀ c, Σ d : D, F.obj c ≅ d := fun c =>
    if h : c = c₀ then ⟨d₀, eqToIso (congrArg F.obj h) ≪≫ n⟩ else ⟨F.obj c, Iso.refl _⟩
  have hs : s c₀ = ⟨d₀, n⟩ := by
    simp only [s, dif_pos rfl, eqToIso_refl, Iso.refl_trans]
  have key : ∀ {x : Σ d : D, F.obj c₀ ≅ d} (hx : x = ⟨d₀, n⟩),
      x.2.hom = n.hom ≫ eqToHom (congrArg Sigma.fst hx).symm := by
    rintro x rfl
    exact (Category.comp_id _).symm
  have hover : ∀ c, ∃ h, r.map (s c).2.hom = eqToHom h := fun c => by
    by_cases h : c = c₀
    · subst h
      refine ⟨hn.trans (congrArg r.obj (congrArg Sigma.fst hs)).symm, ?_⟩
      rw [key hs, r.map_comp, hn', eqToHom_map, eqToHom_trans]
    · have e : s c = ⟨F.obj c, Iso.refl _⟩ := dif_neg h
      rw [e]
      exact ⟨rfl, r.map_id _⟩
  refine ⟨F.copyObj (fun c => (s c).1) fun c => (s c).2,
    F.isoCopyObj (fun c => (s c).1) fun c => (s c).2, congrArg Sigma.fst hs, key hs, ?_, hover⟩
  refine CategoryTheory.Functor.ext (fun c => (hover c).choose.symm) fun c c' f => ?_
  obtain ⟨h, e⟩ := hover c
  obtain ⟨h', e'⟩ := hover c'
  have ei : r.map (s c).2.inv = eqToHom h.symm := by
    rw [← cancel_epi (r.map (s c).2.hom), ← r.map_comp, Iso.hom_inv_id, r.map_id, e, eqToHom_trans,
      eqToHom_refl]
  change r.map ((s c).2.inv ≫ F.map f ≫ (s c').2.hom) = _
  rw [r.map_comp, r.map_comp]
  exact congrArg₂ (· ≫ ·) ei (congrArg (_ ≫ ·) e')

/-- The components at equal objects are equal. -/
theorem app_heq_of_eq {F G : C ⥤ D} (η : F ⟶ G) {a b : C} (h : a = b) :
    HEq (η.app a) (η.app b) := by
  subst h
  rfl

/-- Composing with the image of an equality changes nothing up to the equality. -/
theorem comp_map_eqToHom_heq {G : D ⥤ E} {a b : D} (h : a = b) {x : E} (f : x ⟶ G.obj a) :
    HEq (f ≫ G.map (eqToHom h)) f := by
  subst h
  simp

/-- An identity is a composite of opposite equalities. -/
theorem id_eq_eqToHom_comp {a b : C} (h : a = b) (h' : b = a) :
    𝟙 a = eqToHom h ≫ eqToHom h' := by
  subst h
  simp

/-- Images of equalities in one variable are equalities. -/
theorem map_eqToHom_id (G : C × D ⥤ E) {a b : C} (h : a = b) (v : D) :
    G.map ((eqToHom h, 𝟙 v) : (a, v) ⟶ (b, v)) = eqToHom (congrArg (fun c => G.obj (c, v)) h) := by
  subst h
  exact G.map_id _

/-- A product with a functor in the second variable is a composite. -/
theorem id_prod_comp_prod_id {V W : Type*} [Category V] [Category W] (F : C ⥤ D) (G : V ⥤ W)
    (K : D × W ⥤ E) : (𝟭 C).prod G ⋙ F.prod (𝟭 W) ⋙ K = F.prod G ⋙ K :=
  rfl

/-- Functors in separate variables commute. -/
theorem prod_id_comp_comm {V W : Type*} [Category V] [Category W] (F : C ⥤ D) (G : V ⥤ W)
    (K : D × W ⥤ E) :
    F.prod (𝟭 V) ⋙ (𝟭 D).prod G ⋙ K = (𝟭 C).prod G ⋙ F.prod (𝟭 W) ⋙ K :=
  rfl

/-- A transformation in one variable, whiskered, at a pair. -/
theorem whiskerRight_prod_id_app {V : Type*} [Category V] {F F' : C ⥤ D} (η : F ⟶ F')
    (G : D × V ⥤ E) (c : C) (v : V) :
    (Functor.whiskerRight (NatTrans.prod η (𝟙 (𝟭 V))) G).app (c, v) =
      G.map ((η.app c, 𝟙 v) : (F.obj c, v) ⟶ (F'.obj c, v)) :=
  rfl

end

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X U U' : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [IsSeparated U.hom] [IsSeparated U'.hom] [SmoothOfRelativeDimension 1 X.hom]
  [SmoothOfRelativeDimension 1 U.hom] [SmoothOfRelativeDimension 1 U'.hom]
  (A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))) (i : U ⟶ X)

/-- The algebra of a bundle, as a family over the point. -/
abbrev pointAlgebra : OnePoint.{u} ⥤ CommAlgCat.{u} k :=
  (Functor.const OnePoint.{u}).obj A.toBunPoint.algebra

/-- The algebras of all bundles. -/
abbrev bundleAlgebras (U : Over (Spec (CommRingCat.of k))) [IsSeparated U.hom]
    [SmoothOfRelativeDimension 1 U.hom] (H : Type u) [CommRing H] [HopfAlgebra k H] :
    LocalSystemPoint U ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) ⥤
      CommAlgCat.{u} k :=
  LocalSystemPoint.toAlgebra U _

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] in
/-- An object of bundles over the algebra of `A` lies over its constant family. -/
theorem atObject_bundleAlgebras {B : LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k)))}
    (hB : B.toBunPoint.algebra = A.toBunPoint.algebra) :
    atObject B ⋙ bundleAlgebras U H = pointAlgebra A :=
  CategoryTheory.Functor.ext (fun _ => hB) fun _ _ _ => by
    simp only [Functor.comp_map, Functor.const_obj_map]
    exact ((bundleAlgebras U H).map_id B).trans ((id_eq_eqToHom_comp hB hB.symm).trans
      (congrArg (eqToHom hB ≫ ·) (Category.id_comp _).symm))

/-- The torsors of `A` at the classical points of `U`. -/
abbrev imageTorsors : OnePoint.{u} × ReductionPoint U ⥤ LocallyTrivialTorsor k H :=
  (atObject A).prod (ReductionPoint.map i) ⋙ connectionTorsors k H X

/-- The torsors of the inverse image of `A`. -/
abbrev inverseTorsors : OnePoint.{u} × ReductionPoint U ⥤ LocallyTrivialTorsor k H :=
  (atObject (LocalSystemPoint.restrictObj i A)).prod (𝟭 _) ⋙ connectionTorsors k H U

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] in
/-- The hypothesis on the maps of inverse images. -/
theorem isInverseImage_restrictMap (B : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))) :
    IsInverseImage i B.connection (LocalSystemPoint.restrictConnection i B)
      (LocalSystemPoint.restrictMap i B) :=
  LocalSystemPoint.restrictMap_commutes i B

/-- **The torsors of inverse images of bundles.** -/
def restrictAlong :
    (𝟭 _).prod (ReductionPoint.map i) ⋙ connectionTorsors k H X ⟶
      (LocalSystemPoint.restrict U X i ((Spec (.of H)).asOver (Spec (.of k)))).prod (𝟭 _) ⋙
        connectionTorsors k H U where
  app z := (inverseTorsorApp z.1.connection (LocalSystemPoint.restrictConnection i z.1)
    (LocalSystemPoint.restrictMap i z.1) z.2).hom
  naturality z z' f :=
    inverseTorsorApp_natural (isInverseImage_restrictMap i z.1) (x := z.2) (y := z'.2)
      f.1.toBunHom.map f.1 ((LocalSystemPoint.restrict U X i _).map f.1) rfl rfl
      (LocalSystemPoint.restrictBunHom_hom i f.1) f.2

/-- The torsors of inverse images lie over the values. -/
theorem restrict_connectionTorsors_forget :
    ((LocalSystemPoint.restrict U X i ((Spec (.of H)).asOver (Spec (.of k)))).prod (𝟭 _) ⋙
        connectionTorsors k H U) ⋙ LocallyTrivialTorsor.forget k H =
      familyValues (bundleAlgebras X H) (ReductionPoint.forget U) :=
  rfl

/-- They are the identity of algebras. -/
theorem isOverId_restrictAlong
    (hG : ((𝟭 _).prod (ReductionPoint.map i) ⋙ connectionTorsors k H X) ⋙
        LocallyTrivialTorsor.forget k H =
      familyValues (bundleAlgebras X H) (ReductionPoint.forget U))
    (hT : ((LocalSystemPoint.restrict U X i _).prod (𝟭 _) ⋙ connectionTorsors k H U) ⋙
        LocallyTrivialTorsor.forget k H =
      familyValues (bundleAlgebras X H) (ReductionPoint.forget U)) :
    TorsorValues.IsOverId hG hT (restrictAlong i) :=
  fun _ => rfl

/-- The torsors of `A` at the points, moved along the restriction. -/
theorem atObject_restrictAlong :
    (atObject A).prod (𝟭 _) ⋙ (LocalSystemPoint.restrict U X i _).prod (𝟭 _) ⋙
        connectionTorsors k H U = inverseTorsors A i :=
  congrArg (fun E : OnePoint.{u} ⥤ _ => E.prod (𝟭 _) ⋙ connectionTorsors k H U)
    (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
      ((LocalSystemPoint.restrict U X i _).map_id A).trans ((id_eq_eqToHom_comp rfl rfl).trans
        (congrArg (_ ≫ ·) (Category.id_comp _).symm)) :
        atObject A ⋙ LocalSystemPoint.restrict U X i _ =
          atObject (LocalSystemPoint.restrictObj i A))

/-- **The torsors of the inverse image of a bundle.** -/
def restrictAtObject : imageTorsors A i ⟶ inverseTorsors A i :=
  Functor.whiskerLeft ((atObject A).prod (𝟭 _)) (restrictAlong i) ≫
    eqToHom (atObject_restrictAlong A i)

/-- At a point it is the isomorphism of inverse images. -/
theorem restrictAtObject_app (z : OnePoint.{u} × ReductionPoint U) :
    (restrictAtObject A i).app z = (inverseTorsorApp A.connection
      (LocalSystemPoint.restrictConnection i A) (LocalSystemPoint.restrictMap i A) z.2).hom := by
  refine (NatTrans.comp_app _ _ z).trans ((congrArg (_ ≫ ·) (eqToHom_app _ z)).trans ?_)
  exact Category.comp_id _

omit [IsSeparated U.hom] [SmoothOfRelativeDimension 1 U.hom] in
/-- They lie over the values. -/
theorem imageTorsors_forget :
    imageTorsors A i ⋙ LocallyTrivialTorsor.forget k H =
      familyValues (pointAlgebra A) (ReductionPoint.forget U) :=
  rfl

/-- They lie over the values. -/
theorem inverseTorsors_forget :
    inverseTorsors A i ⋙ LocallyTrivialTorsor.forget k H =
      familyValues (pointAlgebra A) (ReductionPoint.forget U) :=
  rfl

/-- It is the identity of algebras. -/
theorem isOverId_restrictAtObject :
    TorsorValues.IsOverId (imageTorsors_forget A i) (inverseTorsors_forget A i)
      (restrictAtObject A i) :=
  fun z => congrArg (LocallyTrivialTorsor.forget k H).map (restrictAtObject_app A i z)

omit [IsAlgClosed k] [CharZero k] [IsSeparated U.hom] [SmoothOfRelativeDimension 1 U.hom]
    [IsSeparated U'.hom] [SmoothOfRelativeDimension 1 U'.hom] [Algebra.FiniteType k H] in
/-- Restriction to a smaller curve restricts the points. -/
theorem restrictValues_point {BG : Prestack k}
    {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj} (j : U' ⟶ U)
    {r : OnePoint.{u} ⥤ CommAlgCat.{u} k}
    (G : OnePoint.{u} × ReductionPoint U ⥤ LocallyTrivialTorsor k H)
    {h : G ⋙ LocallyTrivialTorsor.forget k H = familyValues r (ReductionPoint.forget U)}
    {G' : OnePoint.{u} × ReductionPoint U' ⥤ LocallyTrivialTorsor k H}
    (e : (𝟭 OnePoint.{u}).prod (ReductionPoint.map j) ⋙ G = G')
    {h' : G' ⋙ LocallyTrivialTorsor.forget k H = familyValues r (ReductionPoint.forget U')} :
    (restrictValues BG r j).app _ (TorsorValues.point ψ G h) = TorsorValues.point ψ G' h' := by
  subst e
  exact TorsorValues.precomp_point ψ _ rfl G h h'

variable (BG : Prestack k) (ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj)
  (ρX : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left)
  (hρX : ρX ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _))
  (σ : (FamilySpace X BG (pointAlgebra A)) _⦋0⦌)
  (cX : hoVertex ((sectionsAt X BG _ ρX hρX).app _ σ) ⟶
    hoVertex (TorsorValues.point ψ ((atObject A).prod (𝟭 _) ⋙ connectionTorsors k H X)
      (rfl : _ = familyValues (pointAlgebra A) (ReductionPoint.forget X))))
  (ρ : arrowTriples (schemeDeRham U).obj.hom (𝟙 _) ⟶ (schemeDeRham U).obj.left)
  (hρ : ρ ≫ (schemeDeRham U).obj.hom = arrowTriples.hom (schemeDeRham U).obj.hom (𝟙 _))

omit [IsSeparated U.hom] [SmoothOfRelativeDimension 1 U.hom] in
/-- The torsors of `A` at the classical points of `U` are the restricted ones. -/
theorem point_imageTorsors :
    TorsorValues.point ψ (imageTorsors A i) (imageTorsors_forget A i) =
      (restrictValues BG (pointAlgebra A) i).app _ (TorsorValues.point ψ
        ((atObject A).prod (𝟭 _) ⋙ connectionTorsors k H X)
        (rfl : _ = familyValues (pointAlgebra A) (ReductionPoint.forget X))) :=
  (restrictValues_point i _ (id_prod_comp_prod_id _ _ _)).symm

/-- A map from the bundles on a curve over `X` to local systems takes the inverse image of `A` to
the restriction of the point, with the restricted class. -/
def IsChartFamily (g : (FamilySpace U BG (bundleAlgebras U H)) _⦋0⦌) : Prop :=
  (indexFamilies U BG (atObject (LocalSystemPoint.restrictObj i A))
      (atObject_bundleAlgebras A rfl)).app _ g = (restrictFamilies BG _ i).app _ σ ∧
    ∃ d : hoVertex ((sectionsAt U BG _ ρ hρ).app _ g) ⟶
        hoVertex (TorsorValues.point ψ (connectionTorsors k H U) connectionTorsors_forget),
      ∀ a : hoVertex ((sectionsAt U BG _ ρ hρ).app _ ((restrictFamilies BG _ i).app _ σ)) ⟶
          hoVertex (TorsorValues.point ψ (imageTorsors A i) (imageTorsors_forget A i)),
        HEq a ((hoMap (restrictValues BG _ i)).map cX) →
          HEq ((hoMap (indexValues U BG (atObject (LocalSystemPoint.restrictObj i A))
              (atObject_bundleAlgebras A rfl))).map d)
            (a ≫ arrowClassOf ψ (isOverId_restrictAtObject A i))

variable {A i BG ψ ρX hρX σ cX ρ hρ}
  (hρρ : ρ ≫ (chartDeRhamMap i).left =
    arrowTriplesMap (chartDeRhamMap i).left (Over.w (chartDeRhamMap i)) (𝟙 _) ≫ ρX)
  (hρc : constTriple (schemeDeRham U).obj.hom (𝟙 _) ≫ ρ =
    pullback.fst (schemeDeRham U).obj.hom (𝟙 _))

include hρρ hρc in
/-- **There are such maps.** -/
theorem exists_isChartFamily : ∃ g, IsChartFamily A i BG ψ ρX hρX σ cX ρ hρ g := by
  have := SmoothOfRelativeDimension.smooth 1 U.hom
  have e₀ := square_app_vertex
    (restrictFamilies_sectionsAt BG (pointAlgebra A) ρX hρX i hρρ (hρ' := hρ)) σ
  have e₁ := point_imageTorsors A i BG ψ
  obtain ⟨a₀, ha₀⟩ := exists_heq_hom (congrArg hoVertex e₀) (congrArg hoVertex e₁)
    ((hoMap (restrictValues BG _ i)).map cX)
  obtain ⟨g, hg, d, hd⟩ := exists_family_over_point BG (bundleAlgebras U H) ρ hρ ψ hρc
    (connectionTorsors_forget (X := U) (H := H))
    (atObject_bundleAlgebras A (B := LocalSystemPoint.restrictObj i A) rfl)
    (inverseTorsors_forget A i) ((restrictFamilies BG _ i).app _ σ)
    (a₀ ≫ arrowClassOf ψ (isOverId_restrictAtObject A i))
  refine ⟨g, hg, d, fun a ha => ?_⟩
  obtain rfl : a = a₀ := eq_of_heq (ha.trans ha₀.symm)
  exact hd

variable (j : U' ⟶ U)
  {ρ' : arrowTriples (schemeDeRham U').obj.hom (𝟙 _) ⟶ (schemeDeRham U').obj.left}
  {hρ' : ρ' ≫ (schemeDeRham U').obj.hom = arrowTriples.hom (schemeDeRham U').obj.hom (𝟙 _)}
  (hρρ' : ρ' ≫ (chartDeRhamMap j).left =
    arrowTriplesMap (chartDeRhamMap j).left (Over.w (chartDeRhamMap j)) (𝟙 _) ≫ ρ)
  (hρρX : ρ' ≫ (chartDeRhamMap (j ≫ i)).left =
    arrowTriplesMap (chartDeRhamMap (j ≫ i)).left (Over.w (chartDeRhamMap (j ≫ i))) (𝟙 _) ≫ ρX)
  (hρc' : constTriple (schemeDeRham U').obj.hom (𝟙 _) ≫ ρ' =
    pullback.fst (schemeDeRham U').obj.hom (𝟙 _))

/-- The torsors of inverse images along a composite, at a point. -/
theorem inverseTorsorApp_trans_heq {L : LocalSystemPoint U ((Spec (.of H)).asOver
      (Spec (.of k))) ⥤ LocalSystemPoint U' ((Spec (.of H)).asOver (Spec (.of k)))}
    (θ : LocalSystemPoint.restrict U' U j _ ≅ L)
    (hL : L.obj (LocalSystemPoint.restrictObj i A) = LocalSystemPoint.restrictObj (j ≫ i) A)
    (hθ : θ.hom.app (LocalSystemPoint.restrictObj i A) =
      (restrictTransIso j i A).hom ≫ eqToHom hL.symm) (v : ReductionPoint U') :
    HEq ((inverseTorsorApp A.connection (LocalSystemPoint.restrictConnection i A)
          (LocalSystemPoint.restrictMap i A) ((ReductionPoint.map j).obj v)).hom ≫
        (restrictAlong j).app (LocalSystemPoint.restrictObj i A, v) ≫
          (connectionTorsors k H U').map ((θ.hom.app (LocalSystemPoint.restrictObj i A), 𝟙 v) :
            (LocalSystemPoint.restrictObj j (LocalSystemPoint.restrictObj i A), v) ⟶ (_, v)))
      (inverseTorsorApp A.connection (LocalSystemPoint.restrictConnection (j ≫ i) A)
        (LocalSystemPoint.restrictMap (j ≫ i) A) v).hom := by
  have h₁ := inverseTorsorApp_comp (isInverseImage_restrictMap i A)
    (s := LocalSystemPoint.restrictMap j (LocalSystemPoint.restrictObj i A))
    (E := LocalSystemPoint.restrictConnection j (LocalSystemPoint.restrictObj i A))
    (q := restrictTransMap j i A) (restrictTransMap_commutes j i A) rfl rfl v
  have h₂ : (inverseTorsorApp A.connection (LocalSystemPoint.restrictConnection (j ≫ i) A)
      (LocalSystemPoint.restrictMap (j ≫ i) A) v).hom =
      (inverseTorsorApp A.connection
        (LocalSystemPoint.restrictConnection j (LocalSystemPoint.restrictObj i A))
        (restrictTransMap j i A) v).hom ≫ (connectionTorsors k H U').map
          (((restrictTransIso j i A).hom, 𝟙 v) :
            (LocalSystemPoint.restrictObj j (LocalSystemPoint.restrictObj i A), v) ⟶
              (LocalSystemPoint.restrictObj (j ≫ i) A, v)) := by
    refine Eq.trans ?_ (inverseTorsorApp_natural
      (C' := A.connection) (D' := LocalSystemPoint.restrictConnection (j ≫ i) A)
      (t' := LocalSystemPoint.restrictMap (j ≫ i) A) (restrictTransMap_commutes j i A)
      (𝟙 _) (𝟙 A) (restrictTransIso j i A).hom rfl rfl
      ((restrictTransHom_hom j i A).trans (Category.comp_id _).symm) (𝟙 v))
    refine ((congrArg (· ≫ _) ?_).trans (Category.id_comp _)).symm
    rw [CategoryTheory.Functor.map_id]
    exact (connectionTorsors k H X).map_id _
  have he : (((restrictTransIso j i A).hom ≫ eqToHom hL.symm, 𝟙 v) :
      (LocalSystemPoint.restrictObj j (LocalSystemPoint.restrictObj i A), v) ⟶
        (L.obj (LocalSystemPoint.restrictObj i A), v)) =
      (((restrictTransIso j i A).hom, 𝟙 v) :
        (LocalSystemPoint.restrictObj j (LocalSystemPoint.restrictObj i A), v) ⟶
          (LocalSystemPoint.restrictObj (j ≫ i) A, v)) ≫
        eqToHom (congrArg (fun B => (B, v)) hL.symm) := by
    refine Prod.ext ?_ ?_
    · exact (congrArg ((restrictTransIso j i A).hom ≫ ·) (eqToHom_fst _)).symm
    · exact ((congrArg (𝟙 v ≫ ·) (eqToHom_snd _)).trans (Category.comp_id _)).symm
  have hm := (congrArg (connectionTorsors k H U').map
    ((congrArg (fun z => ((z, 𝟙 v) : (LocalSystemPoint.restrictObj j
      (LocalSystemPoint.restrictObj i A), v) ⟶ (L.obj (LocalSystemPoint.restrictObj i A), v))) hθ
        ).trans he)).trans ((connectionTorsors k H U').map_comp _ _)
  refine (heq_of_eq ((congrArg (fun z => _ ≫ _ ≫ z) hm).trans
    ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm))).trans
      ((comp_map_eqToHom_heq _ _).trans ?_)
  refine (heq_of_eq (Category.assoc _ _ _).symm).trans (HEq.trans ?_ (heq_of_eq h₂.symm))
  exact heq_comp (congrArg (fun y => (connectionTorsors k H X).obj (A, y))
    (Functor.congr_obj (ReductionPoint.map_comp j i) v).symm) rfl rfl h₁ HEq.rfl

omit [IsAlgClosed k] [CharZero k] [IsSeparated X.hom] [IsSeparated U.hom] [IsSeparated U'.hom]
    [SmoothOfRelativeDimension 1 X.hom] [SmoothOfRelativeDimension 1 U.hom]
    [SmoothOfRelativeDimension 1 U'.hom] in
/-- Restrictions of families along composable maps of curves compose. -/
theorem restrictFamilies_restrictFamilies (r : OnePoint.{u} ⥤ CommAlgCat.{u} k)
    (y : (FamilySpace X BG r) _⦋0⦌) :
    (restrictFamilies BG r j).app _ ((restrictFamilies BG r i).app _ y) =
      (restrictFamilies BG r (j ≫ i)).app _ y := by
  have e : (mappingFibration.precomp (chartDeRhamMap i) BG.obj).left ≫
      (mappingFibration.precomp (chartDeRhamMap j) BG.obj).left =
      (mappingFibration.precomp (chartDeRhamMap (j ≫ i)) BG.obj).left := by
    rw [chartDeRhamMap_comp, mappingFibration.precomp_comp']
    rfl
  exact Subtype.ext ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) e))

omit [IsAlgClosed k] [CharZero k] [IsSeparated X.hom] [IsSeparated U.hom] [IsSeparated U'.hom]
    [SmoothOfRelativeDimension 1 X.hom] [SmoothOfRelativeDimension 1 U.hom]
    [SmoothOfRelativeDimension 1 U'.hom] in
/-- Restrictions of values along composable maps of curves compose. -/
theorem restrictValues_restrictValues (r : OnePoint.{u} ⥤ CommAlgCat.{u} k) :
    restrictValues BG r i ≫ restrictValues BG r j = restrictValues BG r (j ≫ i) :=
  have key : ∀ {A B C D : Type (u + 1)} [Category.{u} A] [Category.{u} B] [Category.{u} C]
      [Category.{u} D] (P : B ⥤ C) (Q : C ⥤ D), nerveMap ((𝟭 A).prod P) ≫ nerveMap ((𝟭 A).prod Q) =
        nerveMap ((𝟭 A).prod (P ⋙ Q)) := fun _ _ => rfl
  (precomp_comp _ _ _ _ _).trans (precomp_congr ((key _ _).trans (congrArg (fun F =>
    nerveMap ((𝟭 OnePoint.{u}).prod F)) (ReductionPoint.map_comp _ _).symm)) _ _)

section

variable {L : LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k))) ⥤
    LocalSystemPoint U' ((Spec (.of H)).asOver (Spec (.of k)))}
  (θ : LocalSystemPoint.restrict U' U j _ ≅ L)

/-- The torsors of inverse images, changed along the isomorphism of the restrictions. -/
abbrev changedAlong :
    (𝟭 _).prod (ReductionPoint.map j) ⋙ connectionTorsors k H U ⟶
      L.prod (𝟭 _) ⋙ connectionTorsors k H U' :=
  restrictAlong j ≫ Functor.whiskerRight (NatTrans.prod θ.hom (𝟙 (𝟭 (ReductionPoint U'))))
    (connectionTorsors k H U')

/-- Values at equalities of algebras are equalities. -/
theorem forget_map_connectionTorsors_map
    {B B' : LocalSystemPoint U' ((Spec (.of H)).asOver (Spec (.of k)))} (w : B ⟶ B')
    {h : B.toBunPoint.algebra = B'.toBunPoint.algebra}
    (hw : (bundleAlgebras U' H).map w = eqToHom h) (v : ReductionPoint U') :
    ∃ e, (LocallyTrivialTorsor.forget k H).map
      ((connectionTorsors k H U').map ((w, 𝟙 v) : (B, v) ⟶ (B', v))) = eqToHom e :=
  ⟨_, (congrArg (fun z => (MonoidalCategory.tensor (CommAlgCat.{u} k)).map
    ((z, (ReductionPoint.forget U').map (𝟙 v)) :
      (B.toBunPoint.algebra, (ReductionPoint.forget U').obj v) ⟶ (B'.toBunPoint.algebra, _))) hw
        ).trans ((congrArg (fun z => (MonoidalCategory.tensor (CommAlgCat.{u} k)).map
          ((eqToHom h, z) : (B.toBunPoint.algebra, (ReductionPoint.forget U').obj v) ⟶ _))
            ((ReductionPoint.forget U').map_id v)).trans (map_eqToHom_id _ h _))⟩

/-- They are the identity of algebras. -/
theorem isOverId_changedAlong
    (hθ : ∀ B, ∃ h, (bundleAlgebras U' H).map (θ.hom.app B) = eqToHom h)
    (hG : ((𝟭 _).prod (ReductionPoint.map j) ⋙ connectionTorsors k H U) ⋙
        LocallyTrivialTorsor.forget k H =
      familyValues (bundleAlgebras U H) (ReductionPoint.forget U'))
    (hT : (L.prod (𝟭 _) ⋙ connectionTorsors k H U') ⋙ LocallyTrivialTorsor.forget k H =
      familyValues (bundleAlgebras U H) (ReductionPoint.forget U')) :
    TorsorValues.IsOverId hG hT (changedAlong j θ) :=
  (isOverId_restrictAlong j hG (restrict_connectionTorsors_forget j)).comp fun z => by
    obtain ⟨h, hh⟩ := hθ z.1
    obtain ⟨e, he⟩ := forget_map_connectionTorsors_map (θ.hom.app z.1) hh z.2
    exact he

/-- At the inverse image of `A` they are those of the composite. -/
theorem changedAlong_app_heq
    (hL : L.obj (LocalSystemPoint.restrictObj i A) = LocalSystemPoint.restrictObj (j ≫ i) A)
    (hθ : θ.hom.app (LocalSystemPoint.restrictObj i A) =
      (restrictTransIso j i A).hom ≫ eqToHom hL.symm) (z : OnePoint.{u} × ReductionPoint U') :
    HEq ((restrictAtObject A i).app (z.1, (ReductionPoint.map j).obj z.2) ≫
        (restrictAlong j).app (LocalSystemPoint.restrictObj i A, z.2) ≫
          (Functor.whiskerRight (NatTrans.prod θ.hom (𝟙 (𝟭 (ReductionPoint U'))))
            (connectionTorsors k H U')).app (LocalSystemPoint.restrictObj i A, z.2))
      ((restrictAtObject A (j ≫ i)).app z) := by
  rw [restrictAtObject_app, restrictAtObject_app, whiskerRight_prod_id_app]
  exact inverseTorsorApp_trans_heq j θ hL hθ z.2

/-- The class at the inverse image of `A` of the changed torsors. -/
theorem heq_class_changedAlong
    (hL : L.obj (LocalSystemPoint.restrictObj i A) = LocalSystemPoint.restrictObj (j ≫ i) A)
    (hθ : θ.hom.app (LocalSystemPoint.restrictObj i A) =
      (restrictTransIso j i A).hom ≫ eqToHom hL.symm)
    (hbL : atObject (LocalSystemPoint.restrictObj i A) ⋙ L =
      atObject (LocalSystemPoint.restrictObj (j ≫ i) A))
    {hG : ((atObject (LocalSystemPoint.restrictObj i A)).prod (𝟭 _) ⋙
        (𝟭 _).prod (ReductionPoint.map j) ⋙ connectionTorsors k H U) ⋙
          LocallyTrivialTorsor.forget k H =
      familyValues (pointAlgebra A) (ReductionPoint.forget U')}
    {hT : ((atObject (LocalSystemPoint.restrictObj i A)).prod (𝟭 _) ⋙
        L.prod (𝟭 _) ⋙ connectionTorsors k H U') ⋙ LocallyTrivialTorsor.forget k H =
      familyValues (pointAlgebra A) (ReductionPoint.forget U')}
    {h₀ : ((𝟭 OnePoint.{u}).prod (ReductionPoint.map j) ⋙ imageTorsors A i) ⋙
        LocallyTrivialTorsor.forget k H =
      familyValues (pointAlgebra A) (ReductionPoint.forget U')}
    (hi : TorsorValues.IsOverId h₀ hG (Functor.whiskerLeft
      ((𝟭 OnePoint.{u}).prod (ReductionPoint.map j)) (restrictAtObject A i)))
    (ht : TorsorValues.IsOverId hG hT (Functor.whiskerLeft
      ((atObject (LocalSystemPoint.restrictObj i A)).prod (𝟭 _)) (changedAlong j θ))) :
    HEq (arrowClassOf ψ hi ≫ arrowClassOf ψ ht)
      (arrowClassOf ψ (isOverId_restrictAtObject A (j ≫ i))) := by
  rw [arrowClassOf_comp]
  refine arrowClassOf_heq ψ _ _ ?_ ?_ fun z => ?_
  · exact congrArg (fun E : ReductionPoint U' ⥤ ReductionPoint X =>
      (atObject A).prod E ⋙ connectionTorsors k H X) (ReductionPoint.map_comp j i).symm
  · exact congrArg (fun E : OnePoint.{u} ⥤ _ => E.prod (𝟭 _) ⋙ connectionTorsors k H U') hbL
  · have e : ((𝟭 OnePoint.{u}).prod (ReductionPoint.map j)).obj z =
        (z.1, (ReductionPoint.map j).obj z.2) := rfl
    have e' : ((atObject (LocalSystemPoint.restrictObj i A)).prod (𝟭 (ReductionPoint U'))).obj z =
        (LocalSystemPoint.restrictObj i A, z.2) := rfl
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app]
    refine HEq.trans ?_ (changedAlong_app_heq j θ hL hθ z)
    exact heq_comp (congrArg (imageTorsors A i).obj e) (congrArg (inverseTorsors A i).obj e)
      (congrArg (L.prod (𝟭 _) ⋙ connectionTorsors k H U').obj e') (app_heq_of_eq _ e) (heq_comp
        (congrArg ((𝟭 _).prod (ReductionPoint.map j) ⋙ connectionTorsors k H U).obj e')
        (congrArg ((LocalSystemPoint.restrict U' U j _).prod (𝟭 _) ⋙
          connectionTorsors k H U').obj e')
        (congrArg (L.prod (𝟭 _) ⋙ connectionTorsors k H U').obj e') (app_heq_of_eq _ e')
        (app_heq_of_eq _ e'))

end

omit [IsAlgClosed k] [CharZero k] [IsSeparated X.hom] [IsSeparated U.hom] [IsSeparated U'.hom]
    [SmoothOfRelativeDimension 1 X.hom] [SmoothOfRelativeDimension 1 U.hom]
    [SmoothOfRelativeDimension 1 U'.hom] [Algebra.FiniteType k H] in
/-- Restriction to a smaller curve restricts the classes. -/
theorem map_restrictValues_arrowClassOf {r : OnePoint.{u} ⥤ CommAlgCat.{u} k}
    {G₀ G₁ : OnePoint.{u} × ReductionPoint U ⥤ LocallyTrivialTorsor k H}
    {h₀ : G₀ ⋙ LocallyTrivialTorsor.forget k H = familyValues r (ReductionPoint.forget U)}
    {h₁ : G₁ ⋙ LocallyTrivialTorsor.forget k H = familyValues r (ReductionPoint.forget U)}
    {η : G₀ ⟶ G₁} (hη : TorsorValues.IsOverId h₀ h₁ η)
    (h₀i : ((𝟭 OnePoint.{u}).prod (ReductionPoint.map j) ⋙ G₀) ⋙
      LocallyTrivialTorsor.forget k H = familyValues r (ReductionPoint.forget U'))
    (h₁i : ((𝟭 OnePoint.{u}).prod (ReductionPoint.map j) ⋙ G₁) ⋙
      LocallyTrivialTorsor.forget k H = familyValues r (ReductionPoint.forget U')) :
    HEq ((hoMap (restrictValues BG r j)).map (arrowClassOf ψ hη))
      (arrowClassOf ψ (hη.whiskerLeft ((𝟭 OnePoint.{u}).prod (ReductionPoint.map j)) h₀i h₁i)) :=
  map_arrowClassOf ψ ((𝟭 OnePoint.{u}).prod (ReductionPoint.map j)) rfl hη h₀i h₁i

omit [IsAlgClosed k] [CharZero k] [IsSeparated X.hom] [IsSeparated U.hom] [IsSeparated U'.hom]
    [SmoothOfRelativeDimension 1 X.hom] [SmoothOfRelativeDimension 1 U.hom]
    [SmoothOfRelativeDimension 1 U'.hom] [Algebra.FiniteType k H] in
/-- Equal diagrams of torsors have equal points. -/
theorem point_congr {K : Type (u + 1)} [Category.{u} K] {D : K ⥤ CommAlgCat.{u} k}
    {G G' : K ⥤ LocallyTrivialTorsor k H} (e : G = G')
    {h : G ⋙ LocallyTrivialTorsor.forget k H = D}
    {h' : G' ⋙ LocallyTrivialTorsor.forget k H = D} :
    TorsorValues.point ψ G h = TorsorValues.point ψ G' h' := by
  subst e
  rfl

include hρρ hρρ' in
/-- The restricted classes compose to the class restricted along the composite. -/
theorem heq_restricted_classes {L : LocalSystemPoint U ((Spec (.of H)).asOver
      (Spec (.of k))) ⥤ LocalSystemPoint U' ((Spec (.of H)).asOver (Spec (.of k)))}
    (θ : LocalSystemPoint.restrict U' U j _ ≅ L)
    (hL : L.obj (LocalSystemPoint.restrictObj i A) = LocalSystemPoint.restrictObj (j ≫ i) A)
    (hθ : θ.hom.app (LocalSystemPoint.restrictObj i A) =
      (restrictTransIso j i A).hom ≫ eqToHom hL.symm)
    (hbL : atObject (LocalSystemPoint.restrictObj i A) ⋙ L =
      atObject (LocalSystemPoint.restrictObj (j ≫ i) A))
    {hG : ((atObject (LocalSystemPoint.restrictObj i A)).prod (𝟭 _) ⋙
        (𝟭 _).prod (ReductionPoint.map j) ⋙ connectionTorsors k H U) ⋙
          LocallyTrivialTorsor.forget k H =
      familyValues (pointAlgebra A) (ReductionPoint.forget U')}
    {hT : ((atObject (LocalSystemPoint.restrictObj i A)).prod (𝟭 _) ⋙
        L.prod (𝟭 _) ⋙ connectionTorsors k H U') ⋙ LocallyTrivialTorsor.forget k H =
      familyValues (pointAlgebra A) (ReductionPoint.forget U')}
    (ht : TorsorValues.IsOverId hG hT (Functor.whiskerLeft
      ((atObject (LocalSystemPoint.restrictObj i A)).prod (𝟭 _)) (changedAlong j θ)))
    (a₀ : hoVertex ((sectionsAt U BG _ ρ hρ).app _ ((restrictFamilies BG _ i).app _ σ)) ⟶
      hoVertex (TorsorValues.point ψ (imageTorsors A i) (imageTorsors_forget A i)))
    (a₀' : hoVertex ((sectionsAt U' BG _ ρ' hρ').app _
        ((restrictFamilies BG _ (j ≫ i)).app _ σ)) ⟶
      hoVertex (TorsorValues.point ψ (imageTorsors A (j ≫ i)) (imageTorsors_forget A (j ≫ i))))
    (ha₀ : HEq a₀ ((hoMap (restrictValues BG _ i)).map cX))
    (ha₀' : HEq a₀' ((hoMap (restrictValues BG _ (j ≫ i))).map cX))
    (a : hoVertex ((sectionsAt U' BG _ ρ' hρ').app _
        ((restrictFamilies BG _ (j ≫ i)).app _ σ)) ⟶ hoVertex (TorsorValues.point ψ _ hG))
    (ha : HEq a ((hoMap (restrictValues BG _ j)).map
      (a₀ ≫ arrowClassOf ψ (isOverId_restrictAtObject A i)))) :
    HEq (a ≫ arrowClassOf ψ ht) (a₀' ≫ arrowClassOf ψ (isOverId_restrictAtObject A (j ≫ i))) := by
  let ι := (𝟭 OnePoint.{u}).prod (ReductionPoint.map j)
  have h₀ : (ι ⋙ imageTorsors A i) ⋙ LocallyTrivialTorsor.forget k H =
      familyValues (pointAlgebra A) (ReductionPoint.forget U') :=
    congrArg (ι ⋙ ·) (imageTorsors_forget A i)
  have hi : TorsorValues.IsOverId h₀ hG (Functor.whiskerLeft ι (restrictAtObject A i)) :=
    (isOverId_restrictAtObject A i).whiskerLeft ι _ _
  have s₁ := square_app_vertex (restrictFamilies_sectionsAt BG (pointAlgebra A) ρX hρX i hρρ
    (hρ' := hρ)) σ
  have t₁ := point_imageTorsors A i BG ψ
  have v₀ : (sectionsAt U' BG (pointAlgebra A) ρ' hρ').app _
      ((restrictFamilies BG _ (j ≫ i)).app _ σ) = (restrictValues BG _ j).app _
        ((sectionsAt U BG _ ρ hρ).app _ ((restrictFamilies BG _ i).app _ σ)) :=
    (congrArg ((sectionsAt U' BG _ ρ' hρ').app _)
      (restrictFamilies_restrictFamilies j _ σ).symm).trans
        (square_app_vertex (restrictFamilies_sectionsAt BG _ ρ hρ j hρρ' (hρ' := hρ')) _)
  have e₁ : HEq ((hoMap (restrictValues BG _ j)).map a₀) a₀' :=
    (map_heq_map_of_heq _ (congrArg hoVertex s₁) (congrArg hoVertex t₁) ha₀).trans
      ((Functor.hcongr_hom ((hoMap_comp _ _).symm.trans (congrArg hoMap
        (restrictValues_restrictValues j (pointAlgebra A)))) cX).trans ha₀'.symm)
  have v₁ : (restrictValues BG _ j).app _
      (TorsorValues.point ψ (imageTorsors A i) (imageTorsors_forget A i)) =
        TorsorValues.point ψ _ h₀ := restrictValues_point j _ rfl
  have v₂ : (restrictValues BG _ j).app _
      (TorsorValues.point ψ (inverseTorsors A i) (inverseTorsors_forget A i)) =
        TorsorValues.point ψ _ hG := restrictValues_point j _ (prod_id_comp_comm _ _ _).symm
  have e₂ : HEq ((hoMap (restrictValues BG _ j)).map
      (arrowClassOf ψ (isOverId_restrictAtObject A i))) (arrowClassOf ψ hi) :=
    map_restrictValues_arrowClassOf j (isOverId_restrictAtObject A i) h₀ hG
  have hc : (ι ⋙ imageTorsors A i) = imageTorsors A (j ≫ i) :=
    congrArg (fun E : ReductionPoint U' ⥤ ReductionPoint X =>
      (atObject A).prod E ⋙ connectionTorsors k H X) (ReductionPoint.map_comp j i).symm
  have hp : TorsorValues.point ψ _ h₀ =
      TorsorValues.point ψ (imageTorsors A (j ≫ i)) (imageTorsors_forget A (j ≫ i)) :=
    point_congr hc
  obtain ⟨b₀, hb₀⟩ := exists_heq_hom rfl (congrArg hoVertex hp) a₀'
  have e₃ : HEq a (b₀ ≫ arrowClassOf ψ hi) :=
    ha.trans ((heq_of_eq ((hoMap (restrictValues BG _ j)).map_comp _ _)).trans
      (heq_comp (congrArg hoVertex v₀.symm) (congrArg hoVertex v₁) (congrArg hoVertex v₂)
        (e₁.trans hb₀.symm) e₂))
  obtain rfl : a = b₀ ≫ arrowClassOf ψ hi := eq_of_heq e₃
  rw [Category.assoc]
  exact heq_comp rfl (congrArg hoVertex hp)
    (congrArg hoVertex (point_congr (congrArg
      (fun E : OnePoint.{u} ⥤ _ => E.prod (𝟭 _) ⋙ connectionTorsors k H U') hbL)))
    hb₀ (heq_class_changedAlong j θ hL hθ hbL hi ht)

include hρρ hρρ' hρρX hρc' in
/-- **Two such maps are compatible**: once restriction is changed at the inverse image of `A`,
they commute up to a homotopy over the base that is constant there. -/
theorem exists_restriction_chartFamily {g g'} (hg : IsChartFamily A i BG ψ ρX hρX σ cX ρ hρ g)
    (hg' : IsChartFamily A (j ≫ i) BG ψ ρX hρX σ cX ρ' hρ' g') :
    ∃ (L : LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k))) ⥤
        LocalSystemPoint U' ((Spec (.of H)).asOver (Spec (.of k))))
      (θ : LocalSystemPoint.restrict U' U j _ ≅ L)
      (hL : L.obj (LocalSystemPoint.restrictObj i A) = LocalSystemPoint.restrictObj (j ≫ i) A)
      (hr : L ⋙ bundleAlgebras U' H = bundleAlgebras U H),
      θ.hom.app (LocalSystemPoint.restrictObj i A) =
        (restrictTransIso j i A).hom ≫ eqToHom hL.symm ∧
      (∀ c, ∃ h, (bundleAlgebras U' H).map (θ.hom.app c) = eqToHom h) ∧
      ∃ e : SSet.Edge ((restrictFamilies BG (bundleAlgebras U H) j).app _ g)
          ((indexFamilies U' BG L hr).app _ g'),
        (indexFamilies U' BG (atObject (LocalSystemPoint.restrictObj i A))
            (atObject_bundleAlgebras A rfl)).app _ e.edge =
          (FamilySpace U' BG (pointAlgebra A)).σ 0
            ((restrictFamilies BG _ (j ≫ i)).app _ σ) := by
  have := SmoothOfRelativeDimension.smooth 1 U.hom
  have := SmoothOfRelativeDimension.smooth 1 U'.hom
  obtain ⟨hgy, d, hd⟩ := hg
  obtain ⟨hgy', d', hd'⟩ := hg'
  obtain ⟨L, θ, hL, hθ, hr, hover⟩ := exists_changed_functor
    (LocalSystemPoint.restrict U' U j _) (bundleAlgebras U' H)
    (LocalSystemPoint.restrictObj i A) (restrictTransIso j i A) rfl rfl
  have hbL : atObject (LocalSystemPoint.restrictObj i A) ⋙ L =
      atObject (LocalSystemPoint.restrictObj (j ≫ i) A) :=
    CategoryTheory.Functor.ext (fun _ => hL) fun _ _ _ =>
      (L.map_id _).trans ((id_eq_eqToHom_comp hL hL.symm).trans
        (congrArg (eqToHom hL ≫ ·) (Category.id_comp _).symm))
  refine ⟨L, θ, hL, hr, hθ, hover, ?_⟩
  let ι := (atObject (LocalSystemPoint.restrictObj i A)).prod (𝟭 (ReductionPoint U'))
  have hT : (L.prod (𝟭 _) ⋙ connectionTorsors k H U') ⋙ LocallyTrivialTorsor.forget k H =
      familyValues (bundleAlgebras U H) (ReductionPoint.forget U') :=
    congrArg (fun E => familyValues E (ReductionPoint.forget U')) hr
  have hat : atObject (LocalSystemPoint.restrictObj i A) ⋙ bundleAlgebras U H = pointAlgebra A :=
    atObject_bundleAlgebras A rfl
  have hT₀ : (ι ⋙ L.prod (𝟭 _) ⋙ connectionTorsors k H U') ⋙
      LocallyTrivialTorsor.forget k H =
        familyValues (pointAlgebra A) (ReductionPoint.forget U') :=
    congrArg (fun E => familyValues E (ReductionPoint.forget U'))
      ((congrArg (atObject (LocalSystemPoint.restrictObj i A) ⋙ ·) hr).trans hat)
  refine exists_edge_over_point BG (bundleAlgebras U H) ρ hρ j hρρ' ψ connectionTorsors_forget hat
    connectionTorsors_forget hρc' hr (atObject_bundleAlgebras A rfl) (hG := rfl) (hT := hT)
    (isOverId_changedAlong j θ hover _ _) hbL g g' hgy hgy'
    (restrictFamilies_restrictFamilies j _ σ) d d'
    (congrArg (fun E => familyValues E (ReductionPoint.forget U')) hat) hT₀ fun a ha => ?_
  have s₁ := square_app_vertex (restrictFamilies_sectionsAt BG (pointAlgebra A) ρX hρX i hρρ
    (hρ' := hρ)) σ
  have t₁ := point_imageTorsors A i BG ψ
  have s₁' := square_app_vertex (restrictFamilies_sectionsAt BG (pointAlgebra A) ρX hρX (j ≫ i)
    hρρX (hρ' := hρ')) σ
  have t₁' := point_imageTorsors A (j ≫ i) BG ψ
  obtain ⟨a₀, ha₀⟩ := exists_heq_hom (congrArg hoVertex s₁) (congrArg hoVertex t₁)
    ((hoMap (restrictValues BG (pointAlgebra A) i)).map cX)
  obtain ⟨a₀', ha₀'⟩ := exists_heq_hom (congrArg hoVertex s₁') (congrArg hoVertex t₁')
    ((hoMap (restrictValues BG (pointAlgebra A) (j ≫ i))).map cX)
  refine HEq.trans ?_ (hd' a₀' ha₀').symm
  refine heq_restricted_classes (A := A) (j := j) hρρ hρρ' θ hL hθ hbL _ a₀ a₀' ha₀ ha₀' a ?_
  refine ha.trans (map_heq_map_of_heq _ ?_ ?_ (hd a₀ ha₀))
  · exact congrArg hoVertex ((square_app_vertex
      (indexFamilies_sectionsAt U BG ρ hρ _ hat) g).symm.trans (congrArg _ hgy))
  · exact congrArg hoVertex (TorsorValues.precomp_point
        (D := familyValues (bundleAlgebras U H) (ReductionPoint.forget U)) ψ
        ((atObject (LocalSystemPoint.restrictObj i A)).prod (𝟭 (ReductionPoint U)))
        (congrArg (fun E => familyValues E (ReductionPoint.forget U)) hat) _ _ _ :
      (indexValues U BG (atObject (LocalSystemPoint.restrictObj i A)) hat).app _
        (TorsorValues.point ψ (connectionTorsors k H U) connectionTorsors_forget) =
        TorsorValues.point ψ (inverseTorsors A i) (inverseTorsors_forget A i))

end SatakeTheory.RankOne.LanglandsSpectral

end
