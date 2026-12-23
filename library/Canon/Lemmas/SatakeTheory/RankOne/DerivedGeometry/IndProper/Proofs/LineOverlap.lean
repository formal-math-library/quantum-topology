import Canon.Bridge.Proofs.DerivedGeometry.ClosedSupport.TorsionValues
import Canon.Lemmas.DerivedGeometry.AffineMorphism.LocallyAffineDiagonal
import Canon.Lemmas.DerivedGeometry.EtaleLift.ModelComparison
import Canon.Lemmas.DerivedGeometry.FlatDescent.LocalisationFlat
import Canon.Lemmas.DerivedGeometry.LeftFibrationInitial
import Canon.Lemmas.DerivedGeometry.PerfectStacks.GluedAlgebras.Models
import Canon.Lemmas.DerivedGeometry.QCohModel
import Canon.Lemmas.DerivedGeometry.SmoothDescent.Bridge
import Canon.Lemmas.InfinityCat.CorepresentedFibreProduct
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.IndProper.LineDeRhamEdges

/-!
# The line over the units of its de Rham prestack

Let `q` be the map from the polynomial line to the de Rham prestack of the line given by a cycle
`τ`, and let `α : H ⟶ A¹` be the inclusion of the units.  The base change of `q` along the de Rham
map of `α` is the principal open where the class of `τ` is invertible: it is corepresented by
every flat map out of the polynomial algebra that localises the homology in degree zero at `τ`.

## Main results

* `DerivedGeometry.Prestack.isPointwiseEquivalence_of_isStronglyInitial`: the criterion.
* `DerivedGeometry.exists_isStronglyInitial_of_localisation`: initial points of principal opens.
* `DerivedGeometry.Prestack.isPointwiseEquivalence_lineOverlap`: the square.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial MonoidalCategory
  CartesianMonoidalCategory SSet InfinityCat CommDGAlgCat

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A class is invertible in the homology of degree zero exactly when it is as a class of the
homology algebra. -/
theorem isUnit_toZeroHomology_iff {A : CommDGAlgCat.{u} k} (c : A.zeroCycles) :
    IsUnit (CommDGAlgCat.toZeroHomology A c) ↔ IsUnit (zeroCycleClass A c) :=
  (MulEquiv.isUnit_map (CommDGAlgCat.zeroClassEquiv A).toMulEquiv).symm

/-- An element is invertible exactly when it is one modulo nilpotents. -/
theorem isUnit_mk_nilradical_iff {A : Type*} [CommRing A] (a : A) :
    IsUnit (Ideal.Quotient.mk (nilradical A) a) ↔ IsUnit a := by
  refine ⟨fun h => ?_, fun h => h.map _⟩
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective h.unit⁻¹.val
  have hn : IsNilpotent (a * c - 1) := mem_nilradical.1 (Ideal.Quotient.eq_zero_iff_mem.1 (by
    rw [map_sub, map_mul, hc, map_one, h.mul_val_inv, sub_self]))
  have hu := hn.isUnit_add_one
  rw [sub_add_cancel] at hu
  exact isUnit_of_mul_isUnit_left hu

/-- The class of a cycle in the reduced ring is invertible exactly when its class in homology
is. -/
theorem LinePoints.isUnit_residue_iff [Algebra ℚ k]
    {S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (c : S.1.zeroCycles) :
    IsUnit (LinePoints.residue S c) ↔ IsUnit (CommDGAlgCat.toZeroHomology S.1 c) :=
  (isUnit_mk_nilradical_iff _).trans
    (MulEquiv.isUnit_map (zeroHomologyEquiv (algebraVertex S) 0).toMulEquiv
      (x := CommDGAlgCat.toZeroHomology S.1 c))

/-- **Initial points of principal opens.**  Let `x` be strongly initial over a semifree algebra
`P` and let the set `Q` contain, of the ends of the edges out of `x`, exactly those where the class
of `τ` is invertible.  Then the lift of the localisation at `τ` is strongly initial in `Q`. -/
theorem exists_isStronglyInitial_of_localisation [Algebra ℚ k] {X : SSet.{u + 1}}
    {p : X ⟶ DGAlgebra k} (hp : SSet.leftFibrations p) {x : X _⦋0⦌} (hx : IsStronglyInitial x)
    {P : {R : CommDGAlgCat.{u} k // IsSemifree R}} (hxP : p.app _ x = algebraVertex P)
    (τ : P.1.zeroCycles) {Q : Set (X _⦋0⦌)}
    (hQ : ∀ (y : X _⦋0⦌) (g : SSet.Edge x y) (S : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (χ : P.1 ⟶ S.1), p.app _ g.edge = (algebraEdge χ).edge →
        (y ∈ Q ↔ IsUnit (CommDGAlgCat.toZeroHomology S.1 (zeroCyclesMap χ τ)))) :
    ∃ (z : (InfinityCat.fullSubcomplex X Q : SSet.{u + 1}) _⦋0⦌) (e : SSet.Edge x z.1),
      p.app _ e.edge = (algebraEdge (R := P) (S := Localisation.obj P τ)
        (Localisation.incl τ)).edge ∧ IsStronglyInitial z := by
  let ε := algebraEdge (R := P) (S := Localisation.obj P τ) (Localisation.incl τ)
  obtain ⟨d, hd, hda⟩ := hp.exists_lift_edge x ε.edge (ε.src_eq.trans hxP.symm)
  let e : SSet.Edge x (X.δ 0 d) := SSet.Edge.mk d hd rfl
  have hmem : X.δ 0 d ∈ Q := (hQ _ e (Localisation.obj P τ) (Localisation.incl τ) hda).2
    ((isUnit_toZeroHomology_iff _).2 (Localisation.isUnit_zeroCycleClass τ))
  refine ⟨⟨X.δ 0 d, (vertex_mem_fullSubcomplex_iff _).2 hmem⟩, e, hda, ?_⟩
  -- the rings of the vertices of semifree algebras are their homology in degree zero
  let κ : ∀ S : (semifreeAlgebras k).Obj, CommAlgCat.of k S.1.zeroHomology ⟶
      pointRing (dgAlgebraPiZero k) (𝟙 _) (dgVertex S) :=
    fun S => constantsClass S ≫ eqToHom (pointRing_dgVertex S).symm
  have hκ : ∀ S, IsIso (κ S) := fun S =>
    @IsIso.comp_isIso _ _ _ _ _ _ _ (isIso_constantsClass S) inferInstance
  have hnat : ∀ (S₀ S : (semifreeAlgebras k).Obj) (χ : S₀.1 ⟶ S.1),
      κ S₀ ≫ edgeMap (dgAlgebraPiZero k) (dgEdge χ) =
        CommAlgCat.ofHom (zeroHomologyMap χ) ≫ κ S := fun S₀ S χ => by
    simp only [κ]
    rw [edgeMap_dgEdge, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      reassoc_of% constantsClass_naturality]
  -- the class at the vertex of `x` inverted by the edges into `Q`
  have key : ∀ {v : (DGAlgebra k) _⦋0⦌}, v = algebraVertex P →
      ∃ r : pointRing (dgAlgebraPiZero k) (𝟙 _) v,
        (∀ {v' : (DGAlgebra k) _⦋0⦌} (ε' : SSet.Edge v v'), ε'.edge = ε.edge →
          InvertsUniversally (edgeMap (dgAlgebraPiZero k) ε') r) ∧
        ∀ {v' : (DGAlgebra k) _⦋0⦌} (ε' : SSet.Edge v v')
          (S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (χ : P.1 ⟶ S.1),
          ε'.edge = (algebraEdge χ).edge →
            IsUnit (CommDGAlgCat.toZeroHomology S.1 (zeroCyclesMap χ τ)) →
              IsUnit ((edgeMap (dgAlgebraPiZero k) ε').hom r) := by
    rintro _ rfl
    refine ⟨(κ P).hom (CommDGAlgCat.toZeroHomology P.1 τ), fun {v'} ε' hε' => ?_,
      fun {v'} ε' S χ hε' hu => ?_⟩
    · obtain rfl : v' = algebraVertex (Localisation.obj P τ) :=
        ε'.tgt_eq.symm.trans ((congrArg _ hε').trans ε.tgt_eq)
      obtain rfl : ε' = ε := SSet.Edge.ext hε'
      obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree P.2
      have := hκ P
      have := hκ (Localisation.obj P τ)
      exact existsUnique_of_isLocalization_away (zeroHomologyMap (Localisation.incl τ))
        (Localisation.isLocalization_zeroMap τ G) (κ P) (κ (Localisation.obj P τ)) _
        (hnat P (Localisation.obj P τ) (Localisation.incl τ))
    · obtain rfl : v' = algebraVertex S :=
        ε'.tgt_eq.symm.trans ((congrArg _ hε').trans (algebraEdge χ).tgt_eq)
      obtain rfl : ε' = algebraEdge χ := SSet.Edge.ext hε'
      refine (congrArg IsUnit (congrArg (fun F : CommAlgCat.of k P.1.zeroHomology ⟶ _ =>
        F.hom (CommDGAlgCat.toZeroHomology P.1 τ)) (hnat P S χ))).mpr ?_
      exact hu.map (κ S).hom
  obtain ⟨r, huniv, hunit⟩ := key hxP
  have h₁ := huniv (e.map p) hda
  have : Epi (nerve.homEquiv (e.map (p ≫ dgAlgebraPiZero k))) := by
    refine ⟨fun {T} f f' h => ?_⟩
    obtain ⟨l, -, hl⟩ := h₁.2 T (edgeMap (dgAlgebraPiZero k) (e.map p) ≫ f) (h₁.1.map f.hom)
    exact (hl f rfl).trans (hl f' h.symm).symm
  refine IsStronglyInitial.push_nerve (π := dgAlgebraPiZero k) hp (Set.subset_univ Q)
    (isStronglyInitial_univ hx) e ?_ fun y hy g => ?_
  · exact (congrArg (IsCoCartesianEdge (dgAlgebraPiZero k)) hda).mpr
      (Localisation.isCoCartesianEdge_incl P τ)
  · obtain ⟨S, hS⟩ := exists_algebraVertex_eq (p.app _ y)
    obtain ⟨χ, hχ⟩ := exists_algebraEdge_eq (R := P) (S := S) ((g.map p).ofEq hxP hS.symm)
    obtain ⟨l, hl, -⟩ := h₁.2 _ _ (hunit (g.map p) S χ hχ.symm ((hQ y g S χ hχ.symm).1 hy))
    exact ⟨l, hl⟩

/-- Two flat localisations of homology in degree zero at one cycle agree. -/
theorem isHomologyBijective_of_isLocalization [Algebra ℚ k]
    {P B : {R : CommDGAlgCat.{u} k // IsSemifree R}} (τ : P.1.zeroCycles) {f : P.1 ⟶ B.1}
    (hf : IsFlatMap f)
    (hloc : letI := (zeroHomologyMap f).toRingHom.toAlgebra
      IsLocalization.Away (CommDGAlgCat.toZeroHomology _ τ) B.1.zeroHomology)
    {l : Localisation.algebra τ ⟶ B.1} (hl : Localisation.incl τ ≫ l = f) :
    IsHomologyBijective (R := (Localisation.obj P τ).1) l := by
  refine isHomologyBijective_of_bijective_homologyModuleMap _
    (CommDGAlgCat.bijective_homologyModuleMap hl ?_ (Localisation.isFlatMap_incl τ).2 hf.2)
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree P.2
  have hbij : Function.Bijective (zeroHomologyMap l) := by
    let i₁ := (zeroHomologyMap f).toRingHom.toAlgebra
    let i₂ := (zeroHomologyMap (Localisation.incl τ)).toRingHom.toAlgebra
    have := hloc
    have : @_root_.IsLocalization _ _ (Submonoid.powers (CommDGAlgCat.toZeroHomology P.1 τ))
        (Localisation.algebra τ).zeroHomology _ i₂ :=
      Localisation.isLocalization_zeroMap τ G
    let eq₁ := IsLocalization.algEquiv (Submonoid.powers (CommDGAlgCat.toZeroHomology P.1 τ))
      (Localisation.algebra τ).zeroHomology B.1.zeroHomology
    have he₁ : (zeroHomologyMap l).toRingHom = eq₁.toAlgHom.toRingHom :=
      IsLocalization.ringHom_ext (Submonoid.powers (CommDGAlgCat.toZeroHomology P.1 τ))
        (RingHom.ext fun r =>
          (DFunLike.congr_fun
            ((CommDGAlgCat.zeroHomologyMap_comp (Localisation.incl τ) l).symm.trans
            (congrArg zeroHomologyMap hl)) r).trans (eq₁.commutes r).symm)
    exact (funext fun y => DFunLike.congr_fun he₁ y :
      ⇑(zeroHomologyMap l) = ⇑eq₁) ▸ eq₁.bijective
  have hc : ∀ r, homologyZeroMap l r = CommDGAlgCat.zeroClassEquiv B.1
      (zeroHomologyMap l ((CommDGAlgCat.zeroClassEquiv (Localisation.algebra τ)).symm r)) :=
    fun r => (congrArg (homologyZeroMap l)
      ((CommDGAlgCat.zeroClassEquiv _).apply_symm_apply r).symm).trans
        (zeroClassEquiv_zeroHomologyMap l _).symm
  exact (funext hc : ⇑(homologyZeroMap l) = _) ▸ (CommDGAlgCat.zeroClassEquiv B.1).bijective.comp
    (hbij.comp (CommDGAlgCat.zeroClassEquiv (Localisation.algebra τ)).symm.bijective)

namespace Prestack

open _root_.DerivedGeometry.Prestack

/-- A map that carries a strongly initial point to one is a pointwise equivalence. -/
theorem isPointwiseEquivalence_of_isStronglyInitial {X Y : Prestack k} (a : X ⟶ Y)
    {o : X.points _⦋0⦌} (ho : IsStronglyInitial o)
    (hao : IsStronglyInitial ((Hom.points a).app _ o)) : IsPointwiseEquivalence a := by
  let r : X ⟶ Prestack.fibreProduct a (𝟙 Y) :=
    fibreProduct.lift (𝟙 X) a ((Category.id_comp a).trans (Category.comp_id a).symm)
  have hσ := (isPointwiseEquivalence_id Y).rlp_monomorphisms_fst a
  have hr : r ≫ fibreProduct.fst a (𝟙 Y) = 𝟙 X := fibreProduct.lift_fst _ _ _
  have hrs : r ≫ fibreProduct.snd a (𝟙 Y) = a := fibreProduct.lift_snd _ _ _
  have hro : IsStronglyInitial ((Hom.points r).app _ o) :=
    (isStronglyInitial_app_iff_of_trivialFibration hσ _).1 (by
      rw [← NatTrans.comp_app_apply, show Hom.points r ≫ Hom.points (fibreProduct.fst a (𝟙 Y)) =
        𝟙 _ from congrArg Hom.points hr]
      exact ho)
  have hsnd : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
      (Hom.points (fibreProduct.snd a (𝟙 Y))) :=
    trivialFibrations_of_isStronglyInitial (fibreProduct.leftFibrations_snd a (𝟙 Y)) hro (by
      rw [← NatTrans.comp_app_apply, show Hom.points r ≫ Hom.points (fibreProduct.snd a (𝟙 Y)) =
        Hom.points a from congrArg Hom.points hrs]
      exact hao)
  exact hrs ▸ (isPointwiseEquivalence_of_section hr hσ).comp (isPointwiseEquivalence_of_rlp hsnd)

/-- The de Rham map of a monomorphism of functors is one on points. -/
theorem mono_points_functorDeRham {G H : CommAlgCat.{u} k ⥤ Type u} (α : H ⟶ G) [Mono α] :
    Mono (Hom.points ((functorDeRham k).map α)) := by
  have h := isPullback_functorDeRham (IsKernelPair.id_of_mono α)
  rw [CategoryTheory.Functor.map_id] at h
  refine ⟨fun f g hfg => ?_⟩
  exact ((h.lift_fst f g hfg).symm.trans (Category.comp_id _)).trans
    ((Category.comp_id _).symm.trans (h.lift_snd f g hfg))

section

variable {H : CommAlgCat.{u} k ⥤ Type u} (α : H ⟶ forget (CommAlgCat.{u} k))

/-- The point of a cycle lifts along a map of functors exactly when its class does. -/
theorem exists_dgPointsMap_eq_pointAt_iff {S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (c : S.1.zeroCycles) :
    (∃ u, (dgPointsMap ((functorDeRham k).map α)).app _ u = LinePoints.pointAt S c) ↔
      ∃ h : H.obj (LinePoints.residueRing S),
        α.app (LinePoints.residueRing S) h = LinePoints.residue S c := by
  constructor
  · rintro ⟨⟨⟨⟨⟨ch, A⟩, hcA⟩, R'⟩, hR⟩, hu⟩
    have e : (CategoryOfElements.map α).obj ((ch : ComposableArrows H.Elements 0).obj 0) =
        ClassicalPrestack.affineLine.point k (LinePoints.residueRing S)
          (LinePoints.residue S c) :=
      congrArg (fun w : (dgPoints (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌ =>
        (w.1.1.1.1 : ComposableArrows (ClassicalPrestack.affineLine k).obj 0).obj 0) hu
    generalize (ch : ComposableArrows H.Elements 0).obj 0 = c₀ at e
    obtain ⟨B, h⟩ := c₀
    obtain rfl : B = LinePoints.residueRing S := congrArg (fun o => o.1) e
    exact ⟨h, eq_of_heq (Sigma.mk.inj e).2⟩
  · rintro ⟨h, hh⟩
    exact ⟨⟨(⟨(ComposableArrows.mk₀ (H.elementsMk (LinePoints.residueRing S) h),
      (toAnimated k).app _ (algebraVertex S)), ComposableArrows.ext₀ rfl⟩, algebraVertex S), rfl⟩,
      Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (ComposableArrows.ext₀
        (congrArg (ClassicalPrestack.affineLine.point k _) hh)) rfl)) rfl)⟩

end

variable {k : Type u} [Field k] [CharZero k] {H : CommAlgCat.{u} k ⥤ Type u}

/-- **The overlap square.**  Over the units the line is corepresented by a flat localisation of
the polynomial algebra at the coordinate: every map of affine prestacks over such a localisation,
with its lift to the units, gives the square. -/
theorem isPointwiseEquivalence_lineOverlap (α : H ⟶ forget (CommAlgCat.{u} k)) [Mono α]
    (hα : ∀ (R : CommAlgCat.{u} k) (x : R), (∃ h, α.app R h = x) ↔ IsUnit x)
    (q : Spec ((toAnimated k).app _ (algebraVertex (polynomialDGAlgebra k 1))) ⟶
      (ClassicalPrestack.affineLine k).deRham) (τ : (polynomialDGAlgebra k 1).1.zeroCycles)
    (hq : (dgPointsMap q).app _ (Spec.dgIdentityPoint (algebraVertex (polynomialDGAlgebra k 1))) =
      LinePoints.pointAt (polynomialDGAlgebra k 1) τ)
    {B : {R : CommDGAlgCat.{u} k // IsSemifree R}} (ψ₀ : (polynomialDGAlgebra k 1).1 ⟶ B.1)
    (hψ : IsFlatMap ψ₀)
    (hloc : letI := (zeroHomologyMap ψ₀).toRingHom.toAlgebra
      IsLocalization.Away (CommDGAlgCat.toZeroHomology _ τ) B.1.zeroHomology)
    (v : Spec ((toAnimated k).app _ (algebraVertex B)) ⟶
      Spec ((toAnimated k).app _ (algebraVertex (polynomialDGAlgebra k 1))))
    (q₀₁ : Spec ((toAnimated k).app _ (algebraVertex B)) ⟶ (functorDeRham k).obj H)
    (w : v ≫ q = q₀₁ ≫ (functorDeRham k).map α)
    (η : SSet.Edge (Spec.dgIdentityPoint (algebraVertex (polynomialDGAlgebra k 1)))
      ((dgPointsMap v).app _ (Spec.dgIdentityPoint (algebraVertex B))))
    (hη : (dgPoints.algebra _).app _ η.edge = (algebraEdge ψ₀).edge) :
    IsPointwiseEquivalence (fibreProduct.lift v q₀₁ w) := by
  have hT := isEquivalence_toAnimated (k := k)
  have := quasicategory_dgAlgebra k
  have := animatedAlgebras.quasicategory k
  let P := polynomialDGAlgebra k 1
  let X := Spec ((toAnimated k).app _ (algebraVertex P))
  let a : (functorDeRham k).obj H ⟶ (ClassicalPrestack.affineLine k).deRham :=
    (functorDeRham k).map α
  let F := Prestack.fibreProduct q a
  let ι := fibreProduct.fst q a
  have hd := fibreProduct.isPullback_of_discrete
    (isDiscreteLeftFibration_functorDeRham (forget (CommAlgCat.{u} k))) q a
  have w₀ : ι ≫ q = fibreProduct.snd q a ≫ a :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext hd.w)
  have hsq := isPullback_dgPointsMap_of_points hd w₀
  have hl : ∀ Y : Prestack k, SSet.leftFibrations (dgPoints.algebra Y) := fun Y =>
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) (isPullback_dgPoints Y) Y.2
  have hιl : SSet.leftFibrations (dgPointsMap ι) :=
    leftFibrations_dgPointsMap ι (fibreProduct.leftFibrations_fst q a)
  have : Mono (dgPointsMap ι) :=
    MorphismProperty.of_isPullback (P := MorphismProperty.monomorphisms SSet.{u + 1}) hsq.flip
      (MorphismProperty.of_isPullback (P := MorphismProperty.monomorphisms SSet.{u + 1})
        (isPullback_dgPointsMap a) (mono_points_functorDeRham α))
  let x := Spec.dgIdentityPoint (algebraVertex P)
  have hx : IsStronglyInitial x :=
    isStronglyInitial_dgPoint_of_point hT X (InfinityCat.HomInitial.isStronglyInitial_identity _)
  -- the points of the open
  let Q : Set ((dgPoints X : SSet.{u + 1}) _⦋0⦌) := Set.range ((dgPointsMap ι).app (op ⦋0⦌))
  have hQ : ∀ (y : (dgPoints X : SSet.{u + 1}) _⦋0⦌) (g : SSet.Edge x y)
      (S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (χ : P.1 ⟶ S.1),
      (dgPoints.algebra X).app _ g.edge = (algebraEdge χ).edge →
        (y ∈ Q ↔ IsUnit (CommDGAlgCat.toZeroHomology S.1 (zeroCyclesMap χ τ))) := by
    intro y g S χ hg
    have hy := LinePoints.eq_pointAt_of_edge χ (g.map (dgPointsMap q)) hq
      ((ConcreteCategory.congr_hom
        (NatTrans.congr_app (dgPointsMap_algebra q) (op ⦋1⦌)) g.edge).trans hg)
    have hp := (Types.isPullback_iff _ _ _ _).1
      (hsq.map ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌)))
    rw [← LinePoints.isUnit_residue_iff, ← hα, ← exists_dgPointsMap_eq_pointAt_iff, ← hy]
    refine ⟨fun ⟨z, hz⟩ => ⟨(dgPointsMap (fibreProduct.snd q a)).app _ z, ?_⟩, fun ⟨u, hu⟩ => ?_⟩
    · rw [← hz]
      exact (ConcreteCategory.congr_hom hp.1 z).symm
    · obtain ⟨z, hz, -⟩ := hp.2.2 y u hu.symm
      exact ⟨z, hz⟩
  obtain ⟨z, e, he, hz⟩ :=
    exists_isStronglyInitial_of_localisation (hl X) hx (P := P) rfl τ hQ
  -- the point of the open in the fibre product
  obtain ⟨y₀, hy₀⟩ : ∃ y, (dgPointsMap ι).app _ y = z.1 := (vertex_mem_fullSubcomplex_iff _).1 z.2
  obtain ⟨s, hs, hsz⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial hιl
    (InfinityCat.fullSubcomplex _ Q).ι hz y₀ hy₀
  have hy₀i : IsStronglyInitial y₀ := fun n σ hσ => by
    obtain ⟨η, hη⟩ := hz n (SSet.Subcomplex.lift (σ ≫ dgPointsMap ι)
      (range_le_fullSubcomplex _ fun v => ⟨σ.app _ v, rfl⟩))
      (Subtype.ext ((congrArg ((dgPointsMap ι).app _) hσ).trans hy₀))
    refine ⟨η ≫ s, ?_⟩
    rw [← cancel_mono (dgPointsMap ι), Category.assoc, Category.assoc, hs, reassoc_of% hη,
      SSet.Subcomplex.lift_ι]
  have hy₀a : (dgPoints.algebra F).app _ y₀ = algebraVertex (Localisation.obj P τ) := by
    rw [show (dgPoints.algebra F).app _ y₀ = (dgPoints.algebra X).app _ z.1 from
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (dgPointsMap_algebra ι) (op ⦋0⦌)) y₀).symm.trans
        (congrArg ((dgPoints.algebra X).app _) hy₀)]
    exact (e.map (dgPoints.algebra X)).tgt_eq.symm.trans ((congrArg _ he).trans
      (algebraEdge (R := P) (S := Localisation.obj P τ) (Localisation.incl τ)).tgt_eq)
  -- the given model
  let := (zeroHomologyMap ψ₀).toRingHom.toAlgebra
  have := hloc
  have hu : IsUnit (CommDGAlgCat.toZeroHomology B.1 (zeroCyclesMap ψ₀ τ)) :=
    IsLocalization.Away.algebraMap_isUnit (S := B.1.zeroHomology)
      (CommDGAlgCat.toZeroHomology P.1 τ)
  obtain ⟨l, hl₀⟩ := Localisation.exists_lift ψ₀ τ ((isUnit_toZeroHomology_iff _).1 hu)
  have hl₁ := isHomologyBijective_of_isLocalization τ hψ hloc hl₀
  -- the dg point over the given model
  let εl := algebraEdge (R := Localisation.obj P τ) (S := B) l
  obtain ⟨d, hd', hda⟩ := (hl F).exists_lift_edge y₀ εl.edge (εl.src_eq.trans hy₀a.symm)
  obtain ⟨y, g, hga⟩ : ∃ (y : (dgPoints F : SSet.{u + 1}) _⦋0⦌) (g : SSet.Edge y₀ y),
      (dgPoints.algebra F).app _ g.edge = εl.edge :=
    ⟨_, SSet.Edge.mk d hd' rfl, hda⟩
  have := quasicategory_dgPoints F
  have hyi : IsStronglyInitial y := by
    have hinv : (DGAlgebra k).IsInvertibleEdge ((dgPoints.algebra F).app _ g.edge) := by
      rw [hga]
      exact (InfinityCat.isInvertibleEdge_iff_edge _).1 hl₁.isInvertibleEdge_algebraEdge
    obtain ⟨I⟩ := (hl F).isInvertibleEdge_of_map hinv
    exact hy₀i.of_invStruct (e := g) (I.ofEq rfl)
  have hyB : (dgPoints.algebra F).app _ y = algebraVertex B :=
    (g.map (dgPoints.algebra F)).tgt_eq.symm.trans ((congrArg _ hga).trans εl.tgt_eq)
  -- the two lifts of the given map agree up to an invertible edge
  obtain ⟨g', hg'⟩ := exists_edge_algebraEdge_comp (hl X) e he
    ((g.map (dgPointsMap ι)).ofEq hy₀ rfl)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_algebra ι) (op ⦋1⦌))
      g.edge).trans hga)
  obtain ⟨h, ⟨hI⟩, -⟩ := (hl X).exists_invertible_of_lifts g' η
    (hg'.trans ((congrArg (fun χ => (algebraEdge (R := P) (S := B) χ).edge) hl₀).trans hη.symm))
  let κ := fibreProduct.lift v q₀₁ w
  obtain ⟨y', hy'⟩ : ∃ y', (dgPointsMap κ).app _ (Spec.dgIdentityPoint (algebraVertex B)) = y' :=
    ⟨_, rfl⟩
  have hy'ι : (dgPointsMap ι).app _ y' =
      (dgPointsMap v).app _ (Spec.dgIdentityPoint (algebraVertex B)) := by
    rw [← hy', ← NatTrans.comp_app_apply, ← dgPointsMap_comp]
    exact congrArg (fun m => (dgPointsMap m).app _ (Spec.dgIdentityPoint (algebraVertex B)))
      (fibreProduct.lift_fst v q₀₁ w)
  obtain ⟨d', hd₁, hd₂⟩ := hιl.exists_lift_edge y h.edge h.src_eq
  have htgt : (dgPoints F : SSet.{u + 1}).δ 0 d' = y' :=
    (mono_iff_injective _).1 (inferInstance : Mono ((dgPointsMap ι).app (op ⦋0⦌)))
      ((δ_naturality_apply (dgPointsMap ι) 0 d').trans
        ((congrArg _ hd₂).trans (h.tgt_eq.trans hy'ι.symm)))
  let h' : SSet.Edge y y' := SSet.Edge.mk d' hd₁ htgt
  have := quasicategory_dgPoints X
  have hinv : (dgPoints X : SSet.{u + 1}).IsInvertibleEdge ((dgPointsMap ι).app _ h'.edge) := by
    rw [show (dgPointsMap ι).app _ h'.edge = h.edge from hd₂]
    exact ⟨hI.ofEq rfl⟩
  obtain ⟨I⟩ := hιl.isInvertibleEdge_of_map hinv
  refine isPointwiseEquivalence_of_isStronglyInitial κ
    (InfinityCat.HomInitial.isStronglyInitial_identity _) ?_
  have hy'i : IsStronglyInitial y' := hyi.of_invStruct (e := h') (I.ofEq rfl)
  rw [← hy'] at hy'i
  exact (isEquivalence_dgPoints_fst hT F).isStronglyInitial_app hy'i

end Prestack

end SatakeTheory.RankOne.DerivedGeometry

end
