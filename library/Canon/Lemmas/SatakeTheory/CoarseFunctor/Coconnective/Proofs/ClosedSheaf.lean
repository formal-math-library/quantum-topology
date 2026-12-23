import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.DiagonalDualisable
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.InitialPointCounit
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.NormalPairs
import Canon.Lemmas.DerivedGeometry.ProperPushforward.SheafRing
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.SliceDiscretePoints
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.ReachedUnits
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.SquareClasses

/-!
# The structure sheaf of a closed subscheme

Let `W` be a smooth affine scheme and `g : W' ⟶ W` a closed affine subscheme, as prestacks with
initial points.  The pushforward of the structure sheaf of `W'` has cyclic homology, in degree zero
alone, at the initial point of `W`.  A finite module over a smooth algebra is perfect, so this sheaf
is perfect, and it has a dual in the monoidal homotopy category.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.4, 1.3.

## Main results

* `SatakeTheory.CoarseFunctor.isPerfectObject_of_closed`: the pushforward is perfect.
* `SatakeTheory.CoarseFunctor.exists_exactPairing_of_isStronglyInitial`: it has a dual.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat MonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne InfinityCat.Operators
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k]

/-- A prestack with an initial point over an algebra has a chart with initial dg point whose
algebra has homology in degree zero alone. -/
theorem exists_chart_of_discretePoint {W : Prestack k} {x : DiscretePoint W.proj}
    (hx : IsStronglyInitial x.pt) :
    ∃ (y : AffineChart W) (e : Edge x.pt y.1.1.1), IsInvertibleEdge e ∧ IsStronglyInitial y.1 ∧
      ∀ n : ℤ, n ≠ 0 → (DGModule.self y.algebra.1.obj).HomologyVanishes n := by
  have hT := isEquivalence_toAnimated k
  have := animatedAlgebras.quasicategory k
  have := W.property.innerFibration
  have : Quasicategory W.points := SSet.quasicategory_of_innerFibration W.proj
  obtain ⟨y, e, he⟩ := exists_chart_of_isAffineOpenPoint hT
    (AffineOpenPoints.isAffineOpenPoint_of_isStronglyInitial hx)
  obtain ⟨I⟩ := he.nonempty_invStruct
  refine ⟨y, e, he, isStronglyInitial_dgPoint_of_point hT W (hx.of_invStruct I),
    y.isTruncated_zero_iff.1 ?_⟩
  exact (animatedAlgebras.isTruncated_iff_of_isInvertibleEdge (e.map W.proj) (he.map _)).1
    (x.over ▸ isTruncated_discreteVertex x.R)

attribute [local instance] DivisionRing.toRatAlgebra

variable {W : Prestack k}

omit [CharZero k] in
/-- A map through which a map onto factors, up to an isomorphism of the targets, is onto. -/
theorem surjective_of_comp_eq {A B C D : CommAlgCat.{u} k} {i : A ⟶ B} {f : B ⟶ D} {g : A ⟶ C}
    {j : C ⟶ D} [IsIso j] (h : i ≫ f = g ≫ j) (hg : Function.Surjective g.hom) :
    Function.Surjective f.hom := fun b => by
  obtain ⟨c, hc⟩ := (ConcreteCategory.bijective_of_isIso j).2 b
  obtain ⟨a, rfl⟩ := hg c
  exact ⟨i.hom a, (congrArg (fun m => m.hom a) h).trans hc⟩

omit [CharZero k] in
/-- On `π₀` an edge is onto if, up to an invertible edge, an edge from an initial point to its end
is so. -/
theorem surjective_pointMap {x y : DiscretePoint W.proj} (hx : IsStronglyInitial x.pt)
    (e : Edge x.pt y.pt) (he : Function.Surjective (DiscretePoint.hom e).hom)
    {v w : W.points _⦋0⦌} (i : Edge x.pt v) {j : Edge y.pt w} (hj : IsInvertibleEdge j)
    (ε : Edge v w) :
    Function.Surjective (pointMap (animatedAlgebras.piZero k) W.proj ε).hom := by
  let π := animatedAlgebras.piZero k
  have : IsIso (pointMap π W.proj j) := isIso_homEquiv_of_isInvertibleEdge (hj.map _)
  obtain ⟨d⟩ := hx.nonempty_edge w
  have h : (x.ringIso.inv ≫ pointMap π W.proj i) ≫ pointMap π W.proj ε =
      DiscretePoint.hom e ≫ y.ringIso.inv ≫ pointMap π W.proj j := by
    rw [Category.assoc, DerivedGeometry.pointMap_comp_of_isStronglyInitial π W.proj hx i ε d,
      ← DerivedGeometry.pointMap_comp_of_isStronglyInitial π W.proj hx e j d, DiscretePoint.hom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, π]
  exact surjective_of_comp_eq h he

/-- An edge of dg points onto on `π₀` of the animated algebras is onto on `H₀`. -/
theorem surjective_zeroHomologyMap {v w : (dgPoints W : SSet.{u + 1}) _⦋0⦌} (c : Edge v w)
    {φ : (algebraOf ((dgPoints.algebra W).app _ v)).1 ⟶
      (algebraOf ((dgPoints.algebra W).app _ w)).1}
    (hφ : (dgPoints.algebra W).app _ c.edge = (algebraEdge φ).edge) {ε : Edge v.1.1 w.1.1}
    (hε : ε.edge = c.edge.1.1)
    (hs : Function.Surjective (pointMap (animatedAlgebras.piZero k) W.proj ε).hom) :
    Function.Surjective (CommDGAlgCat.zeroHomologyMap φ) := fun b => by
  obtain ⟨r, hr⟩ := hs (dgPoints.piZeroEquiv w b)
  obtain ⟨r, rfl⟩ := (dgPoints.piZeroEquiv v).surjective r
  rw [dgPoints.pointMap_piZeroEquiv c hφ ε hε] at hr
  exact ⟨r, (dgPoints.piZeroEquiv w).injective hr⟩

/-- An edge of dg points onto on `H₀` is onto on the rings of the homology of sheaves. -/
theorem surjective_sheafHomology_ring {y y' : (dgPoints W : SSet.{u + 1}) _⦋0⦌}
    {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR : (dgPoints.algebra W).app _ y = algebraVertex R)
    (hS : (dgPoints.algebra W).app _ y' = algebraVertex S) (c : Edge y y') {φ : R.1 ⟶ S.1}
    (hφ : (dgPoints.algebra W).app _ c.edge = (algebraEdge φ).edge)
    (hs : Function.Surjective (CommDGAlgCat.zeroHomologyMap φ))
    (M : ((SSet.truncation 2).obj (QCoh W : SSet.{u + 1})).HomotopyCategory) :
    Function.Surjective ((sheafHomologyIn 0 W).map
      (Prod.mkHom (HomotopyCategory.homMk c.toTruncated) (𝟙 M))).ring.hom := fun b => by
  obtain ⟨r, hr⟩ := hs ((CommDGAlgCat.zeroClassEquiv S.1).symm (sheafRingEquiv 0 hS M b))
  refine ⟨(sheafRingEquiv 0 hR M).symm (CommDGAlgCat.zeroClassEquiv R.1 r),
    (sheafRingEquiv 0 hS M).injective ?_⟩
  rw [sheafRingEquiv_map 0 hR hS c φ hφ, RingEquiv.apply_symm_apply,
    ← CommDGAlgCat.zeroClassEquiv_zeroHomologyMap, hr, RingEquiv.apply_symm_apply]

/-- Over a smooth algebra a sheaf with cyclic homology in degree zero alone has perfect value. -/
theorem isPerfect_valueTuple_of_cyclic {y : (dgPoints W : SSet.{u + 1}) _⦋0⦌}
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR : (dgPoints.algebra W).app _ y = algebraVertex R)
    (hd : ∀ n : ℤ, n ≠ 0 → (DGModule.self R.1.obj).HomologyVanishes n)
    (hsm : Algebra.Smooth k R.1.zeroHomology) {F : (QCoh W : SSet.{u + 1}) _⦋0⦌}
    (hv : ∀ n : ℤ, n ≠ 0 → Subsingleton ((sheafHomologyIn n W).obj
      (HomotopyCategory.mk y, HomotopyCategory.mk F)).module)
    (hcyc : ∃ m : ((sheafHomologyIn 0 W).obj
        (HomotopyCategory.mk y, HomotopyCategory.mk F)).module,
      ∀ v, ∃ r : ((sheafHomologyIn 0 W).obj
        (HomotopyCategory.mk y, HomotopyCategory.mk F)).ring, r • m = v) :
    ∀ b, ((valueTuple W F y).obj b).toDGModule.IsPerfect := by
  let M := moduleOf R ((pointValue hR).app _ F)
  have hM : valueTuple W F y = oneTuple R M := valueTuple_eq_pointValue hR F
  have e : ∀ n : ℤ, (sheafHomologyIn n W).obj (HomotopyCategory.mk y, HomotopyCategory.mk F) =
      (⟨R, M⟩ : SemifreePair k).ringHomologyIn n := fun n =>
    congrArg (fun P : SemifreePair k => P.ringHomologyIn n) (ofVertex_qcohSingle hR F)
  have hv' : ∀ n : ℤ, n ≠ 0 → Subsingleton (M.toDGModule.homology n) := fun n hn => by
    have h := hv n hn
    rw [e n] at h
    exact h
  rw [e 0] at hcyc
  obtain ⟨m, hm⟩ := hcyc
  have hcoh : M.toDGModule.IsCoherent := by
    refine ⟨⟨0, 0, fun n hn => (DGModule.homologyVanishes_iff_subsingleton n).2
      (hv' n (by omega))⟩, fun n => (DGModule.hasFiniteHomology_iff_finite n).2 ?_⟩
    by_cases hn : n = 0
    · subst hn
      exact Module.Finite.of_surjective (LinearMap.toSpanSingleton R.1.zeroHomology
        (M.toDGModule.homology 0) m) hm
    · have := hv' n hn
      exact Module.Finite.of_finite
  obtain ⟨B⟩ := FreeGenerators.nonempty_of_isSemifree R.2
  have hfin : M.IsRetractOfFinite :=
    isRetractOfFinite_of_isCoherent_of_smooth (fun e he a ha => B.eq_zero_of_neg he ha)
      (DGModule.hasFiniteHomology_self_of_discrete hd) hd hsm hcoh
  rw [hM]
  exact fun _ => hfin.isPerfect

variable {W' : Prestack k} (g : W' ⟶ W)

/-- **The pushforward of the structure sheaf of a closed affine subscheme** of a smooth affine
scheme is perfect. -/
theorem isPerfectObject_of_closed {y : AffineChart W} (hy : IsStronglyInitial y.1)
    {z : AffineChart W'} (hz : IsStronglyInitial z.1)
    (hyd : ∀ n : ℤ, n ≠ 0 → (DGModule.self y.algebra.1.obj).HomologyVanishes n)
    (hzd : ∀ n : ℤ, n ≠ 0 → (DGModule.self z.algebra.1.obj).HomologyVanishes n)
    (hsm : Algebra.Smooth k y.algebra.1.zeroHomology)
    (c : Edge y.1 ((dgPointsMap g).app _ z.1))
    {φ : y.algebra.1 ⟶ (algebraOf ((dgPoints.algebra W).app _ ((dgPointsMap g).app _ z.1))).1}
    (hφ : (dgPoints.algebra W).app _ c.edge = (algebraEdge φ).edge)
    (hs : Function.Surjective (CommDGAlgCat.zeroHomologyMap φ))
    {G : ((SSet.truncation 2).obj (QCoh W' : SSet.{u + 1})).HomotopyCategory ⥤
      ((SSet.truncation 2).obj (QCoh W : SSet.{u + 1})).HomotopyCategory}
    (a : mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback g)) ⊣ G)
    {F : (QCoh W : SSet.{u + 1}) _⦋0⦌}
    (hF : HomotopyCategory.mk F = G.obj (HomotopyCategory.mk (structureSheaf W'))) :
    IsPerfectObject W F := by
  have hT := isEquivalence_toAnimated k
  have hbij : ∀ n : ℤ, Function.Bijective ((counitHomologyIn g G a.counit n
      (HomotopyCategory.homMk c.toTruncated)).app (HomotopyCategory.mk (structureSheaf W'))).map :=
    fun n => bijective_counitHomologyIn_of_initial g hT
      (isPerfectArtinStack_of_isStronglyInitial hy).1.2.1
      ⟨_, (isEquivalence_dgPoints_fst hT W').isStronglyInitial_app hz⟩ (R := Set.univ)
      (fun _ _ _ _ => trivial) (isStronglyInitial_univ hy) (isStronglyInitial_univ hz) a _ n _
  let η := a.homEquiv (HomotopyCategory.mk (structureSheaf W))
    (HomotopyCategory.mk (structureSheaf W')) (eqToHom (mapHomotopyCategory_structureSheaf g))
  have hη : (mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback g))).map η ≫
      a.counit.app (HomotopyCategory.mk (structureSheaf W')) =
        eqToHom (mapHomotopyCategory_structureSheaf g) :=
    ((a.homEquiv_counit _ _ η).symm.trans (Equiv.symm_apply_apply _ _) :)
  have hR : (dgPoints.algebra W).app _ y.1 = algebraVertex y.algebra :=
    (algebraVertex_algebraOf _).symm
  have hp : ∀ b, ((valueTuple W F y.1).obj b).toDGModule.IsPerfect := by
    refine isPerfect_valueTuple_of_cyclic hR hyd hsm (fun n hn => ?_) ?_ <;> rw [hF]
    · exact subsingleton_pushforward_of_bijective g a.counit (hbij n)
        (algebraVertex_algebraOf _).symm (subsingleton_homologyModule_of_discrete hzd hn)
    · exact ⟨pushforwardOne η y.1, exists_smul_pushforwardOne g a.counit hη (hbij 0)
        (surjective_sheafHomology_ring hR (algebraVertex_algebraOf _).symm c hφ hs _)⟩
  exact fun w => isPerfect_evaluation_of_edge (hy.nonempty_edge w).some hp

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- A right adjoint of pullback takes a sheaf to an object with a dual if the pushforward of the
sheaf is perfect. -/
theorem exists_exactPairing_of_isPerfectObject {M : (QCoh W' : SSet.{u + 1}) _⦋0⦌}
    (h : ∀ {G : ((SSet.truncation 2).obj (QCoh W' : SSet.{u + 1})).HomotopyCategory ⥤
        ((SSet.truncation 2).obj (QCoh W : SSet.{u + 1})).HomotopyCategory}
      (_ : mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback g)) ⊣ G)
      {F : (QCoh W : SSet.{u + 1}) _⦋0⦌},
      HomotopyCategory.mk F = G.obj (HomotopyCategory.mk M) → IsPerfectObject W F)
    {R : ColoursQCoh hm W' ⥤ ColoursQCoh hm W} (adj : pullbackColourMap hm g ⊣ R) :
    ∃ P, Nonempty (ExactPairing (R.obj ((hoToColours hm W').obj (HomotopyCategory.mk M))) P) := by
  have : (hoToColours hm W').IsEquivalence := isEquivalence_underlyingToColours _
  have : (hoToColours hm W).IsEquivalence := isEquivalence_underlyingToColours _
  let E := (hoToColours hm W).asEquivalence
  let E' := (hoToColours hm W').asEquivalence
  let a₁ := (E.toAdjunction.comp adj).ofNatIsoLeft (Tori.hoToColoursSquare hm g).symm
  let a := (a₁.comp E'.symm.toAdjunction).ofNatIsoLeft (Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ E'.unitIso.symm ≪≫ Functor.rightUnitor _)
  obtain ⟨F, hF⟩ := HomotopyCategory.mk_surjective
    ((E'.functor ⋙ R ⋙ E.inverse).obj (HomotopyCategory.mk M))
  obtain ⟨v, ⟨p⟩⟩ := (isDualisable_iff_exactPairing (C := qcohMonoidal hm W)).1
    ((isDualisable_iff_isPerfectObject W).2 (h a hF))
  have i : R.obj ((hoToColours hm W').obj (HomotopyCategory.mk M)) ≅
      (hoToColours hm W).obj (HomotopyCategory.mk F) :=
    (E.counitIso.app _).symm ≪≫ (hoToColours hm W).mapIso (eqToIso hF.symm)
  exact ⟨v, ⟨exactPairingCongrLeft i⟩⟩

/-- **The structure sheaf of a closed subscheme of a smooth affine scheme has a dual.** -/
theorem exists_exactPairing_of_isStronglyInitial {x : DiscretePoint W.proj}
    (hx : IsStronglyInitial x.pt) [Algebra.Smooth k x.R]
    {q : DiscretePoint W'.proj} (hq : IsStronglyInitial q.pt)
    (e : Edge x.pt ((Hom.points g).app _ q.pt))
    (he : Function.Surjective
      (DiscretePoint.hom (x := x) (y := q.map (Hom.points g) (Hom.points_proj g)) e).hom)
    {R : ColoursQCoh hm W' ⥤ ColoursQCoh hm W} (adj : pullbackColourMap hm g ⊣ R) :
    ∃ P, Nonempty (ExactPairing (R.obj (𝟙_ _)) P) := by
  obtain ⟨y, ey, hey, hy, hyd⟩ := exists_chart_of_discretePoint hx
  obtain ⟨z, ez, hez, hz, hzd⟩ := exists_chart_of_discretePoint hq
  obtain ⟨c⟩ := hy.nonempty_edge ((dgPointsMap g).app _ z.1)
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq ((c.map (dgPoints.algebra W)).ofEq
    (algebraVertex_algebraOf _).symm (algebraVertex_algebraOf _).symm)
  let π := animatedAlgebras.piZero k
  have iy : IsIso (pointMap π W.proj ey) := isIso_homEquiv_of_isInvertibleEdge (hey.map _)
  have hsm : Algebra.Smooth k y.algebra.1.zeroHomology :=
    Algebra.Smooth.of_equiv ((CommAlgCat.algEquivOfIso
      (x.ringIso.symm ≪≫ asIso (pointMap π W.proj ey))).trans (dgPoints.piZeroEquiv y.1).symm)
  have hs : Function.Surjective (CommDGAlgCat.zeroHomologyMap φ) :=
    surjective_zeroHomologyMap c hφ.symm (ε := c.map (dgPoints.point W)) rfl
      (surjective_pointMap (y := q.map (Hom.points g) (Hom.points_proj g)) hx e he ey
        (j := ez.map (Hom.points g)) (hez.map _) _)
  obtain ⟨P, ⟨_⟩⟩ := exists_exactPairing_of_isPerfectObject g
    (isPerfectObject_of_closed g hy hz hyd hzd hsm c hφ.symm hs) adj
  exact ⟨P, ⟨exactPairingCongrLeft (R.mapIso (colourUnit hm W'))⟩⟩

end SatakeTheory.CoarseFunctor

end
