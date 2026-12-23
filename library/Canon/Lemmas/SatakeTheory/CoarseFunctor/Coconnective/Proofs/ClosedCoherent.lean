import Canon.Lemmas.DerivedGeometry.AffineMorphism.SectionSurjective
import Canon.Lemmas.DerivedGeometry.ProperPushforward.CounitRing
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.SmoothPushforward
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.ClosedAffine

/-!
# Direct images of coherent sheaves along closed immersions

The direct image of a coherent sheaf along a closed immersion to a smooth stack is perfect: over the
smooth affines of the stack it has bounded and finitely generated homology, and a smooth algebra is
regular. So it has a dual.

## Main results

* `SatakeTheory.CoarseFunctor.isPerfectObject_of_isCoherent`: on affines.
* `SatakeTheory.CoarseFunctor.exists_exactPairing_of_isCoherent`: on stacks.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat MonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne InfinityCat.Operators
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open DerivedGeometry.animatedAlgebras (piZeroMap)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] DivisionRing.toRatAlgebra

variable {W : Prestack k}

/-- Over a smooth algebra a sheaf with bounded finitely generated homology has perfect value. -/
theorem isPerfect_valueTuple_of_finite {y : (dgPoints W : SSet.{u + 1}) _⦋0⦌}
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR : (dgPoints.algebra W).app _ y = algebraVertex R)
    (hd : ∀ n : ℤ, n ≠ 0 → (DGModule.self R.1.obj).HomologyVanishes n)
    (hsm : Algebra.Smooth k R.1.zeroHomology) {F : (QCoh W : SSet.{u + 1}) _⦋0⦌} {a b : ℤ}
    (hv : ∀ n : ℤ, n < a ∨ b < n → Subsingleton ((sheafHomologyIn n W).obj
      (HomotopyCategory.mk y, HomotopyCategory.mk F)).module)
    (hf : ∀ n : ℤ, Module.Finite ((sheafHomologyIn n W).obj
      (HomotopyCategory.mk y, HomotopyCategory.mk F)).ring ((sheafHomologyIn n W).obj
        (HomotopyCategory.mk y, HomotopyCategory.mk F)).module) :
    ∀ b, ((valueTuple W F y).obj b).toDGModule.IsPerfect := by
  let M := moduleOf R ((pointValue hR).app _ F)
  have hM : valueTuple W F y = oneTuple R M := valueTuple_eq_pointValue hR F
  have e : ∀ n : ℤ, (sheafHomologyIn n W).obj (HomotopyCategory.mk y, HomotopyCategory.mk F) =
      (⟨R, M⟩ : SemifreePair k).ringHomologyIn n := fun n =>
    congrArg (fun P : SemifreePair k => P.ringHomologyIn n) (ofVertex_qcohSingle hR F)
  have hcoh : M.toDGModule.IsCoherent := by
    refine ⟨⟨a, b, fun n hn => (DGModule.homologyVanishes_iff_subsingleton n).2 ?_⟩,
      fun n => (DGModule.hasFiniteHomology_iff_finite n).2 ?_⟩
    · have h := hv n hn
      rw [e n] at h
      exact h
    · have h := hf n
      rw [e n] at h
      exact h
  obtain ⟨B⟩ := FreeGenerators.nonempty_of_isSemifree R.2
  have hfin : M.IsRetractOfFinite :=
    isRetractOfFinite_of_isCoherent_of_smooth (fun e he a ha => B.eq_zero_of_neg he ha)
      (DGModule.hasFiniteHomology_self_of_discrete hd) hd hsm hcoh
  rw [hM]
  exact fun _ => hfin.isPerfect

/-- The homology of a sheaf with coherent value at a point is finitely generated and bounded. -/
theorem finite_sheafHomologyIn_of_isCoherent {y : (dgPoints W : SSet.{u + 1}) _⦋0⦌}
    {F : (QCoh W : SSet.{u + 1}) _⦋0⦌}
    (h : ∀ a, ((valueTuple W F y).obj a).toDGModule.IsCoherent) :
    (∃ a b : ℤ, ∀ n, n < a ∨ b < n → Subsingleton ((sheafHomologyIn n W).obj
      (HomotopyCategory.mk y, HomotopyCategory.mk F)).module) ∧
      ∀ n : ℤ, Module.Finite ((sheafHomologyIn n W).obj
        (HomotopyCategory.mk y, HomotopyCategory.mk F)).ring ((sheafHomologyIn n W).obj
          (HomotopyCategory.mk y, HomotopyCategory.mk F)).module := by
  obtain ⟨R, hR⟩ : ∃ R, (dgPoints.algebra W).app _ y = algebraVertex R :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  let M := moduleOf R ((pointValue hR).app _ F)
  have hM : valueTuple W F y = oneTuple R M := valueTuple_eq_pointValue hR F
  have e : ∀ n : ℤ, (sheafHomologyIn n W).obj (HomotopyCategory.mk y, HomotopyCategory.mk F) =
      (⟨R, M⟩ : SemifreePair k).ringHomologyIn n := fun n =>
    congrArg (fun P : SemifreePair k => P.ringHomologyIn n) (ofVertex_qcohSingle hR F)
  rw [hM] at h
  obtain ⟨⟨a, b, hab⟩, hf⟩ : M.toDGModule.IsCoherent := h (0 : Fin 1)
  refine ⟨⟨a, b, fun n hn => ?_⟩, fun n => ?_⟩ <;> rw [e n]
  · exact (DGModule.homologyVanishes_iff_subsingleton n).1 (hab n hn)
  · exact (DGModule.hasFiniteHomology_iff_finite n).1 (hf n)

variable {W' : Prestack k} (g : W' ⟶ W)

/-- **The pushforward of a coherent sheaf along a closed immersion of affines** into a smooth affine
is perfect. -/
theorem isPerfectObject_of_isCoherent {y : AffineChart W} (hy : IsStronglyInitial y.1)
    {z : (dgPoints W' : SSet.{u + 1}) _⦋0⦌} (hz : IsStronglyInitial z)
    (hyd : ∀ n : ℤ, n ≠ 0 → (DGModule.self y.algebra.1.obj).HomologyVanishes n)
    (hsm : Algebra.Smooth k y.algebra.1.zeroHomology)
    (c : Edge y.1 ((dgPointsMap g).app _ z))
    {φ : y.algebra.1 ⟶ (algebraOf ((dgPoints.algebra W).app _ ((dgPointsMap g).app _ z))).1}
    (hφ : (dgPoints.algebra W).app _ c.edge = (algebraEdge φ).edge)
    (hs : Function.Surjective (CommDGAlgCat.zeroHomologyMap φ))
    {G : ((SSet.truncation 2).obj (QCoh W' : SSet.{u + 1})).HomotopyCategory ⥤
      ((SSet.truncation 2).obj (QCoh W : SSet.{u + 1})).HomotopyCategory}
    (a : mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback g)) ⊣ G)
    {M : (QCoh W' : SSet.{u + 1}) _⦋0⦌}
    (hM : ∀ a, ((valueTuple W' M z).obj a).toDGModule.IsCoherent)
    {F : (QCoh W : SSet.{u + 1}) _⦋0⦌}
    (hF : HomotopyCategory.mk F = G.obj (HomotopyCategory.mk M)) :
    IsPerfectObject W F := by
  have hT := isEquivalence_toAnimated k
  have hbij : ∀ n : ℤ, Function.Bijective ((counitHomologyIn g G a.counit n
      (HomotopyCategory.homMk c.toTruncated)).app (HomotopyCategory.mk M)).map :=
    fun n => bijective_counitHomologyIn_of_initial g hT
      (isPerfectArtinStack_of_isStronglyInitial hy).1.2.1
      ⟨_, (isEquivalence_dgPoints_fst hT W').isStronglyInitial_app hz⟩ (R := Set.univ)
      (fun _ _ _ _ => trivial) (isStronglyInitial_univ hy) (isStronglyInitial_univ hz) a _ n _
  have hR : (dgPoints.algebra W).app _ y.1 = algebraVertex y.algebra :=
    (algebraVertex_algebraOf _).symm
  have hring : ∀ n : ℤ, Function.Surjective ((counitHomologyIn g G a.counit n
      (HomotopyCategory.homMk c.toTruncated)).app (HomotopyCategory.mk M)).ring.hom := fun n =>
    surjective_counitHomologyIn_ring g a.counit n c _
      (surjective_sheafHomology_ring hR (algebraVertex_algebraOf _).symm c hφ hs _)
  obtain ⟨⟨b, b', hb⟩, hf⟩ := finite_sheafHomologyIn_of_isCoherent hM
  refine fun w => isPerfect_evaluation_of_edge (hy.nonempty_edge w).some
    (isPerfect_valueTuple_of_finite hR hyd hsm (a := b) (b := b') (fun n hn => ?_) fun n => ?_)
  · rw [hF]
    have : Subsingleton ((sheafHomologyIn n W').obj (HomotopyCategory.mk z,
      HomotopyCategory.mk M)).module := hb n hn
    exact Function.Injective.subsingleton (β := ((sheafHomologyIn n W').obj (HomotopyCategory.mk z,
      HomotopyCategory.mk M)).module) (hbij n).1
  · rw [hF]
    let K : (sheafHomologyIn n W).obj (HomotopyCategory.mk y.1, G.obj (HomotopyCategory.mk M)) ⟶
        (sheafHomologyIn n W').obj (HomotopyCategory.mk z, HomotopyCategory.mk M) :=
      (counitHomologyIn g G a.counit n (HomotopyCategory.homMk c.toTruncated)).app
        (HomotopyCategory.mk M)
    have : RingHomSurjective K.ring.hom.toRingHom := ⟨hring n⟩
    exact (K.semilinear.finite_iff_of_bijective (hbij n)).2 (hf n)

omit [CharZero k] in
/-- On `π₀` an edge is onto if, up to an invertible edge, an edge from an initial point to its end
is so. -/
theorem surjective_pointMap_of_edge {x y : W.points _⦋0⦌} (hx : IsStronglyInitial x)
    (e : Edge x y) (he : Function.Surjective (piZeroMap (W.proj.app _ e.edge)))
    {v w : W.points _⦋0⦌} (i : Edge x v) {j : Edge y w} (hj : IsInvertibleEdge j)
    (ε : Edge v w) :
    Function.Surjective (pointMap (animatedAlgebras.piZero k) W.proj ε).hom := by
  let π := animatedAlgebras.piZero k
  have : IsIso (pointMap π W.proj j) := isIso_homEquiv_of_isInvertibleEdge (hj.map _)
  obtain ⟨d⟩ := hx.nonempty_edge w
  refine surjective_of_comp_eq (i := pointMap π W.proj i) (g := pointMap π W.proj e)
    (j := pointMap π W.proj j) ?_ ((surjective_hom_piZero_iff (e.map W.proj)).2 he)
  rw [DerivedGeometry.pointMap_comp_of_isStronglyInitial π W.proj hx i ε d,
    DerivedGeometry.pointMap_comp_of_isStronglyInitial π W.proj hx e j d]

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- **The pushforward of a coherent sheaf on a closed subscheme of a smooth affine scheme has a
dual.** -/
theorem exists_exactPairing_of_isCoherent_of_isStronglyInitial {x : DiscretePoint W.proj}
    (hx : IsStronglyInitial x.pt) [Algebra.Smooth k x.R]
    {q : W'.points _⦋0⦌} (hq : IsStronglyInitial q)
    (e : Edge x.pt ((Hom.points g).app _ q))
    (he : Function.Surjective (piZeroMap (W.proj.app _ e.edge)))
    {M : (QCoh W' : SSet.{u + 1}) _⦋0⦌}
    (hM : ∀ z : (dgPoints W' : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial z →
      ∀ a, ((valueTuple W' M z).obj a).toDGModule.IsCoherent)
    {R : ColoursQCoh hm W' ⥤ ColoursQCoh hm W} (adj : pullbackColourMap hm g ⊣ R) :
    ∃ P, Nonempty (ExactPairing (R.obj ((hoToColours hm W').obj (HomotopyCategory.mk M))) P) := by
  have hT := isEquivalence_toAnimated k
  have := animatedAlgebras.quasicategory k
  have : Quasicategory W'.points := quasicategory_of_leftFibrations W'.property
  obtain ⟨y, ey, hey, hy, hyd⟩ := exists_chart_of_discretePoint hx
  obtain ⟨z, hz⟩ := exists_isStronglyInitial_dgPoints_of_point hT ⟨q, hq⟩
  obtain ⟨ez⟩ := hq.nonempty_edge z.1.1
  have hez : IsInvertibleEdge ez := hq.isInvertibleEdge
    ((isEquivalence_dgPoints_fst hT W').isStronglyInitial_app hz) ez
  obtain ⟨c⟩ := hy.nonempty_edge ((dgPointsMap g).app _ z)
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq ((c.map (dgPoints.algebra W)).ofEq
    (algebraVertex_algebraOf _).symm (algebraVertex_algebraOf _).symm)
  let π := animatedAlgebras.piZero k
  have iy : IsIso (pointMap π W.proj ey) := isIso_homEquiv_of_isInvertibleEdge (hey.map _)
  have hsm : Algebra.Smooth k y.algebra.1.zeroHomology :=
    Algebra.Smooth.of_equiv ((CommAlgCat.algEquivOfIso
      (x.ringIso.symm ≪≫ asIso (pointMap π W.proj ey))).trans (dgPoints.piZeroEquiv y.1).symm)
  have hs : Function.Surjective (CommDGAlgCat.zeroHomologyMap φ) :=
    surjective_zeroHomologyMap c hφ.symm (ε := c.map (dgPoints.point W)) rfl
      (surjective_pointMap_of_edge hx e he ey (j := ez.map (Hom.points g)) (hez.map _) _)
  exact exists_exactPairing_of_isPerfectObject g
    (isPerfectObject_of_isCoherent g hy hz hyd hsm c hφ.symm hs · (hM z hz)) adj

/-- **The direct image of a coherent sheaf along a closed map to a smooth stack** has a dual. -/
theorem exists_exactPairing_of_isCoherent {U V : Prestack k} (hV : IsArtinStack V)
    (hs : IsSmoothStack V) (p : U ⟶ V) (hp : leftFibrations (Hom.points p))
    (ha : IsAffineMorphismWith V.proj {e | Function.Surjective (piZeroMap e)} (Hom.points p))
    {M : (QCoh U : SSet.{u + 1}) _⦋0⦌} (hM : ∀ (y : (smoothPoints U : SSet.{u + 1}) _⦋0⦌) (a),
      ((valueTuple U M y.1).obj a).toDGModule.IsCoherent)
    {S : ColoursQCoh hm U ⥤ ColoursQCoh hm V} (adj : pullbackColourMap hm p ⊣ S) :
    ∃ P, Nonempty (ExactPairing (S.obj ((hoToColours hm U).obj (HomotopyCategory.mk M))) P) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory U.points := quasicategory_of_leftFibrations U.property
  have : Quasicategory V.points := quasicategory_of_leftFibrations V.property
  have ha' : IsAffineMorphism (Hom.points p) := fun x => (ha.exists_initial x).imp fun _ h => h.1
  refine exists_exactPairing_of_smoothPoints hV hs fun w hw => ?_
  let t := Prestack.pointSlice.toBase V w.pt
  have ht : leftFibrations (Hom.points t) := pointSlice.leftFibrations_points V w.pt
  let g := strictPullback.fst t p hp
  let l := strictPullback.snd t p hp
  have hsq := strictPullback.isPullback_points t p hp
  have hg : leftFibrations (Hom.points g) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) hsq.flip hp
  have hga : IsAffineMorphism (Hom.points g) := ha'.of_isPullback_over hp V.property
    (by rw [Hom.points_proj t]; exact (Prestack.pointSlice V w.pt).property) hsq.flip
  obtain ⟨Γ, adjΓ, -⟩ := exists_affineProjection hm g hg hga
  obtain ⟨e, -, -, hE⟩ := exists_baseChangeSquare hm p hp ha' t
    (strictPullback.condition t p hp).symm hsq.flip
  have : Algebra.Smooth k (DiscretePoint.identity w).R := DiscretePoint.algebra_smooth hs w hw
  let x₀ : DiscretePoint (Prestack.pointSlice V w.pt).proj := DiscretePoint.identity w
  have hx₀ : IsStronglyInitial x₀.pt := HomInitial.isStronglyInitial_identity w.pt
  obtain ⟨q, c, hq, hc⟩ := ha.exists_edge_pullback surjective_piZeroMap_δ_one
    surjective_piZeroMap_of_isInvertibleEdge V.property ht hx₀
  let q₀ : (strictPullback t p hp).points _⦋0⦌ := q
  have hc' : Function.Surjective (piZeroMap ((Prestack.pointSlice V w.pt).proj.app _ c.edge)) :=
    (congrArg (fun m : (Prestack.pointSlice V w.pt).points ⟶ animatedAlgebras k =>
      Function.Surjective (piZeroMap (m.app _ c.edge))) (Hom.points_proj t)).mp hc
  let M' : (QCoh (strictPullback t p hp) : SSet.{u + 1}) _⦋0⦌ := (underlyingPullback l).app _ M
  have hM' (z : (dgPoints (strictPullback t p hp) : SSet.{u + 1}) _⦋0⦌)
      (hz : IsStronglyInitial z) : ∀ a, ((valueTuple _ M' z).obj a).toDGModule.IsCoherent :=
    (congrArg (fun T => ∀ a, (T.obj a).toDGModule.IsCoherent) (valueTuple_pullback l M z)).mpr
      (hM ⟨(dgPointsMap l).app _ z, Prestack.mem_smoothPoints_of_isSmoothPoint
        (isSmoothPoint_of_isPullback (Hom.points p) (Hom.points_proj p) hw hsq
          ((isEquivalence_dgPoints_fst (isEquivalence_toAnimated k) _).isStronglyInitial_app hz))⟩)
  obtain ⟨P, ⟨_⟩⟩ := exists_exactPairing_of_isCoherent_of_isStronglyInitial g (x := x₀) hx₀
    (q := q₀) hq c hc' hM' adjΓ
  let j : (pullbackColourMap hm t).obj (S.obj ((hoToColours hm U).obj (HomotopyCategory.mk M))) ≅
      Γ.obj ((hoToColours hm (strictPullback t p hp)).obj (HomotopyCategory.mk M')) :=
    @asIso _ _ _ _ _ (hE adj adjΓ _) ≪≫ Γ.mapIso ((Tori.hoToColoursSquare hm l).symm.app _)
  exact ⟨P, ⟨exactPairingCongrLeft j⟩⟩

end SatakeTheory.CoarseFunctor

end
