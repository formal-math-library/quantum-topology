import Canon.Lemmas.InfinityCat.RestrictsPullback
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.AtlasOverChart
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.PoleModel
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Bounds.AffineBaseChange
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.TorsorRetract

/-!
# Torsors over smooth stacks

A torsor of a smooth affine group scheme is smooth and affine over its base.  So the torsor over a
smooth perfect Artin stack with an affine scheme as atlas is a stack of the same kind.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.2, Section 4.

## Main results

* `SatakeTheory.CoarseFunctor.isDerivedStack_strictPullback`: strict pullbacks of derived stacks.
* `SatakeTheory.CoarseFunctor.exists_discretePoint_pullback`: the chart of a smooth affine map.
* `SatakeTheory.CoarseFunctor.isPerfectArtinStack_torsor`: the theorem.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial SSet InfinityCat
open InfinityCat.LeftLocalization (Restricts)
open DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- **The strict pullback** of derived stacks is a derived stack. -/
theorem isDerivedStack_strictPullback {k : Type u} [CommRing k] {U Y Z : Prestack k} (f : U ⟶ Z)
    (g : Y ⟶ Z) (hg : leftFibrations (Hom.points g)) (hU : IsDerivedStack U.obj)
    (hY : IsDerivedStack Y.obj) (hZ : IsDerivedStack Z.obj) :
    IsDerivedStack (strictPullback f g hg).obj := by
  refine (isDerivedStack_iff (strictPullback f g hg).property).2 fun c =>
    isLocalAlong_of_restricts (strictPullback f g hg).property ?_
  have h {W : Prestack k} (hW : IsDerivedStack W.obj) : Restricts c.inclusion W.obj :=
    (isLocalAlong_iff_restricts c.inclusion hW.1).1 ((isDerivedStack_iff hW.1).1 hW c)
  have hU' : Restricts c.inclusion (Over.mk (Hom.points f ≫ Z.obj.hom)) := by
    rw [show Hom.points f ≫ Z.obj.hom = U.proj from Hom.points_proj f]
    exact h hU
  let i := pullbackSymmetry (Hom.points f) (Hom.points g)
  refine Restricts.of_trivialFibration
    (W := Over.mk (pullback.snd (Hom.points g) (Hom.points f) ≫ Hom.points f ≫ Z.obj.hom))
    (Over.homMk i.hom ?_) ?_ ?_
    (Restricts.pullback g.hom hg hY.1 hZ.1 (Hom.points f) (h hY) (h hZ) hU')
  · change i.hom ≫ pullback.snd _ _ ≫ Hom.points f ≫ Z.proj = pullback.fst _ _ ≫ U.proj
    rw [Hom.points_proj, ← Category.assoc, pullbackSymmetry_hom_comp_snd]
  · exact MorphismProperty.rlp_of_isIso _ i.hom
  · exact MorphismProperty.rlp_of_isIso _ i.hom

variable {k : Type u} [Field k]

/-- The path replacement of an affine map with smooth base changes has smooth base changes. -/
theorem isAffineMorphismWith_pathReplacement_proj {V X : Prestack k} (f : V ⟶ X)
    (hf : IsAffineMorphismWith X.proj {e | animatedAlgebras.IsSmooth e} (Hom.points f)) :
    IsAffineMorphismWith X.proj {e | animatedAlgebras.IsSmooth e}
      (Hom.points (pathReplacement.proj f)) := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base V
  have := pointSlice.quasicategory_base X
  have := pointSlice.quasicategory_base (pathReplacement f)
  have hw : Hom.points (pathReplacement.incl f) ≫ Hom.points (pathReplacement.proj f) =
      Hom.points f := congrArg Hom.points (pathReplacement.incl_proj f)
  refine isAffineMorphismWith_of_forall isSmooth_δ_one animatedAlgebras.isSmooth_of_isInvertibleEdge
    X.property (by rw [Hom.points_proj]; exact (pathReplacement f).property) fun y => ?_
  have hσ : leftFibrations (chartMap X y) := altSlice.leftFibrations_forget _
  obtain ⟨v, e, hv, he⟩ := hf.exists_edge_pullback isSmooth_δ_one
    animatedAlgebras.isSmooth_of_isInvertibleEdge X.property hσ
    (HomInitial.isStronglyInitial_identity y)
  obtain ⟨m, hm, hm₁⟩ : ∃ m : pullback (chartMap X y) (Hom.points f) ⟶
      pullback (chartMap X y) (Hom.points (pathReplacement.proj f)),
      IsEquivalence m ∧ m ≫ pullback.fst _ _ = pullback.fst _ _ :=
    ⟨_, isEquivalence_pullback_map_snd hσ hw
      (isEquivalence_points_of_isPointwiseEquivalence (isPointwiseEquivalence_of_section
        (pathReplacement.incl_snd f)
        (InfinityCat.pathFibreProduct.trivialFibrations_snd_id f.hom X.property))),
      (pullback.lift_fst _ _ _).trans (Category.comp_id _)⟩
  exact ⟨_, _, _, _, e.ofEq rfl (ConcreteCategory.congr_hom (NatTrans.congr_app hm₁ (op ⦋0⦌))
    v).symm, hσ, HomInitial.isStronglyInitial_identity y, SSet.yonedaEquiv_const y,
    hm.isStronglyInitial_app hv, he⟩

/-- **The chart of a smooth affine map** over a chart of its target. -/
theorem exists_discretePoint_pullback {X T W : SSet.{u + 1}} {p : X ⟶ animatedAlgebras k}
    (hp : leftFibrations p) {σ : T ⟶ X} (hσ : leftFibrations σ) {π : W ⟶ X}
    (hπ : leftFibrations π) (hf : IsAffineMorphismWith p {e | animatedAlgebras.IsSmooth e} π)
    {x : DiscretePoint (σ ≫ p)} (hx : IsStronglyInitial x.pt) :
    ∃ (q : DiscretePoint (pullback.fst σ π ≫ σ ≫ p))
      (e : SSet.Edge x.pt ((pullback.fst σ π).app _ q.pt)),
      IsStronglyInitial q.pt ∧ (DiscretePoint.hom (x := x) (y := q.map (pullback.fst σ π) rfl)
        e).hom.toRingHom.Smooth := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hp
  have := quasicategory_of_leftFibrations hσ
  have := quasicategory_of_leftFibrations hπ
  obtain ⟨v, e, hv, he⟩ := hf.exists_edge_pullback isSmooth_δ_one
    animatedAlgebras.isSmooth_of_isInvertibleEdge hp hσ hx
  have hfst : leftFibrations (pullback.fst σ π) :=
    MorphismProperty.pullback_fst (P := leftHornInclusions.{u + 1}.rlp) σ π hπ
  have := quasicategory_of_leftFibrations hfst
  obtain ⟨q, j, hj⟩ := exists_discretePoint_of_isTruncated
    (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hfst
      (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hσ hp)) v
    (isTruncated_of_isFlat ((e.map (σ ≫ p)).ofEq x.over rfl) he.1
      (isTruncated_discreteVertex x.R))
  obtain ⟨I⟩ := IsInvertibleEdge.nonempty_invStruct hj
  obtain ⟨e'⟩ := hx.nonempty_edge ((pullback.fst σ π).app _ q.pt)
  obtain ⟨t⟩ := hx.nonempty_compStruct e (j.map (pullback.fst σ π)) e'
  have h : animatedAlgebras.IsSmooth (e'.map (σ ≫ p)).edge :=
    animatedAlgebras.IsSmooth.comp (t.map (σ ≫ p)) he
      (animatedAlgebras.isSmooth_of_isInvertibleEdge _ ((hj.map (pullback.fst σ π)).map (σ ≫ p)))
  exact ⟨q, e', hv.of_invStruct (I.ofEq rfl), DiscretePoint.smooth_hom _ h⟩

variable [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  {Y B : Prestack k} {η : classifyingPoints k H ⟶ B.obj} (hη : IsClassifyingStack k H η)
  (v : Y ⟶ B)

include hη

/-- Torsors of smooth affine group schemes are smooth and affine. -/
theorem isAffineMorphismWith_torsor_proj :
    IsAffineMorphismWith Y.proj {e | animatedAlgebras.IsSmooth e}
      (Hom.points (torsor.proj η v)) := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base Y
  have := pointSlice.quasicategory_base B
  have := pointSlice.quasicategory_base (pointSlice B (η.left.app _ (trivialTorsor k H)))
  have := pointSlice.quasicategory_base (torsor η v)
  have hp := pointSlice.leftFibrations_points B (η.left.app _ (trivialTorsor k H))
  refine isAffineMorphismWith_of_isPullback (F := 𝟙 _) (G := Hom.points v) isSmooth_δ_one
    animatedAlgebras.isSmooth_of_isInvertibleEdge B.property Y.property hp
    (isSmoothPoint_trivialTorsor hη) (by rw [Category.comp_id]; exact Hom.points_proj v)
    (strictPullback.isPullback_points v _ hp).flip fun y => ?_
  let h : altSlice (SSet.const y : Δ[0] ⟶ Y.points) ⟶
      altSlice (SSet.const ((Hom.points v).app _ y) : Δ[0] ⟶ B.points) :=
    altSlice.postcomp (Hom.points v) (const_comp _ _)
  exact ⟨_, _, altSlice.forget _, altSlice.forget _, h, identityPoint y,
    altSlice.leftFibrations_forget _, altSlice.leftFibrations_forget _,
    altSlice.postcomp_forget _ _, isEquivalence_slice_map v y,
    HomInitial.isStronglyInitial_identity y, SSet.yonedaEquiv_const y⟩

/-- **The torsor over a smooth perfect Artin stack** with an affine scheme as atlas is one. -/
theorem isPerfectArtinStack_torsor (hY : IsPerfectArtinStack Y) (x : DiscretePoint Y.proj)
    [Algebra.Smooth k x.R] (hx : IsSmoothPoint Y x.pt)
    (hcov : ∀ y : Y.points _⦋0⦌, ∃ (y' : Y.points _⦋0⦌) (c : SSet.Edge y y'),
      Y.proj.app _ c.edge ∈ etaleCoverings k ∧ Nonempty (SSet.Edge x.pt y')) :
    IsPerfectArtinStack (torsor η v) ∧ IsSmoothStack (torsor η v) ∧
      ∃ y : DiscretePoint (torsor η v).proj, Algebra.Smooth k y.R ∧
        IsSmoothAtlas (torsor η v) (fun _ : PUnit.{u + 2} => y.pt) ∧
        ∀ z : (torsor η v).points _⦋0⦌,
          ∃ (z' : (torsor η v).points _⦋0⦌) (c : SSet.Edge z z'),
            (torsor η v).proj.app _ c.edge ∈ etaleCoverings k ∧ Nonempty (SSet.Edge y.pt z') := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base Y
  obtain ⟨q, e, hq, he⟩ := exists_discretePoint_pullback Y.property
    (altSlice.leftFibrations_forget _) (pathReplacement.leftFibrations_points (torsor.proj η v))
    (isAffineMorphismWith_pathReplacement_proj _ (isAffineMorphismWith_torsor_proj hη v))
    (x := DiscretePoint.identity x) (HomInitial.isStronglyInitial_identity x.pt)
  obtain ⟨hA, hS, y, hy, hat, hc, -⟩ := isArtinStack_over_chart (torsor.proj η v)
    (isDerivedStack_strictPullback v _ _ hY.1.1 (isDerivedStack_pointSlice hη.2.1 _) hη.2.1)
    x hx q hq e he hcov
  exact ⟨isPerfectArtinStack_of_isAffineMorphism _ (isAffineMorphism_torsor_proj v hη).2 hA hY, hS,
    y, hy, hat, hc⟩

end SatakeTheory.CoarseFunctor

end
