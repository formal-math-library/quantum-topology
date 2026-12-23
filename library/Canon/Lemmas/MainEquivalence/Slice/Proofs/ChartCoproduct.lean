import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.DerivedGeometry.IntegralTransform.MonoidalPullback
import Canon.Lemmas.MainEquivalence.DirectImage.Proofs.FixedFunctions
import Canon.Lemmas.MainEquivalence.Slice.DiscreteClasses

/-!
# Base changes to charts are coproducts

Let `f : U ⟶ V` be a map of prestacks and `z` an initial point of `U`.  The initial point of the
base change of `U` to a chart `x` of `V` is the coproduct of `x` and the image of `z`.  A map
`h : U ⟶ U` over `V` acts on it.

## Main definitions and results

* `MainEquivalence.chartPoint`: the image in `V` of a point of the base change.
* `MainEquivalence.exists_chartCoproduct`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
open LanglandsSpectral SatakeTheory.MainEquivalence
open Limits (pullback.fst pullback.snd)

noncomputable section

namespace MainEquivalence

/-- The map of an edge does not see an equality of its end. -/
theorem hom_ofEq {k : Type u} [CommRing k] {P : SSet.{u + 1}} {p : P ⟶ animatedAlgebras k}
    {x : DiscretePoint p} {y y' : P _⦋0⦌} {R : CommAlgCat.{u} k} (hy : p.app _ y = discreteVertex R)
    (hy' : p.app _ y' = discreteVertex R) (h : y = y') (e : Edge x.pt y) :
    DiscretePoint.hom (y := ⟨y', R, hy'⟩) (e.ofEq rfl h) =
      DiscretePoint.hom (y := ⟨y, R, hy⟩) e := by
  subst h
  rfl

/-- Composites with an edge do not see an equality of its source. -/
theorem homotopyHom_ofEq_comp {P : SSet.{u}} {x x' y z : P _⦋0⦌} (h : x = x') (e : Edge x y)
    (e' : Edge x' z) (t : homotopyObj y ⟶ homotopyObj z) :
    homotopyHom (e.ofEq h rfl) ≫ t = homotopyHom e' ↔
      homotopyHom e ≫ t = homotopyHom (e'.ofEq h.symm rfl) := by
  subst h
  rfl

/-- The constant paths at an initial point are an initial point of the path replacement. -/
theorem isStronglyInitial_incl {k : Type u} [CommRing k] {U V : Prestack k} (f : U ⟶ V)
    {z : U.points _⦋0⦌} (hz : IsStronglyInitial z) :
    IsStronglyInitial ((Hom.points (pathReplacement.incl f)).app _ z) := by
  refine (isStronglyInitial_app_iff_of_trivialFibration
    (InfinityCat.pathFibreProduct.trivialFibrations_snd_id f.hom V.property) _).1 ?_
  have e : Hom.points (pathReplacement.incl f) ≫ Hom.points (fibreProduct.snd (𝟙 V) f) = 𝟙 _ :=
    congrArg Hom.points (pathReplacement.incl_snd f)
  change IsStronglyInitial ((Hom.points (fibreProduct.snd (𝟙 V) f)).app _ _)
  rw [← NatTrans.comp_app_apply, e]
  exact hz

variable {k : Type u} [Field k] {U V : Prestack k} {f : U ⟶ V} {x : DiscretePoint V.proj}

/-- The point of `V` of a point of the base change to a chart. -/
def chartPoint (q : DiscretePoint (chartBaseChange x f).hom) : DiscretePoint V.proj :=
  ⟨(Hom.points (pathReplacement.proj f)).app _ ((pullback.snd (chartMap V x.pt) _).app _ q.pt), q.R,
    (congrArg (fun h : _ ⟶ V.points => V.proj.app _ (h.app _ q.pt))
      Limits.pullback.condition.symm).trans q.over⟩

/-- The edge from the chart to the point of `V` of a point of the base change. -/
abbrev chartEdge (q : DiscretePoint (chartBaseChange x f).hom) : Edge x.pt (chartPoint q).pt :=
  underEdge (w := x.pt) (π := Hom.points (pathReplacement.proj f)) q.pt

/-- The edge from the chart has the map of algebras of the base change. -/
theorem hom_chartEdge (q : DiscretePoint (chartBaseChange x f).hom)
    (e : Edge (DiscretePoint.identity x).pt ((pullback.fst (chartMap V x.pt)
      (Hom.points (pathReplacement.proj f))).app _ q.pt)) :
    DiscretePoint.hom (chartEdge q) =
      DiscretePoint.hom (x := DiscretePoint.identity x) (y := q.map _ rfl) e := by
  let l : DiscretePoint (altSlice.forget (SSet.const x.pt : Δ[0] ⟶ V.points) ≫ V.proj) :=
    q.map (pullback.fst (chartMap V x.pt) (Hom.points (pathReplacement.proj f))) rfl
  refine Eq.trans ?_ (DiscretePoint.hom_slicePointEdge x l e)
  exact hom_ofEq (x := x) (l.map (altSlice.forget _) rfl).over (chartPoint q).over
    (congrArg (fun h : _ ⟶ V.points => h.app _ q.pt) Limits.pullback.condition)
    (slicePointEdge l.pt)

variable {z : DiscretePoint U.proj} (hz : IsStronglyInitial z.pt)
  {q : DiscretePoint (chartBaseChange x f).hom} (hq : IsStronglyInitial q.pt)

include hz hq in
/-- **The base change to a chart is a coproduct** of the chart and the image of an initial point,
and maps over `V` act on it. -/
theorem exists_chartCoproduct :
    ∃ α : Edge ((Hom.points f).app _ z.pt) (chartPoint q).pt,
      (∀ (y : DiscretePoint V.proj) (e : Edge ((Hom.points f).app _ z.pt) y.pt)
        (e' : Edge x.pt y.pt), ∃! t : homotopyObj (chartPoint q).pt ⟶ homotopyObj y.pt,
          homotopyHom α ≫ t = homotopyHom e ∧ homotopyHom (chartEdge q) ≫ t = homotopyHom e') ∧
      ∀ (h : U ⟶ U) (w : h ≫ f = f) (ι : Edge z.pt ((Hom.points h).app _ z.pt))
        (a : Edge q.pt (q.map (chartBaseChangeMap x h w).left (Over.w _)).pt),
        ∃ ψ : Edge (chartPoint q).pt (chartPoint q).pt, DiscretePoint.hom ψ =
            DiscretePoint.hom (y := q.map (chartBaseChangeMap x h w).left (Over.w _)) a ∧
          homotopyHom α ≫ homotopyHom ψ = homotopyHom ((ι.map (Hom.points f)).ofEq rfl (congrArg
            (fun h : U ⟶ V => (Hom.points h).app _ z.pt) w)) ≫ homotopyHom α ∧
          homotopyHom (chartEdge q) ≫ homotopyHom ψ = homotopyHom (chartEdge q) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations V.property
  let π := Hom.points (pathReplacement.proj f)
  have hπ : leftFibrations π := pathReplacement.leftFibrations_points f
  have hz' := isStronglyInitial_incl f hz
  have hzπ : π.app _ ((Hom.points (pathReplacement.incl f)).app _ z.pt) =
      (Hom.points f).app _ z.pt :=
    congrArg (fun h : U ⟶ V => (Hom.points h).app _ z.pt) (pathReplacement.incl_proj f)
  obtain ⟨ε⟩ := hz'.nonempty_edge ((pullback.snd (chartMap V x.pt) π).app _ q.pt)
  refine ⟨(ε.map π).ofEq hzπ rfl, fun y e e' => ?_, fun h w ι a => ?_⟩
  · refine (existsUnique_congr fun t => and_congr_left' (homotopyHom_ofEq_comp _ _ _ t)).2 ?_
    exact existsUnique_of_isStronglyInitial hπ hz' hq ε _ _
  · let H := Hom.points (pathReplacementMap h w)
    have hH : H ≫ π = π := congrArg Hom.points (pathReplacementMap_proj h w)
    let κ : Edge ((Hom.points (pathReplacement.incl f)).app _ z.pt)
        (H.app _ ((Hom.points (pathReplacement.incl f)).app _ z.pt)) :=
      (ι.map (Hom.points (pathReplacement.incl f))).ofEq rfl (congrArg
        (fun h : U ⟶ pathReplacement f => (Hom.points h).app _ z.pt)
          (incl_pathReplacementMap h w)).symm
    obtain ⟨ψ, hψ, ⟨c, ⟨t₁⟩, ⟨t₂⟩⟩, t₃⟩ := exists_edge_of_map (w := x.pt) hz' ε H hH κ a
    refine ⟨ψ, ?_, ?_, (TwoCells.nonempty_compStruct_iff _ _ _).1 t₃⟩
    · let r : (chartBaseChange x f).left ⟶ V.points := pullback.snd (chartMap V x.pt) π ≫ π
      have hr : r ≫ V.proj = (chartBaseChange x f).hom :=
        (congrArg (· ≫ V.proj) (Limits.pullback.condition (f := chartMap V x.pt) (g := π))).symm
      let q' := q.map (chartBaseChangeMap x h w).left (Over.w _)
      have hq' : r.app _ q'.pt = (chartPoint q).pt :=
        (a.map r).tgt_eq.symm.trans ((congrArg (V.points.δ 0) hψ.symm).trans ψ.tgt_eq)
      refine (congrArg (DiscretePoint.hom (x := chartPoint q) (y := chartPoint q))
        (Edge.ext hψ : ψ = (a.map r).ofEq rfl hq')).trans ?_
      exact (hom_ofEq (x := chartPoint q) (q'.map r hr).over (chartPoint q).over hq'
        (a.map r)).trans (DiscretePoint.hom_map a r hr)
    · have h₁ := (TwoCells.nonempty_compStruct_iff ((ε.map π).ofEq hzπ rfl) ψ (c.ofEq hzπ rfl)).1
        ⟨t₁.ofEq rfl rfl rfl⟩
      have h₂ := (TwoCells.nonempty_compStruct_iff ((ι.map (Hom.points f)).ofEq rfl (congrArg
        (fun h : U ⟶ V => (Hom.points h).app _ z.pt) w)) ((ε.map π).ofEq hzπ rfl)
          (c.ofEq hzπ rfl)).1 ⟨t₂.ofEq (congrArg (fun h : U ⟶ V => (Hom.points h).app _ ι.edge)
            (pathReplacement.incl_proj f)) rfl rfl⟩
      exact h₁.trans h₂.symm

end MainEquivalence
