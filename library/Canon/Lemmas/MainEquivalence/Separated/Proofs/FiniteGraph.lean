/-
The graph of a smooth affine over a smooth stack is finite on charts if isomorphisms extend.
-/
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.DerivedGeometry.BaseChange.PointSlice
import Canon.Lemmas.MainEquivalence.Separated.GraphArcs
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Rigid.Proofs.SmoothBaseChange

/-!
# Finite graphs

Let `s : S ⟶ Y` be a map from a smooth affine to a smooth stack.  If isomorphisms over `k⸨X⸩`
between points of `Y` over `k⟦X⟧` and images of points of `S` over `k⟦X⟧` extend, the graph of `s`
is finite over each smooth affine chart of `S × Y`.

## Main results

* `MainEquivalence.ExtendsOver.exists_finite_hom`: the theorem.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral
open Limits (pullback.fst pullback.snd)
open SatakeTheory.CoarseFunctor (isSmoothOverBase_of_edge isSmoothOverBase_prod)
open scoped PowerSeries LaurentSeries

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k]

/-- **The base change of a smooth affine to a smooth affine chart** is a smooth affine. -/
theorem smooth_chartBaseChange {U V : Prestack k} (f : U ⟶ V) {x : U.points _⦋0⦌}
    (hx : IsStronglyInitial x) (hs : animatedAlgebras.IsSmoothOverBase (U.proj.app _ x))
    (w : DiscretePoint V.proj) (hw : IsSmoothPoint V w.pt)
    (q : DiscretePoint (chartBaseChange w f).hom) (hq : IsStronglyInitial q.pt) :
    Algebra.Smooth k q.R := by
  have := animatedAlgebras.quasicategory k
  have hU : ∀ W : Prestack k, Quasicategory W.points := fun W ↦ quasicategory_of_leftFibrations W.2
  have := hU U
  have := hU V
  have := hU (pathReplacement f)
  let m := Hom.points (pathReplacement.proj f)
  have hm : m ≫ V.proj = (pathReplacement f).proj := Hom.points_proj _
  have E : InfinityCat.IsEquivalence (Hom.points (fibreProduct.snd (𝟙 V) f)) :=
    isEquivalence_of_trivialFibration _ fun _ ↦ by
      exact InfinityCat.pathFibreProduct.trivialFibrations_snd_id f.hom V.property _
        (MorphismProperty.monomorphisms.infer_property _)
  obtain ⟨c, hc⟩ := (exists_isStronglyInitial_iff_of_isEquivalence E).2 ⟨x, hx⟩
  have hsc : animatedAlgebras.IsSmoothOverBase ((m ≫ V.proj).app _ c) := by
    obtain ⟨e⟩ := hx.nonempty_edge ((Hom.points (fibreProduct.snd (𝟙 V) f)).app _ c)
    have he := hx.isInvertibleEdge (E.isStronglyInitial_app hc) e
    have h := isSmoothOverBase_of_edge hs (e.map U.proj)
      (animatedAlgebras.isSmooth_of_isInvertibleEdge _ (he.map _))
    have h' : (Hom.points (fibreProduct.snd (𝟙 V) f)) ≫ U.proj = m ≫ V.proj :=
      (Hom.points_proj _).trans hm.symm
    exact (congrArg (fun φ : (pathReplacement f).points ⟶ animatedAlgebras k ↦
      animatedAlgebras.IsSmoothOverBase (φ.app _ c)) h').mp h
  obtain ⟨d, hd, hds⟩ := exists_smooth_pullback hw m (hm ▸ (pathReplacement f).2) hc
  obtain ⟨e⟩ := hc.nonempty_edge ((pullback.fst m (chartMap V w.pt)).app _ d)
  have hsd := isSmoothOverBase_of_edge hsc ((e.map m).map V.proj) (hds e)
  let i := Limits.pullbackSymmetry m (chartMap V w.pt)
  have hp : (chartBaseChange w f).hom = pullback.snd (chartMap V w.pt) m ≫ m ≫ V.proj :=
    Limits.pullback.condition_assoc _
  have hpl : leftFibrations (chartBaseChange w f).hom := by
    rw [hp, hm]
    exact MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _
      (MorphismProperty.pullback_snd (P := leftHornInclusions.{u + 1}.rlp) _ _
        (altSlice.leftFibrations_forget _)) (pathReplacement f).2
  have hi : i.hom ≫ (chartBaseChange w f).hom = pullback.fst m _ ≫ m ≫ V.proj := by
    rw [hp]
    exact Limits.pullbackSymmetry_hom_comp_snd_assoc _ _ _
  have := quasicategory_of_leftFibrations hpl
  have hd' := (isStronglyInitial_app_iff_of_isIso i.hom d).2 hd
  have hsd' : animatedAlgebras.IsSmoothOverBase ((chartBaseChange w f).hom.app _ (i.hom.app _ d)) :=
    (congrArg (fun φ : Limits.pullback m (chartMap V w.pt) ⟶ animatedAlgebras k ↦
      animatedAlgebras.IsSmoothOverBase (φ.app _ d)) hi).mpr hsd
  obtain ⟨j⟩ := hd'.nonempty_edge q.pt
  obtain ⟨e, he⟩ := q.over ▸ isSmoothOverBase_of_edge hsd' (j.map _)
    (animatedAlgebras.isSmooth_of_isInvertibleEdge _ ((hd'.isInvertibleEdge hq j).map _))
  exact RingHom.smooth_algebraMap.1
    (DiscreteValues.algebraMap_of_piZeroMap RingHom.Smooth.respectsIso (A := q.R) e he.2)

/-- **The graph of a smooth affine over a smooth stack is finite on charts** if isomorphisms over
formal arcs extend. -/
theorem ExtendsOver.exists_finite_hom [IsAlgClosed k] [CharZero k] {S Y : Prestack k}
    (hY : IsSmoothStack Y) {x : S.points _⦋0⦌} (hx : IsStronglyInitial x)
    (hxs : animatedAlgebras.IsSmoothOverBase (S.proj.app _ x)) {s : S ⟶ Y}
    (hs : ExtendsOver (CommAlgCat.ofHom (Algebra.algHom k k⟦X⟧ k⸨X⸩)) s)
    (w : DiscretePoint (Prestack.prod S Y).proj) (hw : IsSmoothPoint (Prestack.prod S Y) w.pt) :
    ∃ (q : DiscretePoint (chartBaseChange w (Prestack.prod.lift (𝟙 S) s)).hom)
      (e : Edge (DiscretePoint.identity w).pt ((pullback.fst (chartMap (Prestack.prod S Y) w.pt)
        (Hom.points (pathReplacement.proj (Prestack.prod.lift (𝟙 S) s)))).app _ q.pt)),
      IsStronglyInitial q.pt ∧
        (DiscretePoint.hom (x := DiscretePoint.identity w) (y := q.map _ rfl) e).hom.Finite := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations (Prestack.prod S Y).property
  have := w.algebra_smooth_of_isSmoothOverBase (isSmoothOverBase_prod hY hx hxs hw)
  obtain ⟨q, hq⟩ := SatakeTheory.CoarseFunctor.exists_discretePoint_chartBaseChange
    (Prestack.prod.lift (𝟙 S) s) hx hxs w hw
  have := smooth_chartBaseChange (Prestack.prod.lift (𝟙 S) s) hx hxs w hw q hq
  have := pointSlice.quasicategory_base (Prestack.prod S Y)
  obtain ⟨e⟩ : Nonempty (Edge (DiscretePoint.identity w).pt
      ((pullback.fst (chartMap (Prestack.prod S Y) w.pt) (Hom.points
        (pathReplacement.proj (Prestack.prod.lift (𝟙 S) s)))).app _ q.pt)) :=
    (HomInitial.isStronglyInitial_identity w.pt).nonempty_edge _
  refine ⟨q, e, hq, ?_⟩
  have h := (liftsOver_graph hs).finite_hom (Prestack.prod S Y).property
    (pathReplacement.leftFibrations_points _) w q hq e
  with_reducible exact h

end MainEquivalence
