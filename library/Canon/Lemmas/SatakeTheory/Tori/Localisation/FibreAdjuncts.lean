import Canon.Lemmas.InfinityCat.AdjunctionOverFibre
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.InvertibleClass

/-!
# Adjuncts over a base that are invertible in a fibre

Let `F` be left adjoint to `G` over a base.  An arrow `F V ⟶ W` of a fibre through which all such
arrows of the fibre factor uniquely has an invertible adjunct `V ⟶ G W`.

## Main results

* `SatakeTheory.exists_isIso_homEquiv_of_fibre`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace SatakeTheory

open SSet.Truncated (HomotopyCategory)

variable {T : SSet.{u}} {M N : SSet.QCat.{u}} {m : M.obj ⟶ T} {n : N.obj ⟶ T}
  [InnerFibration m] [InnerFibration n] {F : M ⟶ N} {G : N ⟶ M} {adj : InfinityCat.Adjunction F G}
  (hadj : adj.IsOver m n) {x : T _⦋0⦌}

/-- **Adjuncts of couniversal arrows of a fibre are invertible.** -/
theorem exists_isIso_homEquiv_of_fibre {V : (fibre m x : SSet.{u}) _⦋0⦌}
    {W : (fibre n x : SSet.{u}) _⦋0⦌} (e : Edge ((fibreMap F.hom hadj.1 x).app _ V) W)
    (h : ∀ c : (fibre m x : SSet.{u}) _⦋0⦌, Function.Bijective
      fun k : HomotopyCategory.mk (V := (truncation 2).obj (fibre m x : SSet.{u})) c ⟶
          HomotopyCategory.mk V =>
        (Truncated.mapHomotopyCategory ((truncation 2).map (fibreMap F.hom hadj.1 x))).map k ≫
          HomotopyCategory.homMk e.toTruncated) :
    ∃ e' : Edge (F.hom.app _ V.1) W.1, e'.edge = e.edge.1 ∧
      IsIso (adj.homotopyCategoryAdjunction.homEquiv (HomotopyCategory.mk V.1)
        (HomotopyCategory.mk W.1) (HomotopyCategory.homMk e'.toTruncated)) := by
  have := quasicategory_fibre m x
  obtain ⟨a, ha, -⟩ := hadj.exists_fibreAdjunction_unit x
  have hi : IsIso (a.homotopyCategoryAdjunction.homEquiv (HomotopyCategory.mk V)
      (HomotopyCategory.mk W) (HomotopyCategory.homMk e.toTruncated)) := by
    refine isIso_of_yoneda_map_bijective _ fun c => ?_
    obtain ⟨c, rfl⟩ := HomotopyCategory.mk_surjective c
    exact (congrArg Function.Bijective (funext fun k =>
      a.homotopyCategoryAdjunction.homEquiv_naturality_left k _)).mp
        ((a.homotopyCategoryAdjunction.homEquiv (HomotopyCategory.mk c)
          (HomotopyCategory.mk W)).bijective.comp (h c))
  obtain ⟨b, hb⟩ := TwoCells.exists_homMk_eq (E := (fibre m x : SSet.{u}))
    (x := V) (y := (fibreMap G.hom hadj.2.1 x).app _ W)
    (a.homotopyCategoryAdjunction.homEquiv (HomotopyCategory.mk V) (HomotopyCategory.mk W)
      (HomotopyCategory.homMk e.toTruncated))
  obtain ⟨c⟩ := (TwoCells.nonempty_compStruct_iff
    (TwoCells.componentEdge (f := 𝟙 _) (g := _ ≫ _) a.unit a.ι₀_unit a.ι₁_unit V)
    (e.map (fibreMap G.hom hadj.2.1 x)) b).2
      ((a.homotopyCategoryAdjunction.homEquiv_unit _ _ _).symm.trans hb.symm)
  have hb' : InfinityCat.IsInvertibleEdge b := (isInvertibleEdge_iff_isIso_class b).2 (hb ▸ hi)
  let e' : Edge (F.hom.app _ V.1) W.1 := Edge.mk e.edge.1 (congrArg Subtype.val e.src_eq)
    (congrArg Subtype.val e.tgt_eq)
  refine ⟨e', rfl, ?_⟩
  let b' : Edge V.1 (G.hom.app _ W.1) := Edge.mk b.edge.1 (congrArg Subtype.val b.src_eq)
    (congrArg Subtype.val b.tgt_eq)
  have k : Edge.CompStruct (TwoCells.componentEdge (f := 𝟙 M) (g := F ≫ G) adj.unit adj.ι₀_unit
      adj.ι₁_unit V.1) (e'.map G.hom) b' := (c.map (fibre m x).ι).ofEq
    ((congrArg (fun t => SSet.yonedaEquiv (lift (SSet.const V) (𝟙 Δ[1]) ≫ t)) ha).trans
      (HoCat.component_whiskerRight adj.unit (fibre m x).ι V)) rfl rfl
  have := M.property
  have hi' : IsIso (HomotopyCategory.homMk b'.toTruncated) :=
    (isInvertibleEdge_iff_isIso_class b').1 (hb'.map (fibre m x).ι)
  refine (congrArg (fun t => IsIso t) ?_).mpr hi'
  exact (adj.homotopyCategoryAdjunction.homEquiv_unit _ _ _).trans
    ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨k⟩)

end SatakeTheory
