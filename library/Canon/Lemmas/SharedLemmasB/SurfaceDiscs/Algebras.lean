/-
Disk algebras on the oriented surfaces, as framed algebras on the oriented manifolds.
-/
import Canon.Lemmas.SharedLemmasB.SurfaceDiscs.Discs
import Canon.Lemmas.ChainFactorization.OperadicNerveFunctorMonoidal
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.DisjointCover
import Canon.Lemmas.InfinityCat.LeftKanExtensionAlong

/-!
# Disk algebras and framed algebras in dimension two

An algebra on the discs `OrientedMfld.discOp 2` and one on the disks
`FactorizationHomology.Disk2Op false false` are symmetric monoidal functors to the same target.
The map from the discs to the disks is symmetric monoidal, and so each disk algebra is a framed
algebra in dimension two.  The factorization homology of an algebra is, for manifolds as for
surfaces, the one notion `InfinityCat.IsLeftKanExtendedAt`, asked at every manifold.

## Main definitions and results

* `SharedLemmasB.SurfaceDiscs.discMap`: the map from the discs to the disks.
* `SharedLemmasB.SurfaceDiscs.isSymMonFunctor_mfldOpToSurface`, `isSymMonFunctor_discMap`: the maps
  from manifolds to surfaces and from discs to disks are symmetric monoidal.
* `SharedLemmasB.SurfaceDiscs.isFramedEnAlgebra_discMap_comp`: disk algebras as framed algebras.
* `SharedLemmasB.SurfaceDiscs.isFactorizationHomology_iff`: factorization homology as a left Kan
  extension from discs.
-/

open CategoryTheory FactorizationHomology InfinityCat Simplicial Opposite
open InfinityCat.OperadicNerve

noncomputable section

namespace SharedLemmasB.SurfaceDiscs

/-- The functor from oriented manifolds to surfaces preserves disjoint unions. -/
theorem isDisjointUnion_toSurface {ι : Type} [Finite ι] {M : ι → OrientedMfld 2}
    {S : OrientedMfld 2} {inc : ∀ i, M i ⟶ S}
    (h : IsDisjointUnion (OrientedMfld.points 2) M S inc) :
    IsDisjointUnion (Surface.forget.{0} false) (fun i => toSurface.obj (M i)) (toSurface.obj S)
      fun i => toSurface.map (inc i) :=
  Surface.isDisjointUnion_of_cover _ h.2.1 h.2.2.1

/-- The map from oriented manifolds of dimension two to oriented surfaces is symmetric monoidal. -/
theorem isSymMonFunctor_mfldOpToSurface :
    IsSymMonFunctor (OrientedMfld.mfldOp 2).2 (Mfld2Op.{0} false).2 mfldOpToSurface :=
  ChainFactorization.isSymMonFunctor_operadicNerveMap _ _ fun ι _ M => by
    obtain ⟨S, inc, -, h⟩ := exists_isDisjointUnion (U := OrientedMfld.points 2)
      OrientedMfld.continuous_comp (fun _ => True)
      (let ⟨S₀, _, h, hu⟩ := OrientedMfld.exists_empty 2; ⟨S₀, trivial, h, hu⟩)
      (fun A B _ _ => ⟨_, _, _, trivial, OrientedMfld.isBinaryDisjointUnion A B⟩) ι M
      fun _ => trivial
    exact ⟨S, inc, h, isDisjointUnion_toSurface h⟩

/-- The map from the discs among the oriented manifolds of dimension two to the disks without
boundary among the oriented surfaces. -/
def discMap : (OrientedMfld.discOp 2 : SSet.{1}) ⟶ (Disk2Op.{0} false false : SSet.{1}) :=
  SSet.Subcomplex.homOfLE discOp_eq_preimage.le ≫ (Disk2Op.{0} false false).fromPreimage _

/-- The map from discs to disks is the restriction of the map from manifolds to surfaces. -/
theorem discMap_comp_ι :
    discMap ≫ (Disk2Op.{0} false false).ι = (OrientedMfld.discOp 2).ι ≫ mfldOpToSurface :=
  rfl

/-- The map from discs to disks is symmetric monoidal. -/
theorem isSymMonFunctor_discMap :
    IsSymMonFunctor ((OrientedMfld.discOp 2).ι ≫ (OrientedMfld.mfldOp 2).2)
      ((Disk2Op.{0} false false).ι ≫ (Mfld2Op.{0} false).2) discMap := by
  refine ⟨?_, fun ε hε => ?_⟩
  · rw [← Category.assoc, discMap_comp_ι, Category.assoc, mfldOpToSurface_comp_proj]
  refine isCoCartesianEdge_map_of_exists_lift
    (isCoCartesianFibration_memberSubcomplex _ _ OrientedMfld.IsDiscUnion
      (OrientedMfld.exists_empty 2) OrientedMfld.exists_sum_of_isDiscUnion).1
    (isCoCartesianFibration_memberSubcomplex _ _ (Surface.IsDiskUnion false)
      (Surface.exists_empty false false) Surface.exists_sum_of_isDiskUnion).1 _
    (fun x f hf => ?_) hε
  have hf' : NFin.δ 1 f = NFin.pt (family x.1).1 :=
    hf.trans ((congrArg ((OrientedMfld.mfldOp 2).2.app _) (vertex_family x.1)).symm.trans
      (proj_app_vertex (family x.1)))
  obtain ⟨l, α, rfl⟩ := NFin.exists_mk₁_of_δ_one f hf'
  have hx : ∀ i, OrientedMfld.IsDiscUnion ((family x.1).2 i) :=
    (vertex_mem_fullSubcomplex_iff _).1 x.2
  obtain ⟨Y, e, hY, he, hc⟩ := exists_isCoCartesianEdge_edge _ OrientedMfld.continuous_comp
    OrientedMfld.IsDiscUnion (OrientedMfld.exists_empty 2) OrientedMfld.exists_sum_of_isDiscUnion
    (family x.1) hx α
  have key : ∀ F : Fam (OrientedMfld.points 2) OrientedMfld.continuous_comp,
      F = family x.1 ∨ F = Fam.ofFn _ _ Y → ∀ j, OrientedMfld.IsDiscUnion (F.2 j) := by
    rintro F (rfl | rfl)
    exacts [hx, hY]
  have hmem : edge e ∈ (OrientedMfld.discOp 2).obj (op ⦋1⦌) := fun v => key _ (family_map_edge e v)
  exact ⟨⟨_, hmem⟩, Subtype.ext ((δ_one_edge _).trans (vertex_family x.1)),
    (proj_app_edge _).trans (by rw [he]),
    isCoCartesianEdge_memberSubcomplex OrientedMfld.IsDiscUnion ⟨_, hmem⟩ hc,
    isCoCartesianEdge_fullSubcomplex_ι_comp _ _ _ (isSymMonFunctor_mfldOpToSurface.2 _ hc)⟩

/-- **Disk algebras on the oriented surfaces are framed algebras in dimension two.** -/
theorem isFramedEnAlgebra_discMap_comp {V : SSet.{1}} {q : V ⟶ NFin.{1}}
    {A : (Disk2Op.{0} false false : SSet.{1}) ⟶ V} (h : IsDiskAlgebra false false q A) :
    OrientedMfld.IsFramedEnAlgebra 2 q (discMap ≫ A) :=
  ⟨h.1, by rw [Category.assoc, h.2.1, isSymMonFunctor_discMap.1],
    fun e he => h.2.2 _ (isSymMonFunctor_discMap.2 e he)⟩

/-- A map on the oriented manifolds is the factorization homology of the framed algebra that it
gives on the discs exactly when it is at every manifold a left Kan extension from the discs. -/
theorem isFactorizationHomology_iff {n : ℕ} {V : SSet.{1}} {q : V ⟶ NFin.{1}}
    {F : (OrientedMfld.mfldOp n).1 ⟶ V} (hF : F ≫ q = (OrientedMfld.mfldOp n).2)
    (hA : OrientedMfld.IsFramedEnAlgebra n q ((OrientedMfld.discOp n).ι ≫ F)) :
    OrientedMfld.IsFactorizationHomology n q ((OrientedMfld.discOp n).ι ≫ F) (underlyingMap F hF) ↔
      ∀ M, IsLeftKanExtendedAt q (OrientedMfld.mfldOp n).2 (OrientedMfld.discOp n) F
        (OrientedMfld.mfldVertex M) := by
  refine Iff.trans ⟨fun h => h.2.2, fun h => ⟨hA, preimage_ι_comp_underlyingMap F hF, h⟩⟩
    (forall_congr' fun M => isColimitCocone_subcomplexOverCocone_underlyingMap_iff _ F hF)

end SharedLemmasB.SurfaceDiscs
