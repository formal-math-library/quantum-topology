import Canon.Lemmas.SatakeTheory.OneLabel.EvaluationFibre
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.ProductFibres

/-!
# Values of a mapping object at a family of points

A simplex of the mapping object of `N` and `W` over a point is a map to `W` out of the triples over
it, and its restriction to the constant triples at a family of points of `N` is the family of its
values.

## Main results

* `SatakeTheory.markedTriples_ev`
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open InfinityCat InfinityCat.mappingFibration SSet.ArrowRetraction SatakeTheory.OneLabel

noncomputable section

namespace SatakeTheory

variable {J : Type u} {A S X : SSet.{u + 1}}

/-- A map from the point is constant. -/
theorem const_yonedaEquiv (v : (Δ[0] : SSet.{u + 1}) ⟶ A) :
    SSet.const (SSet.yonedaEquiv v) = v := by
  rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

/-- The map from the labels to a family of vertices. -/
def labelVertices (x : J → A _⦋0⦌) : labelSpace J ⟶ A where
  app d := ↾fun j => A.map (d.unop.const _ 0).op (x j.down)
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun j =>
    NatTrans.naturality_apply (SSet.const (x j.down) : labelSpace J ⟶ A) θ j

/-- The vertices of the map from the labels. -/
theorem labelVertices_app_zero (x : J → A _⦋0⦌) (j : ULift.{u + 1} J) :
    (labelVertices x).app (op ⦋0⦌) j = x j.down :=
  (ConcreteCategory.congr_hom (congrArg A.map (congrArg Quiver.Hom.op
    (SimplexCategory.isTerminalZero.hom_ext ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0) (𝟙 _)))) _).trans
      (Functor.map_id_apply A _ _)

/-- A map from the labels to vertices over one vertex lies over the constant map. -/
theorem labelVertices_comp {x : J → A _⦋0⦌} {p : A ⟶ S} {s : S _⦋0⦌} (h : ∀ j, p.app _ (x j) = s) :
    labelVertices x ≫ p = SSet.const s :=
  SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun j =>
    (NatTrans.naturality_apply p (d.unop.const ⦋0⦌ 0).op (x j.down)).trans
      (congrArg (S.map (d.unop.const ⦋0⦌ 0).op) (h j.down))

/-- The member with a label of a restriction to the labels is the value at the vertex. -/
theorem precomp_labelVertices_ev {p : A ⟶ S} {q : X ⟶ S} {s : S _⦋0⦌}
    (v : J → ((Δ[0] : SSet.{u + 1}) ⟶ A)) (hv : ∀ j, v j ≫ p = SSet.const s) (j : J) :
    mapOver.precomp (labelVertices fun j => SSet.yonedaEquiv (v j)) rfl q ≫ atLabel _ j ≫
        mapOver.ev _ q =
      mapOver.precomp (v j) (hv j) q ≫ (mapOver.pointIso q s).hom ≫ pullback.fst _ _ := by
  rw [mapOver.pointIso, pullback.lift_fst]
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  have h : A.map (d.unop.const _ 0).op (SSet.yonedaEquiv (v j)) =
      (v j).app d ((SSet.stdSimplex.isTerminalObj₀.from (mapOver p q)).app d x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (const_yonedaEquiv (v j)) d) _
  exact congrArg (fun a => x.1.app d ((a, SSet.stdSimplex.objEquiv.symm (𝟙 d.unop)) :
    (A ⊗ SSet.stdSimplex.obj d.unop).obj d)) h

/-- The members of the restriction to the labels of a map into a base change. -/
theorem labelled_baseChange_ev {T Y Y' : SSet.{u + 1}} {r : S ⟶ T} {t : Y' ⟶ Y} {g' : Y' ⟶ S}
    {g : Y ⟶ T} (sq : IsPullback t g' g r) (i : labelSpace J ⟶ A) {q : A ⟶ S} {f}
    (hf : i ≫ q ≫ r = f) (j : J) :
    (mapOverIsoOfIsPullback sq q).hom ≫ mapOver.precomp i hf g ≫ atLabel _ j ≫ mapOver.ev _ g =
      mapOver.precomp i rfl g' ≫ atLabel _ j ≫ mapOver.ev _ g' ≫ t := by
  obtain rfl : (i ≫ q) ≫ r = f := (Category.assoc _ _ _).trans hf
  rw [← Category.assoc, ← mapOverIsoOfIsPullback_precomp sq i rfl, Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [← Category.assoc, ← atLabel_whiskerLeft, Category.assoc, mapOverIsoOfIsPullback,
    mapOver.whiskerLeft_curry_ev]

variable {N W : Over S} {s : S _⦋0⦌} {z : J → N.left _⦋0⦌} (hz : ∀ j, N.hom.app _ (z j) = s)

/-- The constant triple at a point over `s`. -/
abbrev markedTriple (j : J) :
    (Δ[0] : SSet.{u + 1}) ⟶ arrowTriples (SSet.const s : Δ[0] ⟶ S) N.hom :=
  markedPair (hz j) ≫ constTriple _ N.hom

/-- A constant triple lies over its point. -/
theorem markedTriple_hom (j : J) : markedTriple hz j ≫ arrowTriples.hom _ N.hom = SSet.const s :=
  (Category.assoc _ _ _).trans ((congrArg (markedPair (hz j) ≫ ·)
    (constTriple_hom (SSet.const s : Δ[0] ⟶ S) N.hom)).trans (markedPair_hom (hz j)))

/-- The end of a constant triple is the point. -/
theorem markedTriple_end (j : J) :
    markedTriple hz j ≫ pullback.snd _ N.hom = SSet.const (z j) :=
  (Category.assoc _ _ _).trans ((congrArg (markedPair (hz j) ≫ ·)
    (pullback.lift_snd _ _ _)).trans (pullback.lift_snd _ _ _))

/-- The arrow of a constant triple is constant. -/
theorem markedTriple_arrow (j : J) :
    markedTriple hz j ≫ pullback.fst _ N.hom = constPair (SSet.const s) := by
  refine (Category.assoc _ _ _).trans ((congrArg (markedPair (hz j) ≫ ·)
    (pullback.lift_fst _ _ _)).trans (pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      ?_))
  rw [Category.assoc, pullback.lift_snd, constPair, pullback.lift_snd, markedPair,
    pullback.lift_fst_assoc, Category.id_comp]

/-- The constant triples at the points of a family. -/
abbrev markedTriples : labelSpace J ⟶ arrowTriples (SSet.const s : Δ[0] ⟶ S) N.hom :=
  labelVertices fun j => SSet.yonedaEquiv (markedTriple hz j)

/-- The constant triples at points over one point lie over it. -/
theorem markedTriples_hom : markedTriples hz ≫ arrowTriples.hom _ N.hom = SSet.const s :=
  labelVertices_comp fun j => (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (markedTriple_hom hz j)).trans (SSet.yonedaEquiv_const s))

/-- **The members of the restriction to the constant triples** of a point of the mapping object are
its values at the points. -/
theorem markedTriples_ev (j : J) :
    ((mapOver.pointIso (mappingFibration N W).hom s).inv ≫
        curriedMap (Over.mk (SSet.const s : Δ[0] ⟶ S)) N W) ≫
      mapOver.precomp (markedTriples hz) rfl W.hom ≫ atLabel _ j ≫ mapOver.ev _ W.hom =
      evalFibre (hz j) ≫ pullback.fst _ _ := by
  have hP := postcomp_curriedMap_precomp_constTriple (Over.mk (SSet.const s : Δ[0] ⟶ S))
    (𝟙 (mappingFibration N W))
  rw [mapOver.postcomp_id _ (𝟙 (mappingFibration N W) : _).left
    (Over.w (𝟙 (mappingFibration N W))) rfl] at hP
  have hR : mapOver.precomp (constTriple (SSet.const s : Δ[0] ⟶ S) N.hom) (constTriple_hom _ N.hom)
      W.hom ≫ mapOver.precomp (markedPair (hz j)) (markedPair_hom (hz j)) W.hom =
      mapOver.precomp (markedTriple hz j) (markedTriple_hom hz j) W.hom := precomp_comp _ _ _ _ _
  refine (congrArg (_ ≫ ·) (precomp_labelVertices_ev (q := W.hom) (markedTriple hz)
    (markedTriple_hom hz) j)).trans ((Category.assoc _ _ _).trans ((Iso.inv_comp_eq _).2 ?_))
  have h := congrArg (· ≫ pullback.fst W.hom (SSet.const s))
    (pointIso_inv_pairsComp (W := W) (hz j))
  rw [← hP] at h
  refine Eq.trans ?_ (h.trans (Category.assoc _ _ _))
  rw [← hR]
  simp only [Category.assoc]
  exact (Category.id_comp _).symm

end SatakeTheory

end
