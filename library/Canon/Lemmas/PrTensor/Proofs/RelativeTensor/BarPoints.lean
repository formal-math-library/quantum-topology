/-
The values of a cocone under the bar construction at the points of a collage.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.RelativeTensor.BarPoints
import Canon.Lemmas.PrTensor.Proofs.LineReadings.Algebra
import Canon.Lemmas.PrTensor.Proofs.LineReadings.ShortChains

/-!
# Cocones under the bar construction and points of a collage

Let a diagram of finite families of locally presentable categories on the chains of elements of
`[2]` be written by a collage `B` on `[2]`.  The chains from `0` to `2` without gaps form the shape
of the two-sided bar construction.  A cocone under the restriction of the diagram to them has a
value at every point of `B` over such a chain, which does not change when the point is restricted.

## Main definitions

* `PrTensor.stepLeg`: the values of a cocone on the cells over the steps of a chain.
* `PrTensor.legIso`: they do not change when a point is restricted.
-/

universe u v w w'

open CategoryTheory Simplicial Published2.DuskinNerve
open ComparisonTheorems.TCPresentation hiding spine
open SSet hiding spine
open BraidedDualizability.TensModel (Collage CollagePoint)
open BraidedDualizability.TensModel.CollagePoint (cellFunctor spine)

namespace PrTensor

/-! ### Spines -/

section Spines

variable {k : Type w} [Field k] {r : ℕ}

/-- The families of cells at the pairs of consecutive indices. -/
abbrev Spine (B : Collage k (Fin (r + 1))) : Type (w + 1) :=
  ∀ t : Fin r, B.Cell t.castSucc t.succ Fin.castSucc_lt_succ.le

end Spines

/-! ### Cells over the steps of a chain -/

section Steps

variable {k : Type w} [Field k]

/-- The cells between two indices, for other names of the indices. -/
def castCell {P : Type} [Preorder P] (B : Collage k P) {i i' j j' : P} (hi : i = i') (hj : j = j')
    (h : i ≤ j) (h' : i' ≤ j') : B.Cell i j h ⥤ B.Cell i' j' h' := by
  subst hi hj
  exact 𝟭 _

variable {N q r s : ℕ} (B : Collage k (Fin (N + 1)))

/-- The cells over the steps of a restriction of a point. -/
def stepsAlong {x : Fin (r + 1) →o Fin (N + 1)} {y : Fin (q + 1) →o Fin (N + 1)}
    (t : Fin (q + 1) →o Fin (r + 1)) (h : x.comp t = y) :
    CollagePoint (B.restrict x) ⥤ Spine (B.restrict y) :=
  Functor.pi' fun i => cellFunctor (B.restrict x) (t i.castSucc) (t i.succ)
      (t.monotone Fin.castSucc_lt_succ.le) ⋙
    castCell B (DFunLike.congr_fun h i.castSucc) (DFunLike.congr_fun h i.succ) _ _

variable {B} {X : Diagram (chainShape.{w + 2} N) (PrOp2.{w} k)}

/-- The functor from the cells over the steps of a chain to the product of the family at the
chain. -/
def CellReading.total (ρ : CellReading B X) (x : Fin (r + 1) →o Fin (N + 1)) :
    Spine (B.restrict x) ⥤ (X.obj (chainVertex x)).total :=
  Functor.pi' fun i => Pi.eval _ (Fin.cast (ρ.size_eq (chainVertex x)) i) ⋙ ρ.cell (chainVertex x) i

namespace PointReading

variable (ρ : PointReading B X)

/-- The reading of the restriction along a map of chains, for another name of the restriction. -/
def restrictIsoTo (x : Fin (r + 1) →o Fin (N + 1)) {y : Fin (q + 1) →o Fin (N + 1)}
    (t : Fin (q + 1) →o Fin (r + 1)) (h : x.comp t = y) :
    ρ.spine (chainVertex x) ⋙ (X.map (chainEdgeTo x t h)).functor ≅
      stepsAlong B t h ⋙ ρ.total y := by
  subst h
  exact ρ.restrictIso (chainEdge x t)

/-- The reading of restrictions is compatible with composition, for another name of the composite
restriction. -/
theorem restrictIsoTo_comp (x : Fin (r + 1) →o Fin (N + 1)) (t : Fin (q + 1) →o Fin (r + 1))
    {z : Fin (s + 1) →o Fin (N + 1)} (v : Fin (s + 1) →o Fin (q + 1)) (h : (x.comp t).comp v = z)
    (T : Edge.CompStruct (chainEdge x t) (chainEdgeTo (x.comp t) v h) (chainEdgeTo x (t.comp v) h))
    (e : CollagePoint (B.restrict x)) :
    (X.comp T).hom.natTrans.app ((ρ.spine (chainVertex x)).obj e) ≫
        (ρ.restrictIsoTo x (t.comp v) h).hom.app e =
      (X.map (chainEdgeTo (x.comp t) v h)).functor.map
          ((ρ.restrictIso (chainEdge x t)).hom.app e) ≫
        (ρ.restrictIsoTo (x.comp t) v h).hom.app (e.restrict t) := by
  subst h
  refine (ρ.restrictIso_comp T e).trans (congrArg (_ ≫ ·) ?_)
  exact (congrArg (_ ≫ ·) ((ρ.spine _).map_id _)).trans (Category.comp_id _)

end PointReading

end Steps

/-! ### Values of cocones -/

section Legs

variable {k : Type w} [Field k] {B : Collage k (Fin 3)}
  {X : Diagrams (chainShape.{w + 2} 2) (PrOp2.{w} k)} (ρ : PointReading B X.as) {Z : PrOp2.{w} k}
  {q r s : ℕ} (F : Diagrams.restrictObj barInclusion X ⟶ Diagrams.const barShape Z)

/-- The value of a cocone on the cells over the steps of a chain. -/
def stepLeg {x : Fin (r + 1) →o Fin 3} (hx : IsBarChain x) : Spine (B.restrict x) ⥤ Z.total :=
  ρ.total x ⋙ (Diagrams.leg F (barVertex hx)).functor

/-- The value of a cocone at a point over a chain does not change when the point is restricted. -/
def legIso {x : Fin (r + 1) →o Fin 3} (hx : IsBarChain x) {y : Fin (q + 1) →o Fin 3}
    (hy : IsBarChain y) (t : Fin (q + 1) →o Fin (r + 1)) (h : x.comp t = y) (h₀ : t 0 = 0)
    (h₁ : t (Fin.last q) = Fin.last r) :
    stepsAlong B t h ⋙ stepLeg ρ F hy ≅ spine (B.restrict x) ⋙ stepLeg ρ F hx :=
  Functor.isoWhiskerRight (ρ.restrictIsoTo x t h).symm (Diagrams.leg F (barVertex hy)).functor ≪≫
    Functor.isoWhiskerLeft (ρ.spine (chainVertex x)) (natIso
      (Diagrams.cellAt F (barEdge hx hy t h h₀ h₁) (barEdge_map hx hy t h h₀ h₁)))

/-- When a point is restricted in two steps, the comparisons of the values of a cocone are
composed. -/
theorem legIso_comp {x : Fin (r + 1) →o Fin 3} (hx : IsBarChain x) {z : Fin (s + 1) →o Fin 3}
    (hz : IsBarChain z) (t : Fin (q + 1) →o Fin (r + 1)) (hy : IsBarChain (x.comp t))
    (v : Fin (s + 1) →o Fin (q + 1)) (h : (x.comp t).comp v = z) (h₀ : t 0 = 0)
    (h₁ : t (Fin.last q) = Fin.last r) (h₀' : v 0 = 0) (h₁' : v (Fin.last s) = Fin.last q)
    (h₀'' : t.comp v 0 = 0) (h₁'' : t.comp v (Fin.last s) = Fin.last r)
    (e : CollagePoint (B.restrict x)) :
    (legIso ρ F hx hz (t.comp v) h h₀'' h₁'').hom.app e =
      (legIso ρ F hy hz v h h₀' h₁').hom.app (e.restrict t) ≫
        (legIso ρ F hx hy t rfl h₀ h₁).hom.app e := by
  obtain ⟨T⟩ : Nonempty (Edge.CompStruct (barEdge.{w + 2} hx hy t rfl h₀ h₁)
      (barEdge hy hz v h h₀' h₁') (barEdge hx hz (t.comp v) h h₀'' h₁'')) :=
    (nerve.nonempty_compStruct_iff _ _ _).2 rfl
  obtain ⟨T'⟩ : Nonempty (Edge.CompStruct (chainEdgeTo.{w + 2} x t rfl)
      (chainEdgeTo (x.comp t) v h) (chainEdgeTo x (t.comp v) h)) := by
    rw [← barEdge_map hx hy t rfl h₀ h₁, ← barEdge_map hy hz v h h₀' h₁',
      ← barEdge_map hx hz (t.comp v) h h₀'' h₁'']
    exact ⟨T.map barInclusion⟩
  have h₂ := Diagrams.cellAt_comp F T (barEdge_map hx hy t rfl h₀ h₁)
    (barEdge_map hy hz v h h₀' h₁') (barEdge_map hx hz (t.comp v) h h₀'' h₁'')
    (subsingleton_compStruct _ _ _) T'
  have h₃ := congrArg (fun η => PrOp2.Hom₂.natTrans η |>.app ((ρ.spine (chainVertex x)).obj e)) h₂
  have h₄ := ρ.restrictIsoTo_comp x t v h T' e
  exact map_inv_comp_eq (Diagrams.leg F (barVertex hz)).functor
    ((ρ.restrictIsoTo x (t.comp v) h).app e) ((ρ.restrictIsoTo (x.comp t) v h).app (e.restrict t))
    ((X.as.map (chainEdgeTo (x.comp t) v h)).functor.mapIso
      ((ρ.restrictIso (chainEdge x t)).app e)) _ h₄
    ((Diagrams.leg F (barVertex hy)).functor.mapIso ((ρ.restrictIso (chainEdge x t)).app e))
    (h₃.trans (Category.id_comp _))
    ((Diagrams.cellAt F (barEdge hy hz v h h₀' h₁')
      (barEdge_map hy hz v h h₀' h₁')).hom.natTrans.naturality _)

end Legs

end PrTensor
