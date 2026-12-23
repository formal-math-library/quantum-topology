import Canon.Lemmas.Supplements.CobordismAction.AxisStrands
import Canon.Lemmas.Supplements.CobordismAction.BallPaths
import Canon.Lemmas.Supplements.CobordismAction.CutModel
import Canon.Lemmas.Supplements.CobordismAction.Proofs.FaceElements

/-!
# Balls, discs and saddles with a strand over sets of faces

A grid of cuts gives a bordism of revolution with a strand for every face at whose cuts it may be
cut.  So it gives a map from a set of such faces to the diagram of the framed bordisms with pictures
to a standard cell.

## Main definitions

* `Supplements.pictureDiagram len`: the diagram of the framed bordisms with pictures.
* `Supplements.withoutBeads len`: the part of the pictures that miss the beads.
* `Supplements.BallCuts.elements`: the bordisms of revolution over a set of faces.
-/

open CategoryTheory Simplicial Opposite
open CobordismLow.Local
open HigherBord HigherFusion

noncomputable section

namespace Supplements

variable {l : ℕ} {len : Fin 3 → ℕ} {Z : Set ℝ} {k : Fin 3 → SimplexCategory}
  {s : LowerSet (Face 1 k)}

/-- The framed bordisms with pictures to a standard cell, as one diagram. -/
abbrev pictureDiagram (len : Fin 3 → ℕ) : Diagram 3 :=
  Functor.uncurry.obj (pictureGamma (Cell.standard len))

/-- The bordisms whose pictures miss the beads. -/
def withoutBeads (len : Fin 3 → ℕ) : Sub (pictureDiagram len) :=
  Sub.ofMem (fun {d L} (q : PictureTuple (Cell.standard len) d.1 (fun i => (d.2.unop i).len)
      L.unop.len) => ∀ β, ∀ z ∈ q.1.2.2 β, ∀ e : GapBead len, z.2.1 ≠ beadPoint e)
    (fun f q h β z hz => h β _ hz)
    fun {d d'} a L q h β z hz => by
      have hz' : z ∈ ⋃ β' : Fin d.1, ⋃ (_ : a.1.hom.toFun β'.succ = β.succ), q.1.2.2 β' := hz.1
      obtain ⟨β', -, hβ⟩ := Set.mem_iUnion₂.1 hz'
      exact h β' z hβ

namespace FaceElements

variable {N r : ℕ} {k : Fin N → SimplexCategory} {s : LowerSet (Face r k)} {Y : Diagram N}

/-- Simplices in a part of the diagram. -/
def lift (y : FaceElements s Y l) (B : Sub Y)
    (hB : ∀ {d : Index N} (g : Index.mk r k ⟶ d) hg, B.Mem (y.val g hg)) :
    FaceElements s B.toDiagram l where
  val g hg := ⟨y.val g hg, hB g hg⟩
  map_val g hg a ha := Subtype.ext (y.map_val g hg a ha)

end FaceElements

/-- The cuts are good for the faces in `s` with a label. -/
def BallCuts.IsGoodOn (X : BallCuts (fun i => (k i).len) l) (s : LowerSet (Face 1 k))
    (Z : Set ℝ) : Prop :=
  ∀ {d : Index 3} (g : Index.mk 1 k ⟶ d), face g ∈ s →
    labelMap (m := d.1) (a := d.2) g 1 ≠ 0 → (X.reindex (vertexMap g)).IsGood Z

/-- The bordisms of revolution over the faces in `s`. -/
def BallCuts.elements {X : BallCuts (fun i => (k i).len) l} (hX : X.IsGoodOn s Z)
    (S : AxisStrand len Z) : FaceElements s (pictureDiagram len) l where
  val {d} g hg := ((X.reindex (vertexMap g)).toFlat S (labelMap (m := d.1) (a := d.2) g 1)
    (hX g hg)).toTuple
  map_val {d d'} g hg a ha := by
    refine (congrArg (PictureTuple.reindex fun i => (a.2.unop i).toOrderHom)
      (gamma_toTuple a.1.hom.toFun a.1.hom.map_point)).trans ?_
    exact reindex_toTuple _

namespace BallCuts

variable {m : ℕ} {k : Fin 3 → ℕ} {X : BallCuts k l} {S : AxisStrand len Z} {c : Fin (m + 1)}
  {h : c ≠ 0 → X.IsGood Z}

/-- The picture misses the beads when the strand is at rest in the bordism. -/
theorem toTuple_misses (hZ : c ≠ 0 → ∀ q ∈ timeDomain X.intervals (revolutionTime (rate l) X.height)
      Set.univ ∩ strandTube (1 / 4) (fun _ _ => 0), q.1 2 ∉ Z) (β : Fin m) :
    ∀ z ∈ (X.toFlat S c h).toTuple.1.2.2 β, ∀ e : GapBead len, z.2.1 ≠ beadPoint e := by
  rintro _ ⟨q, hq, rfl⟩ e he
  have hc : c ≠ 0 := fun hc => β.succ_ne_zero (hq.1.1.symm.trans hc)
  have h₀ : S.height (q.1 2) = 4 * ((e.2 : ℕ) : ℝ) := congrFun he 2
  have h₁ := S.rest _ (S.deriv_eq_zero _ (hZ hc q ⟨⟨trivial, hq.1.2⟩, hq.2⟩))
  rw [h₀] at h₁
  exact not_inStandard (m := (e.2 : ℕ)) (by simp) h₁

/-- The bordism of revolution with a strand at rest. -/
def restTuple {K : Fin 3 → SimplexCategory} (X : BallCuts (fun i => (K i).len) l)
    (S : AxisStrand len ∅) (c : Fin (m + 1)) (h : c ≠ 0 → X.IsGood ∅) :
    ((withoutBeads len).toDiagram.obj (Index.mk m K)) _⦋l⦌ :=
  ⟨(X.toFlat S c h).toTuple, toTuple_misses fun _ _ _ => id⟩

section Rest

variable {K : Fin 3 → SimplexCategory} (S : AxisStrand len ∅)

/-- Bordisms of revolution with a strand at rest lie in one component when the cuts on the straight
way between them are good. -/
theorem π₀_mk_restTuple_eq {X Y : BallCuts (fun i => (K i).len) 0} (h : (path X Y).IsGood ∅)
    (hX : c ≠ 0 → X.IsGood ∅) (hY : c ≠ 0 → Y.IsGood ∅) :
    SSet.π₀.mk (restTuple X S c hX) = SSet.π₀.mk (restTuple Y S c hY) :=
  SSet.π₀.sound
    { edge := restTuple (path X Y) S c fun _ => h
      src_eq := Subtype.ext (spatial_path_zero rfl)
      tgt_eq := Subtype.ext (spatial_path_one rfl) }

/-- The bordisms of revolution with a strand at rest over the faces in `s`. -/
def restElements {X : BallCuts (fun i => (K i).len) l} {s : LowerSet (Face 1 K)}
    (hX : X.IsGoodOn s ∅) : FaceElements s (withoutBeads len).toDiagram l :=
  (elements hX S).lift _ fun _ _ => toTuple_misses fun _ _ _ => id

/-- Maps given by bordisms of revolution with a strand at rest lie in one component when the cuts on
the straight way between them are good. -/
theorem π₀_mk_restElements_eq {X Y : BallCuts (fun i => (K i).len) 0} {s : LowerSet (Face 1 K)}
    (h : (path X Y).IsGoodOn s ∅) (hX : X.IsGoodOn s ∅) (hY : Y.IsGoodOn s ∅) :
    SSet.π₀.mk (Canon.mapSpace.ofHom (restElements S hX).toHom) =
      SSet.π₀.mk (Canon.mapSpace.ofHom (restElements S hY).toHom) :=
  (restElements S h).π₀_mk_toHom_eq
    (fun {d} g hg => Subtype.ext (spatial_path_zero (X := X.reindex (vertexMap g))
      (Y := Y.reindex (vertexMap g)) (S := S) (c := labelMap (m := d.1) (a := d.2) g 1)
      (h := h g hg) (h₀ := hX g hg) rfl))
    fun {d} g hg => Subtype.ext (spatial_path_one (X := X.reindex (vertexMap g))
      (Y := Y.reindex (vertexMap g)) (S := S) (c := labelMap (m := d.1) (a := d.2) g 1)
      (h := h g hg) (h₁ := hY g hg) rfl)

end Rest

end BallCuts

end Supplements
