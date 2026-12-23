/-
The coloured pieces of a banded list.
-/
import Canon.Lemmas.LowDimensionalTopology.PieceMatchings.Basic
import Canon.Manifold3.TopologicalHaken.Proofs.BoundaryTest.BoundaryList
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.DiscDatum
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.PieceProblem

/-!
# The code of a decomposition along discs

The colours of a datum are the components of the sides of its banded list, each with the Euler
characteristic that its numbers of labels, edges and triangles give.  The pieces are the components
of the tetrahedra of the list that are no balls, with the signs that the banded list has on them
and all labels coloured by the components of the sides.

## Main definitions

* `LowDimensionalTopology.componentStarts`, `LowDimensionalTopology.listedEuler`.
* `LowDimensionalTopology.DiscDatum.colourComponents`, `LowDimensionalTopology.DiscDatum.pieceLists`,
  `LowDimensionalTopology.DiscDatum.code`.

## Main results

* `LowDimensionalTopology.DiscDatum.computable_code`, `LowDimensionalTopology.DiscDatum.computable_isDecomposition`.
-/

open LowDimensionalTopology.ListedGroup
open NormalSurfaces (tetraList)
open NormalSurfaces.Haken (componentList componentsList hasSideList hasExactSidesList isPassingRim)

namespace LowDimensionalTopology

/-- The members that come first in their components. -/
def componentStarts (d : ℕ × List (List ℕ)) : List (List ℕ) :=
  d.2.filter fun u => decide ((componentList d u).2.head? = some u)

/-- Whether a label occurs in a list of triangles. -/
def hasLabel (K : List (List ℕ)) (a : ℕ) : Bool :=
  K.any fun u => u.any fun b => decide (b = a)

/-- The pairs `a < b` of labels up to `n` in a common triangle. -/
def edgePairs (n : ℕ) (K : List (List ℕ)) : List (ℕ × ℕ) :=
  (List.range (n + 1)).flatMap fun a => ((List.range (n + 1)).filter fun b => decide (a < b) &&
    K.any fun u => (u.any fun c => decide (c = a)) && u.any fun c => decide (c = b)).map fun b =>
      (a, b)

/-- The Euler characteristic of distinct listed triangles, as the pair of its two parts. -/
def listedEuler (K : ℕ × List (List ℕ)) : ℕ :=
  Nat.pair (((List.range (K.1 + 1)).filter (hasLabel K.2)).length + K.2.length -
      (edgePairs K.1 K.2).length)
    ((edgePairs K.1 K.2).length -
      (((List.range (K.1 + 1)).filter (hasLabel K.2)).length + K.2.length))

namespace DiscDatum

/-- The banded list of a datum. -/
abbrev bandedList (D : DiscDatum) : ℕ × List (List ℕ) := banded D.1 D.2.1

/-- The components of the sides of the banded list: the colours. -/
def colourComponents (D : DiscDatum) : List (ℕ × List (List ℕ)) :=
  (componentStarts ((bandedList D).1, sideList (bandedList D))).map
    (componentList ((bandedList D).1, sideList (bandedList D)))

/-- The colour of each label: the first component of the sides with the label. -/
def colours (D : DiscDatum) : List ℕ :=
  (List.range (D.1.1 + 1)).map fun a => (colourComponents D).findIdx fun K => hasLabel K.2 a

/-- A component with sides, all of whose cocycles on the sides are exact. -/
def isBallLike (e : ℕ × List (List ℕ)) : Bool := hasSideList e && hasExactSidesList e

/-- The components of the tetrahedra of the list that are no balls. -/
def pieceLists (D : DiscDatum) : List (ℕ × List (List ℕ)) :=
  ((componentStarts (D.1.1, tetraList D.1)).map (componentList (D.1.1, tetraList D.1))).filter
    fun e => !isBallLike e

/-- The signs of the banded list on the tetrahedra of a component. -/
def signsOn (D : DiscDatum) (e : ℕ × List (List ℕ)) : List Bool :=
  (tetraList e).map fun l => D.2.2.1.getD ((tetraList (bandedList D)).idxOf l) false

/-- **The code of a datum**: the Euler characteristics of the colours and the coloured pieces. -/
def code (D : DiscDatum) : ColouredCode PieceInput :=
  ((colourComponents D).map listedEuler,
    (pieceLists D).map fun e => (e, signsOn D e, colours D))

/-! ### Computability -/

section Computability

open Primrec

/-- The labels of a list of triangles are recognised primitive recursively. -/
theorem primrec_hasLabel : Primrec₂ hasLabel :=
  NormalSurfaces.primrec_list_any Primrec.fst
    (NormalSurfaces.primrec_list_any Primrec.snd
      (Primrec.eq.comp Primrec.snd (snd.comp (fst.comp fst))).decide.to₂).to₂

/-- The Euler characteristic of listed triangles is primitive recursive. -/
theorem primrec_listedEuler : Primrec listedEuler := by
  have hrange : Primrec fun K : ℕ × List (List ℕ) => List.range (K.1 + 1) :=
    list_range.comp (succ.comp fst)
  have hV : Primrec fun K : ℕ × List (List ℕ) =>
      ((List.range (K.1 + 1)).filter (hasLabel K.2)).length :=
    list_length.comp (NormalSurfaces.primrec_list_filter hrange
      (primrec_hasLabel.comp (snd.comp fst) Primrec.snd).to₂)
  have hedge : Primrec₂ fun (q : (ℕ × List (List ℕ)) × ℕ) (b : ℕ) => decide (q.2 < b) &&
      q.1.2.any fun u => (u.any fun c => decide (c = q.2)) && u.any fun c => decide (c = b) :=
    (Primrec.and.comp (Primrec.nat_lt.comp (snd.comp fst) Primrec.snd).decide
      (NormalSurfaces.primrec_list_any (snd.comp (fst.comp fst))
        (Primrec.and.comp
          (NormalSurfaces.primrec_list_any Primrec.snd
            (Primrec.eq.comp Primrec.snd (snd.comp (fst.comp (fst.comp fst)))).decide.to₂)
          (NormalSurfaces.primrec_list_any Primrec.snd
            (Primrec.eq.comp Primrec.snd (snd.comp (fst.comp fst))).decide.to₂)).to₂)).to₂
  have hE : Primrec fun K : ℕ × List (List ℕ) => (edgePairs K.1 K.2).length :=
    list_length.comp (list_flatMap hrange (list_map
      (NormalSurfaces.primrec_list_filter (hrange.comp fst) hedge)
      (Primrec.pair (snd.comp fst) Primrec.snd).to₂).to₂)
  exact Primrec₂.natPair.comp (nat_sub.comp (nat_add.comp hV (list_length.comp snd)) hE)
    (nat_sub.comp hE (nat_add.comp hV (list_length.comp snd)))

/-- The first members of the components are computable. -/
theorem computable_componentStarts : Computable componentStarts :=
  NormalSurfaces.Conjugacy.computable_filter Computable.snd
    (Primrec.eq.decide.to_comp.comp
      (list_head?.to_comp.comp (Computable.snd.comp NormalSurfaces.Haken.computable_componentList))
      (Computable.option_some.comp Computable.snd)).to₂

/-- The banded list is primitive recursive. -/
theorem primrec_bandedList : Primrec bandedList := by
  have hq : ∀ i : ℕ, Primrec fun q : DiscDatum × List ℕ => q.2.getD i 0 := fun i =>
    (list_getD 0).comp Primrec.snd (const i)
  have hl : ∀ i j k m : ℕ, Primrec fun q : DiscDatum × List ℕ =>
      [q.2.getD i 0, q.2.getD j 0, q.2.getD k 0, q.2.getD m 0] := fun i j k m =>
    list_cons.comp (hq i) (list_cons.comp (hq j) (list_cons.comp (hq k)
      (list_cons.comp (hq m) (const []))))
  exact Primrec.pair (fst.comp fst) (list_append.comp (snd.comp fst)
    (list_flatMap (fst.comp snd) (list_cons.comp (hl 0 1 2 5) (list_cons.comp (hl 0 1 4 5)
      (list_cons.comp (hl 0 3 4 5) (const [])))).to₂))

/-- The colours of the components are computable. -/
theorem computable_colourComponents : Computable colourComponents := by
  have hS : Computable fun D : DiscDatum => ((bandedList D).1, sideList (bandedList D)) :=
    (Primrec.pair (fst.comp primrec_bandedList) (primrec_sideList.comp primrec_bandedList)).to_comp
  exact NormalSurfaces.Conjugacy.computable_map (computable_componentStarts.comp hS)
    (NormalSurfaces.Haken.computable_componentList.comp (hS.comp Computable.fst)
      Computable.snd).to₂

/-- The colours of the labels are computable. -/
theorem computable_colours : Computable colours := by
  have h : Primrec fun q : DiscDatum × List (ℕ × List (List ℕ)) =>
      (List.range (q.1.1.1 + 1)).map fun a => q.2.findIdx fun K => hasLabel K.2 a :=
    list_map (list_range.comp (succ.comp (fst.comp (fst.comp fst))))
      (list_findIdx (snd.comp fst) (primrec_hasLabel.comp (snd.comp Primrec.snd)
        (snd.comp fst)).to₂).to₂
  exact (h.to_comp.comp (Computable.id.pair computable_colourComponents)).of_eq fun D => by
    simp only [colours, id_eq]

/-- The pieces are computable. -/
theorem computable_pieceLists : Computable pieceLists := by
  have hS : Computable fun D : DiscDatum => ((D.1.1, tetraList D.1) : ℕ × List (List ℕ)) :=
    (Primrec.pair (fst.comp fst) (NormalSurfaces.primrec_tetraList.comp fst)).to_comp
  have hball : Computable isBallLike :=
    Primrec.and.to_comp.comp NormalSurfaces.Haken.primrec_hasSideList.to_comp
      NormalSurfaces.Haken.computable_hasExactSidesList
  exact NormalSurfaces.Conjugacy.computable_filter
    (NormalSurfaces.Conjugacy.computable_map (computable_componentStarts.comp hS)
      (NormalSurfaces.Haken.computable_componentList.comp (hS.comp Computable.fst)
        Computable.snd).to₂)
    (Primrec.not.to_comp.comp (hball.comp Computable.snd)).to₂

/-- **The code is computable.** -/
theorem computable_code : Computable code := by
  have hsign : Primrec₂ fun (D : DiscDatum) (e : ℕ × List (List ℕ)) => signsOn D e :=
    (list_map (NormalSurfaces.primrec_tetraList.comp snd)
      ((list_getD false).comp (fst.comp (snd.comp (snd.comp (fst.comp fst))))
        (list_idxOf.comp Primrec.snd
          (NormalSurfaces.primrec_tetraList.comp
            (primrec_bandedList.comp (fst.comp fst))))).to₂).to₂.of_eq fun D e => by
      simp only [signsOn]
      refine List.map_congr_left fun l _ => ?_
      simp only [List.idxOf]
      congr! 3
      exact Bool.eq_iff_iff.2 (by simp)
  exact (NormalSurfaces.Conjugacy.computable_map computable_colourComponents
      (primrec_listedEuler.to_comp.comp Computable.snd).to₂).pair
    (NormalSurfaces.Conjugacy.computable_map computable_pieceLists
      (Computable.snd.pair ((hsign.to_comp.comp Computable.fst Computable.snd).pair
        (computable_colours.comp Computable.fst))).to₂)

/-- The end triangles are primitive recursive. -/
theorem primrec_endTriangles : Primrec endTriangles := by
  have ht : ∀ i j k : ℕ, Primrec fun q : List (List ℕ) × List ℕ =>
      [q.2.getD i 0, q.2.getD j 0, q.2.getD k 0] := fun i j k =>
    list_cons.comp ((list_getD 0).comp Primrec.snd (const i))
      (list_cons.comp ((list_getD 0).comp Primrec.snd (const j))
        (list_cons.comp ((list_getD 0).comp Primrec.snd (const k)) (const [])))
  exact list_flatMap Primrec.id
    (list_cons.comp (ht 0 1 2) (list_cons.comp (ht 3 4 5) (const []))).to₂

/-- The test of the bands is primitive recursive. -/
theorem primrec_isBands : Primrec₂ isBands := by
  have hflat : Primrec fun q : (ℕ × List (List ℕ)) × List (List ℕ) => q.2.flatten :=
    list_flatten.comp Primrec.snd
  have hend : Primrec fun q : (ℕ × List (List ℕ)) × List (List ℕ) => endTriangles q.2 :=
    primrec_endTriangles.comp Primrec.snd
  have hlen : Primrec fun q : (ℕ × List (List ℕ)) × List (List ℕ) =>
      q.2.all fun l => decide (l.length = 6) :=
    NormalSurfaces.primrec_list_all Primrec.snd
      (Primrec.eq.comp (list_length.comp Primrec.snd) (const 6)).decide.to₂
  have hdist : Primrec fun q : (ℕ × List (List ℕ)) × List (List ℕ) =>
      (List.range q.2.flatten.length).all fun i =>
        decide (q.2.flatten.idxOf (q.2.flatten.getD i 0) = i) :=
    NormalSurfaces.primrec_list_all (list_range.comp (list_length.comp hflat))
      (Primrec.eq.comp (list_idxOf.comp ((list_getD 0).comp (hflat.comp fst) Primrec.snd)
        (hflat.comp fst)) Primrec.snd).decide.to₂
  have hside : Primrec fun q : (ℕ × List (List ℕ)) × List (List ℕ) =>
      (endTriangles q.2).all fun t => (sideList q.1).any fun u =>
        t.all fun a => u.any fun b => decide (b = a) :=
    NormalSurfaces.primrec_list_all hend
      (NormalSurfaces.primrec_list_any (primrec_sideList.comp (fst.comp fst))
        (NormalSurfaces.primrec_list_all (snd.comp fst)
          (NormalSurfaces.primrec_list_any (snd.comp fst)
            (Primrec.eq.comp Primrec.snd (snd.comp fst)).decide.to₂).to₂).to₂).to₂
  have hmeet : Primrec fun q : (ℕ × List (List ℕ)) × List (List ℕ) =>
      q.1.2.all fun l => (List.range (endTriangles q.2).length).all fun i =>
        (List.range (endTriangles q.2).length).all fun j => decide (i = j) ||
          !(NormalSurfaces.Haken.sharesLabel l ((endTriangles q.2).getD i []) &&
            NormalSurfaces.Haken.sharesLabel l ((endTriangles q.2).getD j [])) := by
    have hget : ∀ {β : Type} [Primcodable β] {f : β → List (List ℕ)} {k : β → ℕ},
        Primrec f → Primrec k → Primrec fun b => (f b).getD (k b) [] := fun hf hk =>
      (list_getD []).comp hf hk
    exact NormalSurfaces.primrec_list_all (snd.comp fst)
      (NormalSurfaces.primrec_list_all (list_range.comp (list_length.comp (hend.comp fst)))
        (NormalSurfaces.primrec_list_all
          (list_range.comp (list_length.comp (hend.comp (fst.comp fst))))
          (Primrec.or.comp (Primrec.eq.comp (snd.comp fst) Primrec.snd).decide
            (Primrec.not.comp (Primrec.and.comp
              (NormalSurfaces.Haken.primrec_sharesLabel.comp (snd.comp (fst.comp fst))
                (hget (hend.comp (fst.comp (fst.comp fst))) (snd.comp fst)))
              (NormalSurfaces.Haken.primrec_sharesLabel.comp (snd.comp (fst.comp fst))
                (hget (hend.comp (fst.comp (fst.comp fst))) Primrec.snd))))).to₂).to₂).to₂
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp hlen hdist) hside) hmeet

/-- The test of the signs is primitive recursive. -/
theorem primrec_isSigned : Primrec₂ isSigned := by
  have hT : Primrec fun q : (ℕ × List (List ℕ)) × List Bool => tetraList q.1 :=
    NormalSurfaces.primrec_tetraList.comp fst
  have hU : Primrec fun q : (ℕ × List (List ℕ)) × List Bool => sideList q.1 :=
    primrec_sideList.comp fst
  have hcoeff : Primrec fun z : ((ℕ × List (List ℕ)) × List Bool) × List ℕ =>
      faceCoeff (signedFaces (tetraList z.1.1) z.1.2) z.2 :=
    primrec_intSum (list_map (primrec_signedFaces.comp (hT.comp fst) (snd.comp fst))
      (Primrec.cond (Primrec.eq.comp (fst.comp Primrec.snd) (snd.comp fst)).decide
        (snd.comp Primrec.snd) (const 0)).to₂)
  exact Primrec.and.comp (primrec_boundsTest.comp (Primrec.pair hT (Primrec.pair Primrec.snd hU)))
    (NormalSurfaces.primrec_list_all hU (Primrec.or.comp
      (Primrec.eq.comp hcoeff (const 1)).decide (Primrec.eq.comp hcoeff (const (-1))).decide).to₂)

/-- **The test of a decomposition is computable.** -/
theorem computable_isDecomposition : Computable₂ isDecomposition := by
  have h1 : Computable fun q : (ℕ × List (List ℕ)) × DiscDatum =>
      (NormalSurfaces.Haken.isTetraListTest q.1 && NormalSurfaces.Haken.isTetraListTest q.2.1) :=
    (Primrec.and.comp (NormalSurfaces.Haken.primrec_isTetraListTest.comp fst)
      (NormalSurfaces.Haken.primrec_isTetraListTest.comp (fst.comp snd))).to_comp
  have h2 : Computable fun q : (ℕ × List (List ℕ)) × DiscDatum =>
      (isBands q.2.1 q.2.2.1 && isSigned (bandedList q.2) q.2.2.2.1) :=
    (Primrec.and.comp (primrec_isBands.comp (fst.comp snd) (fst.comp (snd.comp snd)))
      (primrec_isSigned.comp (primrec_bandedList.comp snd)
        (fst.comp (snd.comp (snd.comp snd))))).to_comp
  have h3 : Computable fun q : (ℕ × List (List ℕ)) × DiscDatum =>
      NormalSurfaces.Haken.homeoTest (bandedList q.2) q.1 q.2.2.2.2 :=
    (NormalSurfaces.Haken.primrec_homeoTest.comp
      (Primrec.pair (Primrec.pair (primrec_bandedList.comp snd) fst)
        (snd.comp (snd.comp (snd.comp snd))))).to_comp
  have h4 : Computable fun q : (ℕ × List (List ℕ)) × DiscDatum =>
      (componentsList q.2.1).all fun e => isPassingRim e [] :=
    NormalSurfaces.Conjugacy.computable_all
      (NormalSurfaces.Haken.computable_componentsList.comp
        (Computable.fst.comp Computable.snd))
      (NormalSurfaces.Haken.computable_isPassingRim.comp Computable.snd
        (Computable.const [])).to₂
  exact Primrec.and.to_comp.comp (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp h1 h2) h3) h4

end Computability

end DiscDatum

end LowDimensionalTopology
