/-
The union of the pieces of a datum.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.DiscPieces

/-!
# The union of the pieces

The pieces of a datum are some of the components of the space of its list: they are disjoint, each
is open and closed, and off their union lie the components that are taken for balls.

## Main definitions and results

* `LowDimensionalTopology.DiscDatum.pieceSet`, `LowDimensionalTopology.DiscDatum.pieceUnion`.
* `LowDimensionalTopology.DiscDatum.eq_of_mem_pieceSet`: the pieces are disjoint.
* `LowDimensionalTopology.DiscDatum.exists_isBallLike`: off the union a component is taken for a ball.
* `LowDimensionalTopology.DiscDatum.exists_pieceUnion_homeomorph`: homeomorphisms of pieces fit together.
-/

open Set Topology
open Manifold3 (tetrahedraSpace IsTetrahedronList)
open NormalSurfaces (tetraList)
open NormalSurfaces.Haken (componentList mem_componentList_iff mem_of_mem_componentList
  sharesLabel_iff)

noncomputable section

namespace LowDimensionalTopology

/-- A component lists members of the list in their order. -/
theorem exists_componentList_eq_filter {d : ℕ × List (List ℕ)} {k : List ℕ} (hk : k ∈ d.2) :
    ∃ p : List ℕ → Bool, (componentList d k).2 = d.2.filter p := by
  show ∃ p, NormalSurfaces.Conjugacy.reached d.2 _ k = _
  rw [NormalSurfaces.Conjugacy.reached, ← Nat.succ_pred_eq_of_pos (List.length_pos_of_mem hk),
    Function.iterate_succ_apply']
  exact ⟨_, rfl⟩

/-- A component does not depend on its member, as a list. -/
theorem componentList_eq_of_mem {d : ℕ × List (List ℕ)} {l m : List ℕ} (hl : l ∈ d.2)
    (hm : m ∈ (componentList d l).2) : componentList d m = componentList d l := by
  have hmd := mem_of_mem_componentList hl hm
  have hsymm : ∀ {u v : List ℕ}, u ∈ d.2 →
      Relation.ReflTransGen (fun u v => v ∈ d.2 ∧ NormalSurfaces.Haken.sharesLabel u v = true) u v →
      Relation.ReflTransGen (fun u v => v ∈ d.2 ∧ NormalSurfaces.Haken.sharesLabel u v = true)
        v u :=
    fun {u v} hu h => by
      induction h with
      | refl => exact .refl
      | @tail b c hub hbc ih =>
        obtain ⟨x, hx, hx'⟩ := sharesLabel_iff.1 hbc.2
        have hb : b ∈ d.2 := mem_of_mem_componentList hu ((mem_componentList_iff hu).2 hub)
        exact Relation.ReflTransGen.head ⟨hb, sharesLabel_iff.2 ⟨x, hx', hx⟩⟩ ih
  have hlm := (mem_componentList_iff hl).1 hm
  obtain ⟨p, hp⟩ := exists_componentList_eq_filter hmd
  obtain ⟨q, hq⟩ := exists_componentList_eq_filter hl
  refine Prod.ext rfl (hp.trans (hq.symm ▸ List.filter_congr fun k hk => Bool.eq_iff_iff.2 ?_))
  have h1 : k ∈ (componentList d m).2 ↔ k ∈ (componentList d l).2 := by
    rw [mem_componentList_iff hmd, mem_componentList_iff hl]
    exact ⟨hlm.trans, fun h => (hsymm hl hlm).trans h⟩
  rw [hp, hq] at h1
  simpa [hk] using h1

/-- A component has a first member. -/
theorem exists_componentStart_eq {d : ℕ × List (List ℕ)} {l : List ℕ} (hl : l ∈ d.2) :
    ∃ r ∈ componentStarts d, componentList d r = componentList d l := by
  obtain ⟨r, hr⟩ : ∃ r, (componentList d l).2.head? = some r := by
    refine Option.isSome_iff_exists.1 (List.isSome_head?.2 fun h => ?_)
    have := (mem_componentList_iff hl).2 .refl
    rw [h] at this
    exact List.not_mem_nil this
  have hmem := List.mem_of_mem_head? hr
  have heq := componentList_eq_of_mem hl hmem
  refine ⟨r, List.mem_filter.2 ⟨mem_of_mem_componentList hl hmem, decide_eq_true ?_⟩, heq⟩
  rw [heq, hr]

/-- The first members give different components. -/
theorem nodup_map_componentStarts {d : ℕ × List (List ℕ)} (hd : d.2.Nodup) :
    ((componentStarts d).map (componentList d)).Nodup := by
  refine List.Nodup.map_on (fun r hr r' hr' h => ?_) (hd.filter _)
  have h1 := of_decide_eq_true (List.mem_filter.1 hr).2
  have h2 := of_decide_eq_true (List.mem_filter.1 hr').2
  rw [h, h2] at h1
  exact (Option.some_inj.1 h1).symm

namespace DiscDatum

variable (D : DiscDatum)

/-- The bound of a piece is that of the list. -/
theorem fst_getElem_pieceLists (i : Fin (pieceLists D).length) : (pieceLists D)[i].1 = D.1.1 := by
  obtain ⟨r, -, e⟩ := List.mem_map.1 (List.mem_filter.1 (List.getElem_mem i.2)).1
  exact (congrArg Prod.fst e).symm

/-- The points of the list in a piece. -/
def pieceSet (i : Fin (pieceLists D).length) : Set (tetrahedraSpace D.1) :=
  {p | (fun v => (p : Fin (D.1.1 + 1) → ℝ)
    (Fin.cast (by rw [fst_getElem_pieceLists]) v)) ∈ tetrahedraSpace (pieceLists D)[i]}

/-- The union of the pieces. -/
def pieceUnion : Set (tetrahedraSpace D.1) :=
  ⋃ i, pieceSet D i

variable {D}

/-- A point of a piece is a point of the component of its first member. -/
theorem mem_pieceSet {i : Fin (pieceLists D).length} {r : List ℕ}
    (hr : (pieceLists D)[i] = componentList (D.1.1, tetraList D.1) r) (p : tetrahedraSpace D.1) :
    p ∈ pieceSet D i ↔
      (p : Fin (D.1.1 + 1) → ℝ) ∈ tetrahedraSpace (componentList (D.1.1, tetraList D.1) r) := by
  have key : ∀ (e : ℕ × List (List ℕ)) (h : e.1 = D.1.1),
      e = componentList (D.1.1, tetraList D.1) r →
      ((fun v => (p : Fin (D.1.1 + 1) → ℝ) (Fin.cast (by rw [h]) v)) ∈ tetrahedraSpace e ↔
        (p : Fin (D.1.1 + 1) → ℝ) ∈ tetrahedraSpace (componentList (D.1.1, tetraList D.1) r)) := by
    rintro e h rfl
    rfl
  exact key _ (fst_getElem_pieceLists D i) hr

/-- A piece is the component of a first member. -/
theorem exists_componentStart (i : Fin (pieceLists D).length) :
    ∃ r ∈ componentStarts (D.1.1, tetraList D.1),
      (pieceLists D)[i] = componentList (D.1.1, tetraList D.1) r ∧
      isBallLike (componentList (D.1.1, tetraList D.1) r) = false := by
  obtain ⟨h, hb⟩ := List.mem_filter.1 (List.getElem_mem i.2)
  obtain ⟨r, hr, e⟩ := List.mem_map.1 h
  exact ⟨r, hr, e.symm, by simpa [e] using hb⟩

/-- Two pieces with a common point are one. -/
theorem eq_of_mem_pieceSet {i j : Fin (pieceLists D).length} {p : tetrahedraSpace D.1}
    (hi : p ∈ pieceSet D i) (hj : p ∈ pieceSet D j) : i = j := by
  obtain ⟨r, hr, hir, -⟩ := exists_componentStart i
  obtain ⟨r', hr', hjr, -⟩ := exists_componentStart j
  rw [mem_pieceSet hir] at hi
  rw [mem_pieceSet hjr] at hj
  have hrT := mem_of_mem_componentStarts hr
  have hrT' := mem_of_mem_componentStarts hr'
  obtain ⟨m, hm, hpm⟩ := NormalSurfaces.Haken.mem_componentList_space_iff.1 hj
  have hmT := mem_of_mem_componentList hrT' hm
  have hmr := NormalSurfaces.Haken.mem_componentList_of_mem_closedFace hrT hmT hi hpm
  have he := (componentList_eq_of_mem hrT hmr).symm.trans (componentList_eq_of_mem hrT' hm)
  exact Fin.ext ((List.Nodup.getElem_inj_iff ((nodup_map_componentStarts
    (d := (D.1.1, tetraList D.1)) (NormalSurfaces.nodup_tetraList _)).filter _)).1
    (hir.trans (he.trans hjr.symm) : (pieceLists D)[(i : ℕ)] = (pieceLists D)[(j : ℕ)]))

variable (hP : IsTetrahedronList D.1)
include hP

/-- A piece is open and closed. -/
theorem isClopen_pieceSet (i : Fin (pieceLists D).length) : IsClopen (pieceSet D i) := by
  obtain ⟨r, hr, hir, -⟩ := exists_componentStart i
  have h := NormalSurfaces.Haken.isClopen_componentList_space (mem_of_mem_componentStarts hr)
  let φ : tetrahedraSpace D.1 → tetrahedraSpace (D.1.1, tetraList D.1) :=
    fun p => ⟨p.1, (tetrahedraSpace_tetraList hP).symm ▸ p.2⟩
  have hφ : Continuous φ := continuous_subtype_val.subtype_mk _
  have he : pieceSet D i = φ ⁻¹' (Subtype.val ⁻¹'
      tetrahedraSpace (componentList (D.1.1, tetraList D.1) r)) :=
    Set.ext fun p => mem_pieceSet hir p
  rw [he]
  exact h.preimage hφ

/-- The union of the pieces is open and closed. -/
theorem isClopen_pieceUnion : IsClopen (pieceUnion D) :=
  isClopen_iUnion_of_finite fun i => isClopen_pieceSet hP i

/-- **Off the pieces a component is taken for a ball.** -/
theorem exists_isBallLike {p : tetrahedraSpace D.1} (hp : p ∉ pieceUnion D) :
    ∃ r ∈ componentStarts (D.1.1, tetraList D.1),
      (p : Fin (D.1.1 + 1) → ℝ) ∈ tetrahedraSpace (componentList (D.1.1, tetraList D.1) r) ∧
      isBallLike (componentList (D.1.1, tetraList D.1) r) = true ∧
      Subtype.val '' connectedComponent p =
        tetrahedraSpace (componentList (D.1.1, tetraList D.1) r) := by
  have hpT : (p : Fin (D.1.1 + 1) → ℝ) ∈ tetrahedraSpace (D.1.1, tetraList D.1) :=
    (tetrahedraSpace_tetraList hP).symm ▸ p.2
  obtain ⟨l, hl, -, hpl⟩ := NormalSurfaces.Haken.exists_mem_componentsList hpT
  obtain ⟨r, hr, he⟩ := exists_componentStart_eq hl
  replace hpl : (p : Fin (D.1.1 + 1) → ℝ) ∈
      tetrahedraSpace (componentList (D.1.1, tetraList D.1) r) := by
    rw [NormalSurfaces.Haken.mem_componentList_space_iff] at hpl ⊢
    obtain ⟨m, hm, hx⟩ := hpl
    exact ⟨m, (congrArg Prod.snd he).symm ▸ hm, hx⟩
  refine ⟨r, hr, hpl, ?_, ?_⟩
  · by_contra hb
    have hmem : componentList (D.1.1, tetraList D.1) r ∈ pieceLists D :=
      List.mem_filter.2 ⟨List.mem_map_of_mem hr, by simpa using hb⟩
    obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.1 hmem
    exact hp (mem_iUnion.2 ⟨⟨i, hi⟩, (mem_pieceSet hie p).2 hpl⟩)
  · refine (connectedComponentIn_eq_image p.2).symm.trans ?_
    refine Eq.trans (congrArg (connectedComponentIn · (p : Fin (D.1.1 + 1) → ℝ))
      (tetrahedraSpace_tetraList hP).symm) ?_
    exact NormalSurfaces.Haken.connectedComponentIn_eq
      (NormalSurfaces.Haken.ne_nil_and_le_of_isTetrahedronList (isTetrahedronList_tetraList hP))
      (mem_of_mem_componentStarts hr) hpl

/-- **Homeomorphisms of the pieces, matched by a bijection, fit together.** -/
theorem exists_pieceUnion_homeomorph {E : DiscDatum} (hE : IsTetrahedronList E.1)
    (π : Fin (pieceLists D).length ≃ Fin (pieceLists E).length)
    (h : ∀ i, pieceSet D i ≃ₜ pieceSet E (π i)) :
    ∃ H : pieceUnion D ≃ₜ pieceUnion E,
      ∀ i, ∀ p : pieceUnion D, ∀ hp : (p : tetrahedraSpace D.1) ∈ pieceSet D i,
      (H p : tetrahedraSpace E.1) = (h i ⟨p, hp⟩ : tetrahedraSpace E.1) := by
  choose idx hidx using fun p : pieceUnion D => mem_iUnion.1 p.2
  choose idx' hidx' using fun q : pieceUnion E => mem_iUnion.1 q.2
  let F : pieceUnion D → pieceUnion E := fun p =>
    ⟨(h (idx p) ⟨p, hidx p⟩ : tetrahedraSpace E.1), mem_iUnion.2 ⟨_, Subtype.prop _⟩⟩
  let G : pieceUnion E → pieceUnion D := fun q =>
    ⟨((h (π.symm (idx' q))).symm ⟨q, (π.apply_symm_apply (idx' q)).symm ▸ hidx' q⟩ :
      tetrahedraSpace D.1), mem_iUnion.2 ⟨_, Subtype.prop _⟩⟩
  have hF : ∀ (i : Fin (pieceLists D).length) (p : pieceUnion D)
      (hp : (p : tetrahedraSpace D.1) ∈ pieceSet D i),
      (F p : tetrahedraSpace E.1) = h i ⟨p, hp⟩ := fun i p hp => by
    obtain rfl : idx p = i := eq_of_mem_pieceSet (hidx p) hp
    rfl
  have hG : ∀ (i : Fin (pieceLists D).length) (q : pieceUnion E)
      (hq : (q : tetrahedraSpace E.1) ∈ pieceSet E (π i)),
      (G q : tetrahedraSpace D.1) = (h i).symm ⟨q, hq⟩ := fun i q hq => by
    obtain rfl : π.symm (idx' q) = i :=
      π.symm_apply_eq.2 (eq_of_mem_pieceSet (hidx' q) hq)
    rfl
  have hFc : Continuous F := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 p.2
    have hU : IsOpen (Subtype.val ⁻¹' pieceSet D i : Set (pieceUnion D)) :=
      (isClopen_pieceSet hP i).isOpen.preimage continuous_subtype_val
    refine ((continuousOn_iff_continuous_domRestrict.2 ?_).continuousAt (hU.mem_nhds hi))
    refine IsInducing.subtypeVal.continuous_iff.2 ?_
    have : (fun q : ↥(Subtype.val ⁻¹' pieceSet D i : Set (pieceUnion D)) =>
        (F q.1 : tetrahedraSpace E.1)) = fun q => (h i ⟨q.1.1, q.2⟩ : tetrahedraSpace E.1) :=
      funext fun q => hF i q.1 q.2
    show Continuous fun q : ↥(Subtype.val ⁻¹' pieceSet D i : Set (pieceUnion D)) =>
      (F q.1 : tetrahedraSpace E.1)
    rw [this]
    exact continuous_subtype_val.comp ((h i).continuous.comp (by fun_prop))
  have hGc : Continuous G := by
    refine continuous_iff_continuousAt.2 fun q => ?_
    obtain ⟨j, hj⟩ := mem_iUnion.1 q.2
    obtain ⟨i, rfl⟩ := π.surjective j
    have hU : IsOpen (Subtype.val ⁻¹' pieceSet E (π i) : Set (pieceUnion E)) :=
      (isClopen_pieceSet hE (π i)).isOpen.preimage continuous_subtype_val
    refine ((continuousOn_iff_continuous_domRestrict.2 ?_).continuousAt (hU.mem_nhds hj))
    refine IsInducing.subtypeVal.continuous_iff.2 ?_
    have : (fun r : ↥(Subtype.val ⁻¹' pieceSet E (π i) : Set (pieceUnion E)) =>
        (G r.1 : tetrahedraSpace D.1)) = fun r => ((h i).symm ⟨r.1.1, r.2⟩ : tetrahedraSpace D.1) :=
      funext fun r => hG i r.1 r.2
    show Continuous fun r : ↥(Subtype.val ⁻¹' pieceSet E (π i) : Set (pieceUnion E)) =>
      (G r.1 : tetrahedraSpace D.1)
    rw [this]
    exact continuous_subtype_val.comp ((h i).symm.continuous.comp (by fun_prop))
  refine ⟨⟨⟨F, G, fun p => ?_, fun q => ?_⟩, hFc, hGc⟩, hF⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 p.2
    refine Subtype.ext ((hG i (F p) ((hF i p hi).symm ▸ Subtype.prop _)).trans ?_)
    simp only [hF i p hi, Subtype.coe_eta, Homeomorph.symm_apply_apply]
  · obtain ⟨j, hj⟩ := mem_iUnion.1 q.2
    obtain ⟨i, rfl⟩ := π.surjective j
    refine Subtype.ext ((hF i (G q) ((hG i q hj).symm ▸ Subtype.prop _)).trans ?_)
    simp only [hG i q hj, Subtype.coe_eta, Homeomorph.apply_symm_apply]

end DiscDatum

end LowDimensionalTopology
