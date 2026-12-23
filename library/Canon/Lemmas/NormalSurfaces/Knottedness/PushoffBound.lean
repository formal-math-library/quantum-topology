/-
The polygons of a surface parallel to regions of the boundary.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.PushoffCount
import Canon.Lemmas.NormalSurfaces.Knottedness.PushoffPlaces
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod

/-!
# The polygons of a pushed surface

Counting mod 2 the values on the places at the corners of a pushable set `L`, their changes across
edges inside and the values on regions gives that the places and regions are at most the edges
inside and twice the pieces.  If `L` is connected through glued regions too, twice the components
of the surface and the pieces are at most two more than twice the polygons and the band regions.

## Main results

* `PatternedComplex.IsPushable.numCircles_add_regionCount_le`: the count.
* `PatternedComplex.IsPushable.two_mul_card_components_le`: the bound on the components.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles FlagSurface

variable {C : PatternedComplex} {L : Finset (Fin C.size)}

namespace IsPushable

variable {h : C.IsPushable L} (hfree : ∀ d ∈ L, C.flip d ∈ L → C.flip (C.next d) ∉ L)

/-- The regions of `L`. -/
private abbrev regionSetoid (L : Finset (Fin C.size)) : Setoid {d // d ∈ L} :=
  (Perm.SameCycle.setoid C.next).comap Subtype.val

/-- The next corner of the region. -/
private def nextCorner (h : C.IsPushable L) (y : {d // d ∈ L}) : {d // d ∈ L} :=
  ⟨C.next y, (h.next_mem _).2 y.2⟩

/-- Both ends of an edge inside see one change. -/
private theorem change_otherEnd (h : C.IsPushable L) (a : h.Place → ZMod 2) (z : InnerEnd L) :
    a (h.cornerPlace hfree z.1) + a (h.cornerPlace hfree (nextCorner h z.1)) =
      a (h.cornerPlace hfree (otherEnd z).1) +
        a (h.cornerPlace hfree (nextCorner h (otherEnd z).1)) := by
  rw [show h.cornerPlace hfree (nextCorner h z.1) = h.cornerPlace hfree (otherEnd z).1 from
      h.cornerPlace_across hfree z.1 z.2,
    show h.cornerPlace hfree (nextCorner h (otherEnd z).1) =
      h.cornerPlace hfree (otherEnd (otherEnd z)).1 from
        h.cornerPlace_across hfree (otherEnd z).1 (otherEnd z).2, otherEnd_otherEnd, add_comm]

/-- The change of values on places across the edges inside. -/
private noncomputable def placeChange (h : C.IsPushable L) :
    (h.Place → ZMod 2) →ₗ[ZMod 2] (Quotient (innerEdgeSetoid L) → ZMod 2) :=
  { toFun := fun a => Quotient.lift (fun x : InnerEnd L => a (h.cornerPlace hfree x.1) +
      a (h.cornerPlace hfree (nextCorner h x.1))) fun x y e =>
        (show Setoid.ker (fun x : InnerEnd L => a (h.cornerPlace hfree x.1) +
          a (h.cornerPlace hfree (nextCorner h x.1))) x y from
            circleSetoid_le (fun z => change_otherEnd hfree h a z)
              (fun z => change_otherEnd hfree h a z) e)
    map_add' := fun _ _ => funext fun q => Quotient.inductionOn q fun _ =>
      add_add_add_comm _ _ _ _
    map_smul' := fun r _ => funext fun q => Quotient.inductionOn q fun _ =>
      (mul_add r _ _).symm }

open scoped Classical in
/-- The sum of values on regions at the two ends of an edge inside. -/
private noncomputable def regionChange (L : Finset (Fin C.size)) :
    (Quotient (regionSetoid L) → ZMod 2) →ₗ[ZMod 2] (Quotient (innerEdgeSetoid L) → ZMod 2) :=
  { toFun := fun g q => ∑ x : InnerEnd L with ⟦x⟧ = q, g ⟦x.1⟧
    map_add' := fun _ _ => funext fun _ => Finset.sum_add_distrib
    map_smul' := fun _ _ => funext fun _ => (Finset.mul_sum _ _ _).symm }

open scoped Classical in
/-- The changes of the two kinds pair to zero. -/
private theorem sum_change_mul (h : C.IsPushable L)
    [Fintype (Quotient (innerEdgeSetoid L))] (a : h.Place → ZMod 2)
    (g : Quotient (regionSetoid L) → ZMod 2) :
    ∑ q, placeChange hfree h a q * regionChange L g q = 0 := by
  let u := h.cornerPlace hfree
  let nx := nextCorner h
  let Φ := placeChange hfree h
  let δ := regionChange L
  let G : {d // d ∈ L} → ZMod 2 := fun y => g ⟦y⟧
  let A : {d // d ∈ L} → ZMod 2 := fun y => a (u y)
  show ∑ q, Φ a q * δ g q = 0
  calc ∑ q, Φ a q * δ g q = ∑ x : InnerEnd L, (A x.1 + A (nx x.1)) * G x.1 := by
        rw [← Finset.sum_fiberwise Finset.univ fun x : InnerEnd L =>
          (⟦x⟧ : Quotient (innerEdgeSetoid L))]
        refine Finset.sum_congr rfl fun q _ => ?_
        show Φ a q * ∑ x : InnerEnd L with ⟦x⟧ = q, g ⟦x.1⟧ = _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [← (Finset.mem_filter.1 hx).2]
        rfl
    _ = ∑ y : {d // d ∈ L}, (A y + A (nx y)) * G y := by
        rw [← Finset.sum_subtype (Finset.univ.filter fun y : {d // d ∈ L} => C.flip y.1 ∈ L)
          (p := fun y => C.flip y.1 ∈ L) (fun y => by simp) fun y => (A y + A (nx y)) * G y]
        refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
        have : A (nx y) = A y := congrArg a
          (h.cornerPlace_next hfree y fun e => hy (by simpa using e))
        rw [this, CharTwo.add_self_eq_zero, zero_mul]
    _ = 0 := by
        simp only [add_mul, Finset.sum_add_distrib]
        have hnx : Function.Bijective nx := by
          refine ⟨fun y z e => Subtype.ext (C.next.injective (congrArg Subtype.val e)), fun y =>
            ⟨⟨C.next⁻¹ y, (h.next_mem _).1 (by simp)⟩,
              Subtype.ext (C.next.apply_symm_apply _)⟩⟩
        rw [← hnx.sum_comp fun y => A y * G y, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun y _ => ?_
        rw [show G (nx y) = G y from congrArg g
          (Quotient.sound (sameRegion_next y.1).symm),
          CharTwo.add_self_eq_zero]

/-- The pieces of regions. -/
private def regionPiece (h : C.IsPushable L) :
    Quotient (regionSetoid L) → Quotient (pieceSetoid L) :=
  Quotient.map' id fun x y (e : C.next.SameCycle x.1 y.1) => by
    obtain ⟨x, hx⟩ := x
    obtain ⟨y, hy⟩ := y
    obtain ⟨i, rfl⟩ := e.exists_nat_pow_eq
    clear e
    induction i with
    | zero => exact Setoid.refl' _ _
    | succ i ih =>
      have e : (C.next ^ (i + 1)) x = C.next ((C.next ^ i) x) := by rw [pow_succ', Perm.mul_apply]
      have hm : (C.next ^ i) x ∈ L := (h.next_mem _).1 (e ▸ hy)
      exact Setoid.trans' _ (ih hm) (.rel _ _ (.inl e))

open scoped Classical in
/-- Values on regions of change zero come from the pieces. -/
private theorem ker_regionChange_le (h : C.IsPushable L) :
    LinearMap.ker (regionChange L) ≤
      LinearMap.range (LinearMap.funLeft (ZMod 2) (ZMod 2) (regionPiece h)) := by
  intro g hg
  have hk : ∀ x y, pieceSetoid L x y → g ⟦x⟧ = g ⟦y⟧ := fun x y e => by
    induction e with
    | rel a b e =>
      rcases e with e | e
      · exact congrArg g (Quotient.sound (show C.next.SameCycle a.1 b.1 from ⟨1, by simp [e]⟩))
      · have hab := congrFun (LinearMap.mem_ker.1 hg) ⟦⟨a, e ▸ b.2⟩⟧
        change ∑ z : InnerEnd L with ⟦z⟧ = _, g ⟦z.1⟧ = 0 at hab
        rw [innerEdge_fiber, Finset.sum_pair (otherEnd_ne _).symm, CharTwo.add_eq_zero] at hab
        exact hab.trans (congrArg (fun z => g ⟦z⟧) (Subtype.ext e.symm))
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  exact ⟨Quotient.lift (fun x => g ⟦x⟧) hk, funext fun q => Quotient.inductionOn q fun x => rfl⟩

/-- Values on places of change zero come from the pieces. -/
private theorem ker_placeChange_le (h : C.IsPushable L) :
    LinearMap.ker (placeChange hfree h) ≤
      LinearMap.range (LinearMap.funLeft (ZMod 2) (ZMod 2) h.placePiece) := by
  let u := h.cornerPlace hfree
  let nx := nextCorner h
  let Φ := placeChange hfree h
  intro a ha
  have hedge : ∀ x : InnerEnd L, a (u (nx x.1)) = a (u x.1) := fun x =>
    (CharTwo.add_eq_zero.1 (congrFun (LinearMap.mem_ker.1 ha) ⟦x⟧)).symm
  have hk : ∀ x y, pieceSetoid L x y → a (u x) = a (u y) := fun x y e => by
    induction e with
    | rel p q e =>
      rcases e with e | e
      · rw [show q = nx p from Subtype.ext e]
        by_cases hp : C.flip p.1 ∈ L
        · exact (hedge ⟨p, hp⟩).symm
        · exact congrArg a (h.cornerPlace_next hfree p hp).symm
      · have hp : C.flip p.1 ∈ L := e ▸ q.2
        rw [show q = ⟨C.flip p, hp⟩ from Subtype.ext e, ← hedge ⟨p, hp⟩]
        exact congrArg a (h.cornerPlace_across hfree p hp)
    | refl p => rfl
    | symm p q _ ih => exact ih.symm
    | trans p q r _ _ ih ih' => exact ih.trans ih'
  refine ⟨Quotient.lift (fun x => a (u x)) hk, funext fun c => ?_⟩
  obtain ⟨y, rfl⟩ := h.cornerPlace_surjective hfree c
  show Quotient.lift _ hk (h.placePiece _) = _
  rw [h.placePiece_cornerPlace hfree]
  rfl

open scoped Classical in
/-- **The count of polygons.**  Polygons, band regions and regions of `L` are at most the edges
inside and twice the pieces. -/
theorem numCircles_add_regionCount_le (h : C.IsPushable L)
    (hfree : ∀ d ∈ L, C.flip d ∈ L → C.flip (C.next d) ∉ L) :
    2 * numCircles (pushoff h).arc (pushoff h).flipPoint +
        2 * Nat.card (Quotient (bandSetoid L)) + 2 * C.regionCount L ≤
      C.innerEdgeEnds L + 4 * Nat.card (Quotient (pieceSetoid L)) := by
  have : Fintype (Quotient (innerEdgeSetoid L)) := Fintype.ofFinite _
  have : Finite h.Place := inferInstance
  have key := card_add_card_le_of_orth (placeChange hfree h) (regionChange L) h.placePiece
    (regionPiece h) (sum_change_mul hfree h) (ker_placeChange_le hfree h) (ker_regionChange_le h)
  rw [Nat.card_sum] at key
  rw [innerEdgeEnds_eq]
  show 2 * Nat.card (Quotient (circleSetoid (pushoff h).arc (pushoff h).flipPoint)) + _ +
    2 * Nat.card (Quotient (regionSetoid L)) ≤ _
  omega

open scoped Classical in
/-- The component of a place: of the surface, or of the band regions with glued ones as one. -/
noncomputable def placeComponent (h : C.IsPushable L) : h.Place →
    Quotient (flagSetoid (pushoff h).arc (pushoff h).flipPoint (pushoff h).gluePoint) ⊕
      Quotient (bandPairSetoid L) :=
  Sum.map (Quotient.map' id fun _ _ e =>
      (le_sup_left : circleSetoid (pushoff h).arc (pushoff h).flipPoint ≤ flagSetoid _ _ _) e)
    (Quotient.map' id fun x y e =>
      show bandPairSetoid L x y from Relation.EqvGen.rel x y (Or.inl e))

open scoped Classical in
/-- A place is joined to that of the glued band beside it. -/
theorem placeComponent_glue (h : C.IsPushable L) {n : Fin C.size} (hn : n ∉ L)
    (hfn : C.flip n ∈ L) (hg : C.kind n = .glued) (hgn : C.glue n ∉ L)
    (hfg : C.flip (C.glue n) ∈ L) :
    h.placeComponent (h.runPlace (C.glue n) hgn hfg) = h.placeComponent (h.runPlace n hn hfn) := by
  by_cases hb : IsBandRegion L n
  · rw [runPlace, runPlace, dif_pos hb, dif_pos (h.isBandRegion_glue hb)]
    exact congrArg Sum.inr (Quotient.sound
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr rfl))))
  have hbg : ¬ IsBandRegion L (C.glue n) := fun e => hb (C.glue_glue n ▸ h.isBandRegion_glue e)
  rw [h.runPlace_of_not hn hfn hb, h.runPlace_of_not hgn hfg hbg]
  refine congrArg Sum.inl (Quotient.sound ?_)
  have he := h.isHeadMark_runStart hn hb hfn
  set e := runStart L n with hedef
  have heg : C.kind e = .glued := by
    refine Eq.trans ?_ hg
    have := h.apply_eq_apply_next_runStart (F := C.kind)
      (fun x _ _ _ => by rw [next_apply, C.kind_next]) hn hb hfn
    rw [this, next_apply, C.kind_next]
  have hstart : runStart L (C.glue n) = runStart L (C.next⁻¹ (C.glue e)) := by
    rw [next_inv_glue heg]
    refine h.apply_eq_apply_next_runStart (F := fun x => runStart L (C.glue x))
      (fun x hx hfx hfx' => ?_) hn hb hfn
    by_cases hxg : C.kind x = .glued
    · have hng : C.glue (C.next x) ∉ L := fun hm => h.not_glued _ hm (by
        rw [C.kind_glue, next_apply, C.kind_next, hxg])
      have hnx : C.next (C.glue (C.next x)) = C.glue x := C.next_glue_next x hxg
      have := runStart_next (L := L) (n := C.glue (C.next x))
        (by rw [hnx]; exact (h.flip_glue_mem x).2 hfx)
      rw [hnx] at this
      exact this.symm
    · rw [C.glue_eq_self hxg, C.glue_eq_self (by rw [next_apply, C.kind_next]; exact hxg)]
      exact runStart_next hfx'
  have htm : IsTailMark L (C.glue e) := (h.isTailMark_glue heg).2 he
  obtain ⟨he', harc⟩ := h.arc_tailPoint htm
  have h3 : (pushoff h).gluePoint (headPoint he) = tailPoint htm :=
    reversePoint_headPoint _ _ _ ((C.glue_ne_iff e).2 heg) _ _
  show flagSetoid _ _ _ (headPoint _) (headPoint he)
  rw [headPoint_congr hstart _ he', ← harc, ← h3]
  exact Setoid.symm' _ (Setoid.trans' _ (flagSetoid_apply₂ _ _ _ _) (flagSetoid_apply₀ _ _ _ _))

/-- Glued band regions come two at a time at most, and the others one at a time. -/
theorem card_bandRegions_le (h : C.IsPushable L) :
    Nat.card (Quotient (bandSetoid L)) +
        Nat.card {q : Quotient (bandPairSetoid L) // ∃ n, ⟦n⟧ = q ∧ C.kind n.1 ≠ .glued} ≤
      2 * Nat.card (Quotient (bandPairSetoid L)) := by
  classical
  let Q := Quotient (Perm.SameCycle.setoid C.next)
  let pair : {n // IsBandRegion L n} → Sym2 Q := fun n => s(⟦n.1⟧, ⟦C.glue n.1⟧)
  have hpair : ∀ x y, bandPairSetoid L x y → pair x = pair y := fun x y e => by
    induction e with
    | rel a b e =>
      rcases e with e | e
      · obtain ⟨i, hi⟩ := e.exists_nat_pow_eq
        have hk : ∀ j, C.next.SameCycle (C.glue a.1) (C.glue ((C.next ^ j) a.1)) := fun j => by
          induction j with
          | zero => exact Perm.SameCycle.refl _ _
          | succ j ih =>
            rw [pow_succ', Perm.mul_apply]
            by_cases hg : C.kind ((C.next ^ j) a.1) = .glued
            · refine ih.trans (Perm.SameCycle.symm ⟨1, ?_⟩)
              rw [zpow_one]
              exact C.next_glue_next _ hg
            · rw [C.glue_eq_self hg] at ih
              rw [C.glue_eq_self (show C.kind (C.next ((C.next ^ j) a.1)) ≠ .glued by
                rw [next_apply, C.kind_next]; exact hg)]
              exact ih.trans (sameRegion_next _)
        refine congrArg₂ (fun u v : Q => s(u, v)) (Quotient.sound e) (Quotient.sound ?_)
        show C.next.SameCycle _ _
        rw [← hi]
        exact hk i
      · show s(_, _) = s(_, _)
        rw [e, C.glue_glue, Sym2.eq_swap]
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  have : Fintype (Quotient (bandSetoid L)) := Fintype.ofFinite _
  have : Fintype (Quotient (bandPairSetoid L)) := Fintype.ofFinite _
  let f : Quotient (bandSetoid L) → Quotient (bandPairSetoid L) := Quotient.map' id
    fun x y e => show bandPairSetoid L x y from Relation.EqvGen.rel x y (Or.inl e)
  let Lone : Quotient (bandPairSetoid L) → Prop := fun q => ∃ n, ⟦n⟧ = q ∧ C.kind n.1 ≠ .glued
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.card_filter, ← Finset.card_univ, ← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _),
    ← Finset.sum_add_distrib, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun q _ => ?_
  have key : ∀ n, ⟦n⟧ = q → (Finset.univ.filter fun r => f r = q) ⊆
      {⟦n⟧, ⟦⟨C.glue n.1, h.isBandRegion_glue n.2⟩⟧} := fun n hq r hr => by
    induction r using Quotient.ind with
    | _ m =>
      have := hpair m n (Quotient.exact ((Finset.mem_filter.1 hr).2.trans hq.symm))
      have hm : (⟦m.1⟧ : Q) ∈ pair n := this ▸ Sym2.mem_mk_left _ _
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases Sym2.mem_iff.1 hm with e | e
      · exact .inl (Quotient.sound (Quotient.exact e :))
      · exact .inr (Quotient.sound (Quotient.exact e :))
  by_cases hq : Lone q
  · rw [if_pos hq]
    obtain ⟨n, hn, hk⟩ := hq
    refine Nat.succ_le_succ ((Finset.card_le_card ((key n hn).trans ?_)).trans
      (Finset.card_singleton ⟦n⟧).le)
    simp [C.glue_eq_self hk]
  · rw [if_neg hq, Nat.add_zero]
    induction q using Quotient.ind with
    | _ n => exact (Finset.card_le_card (key n rfl)).trans Finset.card_le_two

open scoped Classical in
/-- **The components of the pushed surface.**  If `L` is connected through edges inside and glued
regions, twice the components and the pieces are at most two more than twice the polygons and the
band regions, less one for each of these that is not glued. -/
theorem two_mul_card_components_le (h : C.IsPushable L)
    (hfree : ∀ d ∈ L, C.flip d ∈ L → C.flip (C.next d) ∉ L)
    (hL : ∀ x y : {d // d ∈ L}, Relation.EqvGen (fun a b : {d // d ∈ L} => b.1 = C.next a.1 ∨
      b.1 = C.flip a.1 ∨ b.1 = C.flip (C.glue (C.flip a.1))) x y) :
    2 * Nat.card (Quotient (flagSetoid (pushoff h).arc (pushoff h).flipPoint
        (pushoff h).gluePoint)) + 2 * Nat.card (Quotient (pieceSetoid L)) +
        Nat.card {q : Quotient (bandPairSetoid L) // ∃ n, ⟦n⟧ = q ∧ C.kind n.1 ≠ .glued} ≤
      2 * numCircles (pushoff h).arc (pushoff h).flipPoint +
        Nat.card (Quotient (bandSetoid L)) + 2 := by
  have : Fintype h.Place := Fintype.ofFinite _
  have : Fintype (Quotient (flagSetoid (pushoff h).arc (pushoff h).flipPoint
      (pushoff h).gluePoint) ⊕ Quotient (bandPairSetoid L)) := Fintype.ofFinite _
  have : Fintype (Quotient (pieceSetoid L)) := Fintype.ofFinite _
  let U := LinearMap.funLeft (ZMod 2) (ZMod 2) h.placeComponent
  let K := LinearMap.funLeft (ZMod 2) (ZMod 2) h.placePiece
  have hU : Function.Injective U := LinearMap.funLeft_injective_of_surjective _ _ _
    (Sum.map_surjective.2 ⟨fun q => Quotient.inductionOn q fun p => ⟨⟦p⟧, rfl⟩,
      fun q => Quotient.inductionOn q fun p => ⟨⟦p⟧, rfl⟩⟩)
  have hK : Function.Injective K := LinearMap.funLeft_injective_of_surjective _ _ _ fun q =>
    Quotient.inductionOn q fun y => ⟨_, h.placePiece_cornerPlace hfree y⟩
  have hinter : LinearMap.range U ⊓ LinearMap.range K ≤
      Submodule.span (ZMod 2) {fun _ : h.Place => (1 : ZMod 2)} := by
    rintro _ ⟨⟨ψ, rfl⟩, φ, hφ⟩
    let G : {d // d ∈ L} → ZMod 2 := fun y => φ ⟦y⟧
    have hG : ∀ y, ψ (h.placeComponent (h.cornerPlace hfree y)) = G y := fun y => by
      have := congrFun hφ (h.cornerPlace hfree y)
      simp only [K, U, LinearMap.funLeft_apply, h.placePiece_cornerPlace hfree] at this
      exact this.symm
    have hconst : ∀ x y, G x = G y := fun x y => by
      induction hL x y with
      | rel a b e =>
        rcases e with e | e | e
        · exact congrArg φ (Quotient.sound (.rel _ _ (.inl e)))
        · exact congrArg φ (Quotient.sound (.rel _ _ (.inr e)))
        · by_cases hg : C.kind (C.flip a.1) = .glued
          · have ha : C.flip a.1 ∉ L := fun hm => h.not_glued _ hm hg
            have hgn : C.glue (C.flip a.1) ∉ L := fun hm => h.not_glued _ hm (by
              rw [C.kind_glue, hg])
            rw [← hG, ← hG]
            have hfa : C.flip (C.flip a.1) ∈ L := by rw [C.flip_flip]; exact a.2
            have h1 : h.cornerPlace hfree a = h.runPlace _ ha hfa :=
              h.runPlace_congr (if_neg ha) _ _ _ _
            have h2 : h.cornerPlace hfree b = h.runPlace _ hgn (e ▸ b.2) :=
              h.runPlace_congr (by rw [bandDart, e, C.flip_flip, if_neg hgn]) _ _ _ _
            rw [h1, h2]
            exact congrArg ψ (h.placeComponent_glue ha hfa hg hgn (e ▸ b.2)).symm
          · rw [C.glue_eq_self hg, C.flip_flip] at e
            rw [Subtype.ext e]
      | refl a => rfl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih ih' => exact ih.trans ih'
    by_cases hne : Nonempty {d // d ∈ L}
    · obtain ⟨y₀⟩ := hne
      refine Submodule.mem_span_singleton.2 ⟨G y₀, funext fun c => ?_⟩
      obtain ⟨y, rfl⟩ := h.cornerPlace_surjective hfree c
      show G y₀ * 1 = ψ (h.placeComponent (h.cornerPlace hfree y))
      rw [mul_one, hG, hconst y₀ y]
    · refine Submodule.mem_span_singleton.2 ⟨0, funext fun c => ?_⟩
      exact absurd ⟨(h.cornerPlace_surjective hfree c).choose⟩ hne
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range U) (LinearMap.range K)
  have h₂ := (Submodule.finrank_mono hinter).trans (finrank_span_le_card _)
  rw [LinearMap.finrank_range_of_inj hU, LinearMap.finrank_range_of_inj hK] at h₁
  have h₃ := Submodule.finrank_le (LinearMap.range U ⊔ LinearMap.range K)
  simp only [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, Nat.card_sum,
    Set.toFinset_singleton, Finset.card_singleton] at h₁ h₂ h₃
  have h₄ := h.card_bandRegions_le
  show 2 * Nat.card (Quotient (flagSetoid (pushoff h).arc (pushoff h).flipPoint
      (pushoff h).gluePoint)) + _ + _ ≤
    2 * Nat.card (Quotient (circleSetoid (pushoff h).arc (pushoff h).flipPoint)) + _ + 2
  omega

/-- Beside `L` lies a band region or a point of the pushed surface in the same kind of region. -/
theorem isBandRegion_or_exists_point (h : C.IsPushable L) {v : Fin C.size} (hv : v ∉ L)
    (hfv : C.flip v ∈ L) :
    IsBandRegion L v ∨ ∃ p : Point (pushoff h).count, C.kind p.1 = C.kind v := by
  refine (Classical.em _).imp_right fun hr => ?_
  refine ⟨headPoint (h.isHeadMark_runStart hv hr hfv), ?_⟩
  refine Eq.trans ?_ (h.apply_eq_apply_next_runStart (F := C.kind)
    (fun x _ _ _ => by rw [next_apply, C.kind_next]) hv hr hfv).symm
  show C.kind (runStart L v) = C.kind (C.next (runStart L v))
  rw [next_apply, C.kind_next]

end IsPushable

end NormalSurfaces.Knottedness.PatternedComplex
