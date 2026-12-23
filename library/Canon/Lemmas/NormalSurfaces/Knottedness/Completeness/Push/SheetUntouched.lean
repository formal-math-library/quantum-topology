/-
The sheet at a marked circle through the frontier is untouched.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.CircleSeam
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.RimParity
import Canon.Lemmas.NormalSurfaces.Knottedness.LakeSide

/-!
# The sheet at a marked circle

A circle of marks in the side carried back from the fan that reaches the frontier runs along rims
of the chosen sheet between crossed verticals. Where the rims end the verticals are marked, and
these ends are even in number, so three crossings leave none for the edges out of the sheet. The
boundary circle of the disc then never enters the sheet.

## Main results

* `PatternedComplex.Pattern.IsDisc.forall_lake_of_closed`: the boundary of a disc is one circle.
* `PatternedComplex.IsSheetedEnds.count_eq_zero_of_mem_sheet`.

This file contains auxiliary lemmas only.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Finset StateCircles

/-- A property kept along the boundary of a disc holds at all its points in the lakes once it
holds at one. -/
theorem Pattern.IsDisc.forall_lake_of_closed {C : PatternedComplex} {P : C.Pattern}
    (hP : P.IsDisc) (hsep : C.HasSeparateCaps) {M : Point P.count → Prop}
    (harc : ∀ p, C.kind p.1 = .lake → M p → M (P.arc p))
    (hmate : ∀ p, C.kind p.1 = .lake → M p → M (P.matePoint p)) {p : Point P.count}
    (hp : C.kind p.1 = .lake) (hMp : M p) {q : Point P.count} (hq : C.kind q.1 = .lake) :
    M q := by
  have hlake : ∀ x : Point P.count, C.kind x.1 = .lake → C.kind (P.matePoint x).1 = .lake :=
    fun x hx => by rw [P.fst_matePoint]; exact hsep _ hx
  have key : ∀ x y, P.turnPoint.SameCycle x y → C.kind x.1 = .lake → M x → M y := by
    intro x y hxy hx hM
    obtain ⟨n, rfl⟩ := hxy.exists_nat_pow_eq
    suffices h : C.kind ((P.turnPoint ^ n) x).1 = .lake ∧ M ((P.turnPoint ^ n) x) from h.2
    clear hxy
    induction n with
    | zero => exact ⟨hx, hM⟩
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply, turnPoint_apply]
      exact ⟨(P.kind_arc _).trans (hlake _ ih.1), harc _ (hlake _ ih.1) (hmate _ ih.1 ih.2)⟩
  rcases hP.sameCycle_turnPoint_or hp hq with h | h
  · exact key _ _ h hp hMp
  · exact key _ _ h (hlake p hp) (hmate p hp hMp)

/-- The darts of one end are on one edge. -/
theorem endSetoid_le_circleSetoid {C : PatternedComplex} :
    C.endSetoid ≤ circleSetoid C.flip C.glue := by
  refine Setoid.eqvGen_le ?_
  rintro a _ ⟨-, rfl⟩
  exact Setoid.trans' _ (circleSetoid_right _ _ a) (circleSetoid_left _ _ _)

open scoped Classical in
/-- An even set with an odd class has another one. -/
theorem exists_odd_class {α : Type*} [Fintype α] {r : Setoid α} {T : Finset α}
    (hT : Even T.card) {a₀ : α} (hodd₀ : Odd (T.filter fun e => r a₀ e).card) :
    ∃ a₁ ∈ T, Odd (T.filter fun e => r a₁ e).card ∧ ¬ r a₀ a₁ := by
  classical
  by_contra hno
  push Not at hno
  let cls : α → Quotient r := Quotient.mk r
  have hfib : ∀ a, (T.filter fun e => cls e = cls a) = T.filter fun e => r a e := fun a =>
    filter_congr fun e _ =>
      ⟨fun g => Setoid.symm' _ (Quotient.exact g), fun g => Quotient.sound (Setoid.symm' _ g)⟩
  have h₁ : (T.filter fun e => ¬ cls e = cls a₀).card % 2 = 0 := by
    rw [card_eq_sum_card_fiberwise (f := cls) (t := (T.image cls).erase (cls a₀))
      fun e he => mem_erase.2 ⟨(mem_filter.1 he).2,
        mem_image_of_mem _ (mem_filter.1 he).1⟩, Finset.sum_nat_mod]
    refine (congrArg (· % 2) (sum_eq_zero fun q hq => ?_)).trans rfl
    obtain ⟨hq₀, hq⟩ := mem_erase.1 hq
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hq
    rw [filter_filter, show (T.filter fun e => cls e ≠ cls a₀ ∧ cls e = cls a) =
      T.filter fun e => cls e = cls a from filter_congr fun e _ =>
        ⟨And.right, fun g => ⟨fun g' => hq₀ (g.symm.trans g'), g⟩⟩, hfib a]
    refine Nat.even_iff.1 (Nat.not_odd_iff_even.1 fun ho => hq₀ ?_)
    exact (Quotient.sound (hno a ha ho)).symm
  have h₂ := card_filter_add_card_filter_not (s := T) fun e => cls e = cls a₀
  rw [hfib a₀] at h₂
  rw [Nat.odd_iff] at hodd₀
  rw [Nat.even_iff] at hT
  omega

namespace IsSheetedEnds

variable {X : PatternedComplex} {V : Finset (Fin X.size)} {S : Bool → Finset (Fin X.size)}
  {W : Finset (Fin X.size)} {hW : X.IsUngluable W} (h : X.IsSheetedEnds V S)
  (hV : X.IsProductSet V)
  (hspec : ∀ d, d ∈ W ↔ X.kind d = .glued ∧
    ¬ (d ∈ X.productDarts V ↔ X.glue d ∈ X.productDarts V))
  (hs : X.HasSteadyBridges) (hc : X.IsVertexCapped) (hsep : X.HasSeparateCaps)
  (hseam : ∀ d, X.mark d = true → X.kind d = .lake ∧ X.kind (X.flip d) = .lake)

include h hs in
/-- The dart across a rim is in the sheet of the end beside it. -/
theorem flip_glue_next_mem {c : Bool} {v : Fin X.size} (hv : v ∈ V) (hk : X.kind v = .glued)
    (hvS : X.flip (X.next v) ∈ S c) : X.flip (X.glue (X.next v)) ∈ S c := by
  by_contra hne
  have hmf : X.boundaryMate (X.flip (X.next v)) = X.flip (X.glue (X.next v)) := by
    have := hs.boundaryMate_eq_flip_glue_flip
      (show X.kind (X.flip (X.next v)) ≠ .glued by rw [h.lake c _ hvS]; decide)
      (show X.kind (X.flip (X.flip (X.next v))) = .glued by
        rw [X.flip_flip]; exact (X.kind_next v).trans hk)
    rwa [X.flip_flip] at this
  have := h.seam _ _ hvS (hmf.symm ▸ hne)
  rw [X.mark_flip, h.rim v hv hk] at this
  cases this

variable (b : Bool) (Q : (X.unglue hW).Pattern) (hQ : Q.IsDisc) (hcr : Q.crossings ≤ 3)
  (hQP : ∀ d : Fin X.size, d ∈ X.productDarts V → Q.count d = 0)
  (hfar : ∀ v ∈ V, v ∈ W → X.flip (X.next v) ∈ S (!b) → Q.count (X.glue (X.next v)) = 0)
  {colT : Place ((h.isFanEnds_bandEnds hV hspec hs hc hsep b Q).fan Q).count → Bool}
  (hcol : ((h.isFanEnds_bandEnds hV hspec hs hc hsep b Q).fan Q).IsColouring colT)
  (hfalse : ∀ w : Fin X.size, w ∈ W → colT ⟨w, 0⟩ = false ∧ colT ⟨w, Fin.last _⟩ = false)

include h hV hspec hs hc hsep hQP hfar hcol hfalse in
/-- A dart of the frontier in this colour that the disc misses is a rim of the sheet between
crossed verticals. -/
theorem exists_rim_of_true {a : Fin X.size} (haW : a ∈ W) (h0 : Q.count a = 0)
    (htrue : (h.isFanEnds_bandEnds hV hspec hs hc hsep b Q).fanColour Q colT ⟨a, 0⟩ = true) :
    ∃ v ∈ V, v ∈ W ∧ X.flip (X.next v) ∈ S b ∧ a = X.glue (X.next v) ∧ X.flip a ∈ S b ∧
      (X.unglue hW).boundaryMate a = X.flip a ∧
      Odd (Q.count (X.glue v)) ∧ Odd (Q.count (X.glue (X.next (X.next v)))) := by
  obtain ⟨v, hv, hvW, hb, e, ho, ho'⟩ :=
    h.exists_seam_of_true hV hspec hs hc hsep b Q hQP hfar hcol hfalse haW h0 htrue
  have hS : X.flip a ∈ S b := e ▸ h.flip_glue_next_mem hs hv (hW.kind v hvW) hb
  exact ⟨v, hv, hvW, hb, e, hS, boundaryMate_eq_flip (C := X.unglue hW)
    (by rw [kind_unglue_of_mem hW haW]; decide)
    (by show X.unglueKind W (X.flip a) ≠ _
        rw [show X.unglueKind W (X.flip a) = .lake from h.kind_unglue hW hS]; decide), ho, ho'⟩

include h hV hspec hs hc hsep hQP hfar hcol hfalse in
/-- A dart of the side at a rim starts at the end of a crossed vertical of odd number. -/
theorem exists_bandEnd_of_rim {a : Fin X.size} (hk : (X.unglue hW).kind a = .lake)
    (ha : Q.count a = 0 ∧
      (h.isFanEnds_bandEnds hV hspec hs hc hsep b Q).fanColour Q colT ⟨a, 0⟩ = true)
    (hm : Q.count ((X.unglue hW).boundaryMate a : Fin X.size) = 0 ∧
      (h.isFanEnds_bandEnds hV hspec hs hc hsep b Q).fanColour Q colT
        ⟨((X.unglue hW).boundaryMate a : Fin X.size), 0⟩ = true)
    (hW' : a ∈ W ∨ ((X.unglue hW).boundaryMate a : Fin X.size) ∈ W) :
    ∃ r ∈ W, ∃ u ∈ X.bandEnds V (S b) Q.count, Odd (Q.count r) ∧
      (X.unglue hW).vertexSetoid a u ∧
      (a ∈ W ∧ X.next r = a ∧ u = X.flip r ∨
        a ∉ W ∧ ((X.unglue hW).boundaryMate a : Fin X.size) ∈ W ∧
          r = X.next ((X.unglue hW).boundaryMate a) ∧ u = r) := by
  let mate : Fin X.size → Fin X.size := fun z => (X.unglue hW).boundaryMate z
  let qc : Fin X.size → ℕ := fun z => Q.count z
  let vs : Setoid (Fin X.size) := (X.unglue hW).vertexSetoid
  have hpair : ∀ u ∈ V, u ∈ W → X.IsBandEnd V (X.glue u) ∧
      X.IsBandEnd V (X.flip (X.glue u)) := by
    intro u hu huW
    have hk : X.kind u = .glued := hW.kind u huW
    have huP : u ∈ X.productDarts V := mem_union_left _ (mem_union_left _ hu)
    have hg : X.glue u ∉ X.productDarts V := fun e =>
      ((hspec u).1 huW).2 (iff_of_true huP e)
    refine ⟨⟨hg, X.flip u, hV.flip_mem u hu, Relation.EqvGen.rel _ _
      ⟨(X.kind_glue u).trans hk, by rw [X.glue_glue]⟩⟩,
      fun e => hg ((hV.flip_mem_productDarts_iff _).1 e), u, hu,
      Setoid.symm' _ (Relation.EqvGen.rel _ _ ⟨hk, rfl⟩)⟩
  rcases hW' with haW | hmW
  · obtain ⟨v, hv, hvW, -, e, hS, -, -, ho'⟩ :=
      h.exists_rim_of_true hV hspec hs hc hsep b Q hQP hfar hcol hfalse haW ha.1 ha.2
    set r := X.glue (X.next (X.next v)) with hr
    have hrW : r ∈ W := hW.glue_mem _ (hW.next_mem _ (hW.next_mem v hvW))
    have hn : X.next r = a := by
      rw [e]
      exact X.next_glue_next _ ((X.kind_next v).trans (hW.kind v hvW))
    have hvt : vs a (X.flip r) :=
      Setoid.symm' _ (hn ▸ vertexSetoid_next (C := X.unglue hW) r)
    have hne0 : qc (X.flip r) ≠ 0 := fun e0 => by
      have : qc r = 0 := (Q.count_flip r).symm.trans e0
      change Odd (qc r) at ho'
      simp [this] at ho'
    exact ⟨r, hrW, X.flip r, mem_bandEnds.2 ⟨(hpair _ (hV.next_next_mem v hv)
      (hW.next_mem _ (hW.next_mem v hvW))).2, hne0, X.next (X.flip a), h.next_mem b _ hS,
      Setoid.trans' _ (hW.vertexSetoid_of_unglue (Setoid.symm' _ hvt))
        (Relation.EqvGen.rel _ _ (Or.inl (X.next_flip a)))⟩, ho', hvt, .inl ⟨haW, hn, rfl⟩⟩
  · obtain ⟨v, hv, hvW, -, e, hS, hmm, ho, -⟩ :=
      h.exists_rim_of_true hV hspec hs hc hsep b Q hQP hfar hcol hfalse hmW hm.1 hm.2
    have haS : a ∈ S b := by
      have := hmm.symm.trans (boundaryMate_boundaryMate (C := X.unglue hW) a)
      rwa [this] at hS
    set r := X.next (mate a) with hr
    have hr' : r = X.glue v := by
      rw [hr, show mate a = X.glue (X.next v) from e]
      exact X.next_glue_next v (hW.kind v hvW)
    have hvt : vs a r :=
      vertexSetoid_next_boundaryMate (C := X.unglue hW) (by rw [hk]; decide)
    refine ⟨r, hW.next_mem _ hmW, r, mem_bandEnds.2 ⟨hr' ▸ (hpair v hv hvW).1, fun e0 => ?_, a,
      haS, hW.vertexSetoid_of_unglue (Setoid.symm' _ hvt)⟩, hr' ▸ ho, hvt,
      .inr ⟨h.not_mem_frontier hW haS, hmW, rfl, rfl⟩⟩
    change Odd (qc (X.glue v)) at ho
    rw [← hr', show qc r = 0 from e0] at ho
    exact Nat.not_odd_zero ho

include hV hspec hs hc hseam in
/-- A mark beside the end of a crossed band goes on along its vertical. -/
theorem mark_bandEnd {u e : Fin X.size} (hu : u ∈ X.bandEnds V (S b) Q.count)
    (heW : e ∉ W) (hfW : X.flip e ∉ W) (hm : (X.unglue hW).mark e = true)
    (hk : (X.unglue hW).kind e = .lake) (h0 : Q.count e = 0)
    (hue : (X.unglue hW).vertexSetoid u e) :
    (X.unglue hW).mark u = true ∧ (X.unglue hW).kind u = .lake := by
  have hmold : X.mark e = true := by
    rcases (hW.isUnglueMarked_iff hs).1 ((mark_unglue hW e).1 hm) with g | g | g
    exacts [g, absurd g.1 heW, absurd g.1 hfW]
  have hu' := mem_bandEnds.1 hu
  obtain ⟨hmu, hku, -⟩ := IsBandEnd.mark_end hV hW hspec hs hc hu'.1 hmold
    ((kind_unglue_of_not_mem hW heW).symm.trans hk) (hseam e hmold).2
    (fun hb => hu'.2.1 (by
      rw [← Q.count_eq_of_endSetoid (IsBandEnd.endSetoid_of_vertexSetoid hV hW hspec hs hc
        hb hu'.1 (Setoid.symm' _ hue))]
      exact h0)) hue
  exact ⟨hmu, hku⟩

include h in
/-- The band of a crossed end at a sheet does not come back to the sheet: neither the other end of
the dart nor the tail of its mate is there. -/
theorem not_reach_of_mem_bandEnds {u : Fin X.size} (hu : u ∈ X.bandEnds V (S b) Q.count)
    (hk : (X.unglue hW).kind u = .lake) :
    (¬ ∃ e ∈ S b, X.vertexSetoid (X.next u) e) ∧
      ¬ ∃ e ∈ S b, X.vertexSetoid ((X.unglue hW).boundaryMate u : Fin X.size) e := by
  obtain ⟨⟨-, v, hv, hdv⟩, -, x, hx, hux⟩ := mem_bandEnds.1 hu
  obtain ⟨hdv₁, hdv₂⟩ := vertexSetoid_ends_of_endSetoid hdv
  obtain ⟨c, ⟨x', hx', hvx⟩, y', hy', hvy⟩ := h.exists_mem_ends hv
  obtain rfl := h.sheet_unique hx' hx hvx (Setoid.trans' _ (Setoid.symm' _ hdv₁) hux)
  have hfl : ¬ ∃ e ∈ S c, X.vertexSetoid (X.next u) e := by
    rintro ⟨e, he, hne'⟩
    have := h.sheet_unique hy' he hvy (Setoid.trans' _ (Setoid.symm' _ hdv₂)
      (Setoid.trans' _ (vertexSetoid_next u) hne'))
    simp at this
  refine ⟨hfl, fun ⟨e, he, hme⟩ => hfl ⟨e, he, Setoid.trans' _ ?_ hme⟩⟩
  have hkm : (X.unglue hW).kind ((X.unglue hW).boundaryMate u) ≠ .glued :=
    kind_boundaryMate_ne (C := X.unglue hW) (by rw [hk]; decide)
  have := hW.vertexSetoid_of_unglue (vertexSetoid_next_boundaryMate
    (C := X.unglue hW) hkm)
  rw [show (X.unglue hW).boundaryMate ((X.unglue hW).boundaryMate u) = u from
    boundaryMate_boundaryMate (C := X.unglue hW) u] at this
  exact Setoid.symm' _ this

include h hcr in
/-- Two marked crossed band ends at two vertices use up the crossings: none is left for the edges
out of the sheet. -/
theorem count_exit_eq_zero (hsep₁ : (X.unglue hW).HasSeparateCaps) {u₀ u₁ : Fin X.size}
    (hu₀ : u₀ ∈ X.bandEnds V (S b) Q.count) (hu₁ : u₁ ∈ X.bandEnds V (S b) Q.count)
    (hk₀ : (X.unglue hW).kind u₀ = .lake) (hk₁ : (X.unglue hW).kind u₁ = .lake)
    (hm₀ : (X.unglue hW).mark u₀ = true) (hm₁ : (X.unglue hW).mark u₁ = true)
    (hne : ¬ (X.unglue hW).vertexSetoid u₀ u₁) :
    ∀ z ∈ S b, ((X.unglue hW).boundaryMate z : Fin X.size) ∉ S b → Q.count z = 0 := by
  classical
  let mate : Fin X.size → Fin X.size := fun z => (X.unglue hW).boundaryMate z
  let qc : Fin X.size → ℕ := fun z => Q.count z
  have hmate : ∀ z, mate (mate z) = z := fun z => boundaryMate_boundaryMate _
  have hc₀ : qc u₀ ≠ 0 := (mem_bandEnds.1 hu₀).2.1
  have hc₁ : qc u₁ ≠ 0 := (mem_bandEnds.1 hu₁).2.1
  -- the edges out of the sheet
  let E : Finset (Fin X.size) := (S b).filter fun z => mate z ∉ S b
  -- no dart with both ends at the sheet
  let G : Fin X.size → Prop := fun z =>
    (∃ e ∈ S b, X.vertexSetoid z e) ∧ ∃ e ∈ S b, X.vertexSetoid (X.next z) e
  have hGE : ∀ z ∈ E ∪ E.image mate, G z := by
    intro z hz
    have hS : ∀ y ∈ S b, G y ∧ G (mate y) := fun y hy => by
      have hky : (X.unglue hW).kind y ≠ .glued := by rw [h.kind_unglue hW hy]; decide
      have hkm : (X.unglue hW).kind (mate y) ≠ .glued := kind_boundaryMate_ne hky
      have e₁ := hW.vertexSetoid_of_unglue (vertexSetoid_next_boundaryMate
        (C := X.unglue hW) hky)
      have e₂ := hW.vertexSetoid_of_unglue (vertexSetoid_next_boundaryMate
        (C := X.unglue hW) hkm)
      rw [show (X.unglue hW).boundaryMate (mate y) = y from hmate y] at e₂
      exact ⟨⟨⟨y, hy, Setoid.refl' _ _⟩, _, h.next_mem b y hy, Setoid.refl' _ _⟩,
        ⟨_, h.next_mem b y hy, e₂⟩, y, hy, Setoid.symm' _ e₁⟩
    rcases mem_union.1 hz with hz | hz
    · exact (hS z (mem_filter.1 hz).1).1
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
      exact (hS y (mem_filter.1 hy).1).2
  have hnot : ∀ u, u ∈ X.bandEnds V (S b) Q.count → (X.unglue hW).kind u = .lake →
      u ∉ E ∪ E.image mate ∧ mate u ∉ E ∪ E.image mate := fun u hu hk =>
    ⟨fun g => (h.not_reach_of_mem_bandEnds b Q hu hk).1 (hGE u g).2,
      fun g => (h.not_reach_of_mem_bandEnds b Q hu hk).2 (hGE _ g).1⟩
  have htail : ∀ u u', u ∈ X.bandEnds V (S b) Q.count →
      u' ∈ X.bandEnds V (S b) Q.count → (X.unglue hW).kind u' = .lake → u ≠ mate u' :=
    fun u u' hu hu' hk' e => by
      obtain ⟨-, -, x, hx, hux⟩ := mem_bandEnds.1 hu
      exact (h.not_reach_of_mem_bandEnds b Q hu' hk').2
        ⟨x, hx, show X.vertexSetoid (mate u') x from e ▸ hux⟩
  have h01 : u₀ ≠ u₁ := fun e => hne (e ▸ Setoid.refl' _ _)
  let F : Finset (Fin X.size) := {u₀, u₁, mate u₀, mate u₁}
  have hFsum : 4 ≤ ∑ z ∈ F, qc z := by
    have hm' : ∀ z, qc (mate z) = qc z := fun z => Q.count_boundaryMate z
    simp only [F]
    rw [sum_insert, sum_insert, sum_insert, sum_singleton, hm', hm']
    · omega
    · simpa using fun e => h01 (by rw [← hmate u₀, e, hmate])
    · simpa using ⟨htail u₁ u₀ hu₁ hu₀ hk₀, htail u₁ u₁ hu₁ hu₁ hk₁⟩
    · simpa using ⟨h01, htail u₀ u₀ hu₀ hu₀ hk₀, htail u₀ u₁ hu₀ hu₁ hk₁⟩
  have hdisj : Disjoint F (E ∪ E.image mate) := disjoint_left.2 fun z hz => by
    simp only [F, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    exacts [(hnot _ hu₀ hk₀).1, (hnot _ hu₁ hk₁).1, (hnot _ hu₀ hk₀).2, (hnot _ hu₁ hk₁).2]
  have hEsum : ∑ z ∈ E ∪ E.image mate, qc z = 2 * ∑ z ∈ E, qc z := by
    rw [sum_union (disjoint_left.2 fun z hz hz' => ?_),
      sum_image fun x _ y _ e => by rw [← hmate x, ← hmate y]; exact congrArg mate e, two_mul]
    · exact congrArg₂ _ rfl (sum_congr rfl fun z _ => Q.count_boundaryMate z)
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hz'
      exact (mem_filter.1 hx).2 (mem_filter.1 hz).1
  have hsub : F ∪ (E ∪ E.image mate) ⊆ univ.filter fun z : Fin X.size =>
      (X.unglue hW).mark z = true ∧ (X.unglue hW).kind z = .lake := fun z hz => by
    have hmk : ∀ y : Fin X.size, (X.unglue hW).mark y = true →
        (X.unglue hW).kind y = .lake →
        (X.unglue hW).mark (mate y) = true ∧ (X.unglue hW).kind (mate y) = .lake :=
      fun y g g' => ⟨(mark_boundaryMate (C := X.unglue hW) y).trans g, hsep₁ y g'⟩
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rcases mem_union.1 hz with hz | hz
    · simp only [F, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      exacts [⟨hm₀, hk₀⟩, ⟨hm₁, hk₁⟩, hmk _ hm₀ hk₀, hmk _ hm₁ hk₁]
    · have hE : ∀ y ∈ E, (X.unglue hW).mark y = true ∧ (X.unglue hW).kind y = .lake :=
        fun y hy => ⟨h.mark_exit (mem_filter.1 hy).1 (mem_filter.1 hy).2,
          h.kind_unglue hW (mem_filter.1 hy).1⟩
      rcases mem_union.1 hz with hz | hz
      · exact hE z hz
      · obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
        exact hmk y (hE y hy).1 (hE y hy).2
  have hbound : 4 + 2 * ∑ z ∈ E, qc z ≤ 2 * Q.crossings := by
    refine le_trans (Nat.add_le_add_right hFsum _) ?_
    rw [← hEsum, ← sum_union hdisj, Q.two_mul_crossings]
    exact (sum_le_sum_of_subset hsub).trans (le_of_eq (sum_congr (by congr) fun _ _ => rfl))
  obtain ⟨k, hk⟩ : Even (∑ z ∈ E, qc z) := h.even_sum_exit Q b fun z => by
    simp only [E, mem_filter]
    exact and_congr_right fun _ => not_congr
      ⟨fun g => ⟨_, rfl, g⟩, fun ⟨e, he, g⟩ => by subst he; exact g⟩
  have hE0 : ∑ z ∈ E, qc z = 0 := by omega
  exact fun z hz hzm => sum_eq_zero_iff.1 hE0 z (mem_filter.2 ⟨hz, hzm⟩)

include h hQ in
/-- A disc that meets the frontier and misses the edges out of a sheet misses the sheet. -/
theorem count_eq_zero_of_exits (hsep₁ : (X.unglue hW).HasSeparateCaps) {r : Fin X.size}
    (hrW : r ∈ W) (hr : 0 < Q.count r)
    (hzero : ∀ z ∈ S b, ((X.unglue hW).boundaryMate z : Fin X.size) ∉ S b → Q.count z = 0)
    {x : Fin X.size} (hx : x ∈ S b) : Q.count x = 0 := by
  by_contra hx0
  have := hQ.forall_lake_of_closed hsep₁ (M := fun p => (p.1 : Fin X.size) ∈ S b)
    (fun p _ hp => by
      obtain ⟨n, hn⟩ := (Q.sameRegion_arc p).exists_nat_pow_eq
      rw [← hn]
      clear hn
      induction n with
      | zero => exact hp
      | succ n ih =>
        rw [pow_succ']
        exact h.next_mem b _ ih)
    (fun p _ hp => by
      rw [Q.fst_matePoint]
      by_contra hout
      have := hzero p.1 hp hout
      have := p.2.2
      omega)
    (p := ⟨x, ⟨0, Nat.pos_of_ne_zero hx0⟩⟩) (h.kind_unglue hW hx) hx
    (q := ⟨r, ⟨0, hr⟩⟩) (kind_unglue_of_mem hW hrW)
  exact h.not_mem_frontier hW this hrW

include h hV hspec hs hc hsep hQP hfar hcol hfalse in
/-- Where the disc runs through the hall of a rim of the side it is next to the rim, as the
opposite side is untouched. -/
theorem next_eq_of_rim {g : Fin X.size} (hgW : g ∈ W) (h0 : Q.count g = 0)
    (htrue : (h.isFanEnds_bandEnds hV hspec hs hc hsep b Q).fanColour Q colT ⟨g, 0⟩ = true)
    {p : Point Q.count} (hp : X.SameRegion g p.1) :
    ((X.unglue hW).boundaryMate g : Fin X.size) ∉ W ∧
      (p.1 = X.next g ∨ X.next p.1 = g) := by
  obtain ⟨v, hv, hvW, hb, e, hgS, hm, -, -⟩ := h.exists_rim_of_true hV hspec hs hc hsep b Q
    hQP hfar hcol hfalse hgW h0 htrue
  have hk := hW.kind v hvW
  have hk₂ : X.kind (X.next (X.next v)) = .glued :=
    (X.kind_next _).trans ((X.kind_next v).trans hk)
  have hk₃ : X.kind (X.next (X.next (X.next v))) = .glued := (X.kind_next _).trans hk₂
  have e₁ : X.next g = X.glue v := e ▸ X.next_glue_next v hk
  have e₂ : X.next (X.glue v) = X.glue (X.next (X.next (X.next v))) := by
    have : X.next (X.glue (X.next (X.next (X.next (X.next v))))) =
        X.glue (X.next (X.next (X.next v))) := X.next_glue_next _ hk₃
    rwa [hV.rim v hv] at this
  have e₃ : X.next (X.glue (X.next (X.next (X.next v)))) = X.glue (X.next (X.next v)) :=
    X.next_glue_next _ hk₂
  have e₄ : X.next (X.glue (X.next (X.next v))) = g :=
    e ▸ X.next_glue_next _ ((X.kind_next v).trans hk)
  have hfar' : Q.count (X.glue (X.next (X.next (X.next v)))) = 0 :=
    hfar _ (hV.next_next_mem v hv) (hW.next_mem _ (hW.next_mem v hvW))
      (h.mem_opposite hV hv hb)
  obtain ⟨n, hn⟩ := hp.exists_nat_pow_eq
  have hall : ∀ n : ℕ, (X.next ^ n) g = g ∨ (X.next ^ n) g = X.glue v ∨
      (X.next ^ n) g = X.glue (X.next (X.next (X.next v))) ∨
        (X.next ^ n) g = X.glue (X.next (X.next v)) := by
    intro n
    induction n with
    | zero => exact .inl rfl
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      rcases ih with i | i | i | i <;> rw [i]
      exacts [.inr (.inl e₁), .inr (.inr (.inl e₂)), .inr (.inr (.inr e₃)), .inl e₄]
  have hpos : Q.count p.1 ≠ 0 := by
    have := p.2.2
    omega
  refine ⟨(show (X.unglue hW).boundaryMate g = X.flip g from hm).symm ▸
    h.not_mem_frontier hW hgS, ?_⟩
  rcases hall n with i | i | i | i
  · exact absurd h0 fun g0 => hpos (by rw [← hn, i]; exact g0)
  · exact .inl (by rw [e₁, ← i, hn])
  · exact absurd hfar' fun g0 => hpos (by rw [← hn, i]; exact g0)
  · exact .inr (by rw [← hn, i, e₄])

include h hV hspec hs hc hsep hQ hQP hfar hcol hfalse in
/-- Where the rims close up the boundary of the disc keeps to their verticals and misses the
sheet. -/
theorem count_eq_zero_of_closed (hsep₁ : (X.unglue hW).HasSeparateCaps) {A : Set (Fin X.size)}
    (hA : ∀ a ∈ A, (X.unglue hW).kind a = .lake ∧ Q.count a = 0 ∧
      (h.isFanEnds_bandEnds hV hspec hs hc hsep b Q).fanColour Q colT ⟨a, 0⟩ = true ∧
      ((X.unglue hW).boundaryMate a : Fin X.size) ∈ A)
    (hclosed : ∀ a ∈ A, (a ∈ W ∨ ((X.unglue hW).boundaryMate a : Fin X.size) ∈ W) →
      ∃ a' ∈ A, (a' ∈ W ∨ ((X.unglue hW).boundaryMate a' : Fin X.size) ∈ W) ∧
        (X.unglue hW).vertexSetoid a a' ∧ a ≠ a')
    {d : Fin X.size} (hd : d ∈ A)
    (hd' : d ∈ W ∨ ((X.unglue hW).boundaryMate d : Fin X.size) ∈ W)
    {z : Fin X.size} (hz : z ∈ S b) : Q.count z = 0 := by
  classical
  have hU := h.isFanEnds_bandEnds hV hspec hs hc hsep b Q
  let mate : Fin X.size → Fin X.size := fun z => (X.unglue hW).boundaryMate z
  let vs : Setoid (Fin X.size) := (X.unglue hW).vertexSetoid
  have hmate : ∀ z, mate (mate z) = z := fun z => boundaryMate_boundaryMate _
  let R : Fin X.size → Prop := fun a => a ∈ A ∧ (a ∈ W ∨ mate a ∈ W)
  have hRmate : ∀ a, R a → R (mate a) := fun a ha =>
    ⟨(hA a ha.1).2.2.2, ha.2.elim (fun e => .inr ((hmate a).symm ▸ e)) .inl⟩
  -- the crossed vertical at the tail of such a dart
  let Side : Fin X.size → Fin X.size → Prop := fun a r =>
    a ∈ W ∧ X.next r = a ∨ a ∉ W ∧ mate a ∈ W ∧ r = X.next (mate a)
  have hside : ∀ a, R a → ∃ r ∈ W, ∃ u ∈ X.bandEnds V (S b) Q.count, Odd (Q.count r) ∧ vs a u ∧
      (a ∈ W ∧ X.next r = a ∧ u = X.flip r ∨
        a ∉ W ∧ mate a ∈ W ∧ r = X.next (mate a) ∧ u = r) := fun a ha =>
    h.exists_bandEnd_of_rim hV hspec hs hc hsep b Q hQP hfar hcol hfalse (hA a ha.1).1
      ⟨(hA a ha.1).2.1, (hA a ha.1).2.2.1⟩
      ⟨(hA _ (hA a ha.1).2.2.2).2.1, (hA _ (hA a ha.1).2.2.2).2.2.1⟩ ha.2
  by_contra hz0
  let M : Point Q.count → Prop := fun p => ∃ a, R a ∧ Side a p.1
  have harc : ∀ p : Point Q.count, (X.unglue hW).kind p.1 = .lake → M p → M (Q.arc p) := by
    rintro p - ⟨a, ha, hS⟩
    -- the rim of the square
    obtain ⟨g, hgA, hgW, hpg⟩ : ∃ g, g ∈ A ∧ g ∈ W ∧ X.SameRegion g p.1 := by
      rcases hS with ⟨haW, e⟩ | ⟨-, hmW, e⟩
      · exact ⟨a, ha.1, haW, Perm.SameCycle.symm ⟨1, by rw [zpow_one]; exact e⟩⟩
      · exact ⟨mate a, (hA a ha.1).2.2.2, hmW, ⟨1, by rw [zpow_one]; exact e.symm⟩⟩
    obtain ⟨hgm, e | e⟩ := h.next_eq_of_rim hV hspec hs hc hsep b Q hQP hfar hcol hfalse hgW
      (hA g hgA).2.1 (hA g hgA).2.2.1 (p := Q.arc p) (hpg.trans (Q.sameRegion_arc p))
    · exact ⟨mate g, hRmate g ⟨hgA, .inl hgW⟩, .inr ⟨hgm, (hmate g).symm ▸ hgW,
        by rw [hmate]; exact e⟩⟩
    · exact ⟨g, ⟨hgA, .inl hgW⟩, .inl ⟨hgW, e⟩⟩
  have hmp : ∀ p : Point Q.count, (X.unglue hW).kind p.1 = .lake → M p →
      M (Q.matePoint p) := by
    rintro p - ⟨a, ha, hS⟩
    obtain ⟨r, hrW, u, hu, -, hvu, hr⟩ := hside a ha
    have hpr : r = p.1 := by
      rcases hS with ⟨g₁, e₁⟩ | ⟨g₁, -, e₁⟩ <;> rcases hr with ⟨g₂, e₂, -⟩ | ⟨g₂, -, e₂, -⟩
      exacts [X.next.injective (e₂.trans e₁.symm), absurd g₁ g₂, absurd g₂ g₁, e₂.trans e₁.symm]
    obtain ⟨a', haA', ha'W, hav, hne'⟩ := hclosed a ha.1 ha.2
    obtain ⟨r', hr'W, u', hu', -, hvu', hr'⟩ := hside a' ⟨haA', ha'W⟩
    refine ⟨a', ⟨haA', ha'W⟩, ?_⟩
    -- two at one vertex have opposite verticals
    have hcirc : circleSetoid (X.unglue hW).flip (X.unglue hW).glue r r' := by
      let cs : Setoid (Fin X.size) := circleSetoid (X.unglue hW).flip (X.unglue hW).glue
      have key : ∀ y w : Fin X.size, w = X.flip y ∨ w = y → cs y w := by
        rintro y w (rfl | rfl)
        exacts [circleSetoid_left (X.unglue hW).flip (X.unglue hW).glue y, Setoid.refl' cs _]
      exact Setoid.trans' _ (key r u (hr.imp (·.2.2) (·.2.2.2))) (Setoid.trans' _
        (endSetoid_le_circleSetoid (hU.unique _ hu _ hu'
          (Setoid.trans' _ (Setoid.symm' _ hvu) (Setoid.trans' _ hav hvu'))))
        (Setoid.symm' _ (key r' u' (hr'.imp (·.2.2) (·.2.2.2)))))
    rw [Q.fst_matePoint, ← hpr]
    show Side a' (mate r)
    rcases eq_or_eq_boundaryMate (by rw [kind_unglue_of_mem hW hrW]; decide)
        (by rw [kind_unglue_of_mem hW hr'W]; decide) hcirc with e | e
    · exfalso
      subst e
      rcases hr with ⟨-, e₁, d₁⟩ | ⟨-, -, e₁, d₁⟩ <;> rcases hr' with ⟨-, e₂, d₂⟩ | ⟨-, -, e₂, d₂⟩
      · exact hne' (e₁.symm.trans e₂)
      · subst d₁ d₂
        exact hU.far _ hu' _ hu (Setoid.refl' _ _)
      · subst d₁ d₂
        exact hU.far _ hu _ hu' (Setoid.refl' _ _)
      · have := X.next.injective (e₁.symm.trans e₂)
        exact hne' (by rw [← hmate a, ← hmate a', this])
    · exact (show r' = mate r from e) ▸ hr'.imp (fun g => ⟨g.1, g.2.1⟩)
        fun g => ⟨g.1, g.2.1, g.2.2.1⟩
  obtain ⟨r, hrW, _, -, ho, -, hr⟩ := hside d ⟨hd, hd'⟩
  obtain ⟨a, -, g⟩ := hQ.forall_lake_of_closed hsep₁ harc hmp (p := ⟨r, ⟨0, ho.pos⟩⟩)
    (kind_unglue_of_mem hW hrW)
    ⟨d, ⟨hd, hd'⟩, hr.imp (fun g => ⟨g.1, g.2.1⟩) fun g => ⟨g.1, g.2.1, g.2.2.1⟩⟩
    (q := ⟨z, ⟨0, Nat.pos_of_ne_zero hz0⟩⟩) (h.kind_unglue hW hz)
  refine h.not_mem_frontier hW hz ?_
  rcases g with ⟨g₁, e₁⟩ | ⟨-, g₁, e₁⟩
  · exact (hW.next_mem_iff z).1 (e₁ ▸ g₁)
  · exact (show z = X.next (mate a) from e₁) ▸ hW.next_mem _ g₁

include h hV hspec hs hc hsep hseam hQ hcr hQP hfar hcol hfalse in
/-- **A disc with a marked circle through the frontier in this side misses the sheet.** -/
theorem count_eq_zero_of_mem_sheet (hsep₁ : (X.unglue hW).HasSeparateCaps) {A : Set (Fin X.size)}
    (hA : ∀ d ∈ A, Q.IsMarkedTail
        ((h.isFanEnds_bandEnds hV hspec hs hc hsep b Q).fanColour Q colT) d ∧
      Q.count d = 0 ∧ ∃ e ∈ A, e ≠ d ∧ Q.gapSetoid ⟨d, 0⟩ ⟨e, 0⟩)
    (heven : ∀ d ∈ A, Even (Nat.card {e // e ∈ A ∧ (X.unglue hW).vertexSetoid d e}))
    {d w : Fin X.size} (hd : d ∈ A) (hw : w ∈ W)
    (hdw : circleSetoid (X.unglue hW).flip (X.unglue hW).glue d w) :
    ∀ x ∈ S b, Q.count x = 0 := by
  classical
  let mate : Fin X.size → Fin X.size := fun z => (X.unglue hW).boundaryMate z
  let vs : Setoid (Fin X.size) := (X.unglue hW).vertexSetoid
  have hmate : ∀ z, mate (mate z) = z := fun z => boundaryMate_boundaryMate _
  have hne : ∀ a ∈ A, (X.unglue hW).kind a ≠ .glued := fun a ha => by
    rw [(hA a ha).1.2.1]; decide
  have hneW : ∀ z ∈ W, (X.unglue hW).kind z ≠ .glued := fun z hz => by
    rw [kind_unglue_of_mem hW hz]; decide
  have hmateA : ∀ a ∈ A, mate a ∈ A := fun a ha => by
    obtain ⟨-, -, e, he, hea, hgap⟩ := hA a ha
    have g : e = mate a := (Q.gapSetoid_iff_mateGap (x := ⟨a, 0⟩) (hne a ha) (hne e he)).1 hgap
      |>.elim (fun g => absurd (congrArg Sigma.fst g) hea) fun g => congrArg Sigma.fst g
    exact g ▸ he
  have hA' : ∀ a ∈ A, (X.unglue hW).kind a = .lake ∧ Q.count a = 0 ∧
      (h.isFanEnds_bandEnds hV hspec hs hc hsep b Q).fanColour Q colT ⟨a, 0⟩ = true ∧
      mate a ∈ A := fun a ha => ⟨(hA a ha).1.2.1, (hA a ha).2.1, (hA a ha).1.2.2, hmateA a ha⟩
  let R : Fin X.size → Prop := fun a => a ∈ A ∧ (a ∈ W ∨ mate a ∈ W)
  have hside := fun a (ha : R a) => h.exists_bandEnd_of_rim hV hspec hs hc hsep b Q hQP hfar hcol
    hfalse (hA' a ha.1).1 ⟨(hA' a ha.1).2.1, (hA' a ha.1).2.2.1⟩
    ⟨(hA' _ (hmateA a ha.1)).2.1, (hA' _ (hmateA a ha.1)).2.2.1⟩ ha.2
  have hRd : R d := by
    rcases eq_or_eq_boundaryMate (hne d hd) (hneW w hw) hdw with e | e
    · exact ⟨hd, .inl (e ▸ hw)⟩
    · exact ⟨hd, .inr (show mate d ∈ W by rw [show mate d = w from e.symm]; exact hw)⟩
  let T : Finset (Fin X.size) := univ.filter R
  have hT : Even T.card := Finset.even_card_of_involution T mate
    (fun a ha => by
      obtain ⟨ha, ha'⟩ := (mem_filter.1 ha).2
      exact mem_filter.2 ⟨mem_univ _, hmateA a ha,
        ha'.elim (fun e => .inr ((hmate a).symm ▸ e)) .inl⟩)
    (fun a _ => hmate a)
    fun a ha => boundaryMate_ne (C := X.unglue hW) (hne a (mem_filter.1 ha).2.1)
  by_cases hodd : ∃ a ∈ T, Odd (T.filter fun e => vs a e).card
  · -- ends of the rims, at least two
    obtain ⟨a₀, ha₀, hodd₀⟩ := hodd
    obtain ⟨a₁, ha₁, hodd₁, hne₁⟩ := exists_odd_class hT hodd₀
    -- each end has a marked crossed vertical
    have hend : ∀ a ∈ T, Odd (T.filter fun e => vs a e).card →
        ∃ u, u ∈ X.bandEnds V (S b) Q.count ∧ vs a u ∧ (X.unglue hW).mark u = true ∧
          (X.unglue hW).kind u = .lake := by
      intro a ha ho
      have ha := (mem_filter.1 ha).2
      obtain ⟨e, heA, hev, heR⟩ : ∃ e ∈ A, vs a e ∧ ¬ R e := by
        by_contra hno
        push Not at hno
        have h₁ := heven a ha.1
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype, filter_congr
          (q := fun e => R e ∧ vs a e) fun e _ =>
            ⟨fun g => ⟨hno e g.1 g.2, g.2⟩, fun g => ⟨g.1.1, g.2⟩⟩] at h₁
        exact Nat.not_even_iff_odd.2 (by simpa only [T, filter_filter] using ho) h₁
      obtain ⟨-, -, u, hu, -, hvu, -⟩ := hside a ha
      obtain ⟨⟨hm₁, hk₁, -⟩, h0, -⟩ := hA e heA
      exact ⟨u, hu, hvu, mark_bandEnd hV hspec hs hc hseam b Q hu
        (fun g => heR ⟨heA, .inl g⟩)
        (fun g => heR ⟨heA, .inr (show mate e ∈ W by
          rw [show mate e = X.flip e from boundaryMate_eq_flip (C := X.unglue hW) (hne e heA)
            (hneW _ g)]
          exact g)⟩) hm₁ hk₁ h0 (Setoid.trans' _ (Setoid.symm' _ hvu) hev)⟩
    obtain ⟨u₀, hu₀, hvu₀, hm₀, hk₀⟩ := hend a₀ ha₀ hodd₀
    obtain ⟨u₁, hu₁, hvu₁, hm₁, hk₁⟩ := hend a₁ ha₁ hodd₁
    obtain ⟨r, hrW, -, -, ho, -, -⟩ := hside d hRd
    exact fun x hx => h.count_eq_zero_of_exits b Q hQ hsep₁ hrW ho.pos
      (h.count_exit_eq_zero b Q hcr hsep₁ hu₀ hu₁ hk₀ hk₁ hm₀ hm₁ fun e =>
        hne₁ (Setoid.trans' _ hvu₀ (Setoid.trans' _ e (Setoid.symm' _ hvu₁)))) hx
  · -- the rims close up, and with them the boundary of the disc
    push Not at hodd
    refine fun x hx => h.count_eq_zero_of_closed hV hspec hs hc hsep b Q hQ hQP hfar hcol hfalse
      hsep₁ hA' (fun a ha ha' => ?_) hd hRd.2 hx
    by_contra hno
    push Not at hno
    refine hodd a (mem_filter.2 ⟨mem_univ _, ha, ha'⟩) ?_
    rw [show (T.filter fun e => vs a e) = {a} from ext fun e => by
      simp only [T, mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun g => (hno e g.1.1 g.1.2 g.2).symm,
        fun g => g.symm ▸ ⟨⟨ha, ha'⟩, Setoid.refl' _ _⟩⟩]
    simp

end IsSheetedEnds

end NormalSurfaces.Knottedness.PatternedComplex
