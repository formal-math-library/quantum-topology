import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.LinkNear
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.SourceEdges

/-!
# The sweeps of the edges of the link

Let times in a period of each component of the routes of a layout be those of its visits, counted
from a place which is no visit, one time for each visit. Then each interval from a time to the
next, the last one running around to the first time of the next period, is swept once over one
edge of the link, and every edge is swept in one interval.

## Main results

* `Canon.LinkDiagram.PathDrawing.exists_visitTimes`: the times are those of the visits in turn.
* `Canon.UnorientedDiagram.Layout.IsValid.exists_edgeSweep`
-/

noncomputable section

open Set
open Canon.Flyping Canon.PLDisc

namespace Canon.LinkDiagram.PathDrawing

variable {E : LinkDiagram} (P : E.PathDrawing) {start last : Fin P.numPolygons → ℕ}
  {tm : Fin P.numPolygons → ℕ → ℝ}

/-- When every visit has one of as many times as there are visits, every time is that of a
visit. -/
theorem exists_visit_of_time (hlast : ∀ i, last i + 1 = P.visitCount i)
    (hvisit : ∀ i, ∀ k < P.size i,
      ((P.place i (start i + k)).2 : ℕ) = 0 ↔
        ∃ l ≤ last i, tm i l = (k : ℝ) / P.size i)
    (i : Fin P.numPolygons) {l : ℕ} (hl : l ≤ last i) :
    ∃ k < P.size i, ∃ w,
      P.place i (start i + k) =
        P.atVisit w ∧
      tm i l = (k : ℝ) / P.size i := by
  classical
  have key : ∀ v : {w : Fin E.numCrossings × Bool //
      Quotient.mk _ (P.atVisit w) = P.cycle i},
      ∃ m : Fin (last i + 1), ∃ k < P.size i, P.place i (start i + k) = P.atVisit v.1 ∧
        tm i (m : ℕ) = (k : ℝ) / P.size i := by
    rintro ⟨v, hv⟩
    obtain ⟨j, m, -, hm⟩ := P.exists_place (P.atVisit v)
    obtain rfl : j = i := P.cycle.injective (by rw [← P.mk_place j m, hm, hv])
    set k := (m + P.size j * start j - start j) % P.size j with hk
    have hplace : P.place j (start j + k) = P.atVisit v := by
      have hle : start j ≤ P.size j * start j := Nat.le_mul_of_pos_left _ (P.size_pos j)
      rw [hk, ← P.place_mod, Nat.add_mod_mod,
        show start j + (m + P.size j * start j - start j) = m + P.size j * start j by omega,
        Nat.add_mul_mod_self_left, P.place_mod, hm]
    obtain ⟨l', hl', e'⟩ := (hvisit j k (Nat.mod_lt _ (P.size_pos j))).1 (by rw [hplace]; rfl)
    exact ⟨⟨l', by omega⟩, k, Nat.mod_lt _ (P.size_pos j), hplace, e'⟩
  choose m k hk hplace htm using key
  have hbij : Function.Bijective m := by
    refine (Fintype.bijective_iff_injective_and_card m).2 ⟨fun v v' h => Subtype.ext ?_, ?_⟩
    · have hkk : k v = k v' := by
        have hs : (0 : ℝ) < P.size i := Nat.cast_pos.2 (P.size_pos i)
        have := (htm v).symm.trans (h ▸ htm v')
        exact_mod_cast (div_left_inj' hs.ne').1 this
      have := (hplace v).symm.trans (hkk ▸ hplace v')
      exact congrArg Sigma.fst this
    · rw [Fintype.card_fin, hlast i, ← Nat.card_eq_fintype_card]
      rfl
  obtain ⟨v, hv⟩ := hbij.2 ⟨l, by omega⟩
  exact ⟨k v, hk v, v.1, hplace v, by have := htm v; rwa [hv] at this⟩

/-- **The visits of the times.** With increasing times, one for each visit, the paths of the
visits lead from one time to the next, and from the last one to the first one of the next turn. -/
theorem exists_visitTimes (hlast : ∀ i, last i + 1 = P.visitCount i)
    (hlt : ∀ i, ∀ l < last i, tm i l < tm i (l + 1))
    (hvisit : ∀ i, ∀ k < P.size i, ((P.place i (start i + k)).2 : ℕ) = 0 ↔
      ∃ l ≤ last i, tm i l = (k : ℝ) / P.size i) :
    ∃ (K : Fin P.numPolygons → ℕ → ℕ)
      (W : Fin P.numPolygons → ℕ → Fin E.numCrossings × Bool),
      (∀ i, StrictMonoOn (K i) (Iic (last i))) ∧ ∀ i, ∀ l ≤ last i,
        P.place i (start i + K i l) = P.atVisit (W i l) ∧ tm i l = (K i l : ℝ) / P.size i ∧
        K i l + P.length (W i l) = if l < last i then K i (l + 1) else K i 0 + P.size i := by
  have hex : ∀ i l, ∃ k w, l ≤ last i → k < P.size i ∧
      P.place i (start i + k) =
        P.atVisit w ∧
      tm i l = (k : ℝ) / P.size i := by
    intro i l
    by_cases hl : l ≤ last i
    · obtain ⟨k, hk, w, hw⟩ := P.exists_visit_of_time hlast hvisit i hl
      exact ⟨k, w, fun _ => ⟨hk, hw⟩⟩
    · obtain ⟨k, -, w, -⟩ := P.exists_visit_of_time hlast hvisit i (Nat.zero_le _)
      exact ⟨k, w, fun h => absurd h hl⟩
  choose K W hKW using hex
  have hK := fun i l hl => (hKW i l hl).1
  have hW := fun i l hl => (hKW i l hl).2.1
  have htm := fun i l hl => (hKW i l hl).2.2
  have hs : ∀ i, (0 : ℝ) < P.size i := fun i => Nat.cast_pos.2 (P.size_pos i)
  have hKlt : ∀ i, StrictMonoOn (K i) (Iic (last i)) := fun i =>
    strictMonoOn_of_lt_add_one ordConnected_Iic fun l _ hl₀ hl => by
      have := hlt i l (Nat.lt_of_succ_le hl)
      rw [htm i l hl₀, htm i (l + 1) hl, div_lt_div_iff_of_pos_right (hs i)] at this
      exact_mod_cast this
  have hnext : ∀ i, ∀ l ≤ last i, K i l + P.length (W i l) =
      if l < last i then K i (l + 1) else K i 0 + P.size i := by
    intro i l hl
    have hin : ∀ a < P.length (W i l), (P.place i (start i + (K i l + a))).2.val = a :=
      fun a ha => by
      rw [← add_assoc, P.place_visit_add (hW i l hl) ha]
    have hend : P.place i (start i + (K i l + P.length (W i l))) =
        P.atVisit (E.visitPerm (W i l)) := by
      rw [← add_assoc, P.place_visit_length (hW i l hl)]
    have hvis : ∀ b, (∃ l' ≤ last i, b = K i l' ∨ b = K i l' + P.size i) → K i l < b →
        K i l + P.length (W i l) ≤ b := fun b ⟨l', hl', hb⟩ hlb => by
      by_contra hc
      have h0 := hin (b - K i l) (by omega)
      rw [Nat.add_sub_cancel' hlb.le] at h0
      rcases hb with rfl | rfl
      · rw [hW i l' hl'] at h0
        change 0 = _ at h0
        omega
      · rw [← add_assoc, P.place_add_size, hW i l' hl'] at h0
        change 0 = _ at h0
        omega
    have hmonoK : ∀ {a b}, a ≤ b → b ≤ last i → K i a ≤ K i b := fun hab hb =>
      (hKlt i).monotoneOn (mem_Iic.2 (hab.trans hb)) (mem_Iic.2 hb) hab
    have hKl := hK i l hl
    have hK0 := hK i 0 (Nat.zero_le _)
    have hlen := P.two_le_length (W i l)
    split_ifs with hll
    · have h1 := hKlt i (mem_Iic.2 hl) (mem_Iic.2 hll) (Nat.lt_succ_self l)
      have hle := hvis _ ⟨l + 1, hll, .inl rfl⟩ h1
      have := hK i (l + 1) hll
      refine le_antisymm hle ?_
      obtain ⟨l', hl', e'⟩ := (hvisit i (K i l + P.length (W i l)) (by omega)).1
        (by rw [hend]; rfl)
      rw [htm i l' hl', div_left_inj' (hs i).ne'] at e'
      have e'' : K i l' = K i l + P.length (W i l) := by exact_mod_cast e'
      rcases Nat.lt_or_ge l l' with g | g
      · exact (hmonoK g hl').trans_eq e''
      · have := hmonoK g hl
        omega
    · obtain rfl : l = last i := by omega
      have hle := hvis _ ⟨0, Nat.zero_le _, .inr rfl⟩ (by omega)
      refine le_antisymm hle ?_
      have hge : P.size i ≤ K i (last i) + P.length (W i (last i)) := by
        by_contra hc
        obtain ⟨l', hl', e'⟩ := (hvisit i (K i (last i) + P.length (W i (last i))) (by omega)).1
          (by rw [hend]; rfl)
        rw [htm i l' hl', div_left_inj' (hs i).ne'] at e'
        have e'' : K i l' = K i (last i) + P.length (W i (last i)) := by exact_mod_cast e'
        have := hmonoK hl' le_rfl
        omega
      obtain ⟨l', hl', e'⟩ :=
        (hvisit i (K i (last i) + P.length (W i (last i)) - P.size i) (by omega)).1 (by
          rw [← P.place_add_size, add_assoc, Nat.sub_add_cancel hge, hend]
          rfl)
      rw [htm i l' hl', div_left_inj' (hs i).ne'] at e'
      have e'' : K i l' = K i (last i) + P.length (W i (last i)) - P.size i := by exact_mod_cast e'
      have := hmonoK (Nat.zero_le l') hl'
      omega
  exact ⟨K, W, hKlt, fun i l hl => ⟨hW i l hl, htm i l hl, hnext i l hl⟩⟩

end Canon.LinkDiagram.PathDrawing

namespace Canon.UnorientedDiagram.Layout.IsValid

variable {D : UnorientedDiagram} {P : D.Layout} (hP : P.IsValid)
  {E : LinkDiagram} (e : Fin E.numCrossings ≃ Fin D.numCrossings) (r : Fin E.numCrossings → Bool)
  (hedge : ∀ x, slotEquiv e r (E.edge x) = D.edge (slotEquiv (D := E.toUnorientedDiagram) e r x))
  {start : Fin (hP.routeDrawing e r hedge).numPolygons → ℕ}
  {last : Fin (hP.routeDrawing e r hedge).numPolygons → ℕ}
  {tm : Fin (hP.routeDrawing e r hedge).numPolygons → ℕ → ℝ}

/-- A curve which runs once over a simple path at a constant speed, forwards or backwards. -/
private theorem sweep_of_eq {X : Type*} {f g : ℝ → X} {s L K : ℝ} (hs : 0 < s) (c : Bool)
    (hf : InjOn f (Icc 0 L))
    (hg : ∀ u ∈ Icc 0 L, g ((K + u) / s) = f (if c then u else L - u)) :
    InjOn g (Icc (K / s) ((K + L) / s)) ∧ g '' Icc (K / s) ((K + L) / s) = f '' Icc 0 L := by
  have hrange : ∀ u ∈ Icc 0 L, (if c then u else L - u) ∈ Icc 0 L := fun u hu => by
    cases c <;> simp only [if_true, if_false, Bool.false_eq_true] <;>
      exact ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩
  have hu : ∀ t ∈ Icc (K / s) ((K + L) / s), ∃ u ∈ Icc 0 L, (K + u) / s = t := fun t ht => by
    refine ⟨t * s - K, ⟨?_, ?_⟩, by field_simp; ring⟩
    · linarith [(div_le_iff₀ hs).1 ht.1]
    · linarith [(le_div_iff₀ hs).1 ht.2]
  constructor
  · intro t ht t' ht' htt
    obtain ⟨u, hu₁, rfl⟩ := hu t ht
    obtain ⟨u', hu₁', rfl⟩ := hu t' ht'
    rw [hg u hu₁, hg u' hu₁'] at htt
    have := hf (hrange u hu₁) (hrange u' hu₁') htt
    cases c <;> simp at this <;> rw [this]
  · ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨u, hu₁, rfl⟩ := hu t ht
      exact ⟨_, hrange u hu₁, (hg u hu₁).symm⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨(K + if c then v else L - v) / s, ⟨?_, ?_⟩, ?_⟩
      · exact div_le_div_of_nonneg_right (by linarith [(hrange v hv).1]) hs.le
      · exact div_le_div_of_nonneg_right (by linarith [(hrange v hv).2]) hs.le
      · rw [hg _ (hrange v hv)]
        cases c <;> simp

variable (h : D.IsAlternating) (hsph : (Frame.ofDiagram h).IsSpherical)
  (hred : (Frame.ofDiagram h).IsReduced)

include hP in
/-- **The sweeps of the edges.** Every interval from a time of a visit to the next is swept once
over an edge of the link, and every edge in one interval. -/
theorem exists_edgeSweep (hlast : ∀ i, last i + 1 = (hP.routeDrawing e r hedge).visitCount i)
    (hlt : ∀ i, ∀ l < last i, tm i l < tm i (l + 1))
    (hvisit : ∀ i, ∀ k < (hP.routeDrawing e r hedge).size i,
      (((hP.routeDrawing e r hedge).place i (start i + k)).2 : ℕ) = 0 ↔
        ∃ l ≤ last i, tm i l = (k : ℝ) / (hP.routeDrawing e r hedge).size i) :
    ∃ place : Fin D.numCrossings × Bool → Σ i, Fin (last i + 1), Function.Bijective place ∧
      ∀ k,
        InjOn (fun t => Polygon.curve ((hP.routeDrawing e r hedge).size (place k).1)
            ((hP.routeDrawing e r hedge).polygon (place k).1)
            (Polygon.uniformTime ((hP.routeDrawing e r hedge).size (place k).1)) (max · 0)
            (t + (start (place k).1 : ℝ) / (hP.routeDrawing e r hedge).size (place k).1))
          (Icc (tm (place k).1 ((place k).2 : ℕ)) (if ((place k).2 : ℕ) < last (place k).1
            then tm (place k).1 (((place k).2 : ℕ) + 1) else tm (place k).1 0 + 1)) ∧
        (fun t => Polygon.curve ((hP.routeDrawing e r hedge).size (place k).1)
            ((hP.routeDrawing e r hedge).polygon (place k).1)
            (Polygon.uniformTime ((hP.routeDrawing e r hedge).size (place k).1)) (max · 0)
            (t + (start (place k).1 : ℝ) / (hP.routeDrawing e r hedge).size (place k).1)) ''
          Icc (tm (place k).1 ((place k).2 : ℕ)) (if ((place k).2 : ℕ) < last (place k).1
            then tm (place k).1 (((place k).2 : ℕ) + 1) else tm (place k).1 0 + 1) =
          ⋃ ε ∈ chainEdges ((hP.layoutCells h hsph hred).link k)
            ((hP.layoutCells h hsph hred).linkLength k), convexHull ℝ (ε : Set _) := by
  classical
  obtain ⟨K, W, hKlt, hKW⟩ :=
    (hP.routeDrawing e r hedge).exists_visitTimes hlast hlt hvisit
  have hs : ∀ i, (0 : ℝ) < (hP.routeDrawing e r hedge).size i := fun i =>
    Nat.cast_pos.2 ((hP.routeDrawing e r hedge).size_pos i)
  have hW := fun i l hl => (hKW i l hl).1
  have htm := fun i l hl => (hKW i l hl).2.1
  have hnext := fun i l hl => (hKW i l hl).2.2
  let vt : ∀ i, ℕ → ℕ := fun i l =>
    if l ≤ last i then K i l - K i 0 else (hP.routeDrawing e r hedge).size i
  have hexu := fun k => hP.existsUnique_linkEdge e r hedge h (start := fun i => start i + K i 0)
    (vt := vt) (W := W) (fun i => by simp [vt]) (fun i => if_neg (by
      have := hlast i
      change last i + 1 = (hP.routeDrawing e r hedge).visitCount i at this
      show ¬ (hP.routeDrawing e r hedge).visitCount i ≤ last i
      omega))
    (fun i l hl => by
      have hc : last i + 1 = (hP.routeDrawing e r hedge).visitCount i := hlast i
      have hl' : l ≤ last i := Nat.lt_succ_iff.1 (hl.trans_eq hc.symm)
      have h0l := (hKlt i).monotoneOn (mem_Iic.2 (Nat.zero_le _)) (mem_Iic.2 hl') (Nat.zero_le l)
      have hn := hnext i l hl'
      simp only [vt, if_pos hl']
      refine ⟨by rw [add_assoc, Nat.add_sub_cancel' h0l]; exact hW i l hl', ?_⟩
      split_ifs with g
      · rw [if_pos (Nat.lt_of_succ_le g)] at hn
        omega
      · rw [if_neg (by omega)] at hn
        omega) k
  choose p hp huniq using hexu
  refine ⟨fun k => ⟨(p k).1, Fin.cast (hlast _).symm (p k).2⟩,
    ⟨fun k k' hkk => ?_, fun x => ?_⟩, fun k => ?_⟩
  · have key : ∀ q q' : Σ i, Fin ((hP.routeDrawing e r hedge).visitCount i),
        (⟨q.1, Fin.cast (hlast q.1).symm q.2⟩ : Σ i, Fin (last i + 1)) =
          ⟨q'.1, Fin.cast (hlast q'.1).symm q'.2⟩ → q = q' := by
      rintro ⟨i, a⟩ ⟨j, b⟩ hq
      obtain ⟨rfl, hab⟩ := Sigma.mk.inj_iff.1 hq
      exact congrArg _ (Fin.cast_injective _ (eq_of_heq hab))
    rw [← hp k, ← hp k', key _ _ hkk]
  · obtain ⟨i, l⟩ := x
    refine ⟨linkEdge e r (W i l), ?_⟩
    have key : ∀ q, q = (⟨i, Fin.cast (hlast i) l⟩ :
        Σ i, Fin ((hP.routeDrawing e r hedge).visitCount i)) →
        (⟨q.1, Fin.cast (hlast q.1).symm q.2⟩ : Σ i, Fin (last i + 1)) = ⟨i, l⟩ := by
      rintro _ rfl
      rfl
    exact key _ (huniq _ ⟨i, Fin.cast (hlast i) l⟩ rfl).symm
  · have hl : ((p k).2 : ℕ) ≤ last (p k).1 := by
      have := (p k).2.isLt
      have := hlast (p k).1
      omega
    set i := (p k).1
    set l := ((p k).2 : ℕ)
    simp only [Fin.val_cast]
    change InjOn _ (Icc (tm i l) (if l < last i then tm i (l + 1) else tm i 0 + 1)) ∧ _ ''
      Icc (tm i l) (if l < last i then tm i (l + 1) else tm i 0 + 1) = _
    set w := W i l with hw
    have hk : linkEdge e r w = k := hp k
    have hlen : (hP.layoutCells h hsph hred).linkLength k =
        (hP.routeDrawing e r hedge).length w := by
      rw [← hk, hP.linkLength_linkEdge e r hedge h hsph hred w]
    have hhi : (if l < last i then tm i (l + 1) else tm i 0 + 1) =
        ((K i l : ℝ) + (hP.layoutCells h hsph hred).linkLength k) /
          (hP.routeDrawing e r hedge).size i := by
      have hn := congrArg (Nat.cast : ℕ → ℝ) (hnext i l hl)
      push_cast at hn
      rw [← hw, ← hlen] at hn
      rw [hn]
      split_ifs with g
      · exact htm i (l + 1) g
      · rw [htm i 0 (Nat.zero_le _), add_div, div_self (hs i).ne']
    rw [htm i l hl, hhi]
    obtain ⟨hinj, himage⟩ := sweep_of_eq (hs i) (decide (startsOver e r w = true))
      ((hP.layoutCells h hsph hred).chainPoint_link_injOn k) (g := fun t =>
        Polygon.curve ((hP.routeDrawing e r hedge).size i) ((hP.routeDrawing e r hedge).polygon i)
          (Polygon.uniformTime ((hP.routeDrawing e r hedge).size i)) (max · 0)
          (t + (start i : ℝ) / (hP.routeDrawing e r hedge).size i)) (K := (K i l : ℝ)) (by
      intro u hu
      have := hP.curve_eq_link e r hedge h hsph hred (hW i l hl) (s := u)
        (by rw [← hw, hk]; exact hu)
      rw [← hw, hk] at this
      simp only [decide_eq_true_eq]
      rw [← this]
      congr 1
      have := (hs i).ne'
      push_cast
      field_simp
      ring)
    refine ⟨hinj, himage.trans ?_⟩
    rw [chainPoint_image ((hP.layoutCells h hsph hred).linkLength_pos k)]
    simp only [chainEdges, Finset.set_biUnion_finset_image, Finset.coe_pair, convexHull_pair]

end Canon.UnorientedDiagram.Layout.IsValid
