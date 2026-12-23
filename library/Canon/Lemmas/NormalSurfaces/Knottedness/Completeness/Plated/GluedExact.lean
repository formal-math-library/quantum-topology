/-
The pattern glued from a pattern of plates and exact patterns of the parts is exact.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.Components
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.Glued

/-!
# Exactness of the glued pattern

A closed cochain on the glued pattern is exact on each part. Its values at the rims of the parts,
with the cochain on the kept cells, make a closed cochain of the pattern with plates, and the
values at the points that this gives differ from those of a part by one value for each circle on
the plate. A component of a part stands for one circle, so these differences can be added there.

## Main results

* `PatternedComplex.Pattern.IsClosedCochain.of_halves`.
* `PatternedComplex.CollapseSetting.IsGlued.isExact`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles PlateData

section Carried

variable {X C : PatternedComplex} {P : X.Pattern} {R : C.Pattern} {f : Fin X.size → Fin C.size}

/-- A point seen from the other side of its edge is carried. -/
theorem IsPointOver.flipPoint {p : Point P.count} {q : Point R.count} (h : IsPointOver f p q)
    (hf : C.flip (f p.1) = f (X.flip p.1)) (hc : R.count (f p.1) = P.count p.1) :
    IsPointOver f (P.flipPoint p) (R.flipPoint q) := by
  refine ⟨by rw [R.fst_flipPoint, P.fst_flipPoint, h.1, hf], ?_⟩
  have e : R.count q.1 = P.count p.1 := (congrArg R.count h.1).trans hc
  have := h.2
  rw [R.val_flipPoint, P.val_flipPoint]
  omega

/-- A point seen from the glued region is carried. -/
theorem IsPointOver.gluePoint {p : Point P.count} {q : Point R.count} (h : IsPointOver f p q)
    (hf : C.glue (f p.1) = f (X.glue p.1)) (hk : C.kind (f p.1) = X.kind p.1)
    (hc : R.count (f p.1) = P.count p.1) : IsPointOver f (P.gluePoint p) (R.gluePoint q) := by
  refine ⟨by rw [R.fst_gluePoint, P.fst_gluePoint, h.1, hf], ?_⟩
  by_cases hg : X.kind p.1 = .glued
  · have e : R.count q.1 = P.count p.1 := (congrArg R.count h.1).trans hc
    have := h.2
    rw [R.val_gluePoint (by rw [h.1, hk, hg]), P.val_gluePoint hg]
    omega
  · rw [R.gluePoint_eq_self (by rw [h.1, hk]; exact hg), P.gluePoint_eq_self hg, h.2]

variable {dom : Fin X.size → Prop} (hf : IsCarrying f dom P.count R.count)
include hf

/-- **Sums round carried circles.** -/
theorem IsCarrying.sum_circle {M : Type*} [AddCommMonoid M]
    (hflip : ∀ x, dom x → dom (X.flip x) ∧ f (X.flip x) = C.flip (f x))
    (harc : ∀ p q, dom p.1 → IsPointOver f p q → IsPointOver f (P.arc p) (R.arc q))
    {v : Point P.count → M} {w : Point R.count → M}
    (hv : ∀ p q, dom p.1 → IsPointOver f p q → v p = w q)
    {p : Point P.count} {q : Point R.count} (hp : dom p.1) (hpq : IsPointOver f p q)
    [DecidablePred fun x => circleSetoid P.arc P.flipPoint p x]
    [DecidablePred fun y => circleSetoid R.arc R.flipPoint q y] :
    ∑ x with circleSetoid P.arc P.flipPoint p x, v x =
      ∑ y with circleSetoid R.arc R.flipPoint q y, w y := by
  have hflipPoint : ∀ {x y}, dom x.1 → IsPointOver f x y →
      IsPointOver f (P.flipPoint x) (R.flipPoint y) := fun {x y} hx h =>
    h.flipPoint (hflip _ hx).2.symm (hf.count_map _ hx)
  have hinv : ∀ {Z : Type} (T : Z → Prop) (σ : Z → Z), (∀ z, σ (σ z) = z) →
      (∀ z, T z → T (σ z)) → ∀ z, T z = T (σ z) := fun {Z} T σ hσ hT z =>
    propext ⟨hT z, fun hz => hσ z ▸ hT _ hz⟩
  have hfwd : ∀ x, circleSetoid P.arc P.flipPoint p x → dom x.1 ∧
      ∀ y, IsPointOver f x y → circleSetoid R.arc R.flipPoint q y := by
    intro x hx
    let T : Point P.count → Prop := fun x =>
      dom x.1 ∧ ∀ y, IsPointOver f x y → circleSetoid R.arc R.flipPoint q y
    have hT : T p := ⟨hp, fun y hy => by rw [hy.right_unique hpq]⟩
    have key : T p = T x := circleSetoid_le (r := Setoid.ker T)
      (hinv T P.arc P.arc_arc fun z ⟨hz, hzy⟩ => ⟨hf.dom_of_sameRegion hz (P.sameRegion_arc z),
        fun y hy => by
          obtain ⟨y₀, hy₀⟩ := hf.exists_point hz
          rw [hy.right_unique (harc z y₀ hz hy₀)]
          exact Setoid.trans' _ (hzy y₀ hy₀) (circleSetoid_left _ _ _)⟩)
      (hinv T P.flipPoint P.flipPoint_flipPoint fun z ⟨hz, hzy⟩ =>
        ⟨(P.fst_flipPoint z).symm ▸ (hflip _ hz).1, fun y hy => by
          obtain ⟨y₀, hy₀⟩ := hf.exists_point hz
          rw [hy.right_unique (hflipPoint hz hy₀)]
          exact Setoid.trans' _ (hzy y₀ hy₀) (circleSetoid_right _ _ _)⟩) hx
    show T x
    exact key ▸ hT
  have hbwd : ∀ y, circleSetoid R.arc R.flipPoint q y →
      ∃ x, circleSetoid P.arc P.flipPoint p x ∧ IsPointOver f x y := by
    intro y hy
    let U : Point R.count → Prop := fun y =>
      ∃ x, circleSetoid P.arc P.flipPoint p x ∧ IsPointOver f x y
    have key : U q = U y := circleSetoid_le (r := Setoid.ker U)
      (hinv U R.arc R.arc_arc fun _ ⟨x, hx, hxy⟩ =>
        ⟨_, Setoid.trans' _ hx (circleSetoid_left _ _ _), harc x _ (hfwd x hx).1 hxy⟩)
      (hinv U R.flipPoint R.flipPoint_flipPoint fun _ ⟨x, hx, hxy⟩ =>
        ⟨_, Setoid.trans' _ hx (circleSetoid_right _ _ _), hflipPoint (hfwd x hx).1 hxy⟩) hy
    show U y
    exact key ▸ ⟨p, Setoid.refl' _ p, hpq⟩
  refine Finset.sum_bij (fun x hx => (hf.exists_point (hfwd x (Finset.mem_filter.1 hx).2).1).choose)
    (fun x hx => ?_) (fun x hx x' hx' e => ?_) (fun y hy => ?_) (fun x hx => ?_)
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    exact (hfwd x (Finset.mem_filter.1 hx).2).2 _
      (hf.exists_point (hfwd x (Finset.mem_filter.1 hx).2).1).choose_spec
  · have h₁ := hfwd x (Finset.mem_filter.1 hx).2
    have h₂ := hfwd x' (Finset.mem_filter.1 hx').2
    refine hf.left_unique_point h₁.1 h₂.1 (hf.exists_point h₁.1).choose_spec ?_
    rw [e]
    exact (hf.exists_point h₂.1).choose_spec
  · obtain ⟨x, hx, hxy⟩ := hbwd y (Finset.mem_filter.1 hy).2
    exact ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩,
      (hf.exists_point (hfwd x hx).1).choose_spec.right_unique hxy⟩
  · exact hv x _ (hfwd x (Finset.mem_filter.1 hx).2).1
      (hf.exists_point (hfwd x (Finset.mem_filter.1 hx).2).1).choose_spec

end Carried

open scoped Classical in
/-- **A cochain is closed** when any halves of its sides add up to zero round every polygon. -/
theorem Pattern.IsClosedCochain.of_halves {C : PatternedComplex} {P : C.Pattern}
    {z : Point P.count → ZMod 2} (harc : ∀ p, z (P.arc p) = z p)
    (hglue : ∀ p, z (P.gluePoint p) = z p) (h : Point P.count → ZMod 2)
    (hh : ∀ p, h p + h (P.arc p) = z p)
    (hsum : ∀ p, ∑ q with circleSetoid P.arc P.flipPoint p q, h q = 0) : P.IsClosedCochain z := by
  refine ⟨harc, hglue, fun p => ?_⟩
  have key : ∑ q with circleSetoid P.arc P.flipPoint p q, (P.halfValue z q + h q) = 0 := by
    refine Finset.sum_involution (fun q _ => P.arc q) (fun q _ => ?_)
      (fun q _ _ => P.arc_ne q) (fun q hq => ?_) (fun q _ => P.arc_arc q)
    · calc P.halfValue z q + h q + (P.halfValue z (P.arc q) + h (P.arc q))
          = (P.halfValue z q + P.halfValue z (P.arc q)) + (h q + h (P.arc q)) := by ring
        _ = 0 := by rw [P.halfValue_add_arc harc q, hh q, CharTwo.add_self_eq_zero]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact Setoid.trans' _ hq (circleSetoid_left _ _ _)
  rwa [Finset.sum_add_distrib, hsum, add_zero] at key

namespace CollapseSetting

variable {C : PatternedComplex} {D : C.PlateData} {S : C.CollapseSetting D}

variable (S) in
/-- A glued dart of a plate is glued to a kept dart. -/
theorem exists_old_eq_glue {a : Fin (C.plated D).size} (ha : ∀ d ∈ D.kept, S.old d ≠ a)
    (hg : (C.plated D).kind a = .glued) :
    ∃ d ∈ D.kept, S.old d = (C.plated D).glue a := by
  have hne := ((C.plated D).glue_ne_iff a).2 hg
  obtain ⟨u, rfl⟩ := D.dartNumber.surjective a
  rcases u with ⟨d, hd⟩ | x | ⟨i, b⟩
  · exact absurd (S.old_of_mem hd) (ha d hd)
  · rcases D.exists_isCorner_or_none x with ⟨c, hc⟩ | hn
    · exact ⟨c, hc.mem, by rw [S.old_of_mem hc.mem, plated_glue_apply, D.plateGlue_side hc]⟩
    · exact absurd (by rw [plated_glue_apply, D.plateGlue_side_none hn]) hne
  · exact absurd (by rw [plated_glue_apply]; rfl) hne

/-- The point on the end edge of the path of the edge of a point, with the same number. -/
def IsRimLift {P : (C.plated D).Pattern} {Q : ∀ k, (S.part k).Pattern} (RS : S.Refinements)
    (k : Fin S.count) (s : Point P.count) (p : Point (Q k).count) : Prop :=
  IsRefinement.segDart (RS.path k) s.1 = some p.1 ∧ p.2.1 = s.2.1

variable {RS : S.Refinements} {P : (C.plated D).Pattern} {hP g : Place P.count → ℤ}
  {Q : ∀ k, (S.part k).Pattern} {H G : ∀ k, Place (Q k).count → ℤ}
  (hQ : ∀ k, IsRefinement.IsPushed (RS.cell k) (RS.path k) (RS.face k) P hP g (Q k) (H k) (G k))

include hQ in
/-- A point of a cell is lifted to one point, which stands for it. -/
theorem exists_isRimLift {k : Fin S.count} {s : Point P.count}
    (hs : RS.cell k s.1) :
    ∃ p : Point (Q k).count, IsRimLift RS k s p ∧ (S.part k).kind p.1 = .lake ∧
      IsRefinement.StandsFor (RS.cell k) (RS.path k) (RS.face k) P hP p s ∧
      IsRimLift RS k (P.flipPoint s) ((Q k).matePoint p) := by
  have h := RS.isRefinement k
  obtain ⟨e, hseg, hmem⟩ := h.exists_segDart hs
  have hk := h.kind_path _ hs e hmem
  have hc : (Q k).count e = P.count s.1 := by
    rw [(hQ k).count_lake e hk, h.refCount_rim hs hmem, if_pos hseg]
  let p : Point (Q k).count := ⟨e, ⟨s.2.1, by rw [hc]; exact s.2.2⟩⟩
  refine ⟨p, ⟨hseg, rfl⟩, hk, ?_, ?_, ?_⟩
  · obtain ⟨i, hi, h₁, -⟩ := (hQ k).refGap_matePoint h (p := p) hk hs hmem
    have : (⟨s.1, i⟩ : Point P.count) = s := Point.ext_val rfl hi
    rwa [this] at h₁
  · rw [Pattern.fst_matePoint, Pattern.fst_flipPoint]
    have hne := (C.plated D).flip_ne s.1
    simp only [IsRefinement.segDart, (C.plated D).flip_flip, h.path_flip _ hs, List.head?_map,
      List.getLast?_map, List.head?_reverse, List.getLast?_reverse] at hseg ⊢
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [if_neg (not_lt.2 hlt.le)] at hseg
      rw [if_pos hlt, hseg]
      rfl
    · rw [if_pos hgt] at hseg
      rw [if_neg (not_lt.2 hgt.le), hseg]
      rfl
  · rw [(Q k).val_matePoint (by rw [hk]; exact nofun), P.val_flipPoint]
    show (Q k).count e - 1 - s.2.1 = P.count s.1 - 1 - s.2.1
    rw [hc]

omit hQ in
/-- A chain point is the lift of the point over it on its side. -/
theorem isRimLift_chainDart {k : Fin S.count} {s : Point P.count} {p : Point (Q k).count}
    (hp : p.1 ∈ (S.part k).quadDarts (S.out k)) (hs : IsPointOver (S.chainDart k) p s) :
    RS.cell k s.1 ∧ IsRimLift RS k s p := by
  obtain ⟨hc, hpath⟩ := RS.path_across k _ hp
  have e : s.1 = S.across (S.emb k p.1) := hs.1
  refine ⟨e.symm ▸ hc, ?_, hs.2.symm⟩
  rw [e]
  simp [IsRefinement.segDart, hpath]

omit hQ in
/-- A point has one lift. -/
theorem IsRimLift.unique {k : Fin S.count} {s : Point P.count} {p p' : Point (Q k).count}
    (h : IsRimLift RS k s p) (h' : IsRimLift RS k s p') : p = p' :=
  Point.ext_val (Option.some_inj.1 (h.1.symm.trans h'.1)) (h.2.trans h'.2.symm)

variable {R : C.Pattern} (hR : S.IsGlued P Q R)
include hR

omit hQ in
/-- The kept part of a glued pattern is carried. -/
theorem IsGlued.isCarrying_old : IsCarrying S.old (· ∈ D.kept) R.count P.count :=
  ⟨fun _ h => D.next_mem h, fun _ h => (S.next_old h).symm, fun _ _ => S.old_inj, hR.count_old⟩

omit hQ in
/-- A kept point glued into a part, seen from there and over the plate. -/
theorem IsGlued.exists_chain_point {q : Point R.count} (hq : q.1 ∈ D.kept)
    (hg : C.glue q.1 ∉ D.kept) {s : Point P.count} (hs : IsPointOver S.old q s) :
    ∃ k, ∃ p : Point (Q k).count, p.1 ∈ (S.part k).quadDarts (S.out k) ∧
      IsPointOver (S.emb k) p (R.gluePoint q) ∧
      IsPointOver (S.chainDart k) p (P.gluePoint s) := by
  obtain ⟨k, x, hx, e⟩ := S.exists_quad_of_glue hq hg
  have hk : C.kind q.1 = .glued := (C.glue_ne_iff _).1 fun e' => hg (e'.symm ▸ hq)
  have hks : (C.plated D).kind s.1 = .glued := by rw [hs.1, S.kind_old hq, hk]
  have hc : (Q k).count x = R.count q.1 := by rw [← hR.count_emb, e, R.count_glue]
  refine ⟨k, ⟨x, ⟨R.count q.1 - 1 - q.2.1, by rw [hc]; have := q.2.2; omega⟩⟩, hx, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [R.fst_gluePoint, e]
  · rw [R.val_gluePoint hk]
  · rw [P.fst_gluePoint, hs.1, chainDart, e, across, C.glue_glue]
  · have e' : P.count s.1 = R.count q.1 := (congrArg P.count hs.1).trans (hR.count_old _ hq)
    have := hs.2
    rw [P.val_gluePoint hks]
    show _ = R.count q.1 - 1 - q.2.1
    omega

omit hQ in
/-- The arc of a chain point lies over the arc of its side. -/
theorem IsGlued.arc_chain_point {q : Point R.count} (hq : q.1 ∈ D.kept)
    {s : Point P.count} (hs : IsPointOver S.old q s)
    {k : Fin S.count} {p : Point (Q k).count} (hp : IsPointOver (S.emb k) p (R.gluePoint q)) :
    ((Q k).arc p).1 ∈ (S.part k).quadDarts (S.out k) ∧
      IsPointOver (S.chainDart k) ((Q k).arc p) (P.arc (P.gluePoint s)) := by
  have harc := hR.arc_emb k p _ hp
  rw [R.arc_gluePoint] at harc
  have hq' : (R.arc q).1 ∈ D.kept :=
    hR.isCarrying_old.dom_of_sameRegion hq (R.sameRegion_arc q)
  have hg' : C.glue (R.arc q).1 ∉ D.kept := by
    rw [← R.fst_gluePoint, harc.1]
    exact S.emb_notMem _ _
  obtain ⟨l, p', hquad, hp', hs'⟩ := hR.exists_chain_point hq' hg' (hR.arc_old q s hq hs)
  obtain rfl := S.eq_of_emb_eq l k _ _ (hp'.1.symm.trans harc.1)
  obtain rfl : p' = (Q l).arc p :=
    (hR.isCarrying S l).left_unique_point trivial trivial hp' harc
  rw [P.arc_gluePoint]
  exact ⟨hquad, hs'⟩

omit hQ in
/-- A closed cochain of a glued pattern is one on each part. -/
theorem IsGlued.isClosedCochain_part {z : Point R.count → ZMod 2} (hz : R.IsClosedCochain z)
    {k : Fin S.count} {zk : Point (Q k).count → ZMod 2}
    (hzk : ∀ p q, IsPointOver (S.emb k) p q → zk p = z q) : (Q k).IsClosedCochain zk := by
  classical
  have hf := hR.isCarrying S k
  have hex : ∀ p : Point (Q k).count, ∃ q : Point R.count, IsPointOver (S.emb k) p q :=
    fun p => hf.exists_point (p := p) trivial
  choose φ hφ using hex
  refine .of_halves (fun p => ?_) (fun p => ?_) (fun p => R.halfValue z (φ p)) (fun p => ?_)
    fun p => ?_
  · rw [hzk _ _ (hR.arc_emb k p _ (hφ p)), hz.arc, hzk _ _ (hφ p)]
  · by_cases hp : p.1 ∈ (S.part k).quadDarts (S.out k)
    · rw [(Q k).gluePoint_eq_self (by rw [(S.chain_dart k hp).2.2.2]; exact nofun)]
    · rw [hzk _ _ ((hφ p).gluePoint (S.emb_glue k _ hp).symm (S.kind_emb k _ hp).symm
        (hR.count_emb k _)), hz.glue, hzk _ _ (hφ p)]
  · rw [(hφ _).right_unique (hR.arc_emb k p _ (hφ p)), R.halfValue_add_arc hz.arc,
      hzk _ _ (hφ p)]
  · rw [hf.sum_circle (fun x _ => ⟨trivial, S.emb_flip k x⟩) (fun p q _ => hR.arc_emb k p q)
      (w := R.halfValue z) (fun p q _ hq => by rw [(hφ p).right_unique hq]) trivial (hφ p)]
    exact hz.polygon _

omit hR hQ in
/-- The arc of a point of a cell is in it. -/
theorem cell_arc {k : Fin S.count} {s : Point P.count} (hs : RS.cell k s.1) :
    RS.cell k (P.arc s).1 :=
  (RS.isRefinement k).cell_of_sameRegion hs (P.sameRegion_arc s)

omit hR hQ in
/-- A point of a cell seen from the other side of its edge is in it. -/
theorem cell_flipPoint {k : Fin S.count} {s : Point P.count} (hs : RS.cell k s.1) :
    RS.cell k (P.flipPoint s).1 := by
  rw [P.fst_flipPoint]
  exact ((RS.isRefinement k).cell_flip _).2 hs

omit hQ in
/-- A point off the kept cells comes from a part. -/
theorem IsGlued.exists_point_part {q : Point R.count} (hq : q.1 ∉ D.kept) :
    ∃ k, ∃ p : Point (Q k).count, IsPointOver (S.emb k) p q := by
  obtain ⟨k, x, e⟩ := S.exists_emb hq
  exact ⟨k, ⟨x, ⟨q.2.1, by rw [← hR.count_emb, e]; exact q.2.2⟩⟩, e.symm, rfl⟩

omit hQ in
/-- A closed cochain has values at the points of a part with exact pattern. -/
theorem IsGlued.exists_partValues {z : Point R.count → ZMod 2} (hz : R.IsClosedCochain z)
    {k : Fin S.count} (hex : (Q k).IsExact) :
    ∃ F : Point (Q k).count → ZMod 2, (∀ p, F ((Q k).flipPoint p) = F p) ∧
      (∀ p, F ((Q k).gluePoint p) = F p) ∧
      ∀ p q, IsPointOver (S.emb k) p q → z q = F p + F ((Q k).arc p) := by
  choose φ hφ using fun p : Point (Q k).count => (hR.isCarrying S k).exists_point (p := p) trivial
  obtain ⟨F, h₁, h₂, h₃⟩ := hex _ (hR.isClosedCochain_part hz (zk := fun p => z (φ p))
    fun p q hq => by rw [(hφ p).right_unique hq])
  exact ⟨F, h₁, h₂, fun p q hq => by rw [← h₃ p, (hφ p).right_unique hq]⟩

open scoped Classical in
omit hQ in
/-- **The cochain of the pattern with plates**: that of the kept cells and, on a plate, the
differences of the values at the rims of its part. -/
theorem IsGlued.exists_plateCochain {z : Point R.count → ZMod 2} (hz : R.IsClosedCochain z)
    {F : ∀ k, Point (Q k).count → ZMod 2}
    (hFz : ∀ k p q, IsPointOver (S.emb k) p q → z q = F k p + F k ((Q k).arc p))
    {B : Fin S.count → Point P.count → ZMod 2}
    (hB : ∀ k s p, IsRimLift RS k s p → B k s = F k p)
    (hBf : ∀ k s, RS.cell k s.1 → B k (P.flipPoint s) = B k s) :
    ∃ z', P.IsClosedCochain z' ∧
      (∀ s q, q.1 ∈ D.kept → IsPointOver S.old q s → z' s = z q) ∧
      ∀ s k, RS.cell k s.1 → z' s = B k s + B k (P.arc s) := by
  have hf := hR.isCarrying_old
  have hsplit : ∀ s : Point P.count,
      (∃ q : Point R.count, q.1 ∈ D.kept ∧ IsPointOver S.old q s) ∨ ∃ k, RS.cell k s.1 := by
    intro s
    by_cases hs : ∃ d ∈ D.kept, S.old d = s.1
    · obtain ⟨d, hdk, e⟩ := hs
      exact .inl ⟨⟨d, ⟨s.2.1, by rw [← hR.count_old d hdk, e]; exact s.2.2⟩⟩, hdk, e.symm, rfl⟩
    · exact .inr (RS.exists_cell _ fun d hdk e => hs ⟨d, hdk, e⟩)
  have hsel : ∀ s : Point P.count, ∃ v h : ZMod 2,
      (∀ q : Point R.count, q.1 ∈ D.kept → IsPointOver S.old q s →
        v = z q ∧ h = R.halfValue z q) ∧
      ∀ k, RS.cell k s.1 → v = B k s + B k (P.arc s) ∧ h = B k s := by
    intro s
    rcases hsplit s with ⟨q, hq, hqs⟩ | ⟨k, hk⟩
    · refine ⟨z q, R.halfValue z q, fun q' hq' hqs' => ?_, fun k hk => ?_⟩
      · rw [hf.left_unique_point hq hq' hqs hqs']
        exact ⟨rfl, rfl⟩
      · rw [hqs.1] at hk
        exact absurd hk (RS.not_cell_old k _ hq)
    · refine ⟨B k s + B k (P.arc s), B k s, fun q hq hqs => ?_, fun l hl => ?_⟩
      · rw [hqs.1] at hk
        exact absurd hk (RS.not_cell_old k _ hq)
      · rw [RS.eq_of_cell l k _ hl hk]
        exact ⟨rfl, rfl⟩
  choose z' hh hold hplate using hsel
  have hglueOld : ∀ (q : Point R.count) (s : Point P.count), q.1 ∈ D.kept →
      IsPointOver S.old q s → z' (P.gluePoint s) = z' s := by
    intro q s hq hs
    rw [(hold s q hq hs).1]
    by_cases hg : C.glue q.1 ∈ D.kept
    · rw [(hold _ (R.gluePoint q) (by rw [R.fst_gluePoint]; exact hg)
        (hs.gluePoint (S.glue_old hq hg) (S.kind_old hq) (hR.count_old _ hq))).1, hz.glue]
    · obtain ⟨k, p, hquad, hp, hps⟩ := hR.exists_chain_point hq hg hs
      obtain ⟨hquad', hps'⟩ := hR.arc_chain_point hq hs hp
      obtain ⟨hcell, hl⟩ := isRimLift_chainDart (RS := RS) hquad hps
      obtain ⟨-, hl'⟩ := isRimLift_chainDart (RS := RS) hquad' hps'
      rw [(hplate _ k hcell).1, hB k _ _ hl, hB k _ _ hl', ← hFz k p _ hp, hz.glue]
  have hclosed : P.IsClosedCochain z' := by
    refine .of_halves (fun s => ?_) (fun s => ?_) hh (fun s => ?_) fun s => ?_
    · rcases hsplit s with ⟨q, hq, hs⟩ | ⟨k, hk⟩
      · rw [(hold _ _ (hf.dom_of_sameRegion hq (R.sameRegion_arc q)) (hR.arc_old q s hq hs)).1,
          (hold s q hq hs).1, hz.arc]
      · rw [(hplate _ k (cell_arc hk)).1, (hplate s k hk).1, P.arc_arc, add_comm]
    · rcases hsplit s with ⟨q, hq, hs⟩ | ⟨k, hk⟩
      · exact hglueOld q s hq hs
      · by_cases hg : (C.plated D).kind s.1 = .glued
        · obtain ⟨d, hdk, e⟩ := S.exists_old_eq_glue
            (fun d hdk e => RS.not_cell_old k d hdk (e ▸ hk)) hg
          let q : Point R.count := ⟨d, ⟨(P.gluePoint s).2.1, by
            rw [← hR.count_old d hdk, e, ← P.fst_gluePoint]; exact (P.gluePoint s).2.2⟩⟩
          have h := hglueOld q (P.gluePoint s) hdk ⟨by rw [P.fst_gluePoint, e], rfl⟩
          rwa [P.gluePoint_gluePoint, eq_comm] at h
        · rw [P.gluePoint_eq_self hg]
    · rcases hsplit s with ⟨q, hq, hs⟩ | ⟨k, hk⟩
      · rw [(hold s q hq hs).2,
          (hold _ _ (hf.dom_of_sameRegion hq (R.sameRegion_arc q)) (hR.arc_old q s hq hs)).2,
          R.halfValue_add_arc hz.arc, (hold s q hq hs).1]
      · rw [(hplate s k hk).2, (hplate _ k (cell_arc hk)).2, (hplate s k hk).1]
    · rcases hsplit s with ⟨q, hq, hs⟩ | ⟨k, hk⟩
      · rw [← hf.sum_circle (fun d hd' => ⟨D.flip_mem _ hd', (S.flip_old hd').symm⟩)
          (fun q s hq hs => hR.arc_old q s hq hs) (v := R.halfValue z)
          (fun q s hq hs => (hold s q hq hs).2.symm) hq hs]
        exact hz.polygon q
      · have hin : ∀ t, circleSetoid P.arc P.flipPoint s t → RS.cell k t.1 := fun t ht => by
          have key : RS.cell k s.1 = RS.cell k t.1 := circleSetoid_le
            (r := Setoid.ker fun u : Point P.count => RS.cell k u.1)
            (fun u => propext ⟨cell_arc, fun hu => P.arc_arc u ▸ cell_arc hu⟩)
            (fun u => propext ⟨cell_flipPoint,
              fun hu => P.flipPoint_flipPoint u ▸ cell_flipPoint hu⟩) ht
          exact key ▸ hk
        rw [Finset.sum_congr rfl fun t ht =>
          (hplate t k (hin t (Finset.mem_filter.1 ht).2)).2]
        refine Finset.sum_involution (fun t _ => P.flipPoint t) (fun t ht => ?_)
          (fun t _ _ => P.flipPoint_ne t) (fun t ht => ?_) (fun t _ => P.flipPoint_flipPoint t)
        · rw [hBf k t (hin t (Finset.mem_filter.1 ht).2), CharTwo.add_self_eq_zero]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          exact Setoid.trans' _ ht (circleSetoid_right _ _ _)
  exact ⟨z', hclosed, fun s q hq hs => (hold s q hq hs).1, fun s k hk => (hplate s k hk).1⟩

omit hR in
include hQ in
/-- A function constant on the circles of the plates belongs to the components of a part. -/
theorem exists_joinedValue (hd : P.IsDepth hP) {k : Fin S.count} (hex : (Q k).IsExact)
    (μ : Point P.count → ZMod 2)
    (hμ : ∀ {s t}, circleSetoid P.arc P.flipPoint s t → μ s = μ t) :
    ∃ M : Point (Q k).count → ZMod 2, (∀ p p', (Q k).joinedSetoid p p' → M p = M p') ∧
      ∀ p s, (S.part k).kind p.1 = .lake →
        IsRefinement.StandsFor (RS.cell k) (RS.path k) (RS.face k) P hP p s → M p = μ s := by
  have hM : ∀ p : Point (Q k).count, ∃ v : ZMod 2, ∀ p' s, (Q k).joinedSetoid p p' →
      (S.part k).kind p'.1 = .lake →
      IsRefinement.StandsFor (RS.cell k) (RS.path k) (RS.face k) P hP p' s → v = μ s := by
    intro p
    by_cases h : ∃ p' s, (Q k).joinedSetoid p p' ∧ (S.part k).kind p'.1 = .lake ∧
        IsRefinement.StandsFor (RS.cell k) (RS.path k) (RS.face k) P hP p' s
    · obtain ⟨p₁, s₁, h₁, hk₁, hs₁⟩ := h
      exact ⟨μ s₁, fun p' s h' hk' hs' => hμ ((hQ k).circle_of_joined (RS.isRefinement k) hd
        hex hk₁ hk' (Setoid.trans' _ (Setoid.symm' _ h₁) h') hs₁ hs')⟩
    · exact ⟨0, fun p' s h' hk' hs' => absurd ⟨p', s, h', hk', hs'⟩ h⟩
  choose v hv using hM
  refine ⟨fun p => v (Quotient.mk (Q k).joinedSetoid p).out, fun p p' h => ?_,
    fun p s hp hs => hv _ p s (Quotient.mk_out (s := (Q k).joinedSetoid) p) hp hs⟩
  exact congrArg (fun c => v (Quotient.out c)) (Quotient.sound h)

omit hQ in
/-- Values at the points of the kept cells and of the parts give values at all points. -/
theorem IsGlued.exists_pointValues (V : Point P.count → ZMod 2)
    (W : ∀ k, Point (Q k).count → ZMod 2) :
    ∃ U : Point R.count → ZMod 2, (∀ q s, q.1 ∈ D.kept → IsPointOver S.old q s → U q = V s) ∧
      ∀ q k p, IsPointOver (S.emb k) p q → U q = W k p := by
  have hval : ∀ q : Point R.count, ∃ v : ZMod 2,
      (∀ s, q.1 ∈ D.kept → IsPointOver S.old q s → v = V s) ∧
      ∀ k p, IsPointOver (S.emb k) p q → v = W k p := by
    intro q
    by_cases hq : q.1 ∈ D.kept
    · obtain ⟨s, hs⟩ := hR.isCarrying_old.exists_point hq
      exact ⟨V s, fun s' _ hs' => by rw [hs.right_unique hs'],
        fun k p hp => absurd (hp.1 ▸ hq) (S.emb_notMem _ _)⟩
    · obtain ⟨k, p, hp⟩ := hR.exists_point_part hq
      refine ⟨W k p, fun s hq' => absurd hq' hq, fun l p' hp' => ?_⟩
      obtain rfl := S.eq_of_emb_eq l k _ _ (hp'.1.symm.trans hp.1)
      rw [(hR.isCarrying S l).left_unique_point trivial trivial hp' hp]
  choose U hUold hUemb using hval
  exact ⟨U, hUold, hUemb⟩

include hQ in
/-- **The glued pattern is exact** when those of the plates and of the parts are. -/
theorem IsGlued.isExact (hd : P.IsDepth hP) (hex : ∀ k, (Q k).IsExact) (hPex : P.IsExact) :
    R.IsExact := by
  classical
  intro z hz
  have hf := hR.isCarrying_old
  -- values at the points of the parts
  have hpart := fun k => hR.exists_partValues hz (hex k)
  choose F hFf hFg hFz using hpart
  have hFm : ∀ k (p : Point (Q k).count), (S.part k).kind p.1 = .lake →
      F k ((Q k).matePoint p) = F k p := fun k p hp => by
    refine ((circleSetoid_le (r := Setoid.ker (F k)) (fun x => (hFf k x).symm)
      fun x => (hFg k x).symm) ?_).symm
    exact ((Q k).circleSetoid_iff_matePoint (by rw [hp]; exact nofun)
      (by rw [Pattern.fst_matePoint]; exact kind_boundaryMate_ne (by rw [hp]; exact nofun))).2
      (.inr rfl)
  -- values at the points of the plates, seen on the rims
  have hb : ∀ k (s : Point P.count), ∃ v : ZMod 2, ∀ p, IsRimLift RS k s p → v = F k p :=
    fun k s => by
      by_cases h : ∃ p : Point (Q k).count, IsRimLift RS k s p
      · exact ⟨F k h.choose, fun p hp => by rw [h.choose_spec.unique hp]⟩
      · exact ⟨0, fun p hp => absurd ⟨p, hp⟩ h⟩
  choose B hB using hb
  have hBf : ∀ k (s : Point P.count), RS.cell k s.1 → B k (P.flipPoint s) = B k s :=
      fun k s hs => by
    obtain ⟨p, hp, hk, -, hm⟩ := exists_isRimLift hQ hs
    rw [hB k _ _ hm, hB k _ _ hp, hFm k p hk]
  -- the cochain of the pattern with plates
  obtain ⟨z', hclosed, hold, hplate⟩ := hR.exists_plateCochain hz hFz hB hBf
  obtain ⟨V, hVf, hVg, hVz⟩ := hPex z' hclosed
  -- what is left on a plate is one value for each circle
  let μ : ∀ _ : Fin S.count, Point P.count → ZMod 2 := fun k s =>
    if RS.cell k s.1 then V s + B k s else 0
  have hμ : ∀ k {s t}, circleSetoid P.arc P.flipPoint s t → μ k s = μ k t := fun k {s t} hst => by
    refine (circleSetoid_le (r := Setoid.ker (μ k)) (fun u => ?_) (fun u => ?_)) hst
    · show μ k u = μ k (P.arc u)
      by_cases hu : RS.cell k u.1
      · simp only [μ, if_pos hu, if_pos (cell_arc hu)]
        have := (hplate u k hu).symm.trans (hVz u)
        refine CharTwo.add_eq_zero.1 ?_
        linear_combination this + (V u + V (P.arc u)) * CharTwo.two_eq_zero (R := ZMod 2)
      · simp only [μ, if_neg hu, if_neg fun h => hu (P.arc_arc u ▸ cell_arc h)]
    · show μ k u = μ k (P.flipPoint u)
      by_cases hu : RS.cell k u.1
      · simp only [μ, if_pos hu, if_pos (cell_flipPoint hu), hVf, hBf k u hu]
      · simp only [μ, if_neg hu, if_neg fun h => hu (P.flipPoint_flipPoint u ▸ cell_flipPoint h)]
  have hMj := fun k => exists_joinedValue hQ hd (hex k) (μ k) (hμ k)
  choose M hMjoin hMlake using hMj
  -- the values at the points
  obtain ⟨U, hUold, hUemb⟩ := hR.exists_pointValues V fun k p => F k p + M k p
  have hchain : ∀ (q : Point R.count), q.1 ∈ D.kept → C.glue q.1 ∉ D.kept →
      U (R.gluePoint q) = U q := by
    intro q hq hg
    obtain ⟨s, hs⟩ := hf.exists_point hq
    obtain ⟨k, p, hquad, hp, hps⟩ := hR.exists_chain_point hq hg hs
    obtain ⟨hcell, hlp⟩ := isRimLift_chainDart (RS := RS) hquad hps
    obtain ⟨p', hl, hk, hst, -⟩ := exists_isRimLift hQ hcell
    obtain rfl : p' = p := hl.unique hlp
    rw [hUemb _ k p' hp, hMlake k p' _ hk hst, hUold q s hq hs]
    simp only [μ, if_pos hcell, hB k _ _ hl, hVg]
    rw [add_comm (V s), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  refine ⟨U, fun q => ?_, fun q => ?_, fun q => ?_⟩
  · by_cases hq : q.1 ∈ D.kept
    · obtain ⟨s, hs⟩ := hf.exists_point hq
      rw [hUold _ (P.flipPoint s) (by rw [R.fst_flipPoint]; exact D.flip_mem _ hq)
        (hs.flipPoint (S.flip_old hq) (hR.count_old _ hq)), hVf, hUold q s hq hs]
    · obtain ⟨k, p, hp⟩ := hR.exists_point_part hq
      rw [hUemb _ k _ (hp.flipPoint (S.emb_flip k _).symm (hR.count_emb k _)), hFf,
        hUemb q k p hp, ← hMjoin k _ _ ((Q k).joined_flipPoint p)]
  · by_cases hq : q.1 ∈ D.kept
    · by_cases hg : C.glue q.1 ∈ D.kept
      · obtain ⟨s, hs⟩ := hf.exists_point hq
        rw [hUold _ (P.gluePoint s) (by rw [R.fst_gluePoint]; exact hg)
          (hs.gluePoint (S.glue_old hq hg) (S.kind_old hq) (hR.count_old _ hq)), hVg,
          hUold q s hq hs]
      · exact hchain q hq hg
    · obtain ⟨k, p, hp⟩ := hR.exists_point_part hq
      by_cases hquad : p.1 ∈ (S.part k).quadDarts (S.out k)
      · have h := hchain (R.gluePoint q) (by rw [R.fst_gluePoint, hp.1]; exact
          (S.chain_dart k hquad).2.1) (by rw [R.fst_gluePoint, C.glue_glue]; exact hq)
        rwa [R.gluePoint_gluePoint, eq_comm] at h
      · rw [hUemb _ k _ (hp.gluePoint (S.emb_glue k _ hquad).symm (S.kind_emb k _ hquad).symm
          (hR.count_emb k _)), hFg, hUemb q k p hp, ← hMjoin k _ _ ((Q k).joined_gluePoint p)]
  · by_cases hq : q.1 ∈ D.kept
    · obtain ⟨s, hs⟩ := hf.exists_point hq
      rw [hUold q s hq hs, hUold _ (P.arc s) (hf.dom_of_sameRegion hq (R.sameRegion_arc q))
        (hR.arc_old q s hq hs), ← hVz s, hold s q hq hs]
    · obtain ⟨k, p, hp⟩ := hR.exists_point_part hq
      rw [hUemb q k p hp, hUemb _ k _ (hR.arc_emb k p q hp), hFz k p q hp,
        ← hMjoin k _ _ ((Q k).joined_arc p), add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]

end CollapseSetting

end NormalSurfaces.Knottedness.PatternedComplex
