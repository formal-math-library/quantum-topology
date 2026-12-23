/-
The key of a compressed surface.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CompressedRegions
import Canon.Lemmas.NormalSurfaces.Knottedness.LakeSide

/-!
# The key of a compressed surface

Let `S` be lakes without common edges whose edges beside other lakes are just its marked edges, as
the new lakes of a cut are, and `D` a surface. The key of the surface compressed along `D` is at
most that of `S` plus twice the crossings of `D` less eight times its Euler characteristic.

## Main definitions

* `PatternedComplex.IsLakeSheet`: lakes as the new ones on one side of a cut.

## Main results

* `PatternedComplex.Pattern.linKey_lift`: lifting keeps points less sides.
* `PatternedComplex.Pattern.pushoffKey_compressed_le`: the bound.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles

variable {C : PatternedComplex} {S : Finset (Fin C.size)}

/-- Lakes like the new lakes on one side of a cut: apart, with the marked edges those to other
lakes. -/
structure IsLakeSheet (S : Finset (Fin C.size)) : Prop where
  /-- They can be pushed off. -/
  pushable : C.IsPushable S
  /-- No two have an edge in common. -/
  apart : C.IsApart S
  /-- They are lakes. -/
  kind_eq : ∀ d ∈ S, C.kind d = .lake
  /-- Their edges are marked just beside lakes. -/
  mark_iff : ∀ d ∈ S, C.kind (C.flip d) ≠ .cap →
    (C.mark d = true ↔ C.kind (C.flip d) = .lake)

namespace Pattern

/-- Lifting keeps four times the points less the sides. -/
theorem linKey_lift {P : C.Pattern} {Q : (C.cut P).Pattern} (hQ : IsOnSegments Q) :
    C.linKey (lift hQ).count = (C.cut P).linKey Q.count := by
  have h := (lift hQ).four_mul_eulerChar_eq
  have h' := Q.four_mul_eulerChar_eq
  rw [eulerChar_lift, Contraction.numCircles_congr (lift hQ).arc (lift hQ).flipPoint Q.arc
    Q.flipPoint (liftPoint hQ) (fun u => (lift_arc hQ u).symm)
    (fun u => (lift_flipPoint hQ u).symm)] at h
  linarith

variable (D : C.Pattern)

open Classical in
/-- The numbers of points of a surface on the edges of a set. -/
noncomputable def onCount (S : Finset (Fin C.size)) (d : Fin C.size) : ℕ :=
  if IsOff S d then 0 else D.count d

/-- The points on and off the edges of a set are all. -/
theorem offCount_add_onCount (S : Finset (Fin C.size)) :
    D.offCount S + D.onCount S = D.count := by
  funext d
  simp only [Pi.add_apply, offCount, onCount]
  split_ifs <;> omega

/-- An edge is away from a set of whole lakes with all its darts. -/
theorem isOff_congr (hS : C.IsPushable S) {d e : Fin C.size}
    (h : circleSetoid C.flip C.glue d e) : IsOff S d ↔ IsOff S e := by
  refine Iff.of_eq (circleSetoid_le (r := Setoid.ker fun x => IsOff S x) (fun x => ?_)
    (fun x => ?_) h)
  · exact propext (isOff_flip x).symm
  · refine propext ?_
    by_cases hx : C.kind x = .glued
    · have h1 : x ∉ S := fun hm => hS.not_glued _ hm hx
      have h2 : C.glue x ∉ S := fun hm => hS.not_glued _ hm (by rw [C.kind_glue, hx])
      simp only [IsOff, h1, h2, not_false_eq_true, true_and, hS.flip_glue_mem]
    · rw [C.glue_eq_self hx]

/-- The key of the points on the edges of a set. -/
theorem linKey_onCount (hS : C.IsPushable S) :
    C.linKey (D.onCount S) = -∑ d with C.kind d = .glued, (D.onCount S d : ℤ) := by
  refine linKey_eq_neg (fun d e h => ?_) fun d hd => ?_
  · classical
    unfold onCount
    rw [D.count_eq_of_edge h]
    exact if_congr (isOff_congr hS h) rfl rfl
  · have hon : ¬ IsOff S d := fun h => hd (by rw [onCount, if_pos h])
    by_cases hdS : d ∈ S
    · exact ⟨d, Setoid.refl' _ _, hS.not_glued _ hdS⟩
    · exact ⟨C.flip d, circleSetoid_left _ _ _,
        hS.not_glued _ (not_not.1 fun h => hon ⟨hdS, h⟩)⟩

/-- A sum over the darts beside a set, seen from inside it. -/
theorem sum_onCount_flip (p : Fin C.size → Prop) [DecidablePred p]
    (hp : ∀ d ∈ S, ¬ p d) :
    ∑ d with p d, D.onCount S d = ∑ d ∈ S with p (C.flip d), D.count d := by
  classical
  rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun d => p d ∧ C.flip d ∈ S)]
  · refine Finset.sum_equiv C.flip (fun d => ?_) fun d hd => ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, C.flip_flip]
      exact and_comm
    · rw [D.count_flip, onCount, if_neg fun h => h.2 (Finset.mem_filter.1 hd).2.2]
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    exact hd.1
  · intro d hd hd'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hd hd'
    rw [onCount, if_pos ⟨fun h => hp d h hd, hd' hd⟩]

/-- The glued darts beside a set. -/
theorem sum_glued_onCount (h : C.IsLakeSheet S) :
    ∑ d with C.kind d = .glued, D.onCount S d =
      ∑ d ∈ S with C.kind (C.flip d) = .glued, D.count d :=
  D.sum_onCount_flip (fun d => C.kind d = .glued)
    fun d hd e => h.pushable.not_glued d hd e

/-- The marked lakes at the edges of a set: twice its edges beside lakes. -/
theorem sum_marked_onCount (h : C.IsLakeSheet S) :
    ∑ d with C.mark d ∧ C.kind d = .lake, D.onCount S d =
      2 * ∑ d ∈ S with ¬ C.kind (C.flip d) = .glued, D.count d := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter fun d => C.mark d ∧ C.kind d = .lake) (fun d => d ∈ S) (D.onCount S)
  have hout := D.sum_onCount_flip
    (fun d => (C.mark d ∧ C.kind d = .lake) ∧ d ∉ S) fun d hd e => e.2 hd
  rw [← Finset.filter_filter] at hout
  rw [← hsplit, hout, two_mul]
  have hcap : ∀ d, C.kind (C.flip d) = .cap → D.count d = 0 := fun d hd => by
    rw [← D.count_flip]
    exact D.count_eq_zero_of_cap _ hd
  have key : ∀ d ∈ S, (¬ C.kind (C.flip d) = .glued ∧ D.count d ≠ 0) ↔
      (C.mark d = true ∧ D.count d ≠ 0) := fun d hd => by
    refine and_congr_left fun hc => ?_
    rw [h.mark_iff d hd fun e => hc (hcap d e)]
    cases hk : C.kind (C.flip d) <;> simp
    exact absurd (hcap d hk) hc
  congr 1
  · rw [← Finset.sum_filter_ne_zero, ← Finset.sum_filter_ne_zero (s := S.filter _)]
    refine Finset.sum_congr ?_ fun d hd => ?_
    · ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [onCount]
      constructor
      · rintro ⟨⟨⟨hm, -⟩, hd⟩, hne⟩
        rw [if_neg fun e => e.1 hd] at hne
        exact ⟨⟨hd, ((key d hd).2 ⟨hm, hne⟩).1⟩, hne⟩
      · rintro ⟨⟨hd, hk⟩, hne⟩
        exact ⟨⟨⟨((key d hd).1 ⟨hk, hne⟩).1, h.kind_eq d hd⟩, hd⟩,
          by rwa [if_neg fun e => e.1 hd]⟩
    · exact if_neg fun e => e.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hd).1).1
  · rw [← Finset.sum_filter_ne_zero, ← Finset.sum_filter_ne_zero (s := S.filter _)]
    refine Finset.sum_congr ?_ fun d _ => rfl
    ext d
    simp only [Finset.mem_filter, C.mark_flip]
    constructor
    · rintro ⟨⟨hd, ⟨hm, -⟩, -⟩, hne⟩
      exact ⟨⟨hd, ((key d hd).2 ⟨hm, hne⟩).1⟩, hne⟩
    · rintro ⟨⟨hd, hk⟩, hne⟩
      have hm := ((key d hd).1 ⟨hk, hne⟩).1
      exact ⟨⟨hd, ⟨hm, (h.mark_iff d hd fun e => hne (hcap d e)).1 hm⟩, h.apart d hd⟩, hne⟩

/-- The points on a set as darts. -/
theorem card_points_mem (S : Finset (Fin C.size)) :
    Nat.card {q : Point D.count // q.1 ∈ S} = ∑ d ∈ S, D.count d := by
  rw [Nat.card_congr (Equiv.subtypeSigmaEquiv (fun d => Fin (D.count d)) fun d => d ∈ S),
    Nat.card_sigma, ← Finset.sum_coe_sort S]
  simp

/-- The inner edges of the compressed set: the two sides of each point on the set. -/
theorem innerEdgeEnds_compressed (hA : C.IsApart S) :
    (C.cut D).innerEdgeEnds (D.compressedRegions S) = 2 * ∑ d ∈ S, D.count d := by
  classical
  have hmem : ∀ u : D.CutDart, (cutEquiv D u ∈ D.compressedRegions S ∧
      (C.cut D).flip (cutEquiv D u) ∈ D.compressedRegions S) ↔
      ∃ q : Point D.count, q.1 ∈ S ∧ (u = .along q ∨ u = .beside q) := by
    intro u
    rw [cut_flip, mem_compressedRegions, mem_compressedRegions]
    rcases u with x | q | q
    · simp only [cutFlip, IsCompressedDart, reduceCtorEq, or_self, and_false, exists_false,
        iff_false, not_and]
      exact hA x.1
    · simp [cutFlip, IsCompressedDart]
    · simp [cutFlip, IsCompressedDart]
  rw [innerEdgeEnds, ← D.card_points_mem S, ← Nat.card_eq_finsetCard, two_mul, ← Nat.card_sum]
  refine (Nat.card_eq_of_bijective
    (Sum.elim
      (fun q : {q : Point D.count // q.1 ∈ S} => (⟨cutEquiv D (.along q.1), Finset.mem_filter.2
        ((hmem _).2 ⟨q.1, q.2, Or.inl rfl⟩)⟩ : {x // x ∈ _}))
      fun q => ⟨cutEquiv D (.beside q.1), Finset.mem_filter.2
        ((hmem _).2 ⟨q.1, q.2, Or.inr rfl⟩)⟩) ⟨?_, ?_⟩).symm
  · rintro (⟨q, _⟩ | ⟨q, _⟩) (⟨r, _⟩ | ⟨r, _⟩) e <;>
      simpa using (cutEquiv D).injective (congrArg Subtype.val e :)
  · rintro ⟨v, hv⟩
    obtain ⟨u, rfl⟩ := (cutEquiv D).surjective v
    obtain ⟨q, hq, rfl | rfl⟩ := (hmem u).1 (Finset.mem_filter.1 hv)
    exacts [⟨Sum.inl ⟨q, hq⟩, rfl⟩, ⟨Sum.inr ⟨q, hq⟩, rfl⟩]

/-- The regions of the compressed set are at least the cycles along chords and the curves. -/
theorem card_cycles_add_le_regionCount (hS : C.IsPushable S)
    (hσS : ∀ x : Place D.count, (D.succPerm x).1 ∈ S ↔ x.1 ∈ S)
    (hAS : ∀ x : Place D.count, (D.chordPerm x).1 ∈ S ↔ x.1 ∈ S) :
    Nat.card (Quotient (Perm.SameCycle.setoid
        (D.chordPerm.subtypePerm (p := fun x => x.1 ∈ S) hAS *
          D.succPerm.subtypePerm (p := fun x => x.1 ∈ S) hσS))) +
      Nat.card (Quotient (Perm.SameCycle.setoid (D.arc * D.flipPoint))) ≤
      (C.cut D).regionCount (D.compressedRegions S) := by
  classical
  rw [← Nat.card_sum]
  set σ := D.succPerm.subtypePerm (p := fun x => x.1 ∈ S) hσS with hσ
  set A := D.chordPerm.subtypePerm (p := fun x => x.1 ∈ S) hAS with hA
  let φ : ∀ u : D.CutDart, D.IsCompressedDart S u →
      Quotient (Perm.SameCycle.setoid (A * σ)) ⊕
        Quotient (Perm.SameCycle.setoid (D.arc * D.flipPoint))
    | .seg x, h => .inl ⟦⟨x, h⟩⟧
    | .along q, h => .inl ⟦⟨(D.arc q).place,
        (hS.mem_iff_of_sameRegion (D.sameRegion_arc q)).2 h⟩⟧
    | .beside q, _ => .inr ⟦q⟧
  let f : {v // v ∈ D.compressedRegions S} → _ := fun v =>
    φ ((cutEquiv D).symm v.1)
      (mem_compressedRegions.1 (by rw [Equiv.apply_symm_apply]; exact v.2))
  have hstep : ∀ u h h', φ (D.cutNext u) h = φ u h' := by
    rintro (x | q | q) h h'
    · by_cases hx : x.2.1 < D.count x.1
      · simp only [D.cutNext_seg_eq_along (q := ⟨x.1, ⟨x.2.1, hx⟩⟩) rfl rfl]
        refine congrArg Sum.inl (Quotient.sound (Perm.SameCycle.symm ⟨1, Subtype.ext ?_⟩))
        show D.chordPerm (D.succPerm x) = _
        rw [← nextGap_eq, nextGap, dif_pos hx]
      · have := x.2.2
        simp only [D.cutNext_seg_eq_seg (y := ⟨C.next x.1, 0⟩) (by omega) rfl rfl]
        refine congrArg Sum.inl (Quotient.sound (Perm.SameCycle.symm ⟨1, Subtype.ext ?_⟩))
        show D.chordPerm (D.succPerm x) = _
        rw [← nextGap_eq, nextGap, dif_neg hx]
    · rfl
    · exact congrArg Sum.inr (Quotient.sound (Perm.SameCycle.symm ⟨1, rfl⟩))
  have hpow : ∀ (n : ℕ) (u : D.CutDart) (h : D.IsCompressedDart S u)
      (h' : D.IsCompressedDart S (D.cutNext^[n] u)), φ (D.cutNext^[n] u) h' = φ u h := by
    intro n
    induction n with
    | zero => exact fun u h h' => rfl
    | succ n ih =>
      intro u h h'
      have hn : D.IsCompressedDart S (D.cutNext u) := by
        have := ((isPushable_compressedRegions (D := D) hS).next_mem (cutEquiv D u)).2
          (mem_compressedRegions.2 h)
        rwa [cut_next, mem_compressedRegions] at this
      exact (ih (D.cutNext u) hn h').trans (hstep u hn h)
  have hf : ∀ v w : {v // v ∈ D.compressedRegions S},
      (C.cut D).next.SameCycle v.1 w.1 → f v = f w := by
    rintro ⟨v, hv⟩ ⟨w, hw⟩ h
    obtain ⟨u, rfl⟩ := (cutEquiv D).surjective v
    obtain ⟨t, rfl⟩ := (cutEquiv D).surjective w
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    rw [Perm.coe_pow, iterate_cut_next] at hn
    obtain rfl := (cutEquiv D).injective hn
    simp only [f, Equiv.symm_apply_apply]
    exact (hpow n u _ _).symm
  have hφ : ∀ u v h h', u = v → φ u h = φ v h' := by
    rintro u v h h' rfl
    rfl
  refine Nat.card_le_card_of_surjective (Quotient.lift f fun v w h => hf v w h) ?_
  rintro (q | q) <;> induction q using Quotient.inductionOn with | _ x => ?_
  · exact ⟨⟦⟨cutEquiv D (.seg x.1), mem_compressedRegions.2 x.2⟩⟧,
      hφ _ (.seg x.1) _ x.2 ((cutEquiv D).symm_apply_apply _)⟩
  · exact ⟨⟦⟨cutEquiv D (.beside x), mem_compressedRegions.2 trivial⟩⟧,
      hφ _ (.beside x) _ trivial ((cutEquiv D).symm_apply_apply _)⟩

/-- **The regions of the compressed set**: two for each curve of `D`, and those of the set divided
by the chords. -/
theorem regionCount_compressed_ge (hS : C.IsPushable S) :
    2 * C.regionCount S + ∑ d ∈ S, D.count d + 4 * numCircles D.arc D.flipPoint ≤
      2 * (C.cut D).regionCount (D.compressedRegions S) := by
  classical
  let G := {x : Place D.count // x.1 ∈ S}
  have hσS : ∀ x : Place D.count, (D.succPerm x).1 ∈ S ↔ x.1 ∈ S := fun x =>
    hS.mem_iff_of_sameRegion (by rw [coe_succPerm]; exact sameRegion_succPlace x)
  have hAS : ∀ x : Place D.count, (D.chordPerm x).1 ∈ S ↔ x.1 ∈ S := fun x => by
    by_cases h : D.chordPerm x = x
    · rw [h]
    · obtain ⟨q, rfl⟩ := D.exists_place_of_chordPerm_ne h
      rw [chordPerm_place]
      exact hS.mem_iff_of_sameRegion (D.sameRegion_arc q)
  let σ : Perm G := D.succPerm.subtypePerm hσS
  let A : Perm G := D.chordPerm.subtypePerm hAS
  have hchords : 2 * Nat.card (Quotient (Perm.SameCycle.setoid σ)) + Nat.card {x // A x ≠ x} ≤
      2 * Nat.card (Quotient (Perm.SameCycle.setoid (A * σ))) := by
    have hiter : ∀ (j : ℕ) (x : G), (σ^[j] x).1 = (⇑D.succPerm)^[j] x.1 := fun j x =>
      (show Function.Semiconj Subtype.val σ D.succPerm from fun _ => rfl).iterate_right j x
    refine two_mul_card_cycles_le_of_chords (fun x => Subtype.ext ?_) (fun x => ?_) ?_
    · exact D.chordPerm.symm_apply_apply x.1
    · refine Perm.sameCycle_subtypePerm.2 (D.sameCycle_succPerm_iff.2 ?_)
      by_cases h : D.chordPerm x.1 = x.1
      · show C.SameRegion x.1.1 (D.chordPerm x.1).1
        rw [h]
        exact Perm.SameCycle.refl _ _
      · obtain ⟨q, hq⟩ := D.exists_place_of_chordPerm_ne h
        show C.SameRegion x.1.1 (D.chordPerm x.1).1
        rw [← hq, chordPerm_place]
        exact D.sameRegion_arc q
    · intro x y hx hy h
      have hval : ∀ u w r : G, CycleBetween σ u w r ↔
          CycleBetween D.succPerm u.1 w.1 r.1 := fun u w r => by
        simp only [CycleBetween, ← hiter, ne_eq, ← Subtype.ext_iff]
      rw [hval] at h ⊢
      exact D.cycleBetween_chordPerm (fun e => hx (Subtype.ext e)) (fun e => hy (Subtype.ext e)) h
  have hplace : ∀ q r : Point D.count, q.place = r.place → q = r := fun q r e =>
    Point.ext_val (congrArg Sigma.fst e :)
      (by simpa [Point.place] using congrArg (fun x : Place D.count => x.2.1) e)
  have hmoved : Nat.card {x // A x ≠ x} = ∑ d ∈ S, D.count d := by
    rw [← D.card_points_mem S]
    refine (Nat.card_eq_of_bijective (fun q : {q : Point D.count // q.1 ∈ S} =>
      (⟨⟨q.1.place, q.2⟩, fun e => D.arc_ne q.1 (hplace _ _
        ((D.chordPerm_place q.1).symm.trans (congrArg Subtype.val e :)))⟩ :
          {x // A x ≠ x})) ⟨fun q r e => ?_, fun x => ?_⟩).symm
    · exact Subtype.ext (hplace _ _ (congrArg (fun x => x.1.1) e :))
    · obtain ⟨q, hq⟩ := D.exists_place_of_chordPerm_ne (x := x.1.1)
        fun e => x.2 (Subtype.ext e)
      exact ⟨⟨q, (congrArg (fun u : Place D.count => u.1 ∈ S) hq).mpr x.1.2⟩,
        Subtype.ext (Subtype.ext hq)⟩
  have hR : C.regionCount S ≤ Nat.card (Quotient (Perm.SameCycle.setoid σ)) := by
    refine Nat.card_le_card_of_surjective
      (Quotient.map (fun x : G => (⟨x.1.1, x.2⟩ : {d // d ∈ S})) fun x y h =>
        D.sameCycle_succPerm_iff.1 (Perm.sameCycle_subtypePerm.1 h)) fun q => ?_
    induction q using Quotient.inductionOn with
    | _ d => exact ⟨⟦⟨⟨d.1, 0⟩, d.2⟩⟧, rfl⟩
  have hcurves : Nat.card (Quotient (Perm.SameCycle.setoid (D.arc * D.flipPoint))) =
      2 * numCircles D.arc D.flipPoint := by
    rw [card_sameCycle_quotient D.flipPoint_flipPoint D.flipPoint_ne D.arc_arc D.arc_ne,
      Contraction.numCircles_comm D.flipPoint D.arc]
  have hbig : Nat.card (Quotient (Perm.SameCycle.setoid (A * σ))) +
      Nat.card (Quotient (Perm.SameCycle.setoid (D.arc * D.flipPoint))) ≤
      (C.cut D).regionCount (D.compressedRegions S) :=
    card_cycles_add_le_regionCount D hS hσS hAS
  omega

/-- **The key of a compressed surface.** -/
theorem pushoffKey_compressed_le (h : C.IsLakeSheet S) :
    pushoffKey (isPushable_compressedRegions (D := D) h.pushable) ≤
      pushoffKey h.pushable + 2 * D.crossings - 8 * D.eulerChar := by
  classical
  have hcount : (D.compressedSurface h.pushable).count =
      (pushoff h.pushable).count + (D.offCount S + D.offCount S) := by
    funext d
    rw [count_compressedSurface, Pi.add_apply, Pi.add_apply, two_mul]
  have hlin : (C.cut D).linKey (pushoff (isPushable_compressedRegions (D := D) h.pushable)).count =
      C.linKey (pushoff h.pushable).count + 2 * C.linKey (D.offCount S) := by
    rw [← linKey_lift (isOnSegments_compressed h.pushable),
      show (lift (isOnSegments_compressed (D := D) h.pushable)).count = _ from hcount, linKey_add,
      linKey_add]
    ring
  have hcr : 2 * (pushoff (isPushable_compressedRegions (D := D) h.pushable)).crossings =
      2 * (pushoff h.pushable).crossings +
        2 * ∑ d with C.mark d ∧ C.kind d = .lake, D.offCount S d := by
    rw [← crossings_lift (isOnSegments_compressed h.pushable), two_mul_crossings,
      two_mul_crossings, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ => count_compressedSurface h.pushable d
  have hsplit : C.linKey D.count = C.linKey (D.offCount S) + C.linKey (D.onCount S) := by
    rw [← linKey_add, offCount_add_onCount]
  have hcrD : 2 * D.crossings = ∑ d with C.mark d ∧ C.kind d = .lake, D.offCount S d +
      2 * ∑ d ∈ S with ¬ C.kind (C.flip d) = .glued, D.count d := by
    rw [two_mul_crossings, ← D.sum_marked_onCount h, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ => (congrFun (D.offCount_add_onCount S) d).symm
  have hGS := Finset.sum_filter_add_sum_filter_not S (fun d => C.kind (C.flip d) = .glued) D.count
  have hR := D.regionCount_compressed_ge h.pushable
  have hI := D.innerEdgeEnds_compressed h.apart
  have hI0 : C.innerEdgeEnds S = 0 :=
    Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun d hd => h.apart d hd)
  have hG := congrArg (Nat.cast : ℕ → ℤ) (D.sum_glued_onCount h)
  push_cast at hG
  have hon := D.linKey_onCount h.pushable
  rw [hG] at hon
  have hχ := D.four_mul_eulerChar_eq
  have hR' := Int.ofNat_le.2 hR
  push_cast at hR'
  have hGS' := congrArg (Nat.cast : ℕ → ℤ) hGS
  push_cast at hGS'
  have hcr' := congrArg (Nat.cast : ℕ → ℤ) hcr
  push_cast at hcr'
  have hcrD' := congrArg (Nat.cast : ℕ → ℤ) hcrD
  push_cast at hcrD'
  simp only [pushoffKey, hlin, hI, hI0]
  push_cast
  linarith

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
