/-
The key of a pushable set bounds the Euler characteristic of its surface.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Compression.DualSurface

/-!
# The key of a pushable set and its surface

When glued edges beside a pushable set have inner edges at corresponding ends alike, four times
the Euler characteristic of the surface of its regions is at least minus the key of the set: a
vertex at corners with one region of the set is a point of the pushed surface, and one at corners
with two holds at most four flags of the edges beside the set.

## Main results

* `PatternedComplex.IsPushable.neg_pushoffKey_le_dual`: **the bound**.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles FlagSurface

namespace IsPushable

variable {C : PatternedComplex} {L : Finset (Fin C.size)} (h : C.IsPushable L)

open scoped Classical in
/-- **Four times the Euler characteristic is at least minus the key.** -/
theorem neg_pushoffKey_le_dual (hfree : ∀ d ∈ L, C.flip d ∈ L → C.flip (C.next d) ∉ L)
    (hpure : IsPure L) :
    -pushoffKey h ≤ 4 * FlagSurface.eulerChar (dualEnd L) h.dualSide h.dualAcross := by
  set P := pushoff h
  set s := h.dualSide
  set c := h.dualAcross
  have hss : ∀ x, s (s x) = x := h.isBorderedSurface_dual.invol₁
  have hcc : ∀ x, c (c x) = x := h.isBorderedSurface_dual.invol₂
  let Bd : {d // d ∈ L} × Bool → Prop := fun x => C.flip x.1.1 ∉ L
  let One : {d // d ∈ L} × Bool → Prop := fun x => Bd x ∧ Bd (s x)
  have hnn : ∀ z, C.next (C.next⁻¹ z) = z := C.next.apply_symm_apply
  have hnn' : ∀ z, C.next⁻¹ (C.next z) = z := C.next.symm_apply_apply
  have hkn : ∀ z, C.kind (C.next z) = C.kind z := fun z => by rw [next_apply, C.kind_next]
  have hkn' : ∀ z, C.kind (C.next⁻¹ z) = C.kind z := fun z => by rw [← hkn, hnn]
  -- an inner edge has edges beside the set next to it
  have hfree' : ∀ x, ¬ Bd x → Bd (s x) := by
    rintro ⟨d, _ | _⟩ hx
    · intro hp
      exact hfree (C.next⁻¹ d) ((h.next_mem _).1 (by simp)) hp (by rw [hnn]; exact not_not.1 hx)
    · exact hfree _ d.2 (not_not.1 hx)
  have hinner : ∀ x, ¬ Bd x → ¬ Bd (c x) := fun x hx hcx => by
    rw [show c x = _ from h.dualAcross_of_mem (not_not.1 hx)] at hcx
    exact hcx (by rw [C.flip_flip]; exact x.1.2)
  have hbd : ∀ x, Bd x → Bd (c x) := fun x hx hm =>
    hinner (c x) (not_not.2 hm) ((hcc x).symm ▸ hx)
  have hone_s : ∀ x, One (s x) ↔ One x := fun x => by
    simp only [One, hss]
    exact and_comm
  have hone_c' : ∀ x, One x → One (c x) := by
    intro x hx
    refine ⟨hbd x hx.1, ?_⟩
    by_cases hg : C.kind (C.flip x.1.1) = .glued
    swap
    · rw [show c x = x from h.dualAcross_eq_self hx.1 hg]
      exact hx.2
    obtain ⟨d, b⟩ := x
    have hd' : C.flip (C.flip (C.glue (C.flip d.1))) ∉ L := by
      rw [C.flip_flip]
      exact fun hm => h.not_glued _ hm (by rw [C.kind_glue]; exact hg)
    rw [show c (d, b) = _ from h.dualAcross_of_glued hx.1 hg]
    cases b
    · intro hn
      have hp := (hpure (C.flip (C.glue (C.flip d.1)))
        ((h.flip_glue_mem _).2 (by rw [C.flip_flip]; exact d.2)) hd'
        (by rw [C.flip_flip, C.kind_glue]; exact hg)).1 hn
      rw [C.flip_flip, C.glue_glue, C.flip_flip] at hp
      exact hx.2 hp
    · exact fun hn => hx.2 ((hpure _ d.2 hx.1 hg).2 hn)
  have hone_c : ∀ x, One (c x) ↔ One x := fun x =>
    ⟨fun hx => hcc x ▸ hone_c' _ hx, hone_c' x⟩
  -- the points of the pushed surface
  have hhead : ∀ {d : {d // d ∈ L}}, One (d, true) → IsHeadMark L (C.next⁻¹ (C.flip d.1)) := by
    intro d hx
    refine ⟨h.next_inv_notMem hx.1, ?_, by rw [hnn, C.flip_flip]; exact d.2⟩
    rw [flip_next_inv_flip, h.next_mem]
    exact hx.2
  have htail : ∀ {d : {d // d ∈ L}}, One (d, false) → IsTailMark L (C.next (C.flip d.1)) := by
    intro d hx
    refine ⟨fun hm => hx.1 ((h.next_mem _).1 hm), ?_, by rw [hnn', C.flip_flip]; exact d.2⟩
    intro hm
    have e := flip_next_inv_flip (C.next⁻¹ d.1)
    rw [hnn] at e
    rw [← e, C.flip_flip] at hm
    refine hx.2 ?_
    have := (h.next_mem _).2 hm
    rwa [hnn] at this
  let pt : {x // One x} → Point P.count := fun x =>
    match x with
    | ⟨(_, true), hx⟩ => headPoint (hhead hx)
    | ⟨(_, false), hx⟩ => tailPoint (htail hx)
  have hpt : Function.Bijective pt := by
    refine ⟨fun x y e => ?_, fun p => ?_⟩
    · obtain ⟨⟨d, b⟩, hx⟩ := x
      obtain ⟨⟨d', b'⟩, hy⟩ := y
      have hnear := congrArg h.nearDart e
      cases b <;> cases b' <;>
        simp only [pt, nearDart_headPoint, nearDart_tailPoint, hnn, hnn', C.flip_flip] at hnear
      · exact Subtype.ext (Prod.ext (Subtype.ext hnear) rfl)
      · exact absurd e (tailPoint_ne_headPoint _ _)
      · exact absurd e.symm (tailPoint_ne_headPoint _ _)
      · exact Subtype.ext (Prod.ext (Subtype.ext hnear) rfl)
    · rcases eq_tailPoint_or_headPoint p with ⟨t, ht, rfl⟩ | ⟨e, he, rfl⟩
      · refine ⟨⟨(⟨C.flip (C.next⁻¹ t), ht.2.2⟩, false), ?_, ?_⟩, ?_⟩
        · show C.flip (C.flip _) ∉ L
          rw [C.flip_flip]
          exact h.next_inv_notMem ht.1
        · show C.flip (C.next⁻¹ (C.flip (C.next⁻¹ t))) ∉ L
          rw [flip_next_inv_flip, hnn, h.next_mem]
          exact ht.2.1
        · exact tailPoint_congr (by rw [C.flip_flip, hnn]) _ _
      · refine ⟨⟨(⟨C.flip (C.next e), he.2.2⟩, true), ?_, ?_⟩, ?_⟩
        · show C.flip (C.flip _) ∉ L
          rw [C.flip_flip]
          exact fun hm => he.1 ((h.next_mem _).1 hm)
        · show C.flip (C.next (C.flip (C.next e))) ∉ L
          rw [← flip_next_inv_flip, C.flip_flip]
          exact h.next_inv_notMem he.2.1
        · exact headPoint_congr (by rw [C.flip_flip, hnn']) _ _
  have hpk : ∀ x : {x // One x}, C.kind (pt x).1 = C.kind (C.flip x.1.1.1) := by
    rintro ⟨⟨d, _ | _⟩, hx⟩
    exacts [hkn _, hkn' _]
  have hptc : ∀ x y hx hy, x = y → pt ⟨x, hx⟩ = pt ⟨y, hy⟩ := by
    rintro x _ hx hy rfl
    rfl
  -- vertices at corners with one region map to points
  let ψ : {d // d ∈ L} × Bool → Option (Quotient (circleSetoid P.flipPoint P.gluePoint)) :=
    fun x => if hx : One x then some ⟦pt ⟨x, hx⟩⟧ else none
  have hψs : ∀ x, ψ x = ψ (s x) := by
    intro x
    by_cases hx : One x
    swap
    · simp only [ψ, dif_neg hx, dif_neg (mt (hone_s x).1 hx)]
    simp only [ψ, dif_pos hx, dif_pos ((hone_s x).2 hx)]
    refine congrArg some (Quotient.sound ?_)
    have key : ∀ (d : {d // d ∈ L}) (hd : One (d, true)) (hd' : One (s (d, true))),
        P.flipPoint (pt ⟨_, hd⟩) = pt ⟨_, hd'⟩ := fun d hd hd' =>
      (h.flipPoint_headPoint (hhead hd)).trans
        (tailPoint_congr (flip_next_inv_flip d.1) _ _)
    obtain ⟨d, _ | _⟩ := x
    · have := key ⟨C.next⁻¹ d, (h.next_mem _).1 (by simp)⟩ ((hone_s (d, false)).2 hx)
        ((hone_s _).2 ((hone_s (d, false)).2 hx))
      exact Setoid.symm' _ ((this.trans (hptc (s (s (d, false))) _
        ((hone_s _).2 ((hone_s (d, false)).2 hx)) hx (hss (d, false)))) ▸
        circleSetoid_left P.flipPoint P.gluePoint _)
    · exact key d hx ((hone_s _).2 hx) ▸ circleSetoid_left P.flipPoint P.gluePoint _
  have hψc : ∀ x, ψ x = ψ (c x) := by
    intro x
    by_cases hg : Bd x ∧ C.kind (C.flip x.1.1) = .glued
    swap
    · by_cases hx : Bd x
      · rw [show c x = x from h.dualAcross_eq_self hx fun e => hg ⟨hx, e⟩]
      · simp only [ψ, dif_neg fun e : One x => hx e.1, dif_neg fun e : One (c x) =>
          hx ((hone_c x).1 e).1]
    by_cases hx : One x
    swap
    · simp only [ψ, dif_neg hx, dif_neg (mt (hone_c x).1 hx)]
    simp only [ψ, dif_pos hx, dif_pos ((hone_c x).2 hx)]
    refine congrArg some (Quotient.sound ?_)
    have key : ∀ (d : {d // d ∈ L}), C.kind (C.flip d.1) = .glued →
        ∀ (hd : One (d, true)) (hd' : One (c (d, true))),
          P.gluePoint (pt ⟨_, hd⟩) = pt ⟨_, hd'⟩ := fun d hd₀ hd hd' => by
      have hek : C.kind (C.next⁻¹ (C.flip d.1)) = .glued := by rw [hkn']; exact hd₀
      refine (reversePoint_headPoint C.glue C.glue_glue P.count_glue ((C.glue_ne_iff _).2 hek)
        (hhead hd) ((h.isTailMark_glue hek).2 (hhead hd))).trans ?_
      have e' : c (d, true) = _ := h.dualAcross_of_glued hd.1 hd₀
      rw [show (⟨_, hd'⟩ : {x // One x}) = ⟨_, e' ▸ hd'⟩ from Subtype.ext e']
      refine tailPoint_congr ?_ _ _
      rw [C.flip_flip]
      rw [← hnn (C.glue (C.next⁻¹ (C.flip d.1))), next_inv_glue hek, hnn]
    obtain ⟨d, _ | _⟩ := x
    · have hy := h.dualAcross_of_glued (x := (d, false)) hg.1 hg.2
      let d' : {d // d ∈ L} := (c (d, false)).1
      have hyd : c (d, false) = (d', true) :=
        Prod.ext rfl (by rw [show c (d, false) = _ from hy]; rfl)
      have hd'g : C.kind (C.flip d'.1) = .glued := by
        show C.kind (C.flip (c (d, false)).1.1) = _
        rw [show c (d, false) = _ from hy]
        simp only [C.flip_flip, C.kind_glue]
        exact hg.2
      have h1 : One (d', true) := hyd ▸ (hone_c (d, false)).2 hx
      have hback : c (d', true) = (d, false) := by rw [← hyd, hcc]
      have := key d' hd'g h1 (hback ▸ hx)
      rw [show (⟨c (d', true), hback ▸ hx⟩ : {x // One x}) = ⟨(d, false), hx⟩ from
          Subtype.ext hback,
        show (⟨(d', true), h1⟩ : {x // One x}) = ⟨c (d, false), (hone_c (d, false)).2 hx⟩ from
          Subtype.ext hyd.symm] at this
      exact Setoid.symm' _ (this ▸ circleSetoid_right P.flipPoint P.gluePoint _)
    · exact key d hg.2 hx ((hone_c _).2 hx) ▸ circleSetoid_right P.flipPoint P.gluePoint _
  -- corners with two regions
  let a : {d // d ∈ L} × Bool → {d // d ∈ L} × Bool := fun x => s (c (s x))
  have haa : ∀ x, a (a x) = x := fun x => by simp only [a, hss, hcc]
  let Two : {d // d ∈ L} × Bool → Prop := fun x => Bd x ∧ ¬ One x
  have htwo : ∀ x, Two x ↔ Bd x ∧ ¬ Bd (s x) := fun x =>
    ⟨fun hx => ⟨hx.1, fun hs => hx.2 ⟨hx.1, hs⟩⟩, fun hx => ⟨hx.1, fun ho => hx.2 ho.2⟩⟩
  have htwo_a : ∀ x, Two x → Two (a x) := fun x hx => by
    have hi := hinner _ ((htwo x).1 hx).2
    exact (htwo _).2 ⟨hfree' _ hi, by simpa only [a, hss] using hi⟩
  have htwo_c : ∀ x, Two x → Two (c x) := fun x hx =>
    ⟨hbd x hx.1, fun ho => hx.2 ((hone_c x).1 ho)⟩
  have hcomm_true : ∀ d, Two (d, true) → a (c (d, true)) = c (a (d, true)) := by
    intro d hx
    have hn := not_not.1 ((htwo _).1 hx).2
    have hax : a (d, true) = (⟨C.flip (C.next⁻¹ (C.flip d.1)), by
        rw [flip_next_inv_flip]; exact (h.next_mem _).2 hn⟩, false) := by
      simp only [a, s, c, dualSide_true]
      rw [h.dualAcross_of_mem (x := (⟨C.next d.1, _⟩, false)) hn]
      exact Prod.ext (Subtype.ext (flip_next_inv_flip d.1).symm) rfl
    have hek := hkn' (C.flip d.1)
    by_cases hg : C.kind (C.flip d.1) = .glued
    swap
    · rw [show c (d, true) = _ from h.dualAcross_eq_self hx.1 hg]
      refine (h.dualAcross_eq_self (htwo_a _ hx).1 ?_).symm
      rw [hax, C.flip_flip, hek]
      exact hg
    have hcx := h.dualAcross_of_glued (x := (d, true)) hx.1 hg
    have hi := not_not.1 ((htwo _).1 (htwo_c _ hx)).2
    have he' : C.flip (C.flip (C.next⁻¹ (C.flip d.1))) ∉ L := by
      rw [C.flip_flip]
      exact h.next_inv_notMem hx.1
    rw [show c (a (d, true)) = _ from (congrArg c hax).trans
      (h.dualAcross_of_glued (x := (_, false)) he' (by rw [C.flip_flip, hek]; exact hg))]
    simp only [c, hcx, Bool.not_true] at hi ⊢
    simp only [s, dualSide_false] at hi
    simp only [a, s, c, dualSide_false]
    rw [h.dualAcross_of_mem (x := (⟨C.next⁻¹ _, _⟩, true)) hi]
    refine Prod.ext (Subtype.ext ?_) rfl
    simp only [Bool.not_true, dualSide_false, C.flip_flip]
    refine C.flip.injective ?_
    rw [flip_next_inv_flip, hnn, C.flip_flip, C.flip_flip]
    rw [← hnn (C.glue (C.next⁻¹ (C.flip d.1))), next_inv_glue (hek.trans hg), hnn]
  have hcomm : ∀ x, Two x → a (c x) = c (a x) := by
    rintro ⟨d, _ | _⟩ hx
    swap
    · exact hcomm_true d hx
    have hb : (a (d, false)).2 = true := by
      simp only [a, s, c, dualSide_snd, h.dualAcross_of_mem (not_not.1 ((htwo _).1 hx).2)]
      rfl
    have hy : a (d, false) = ((a (d, false)).1, true) := Prod.ext rfl hb
    have e := hcomm_true _ (hy ▸ htwo_a _ hx)
    rw [← hy, haa] at e
    rw [← e, haa]
  -- a class holds at most four of their flags
  have hclass : ∀ x, Two x → ∀ y, circleSetoid s c x y → Bd y →
      y = x ∨ y = a x ∨ y = c x ∨ y = c (a x) := by
    intro x hx
    let rep : {d // d ∈ L} × Bool → {d // d ∈ L} × Bool := fun y => if Bd y then y else s y
    let S : {d // d ∈ L} × Bool → Prop := fun u => u = x ∨ u = a x ∨ u = c x ∨ u = c (a x)
    let T : {d // d ∈ L} × Bool → Prop := fun y => ¬ One y ∧ S (rep y)
    have hSa : ∀ u, S u → S (a u) := by
      rintro u (rfl | rfl | rfl | rfl)
      exacts [.inr (.inl rfl), .inl (haa _), .inr (.inr (.inr (hcomm _ hx))),
        .inr (.inr (.inl (by rw [← hcomm _ hx, haa])))]
    have hSc : ∀ u, S u → S (c u) := by
      rintro u (rfl | rfl | rfl | rfl)
      exacts [.inr (.inr (.inl rfl)), .inr (.inr (.inr rfl)), .inl (hcc _),
        .inr (.inl (hcc _))]
    have hTs : ∀ y, T y → T (s y) := by
      rintro y ⟨hy, hS⟩
      refine ⟨mt (hone_s y).1 hy, ?_⟩
      by_cases hb : Bd y
      · have hsb : ¬ Bd (s y) := fun e => hy ⟨hb, e⟩
        simpa only [rep, if_pos hb, if_neg hsb, hss] using hS
      · simpa only [rep, if_neg hb, if_pos (hfree' y hb)] using hS
    have hTc : ∀ y, T y → T (c y) := by
      rintro y ⟨hy, hS⟩
      refine ⟨mt (hone_c y).1 hy, ?_⟩
      by_cases hb : Bd y
      · simp only [rep, if_pos hb] at hS
        simpa only [rep, if_pos (hbd y hb)] using hSc _ hS
      · simp only [rep, if_neg hb] at hS
        simpa only [rep, if_neg (hinner y hb), a, hss] using hSa _ hS
    intro y hxy hy
    have hT : T y := by
      have e : T x = T y := (circleSetoid_le (r := Setoid.ker T)
        (fun z => propext ⟨hTs z, fun e => hss z ▸ hTs _ e⟩)
        fun z => propext ⟨hTc z, fun e => hcc z ▸ hTc _ e⟩) hxy
      exact e ▸ ⟨hx.2, by simp only [rep, if_pos hx.1]; exact Or.inl rfl⟩
    simpa only [rep, if_pos hy] using hT.2
  -- the weights of the flags
  let w : {d // d ∈ L} × Bool → ℕ := fun x => 1 + if c x = x then 1 else 0
  let Q := Quotient (circleSetoid s c)
  have : Fintype Q := Fintype.ofFinite Q
  let OneQ : Q → Prop := fun q => ∃ x, One x ∧ Quotient.mk _ x = q
  have hψle : circleSetoid s c ≤ Setoid.ker ψ := circleSetoid_le hψs hψc
  have honeQ : ∀ x, OneQ (Quotient.mk _ x) → One x := by
    rintro x ⟨y, hy, e⟩
    by_contra hx
    have := hψle (Quotient.exact e)
    simp [Setoid.ker_def, ψ, hy, hx] at this
  have hpoints : numCircles P.flipPoint P.gluePoint ≤ (Finset.univ.filter OneQ).card := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    choose inv hinv using hpt.2
    refine Nat.card_le_card_of_injective (fun v : Quotient (circleSetoid P.flipPoint P.gluePoint) =>
      (⟨Quotient.mk _ (inv v.out).1, (inv v.out).1, (inv v.out).2, rfl⟩ : {q : Q // OneQ q}))
      fun u v e => ?_
    have := hψle (Quotient.exact (congrArg Subtype.val e))
    simpa [Setoid.ker_def, ψ, (inv u.out).2, (inv v.out).2, hinv, Quotient.out_eq] using this
  have hfour : ∑ x with Two x, w x ≤ 4 * (Finset.univ.filter fun q => ¬ OneQ q).card := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.filter fun q => ¬ OneQ q)
      (g := fun x => (Quotient.mk (circleSetoid s c) x : Q)) fun x hx => Finset.mem_filter.2
        ⟨Finset.mem_univ _, fun e => ((Finset.mem_filter.1 hx).2).2 (honeQ x e)⟩,
      mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun q _ => ?_
    set F := (Finset.univ.filter Two).filter fun x => (Quotient.mk _ x : Q) = q
    rcases F.eq_empty_or_nonempty with hF | ⟨x, hx⟩
    · rw [hF]
      exact Nat.zero_le _
    obtain ⟨hx₁, hxq⟩ := Finset.mem_filter.1 hx
    have hx₂ := (Finset.mem_filter.1 hx₁).2
    have hsub : F ⊆ {x, a x, c x, c (a x)} := fun y hy => by
      obtain ⟨hy₁, hyq⟩ := Finset.mem_filter.1 hy
      simpa using hclass x hx₂ y (Quotient.exact (hxq.trans hyq.symm)) (Finset.mem_filter.1 hy₁).2.1
    refine (Finset.sum_le_sum_of_subset hsub).trans ?_
    by_cases hfix : c x = x
    · have hfa : c (a x) = a x := by rw [← hcomm x hx₂, hfix]
      calc ∑ y ∈ ({x, a x, c x, c (a x)} : Finset _), w y ≤ ∑ y ∈ ({x, a x} : Finset _), w y :=
            Finset.sum_le_sum_of_subset (by rw [hfix, hfa]; intro y; simp)
        _ ≤ ({x, a x} : Finset _).card • 2 := Finset.sum_le_card_nsmul _ _ _ fun y _ => by
            simp only [w]; split <;> omega
        _ ≤ 4 := by
            have := Finset.card_le_two (a := x) (b := a x)
            rw [smul_eq_mul]
            omega
    · have hne : ∀ y ∈ ({x, a x, c x, c (a x)} : Finset _), w y ≤ 1 := fun y hy => by
        suffices c y ≠ y by simp [w, this]
        have hna : c (a x) ≠ a x := fun e => hfix (by
          have := congrArg a e
          rwa [← hcomm x hx₂, haa, haa] at this)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        exacts [hfix, hna, fun e => hfix (c.injective e), fun e => hna (c.injective e)]
      refine (Finset.sum_le_card_nsmul _ _ 1 hne).trans ?_
      rw [smul_eq_mul, mul_one]
      exact Finset.card_le_four
  have hinnerCount : ∑ x with ¬ Bd x, w x = 2 * C.innerEdgeEnds L := by
    rw [Finset.sum_congr rfl fun x hx => show w x = 1 from by
      have : c x ≠ x := fun e =>
        (Finset.mem_filter.1 hx).2 ((h.dualAcross_eq_self_iff x).1 e).1
      simp [w, this], Finset.sum_const, smul_eq_mul, mul_one, innerEdgeEnds]
    rw [show (Finset.univ.filter fun x => ¬ Bd x) =
        ((Finset.univ : Finset {d // d ∈ L}).filter fun d => C.flip d.1 ∈ L) ×ˢ Finset.univ from by
      ext x; simp [Bd], Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
    congr 1
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    congr 1
    ext d
    simp [and_comm]
  have honeCount : ∑ x with One x, w x =
      ∑ d, P.count d + ∑ d with C.kind d ≠ .glued, P.count d := by
    rw [Finset.sum_subtype (p := One) (F := inferInstance) _ (fun x => by simp) w]
    rw [show ∑ x : {x // One x}, w x.1 =
        ∑ p : Point P.count, (1 + if C.kind p.1 ≠ .glued then 1 else 0) from
      Fintype.sum_bijective pt hpt _ _ fun x => by
        have : c x.1 = x.1 ↔ C.kind (pt x).1 ≠ .glued := by
          rw [hpk, h.dualAcross_eq_self_iff]
          exact and_iff_right x.2.1
        simp only [w, this]]
    rw [Finset.sum_add_distrib, Fintype.sum_sigma, Fintype.sum_sigma]
    refine congrArg₂ (· + ·) (by simp) ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hk : C.kind d = .glued <;> simp [hk]
  have hsplit : ∑ x, w x =
      ∑ x with One x, w x + ∑ x with Two x, w x + ∑ x with ¬ Bd x, w x := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ Bd w,
      ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter Bd) One w, Finset.filter_filter,
      Finset.filter_filter]
    congr 2
    refine Finset.sum_congr (Finset.filter_congr fun x _ => ?_) fun _ _ => rfl
    exact ⟨fun e => e.2, fun e => ⟨e.1, e⟩⟩
  have hV : (Finset.univ.filter OneQ).card + (Finset.univ.filter fun q => ¬ OneQ q).card =
      numCircles s c := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, ← Nat.card_eq_fintype_card]
    rfl
  have hE := h.four_mul_numCircles_dualEnd_dualAcross
  change 4 * numCircles (dualEnd L) c = ∑ x, w x at hE
  have hF := h.numCircles_dualEnd_dualSide
  have hVs := P.numCircles_flipPoint_gluePoint
  have hcr : 0 ≤ (P.crossings : ℤ) := Int.natCast_nonneg _
  rw [pushoffKey, linKey]
  unfold FlagSurface.eulerChar
  have h₁ := congrArg (Nat.cast : ℕ → ℤ) hVs
  have h₂ := congrArg (Nat.cast : ℕ → ℤ) (hE.trans (hsplit.trans
    (congrArg₂ (fun u v => u + ∑ x with Two x, w x + v) honeCount hinnerCount)))
  push_cast at h₁ h₂
  have h₃ : ((Finset.univ.filter OneQ).card : ℤ) + (Finset.univ.filter fun q => ¬ OneQ q).card =
      numCircles s c := by exact_mod_cast hV
  have h₄ : (numCircles P.flipPoint P.gluePoint : ℤ) ≤ (Finset.univ.filter OneQ).card := by
    exact_mod_cast hpoints
  have h₅ : ((∑ x with Two x, w x : ℕ) : ℤ) ≤ 4 * (Finset.univ.filter fun q => ¬ OneQ q).card := by
    exact_mod_cast hfour
  push_cast at h₅
  change _ ≤ 4 * ((numCircles s c : ℤ) - numCircles (dualEnd L) c + numCircles (dualEnd L) s)
  rw [hF]
  linarith

end IsPushable

end NormalSurfaces.Knottedness.PatternedComplex
