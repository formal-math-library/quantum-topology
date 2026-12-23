import Canon.Lemmas.WFoam.ArrowFlow

/-!
# Flows on foam skeleta: orientation switch, wenjugation and deletion

The subspace `ArrowFlow.Nc K` of the formal combinations of arrow diagrams on which all
weights vanish is preserved by the orientation switch of an edge (`ArrowFlow.switch_mem`),
by wenjugation (`ArrowFlow.wenjugate_mem`) and by the deletion of a long strand
(`ArrowFlow.delete_mem`), each taken on valid diagrams. In each case the weight of the
terms of the operation on a diagram is, up to the sign of the operation, a weight of the
diagram for another pair of functions, which depends only on the class of the diagram.
-/

namespace WFoamB

open Diagram

namespace ArrowFlow

variable {K : Type*} [Field K]

/-! ### The orientation switch -/

section Switch

/-- Reversing a strand does not change its sign. -/
theorem chi_rev (vs : List Bool) (s : Strand) :
    chi K vs (s.2.2, s.2.1.reverse, s.1) = chi K vs s := by
  unfold chi
  rw [wenCount_reverse]
  ring

/-- The pair of functions with the opposite values at the two ends of a strand. -/
def swPb (θ : End → K × K) (a b : End) : End → K × K :=
  fun e => if e = a ∨ e = b then -θ e else θ e

/-- `θ` is a flow along the strands with the strand `s` reversed if and only if the pair of
functions with opposite values at the two ends of `s` is a flow along the original strands. -/
theorem sflow_switch (θ : End → K × K) (vs : List Bool) {s : Strand} {R : List Strand}
    (hR : ∀ t ∈ R, t.1 ≠ s.1 ∧ t.1 ≠ s.2.2 ∧ t.2.2 ≠ s.1 ∧ t.2.2 ≠ s.2.2) :
    SFlow (swPb θ s.1 s.2.2) vs (s :: R) ↔ SFlow θ vs ((s.2.2, s.2.1.reverse, s.1) :: R) := by
  have ha : swPb θ s.1 s.2.2 s.1 = -θ s.1 := if_pos (Or.inl rfl)
  have hb : swPb θ s.1 s.2.2 s.2.2 = -θ s.2.2 := if_pos (Or.inr rfl)
  have hr : SFlow (swPb θ s.1 s.2.2) vs R ↔ SFlow θ vs R :=
    sflow_congr fun t ht => ⟨if_neg (fun h => h.elim (hR t ht).1 (hR t ht).2.1),
      if_neg (fun h => h.elim (hR t ht).2.2.1 (hR t ht).2.2.2)⟩
  rw [sflow_cons, sflow_cons, hr, ha, hb, chi_rev]
  have hc := chi_mul_self (K := K) vs s
  refine and_congr_left fun _ => ?_
  simp only [Prod.fst_neg, Prod.snd_neg, neg_inj]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2.symm⟩
    have h1' : (θ s.2.2).1 = chi K vs s * (θ s.1).1 := by linear_combination -h1
    rw [h1']
    linear_combination (-(θ s.1).1) * hc
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2.symm⟩
    rw [h1]
    linear_combination ((θ s.2.2).1) * hc

/-- The weight of the strands for the pair of functions with opposite values at the ends of `s` is
the weight of the strands with `s` reversed, times `-1` for every mark of `s` that is not a wen.
-/
theorem swt_switch (θ : End → K × K) (vs : List Bool) {s : Strand} {R : List Strand}
    (hR : ∀ t ∈ R, t.1 ≠ s.1 ∧ t.1 ≠ s.2.2 ∧ t.2.2 ≠ s.1 ∧ t.2.2 ≠ s.2.2)
    (hf : SFlow θ vs ((s.2.2, s.2.1.reverse, s.1) :: R)) :
    SWt (swPb θ s.1 s.2.2) vs (s :: R) =
      (-1) ^ (s.2.1.length - wenCount s.2.1) * SWt θ vs ((s.2.2, s.2.1.reverse, s.1) :: R) := by
  have ha : swPb θ s.1 s.2.2 s.1 = -θ s.1 := if_pos (Or.inl rfl)
  have hr : SWt (swPb θ s.1 s.2.2) vs R = SWt θ vs R :=
    swt_congr fun t ht => if_neg (fun h => h.elim (hR t ht).1 (hR t ht).2.1)
  obtain ⟨⟨h1, h2⟩, -⟩ := sflow_cons.1 hf
  rw [chi_rev] at h1
  rw [swt_cons, swt_cons, hr, ha]
  simp only [Prod.fst_neg, Prod.snd_neg, neg_mul, wordWt_neg_neg]
  have hrev := wordWt_reverse ((θ s.2.2).1 * tau K vs s.2.2) (θ s.2.2).2 s.2.1.reverse
  rw [List.reverse_reverse, wenCount_reverse] at hrev
  have hΦ : (θ s.1).1 * tau K vs s.1 =
      (-1) ^ wenCount s.2.1 * ((θ s.2.2).1 * tau K vs s.2.2) := by
    change (θ s.1).1 = chi K vs s * (θ s.2.2).1 at h1
    rw [h1]
    unfold chi
    have := tau_mul_self (K := K) vs s.1
    linear_combination ((-1) ^ wenCount s.2.1 * tau K vs s.2.2 * (θ s.2.2).1) * this
  change (θ s.1).2 = (θ s.2.2).2 at h2
  rw [hΦ, h2, hrev]
  ring

/-- The law of Kirchhoff for the strands with `s` reversed is the law of Kirchhoff for the
original strands and the pair of functions with opposite values at the two ends of `s`. -/
theorem kirAt_switch (θ : End → K × K) {s : Strand} {R : List Strand} (hne : s.1 ≠ s.2.2)
    (hR : ∀ t ∈ R, t.1 ≠ s.1 ∧ t.1 ≠ s.2.2 ∧ t.2.2 ≠ s.1 ∧ t.2.2 ≠ s.2.2) (v : ℕ) :
    KirAt (swPb θ s.1 s.2.2) (s :: R) v ↔ KirAt θ ((s.2.2, s.2.1.reverse, s.1) :: R) v := by
  refine kirAt_congr' fun l => ?_
  simp only [List.map_cons, List.mem_cons]
  have hnR1 : s.1 ∉ R.map (fun t => t.2.2) := by
    intro h
    obtain ⟨t, ht, he⟩ := List.mem_map.1 h
    exact (hR t ht).2.2.1 he
  have hnR2 : s.2.2 ∉ R.map (fun t => t.2.2) := by
    intro h
    obtain ⟨t, ht, he⟩ := List.mem_map.1 h
    exact (hR t ht).2.2.2 he
  by_cases h1 : End.leg v l = s.1
  · rw [h1]
    have ha : swPb θ s.1 s.2.2 s.1 = -θ s.1 := if_pos (Or.inl rfl)
    rw [if_neg (fun h => h.elim hne hnR1), if_pos (Or.inl rfl), ha]
    simp
  · by_cases h2 : End.leg v l = s.2.2
    · rw [h2]
      have hb : swPb θ s.1 s.2.2 s.2.2 = -θ s.2.2 := if_pos (Or.inr rfl)
      rw [if_pos (Or.inl rfl), if_neg (fun h => h.elim (fun h' => hne h'.symm) hnR2), hb]
      simp
    · have hc : swPb θ s.1 s.2.2 (End.leg v l) = θ (End.leg v l) :=
        if_neg (fun h => h.elim h1 h2)
      rw [hc]
      simp only [h1, h2, false_or]

/-- The condition at the caps is the same for the pair of functions with opposite values at
two ends. -/
theorem capL_swPb (θ : End → K × K) (a b : End) (n : ℕ) : CapL (swPb θ a b) n ↔ CapL θ n := by
  unfold CapL
  refine forall₂_congr fun c _ => ?_
  unfold swPb
  split_ifs
  · rw [Prod.snd_neg, neg_eq_zero]
  · rfl

/-- Switching at an end with no strand does not change the diagram. -/
theorem switch_of_none (ε : End) {d : Diagram Unit} (h : d.strandAt ε = none) :
    d.switch id ε = d := by
  unfold Diagram.switch
  rw [h]

/-- Switching at an end, with the identity on the labels of the chords, reverses the strand at
that end. -/
theorem switch_of_some (ε : End) {d : Diagram Unit} {s : Strand} (h : d.strandAt ε = some s) :
    d.switch id ε = (d.setStrands
      (d.strands.map fun t => if t = s then (s.2.2, s.2.1.reverse, s.1) else t)).setChords
      (d.chords.zipIdx.map fun a =>
        if Mark.over a.2 ∈ s.2.1 ↔ Mark.under a.2 ∈ s.2.1 then a.1 else id a.1) := by
  unfold Diagram.switch
  rw [h]

/-- The strands of a valid diagram with one strand reversed are, up to order, the reversed strand
and the other strands. -/
theorem switch_perm {d : Diagram Unit} (hd : d.Valid) {s : Strand} (hs : s ∈ d.strands) :
    (d.strands.map fun t => if t = s then (s.2.2, s.2.1.reverse, s.1) else t).Perm
      ((s.2.2, s.2.1.reverse, s.1) :: d.strands.erase s) := by
  have h1 := (List.perm_cons_erase hs).map
    (fun t => if t = s then (s.2.2, s.2.1.reverse, s.1) else t)
  rw [List.map_cons, if_pos rfl] at h1
  have h2 : (d.strands.erase s).map (fun t => if t = s then (s.2.2, s.2.1.reverse, s.1) else t) =
      d.strands.erase s := by
    conv_rhs => rw [← List.map_id (d.strands.erase s)]
    refine List.map_congr_left fun t ht => ?_
    rw [if_neg ((List.Nodup.mem_erase_iff (nodup_strands_of_valid hd)).1 ht).1]
    rfl
  rwa [h2] at h1

open Classical in
/-- The orientation switch of a valid diagram at a strand `s`: the weights of the switched
diagram are, up to the sign of the switch, weights of the diagram, and its class is given by
the class of the diagram. -/
theorem switch_spec (ε : End) {d : Diagram Unit} (hd : d.Valid) {s : Strand}
    (hs : d.strandAt ε = some s) :
    (∀ θ : End → K × K, Vc (swPb θ s.1 s.2.2) d =
      (-1) ^ (s.2.1.length - wenCount s.2.1) * Vc θ (d.switch id ε)) ∧
    cls K (d.switch id ε) = (d.ends, d.vertices.length, d.caps,
      (s.2.2, chi K d.vertices s, s.1) ::ₘ
        ((d.strands.map (key K d.vertices) : List _) : Multiset (End × K × End)).erase
          (key K d.vertices s)) := by
  have hsm := (strandAt_some hs).1
  obtain ⟨hne, hR⟩ := ends_erase_of_valid hd hsm
  have hp := switch_perm hd hsm
  have hp0 := List.perm_cons_erase hsm
  have hv : (d.switch id ε).Valid := (valid_switch id ε d).2 hd
  rw [switch_of_some ε hs] at hv ⊢
  constructor
  · intro θ
    refine Vc_congr_mul _ (iff_of_true hd hv) (capL_swPb θ s.1 s.2.2 d.caps) Iff.rfl ?_ ?_ ?_
    · change KirL _ _ d.strands ↔ KirL θ _ (List.map _ d.strands)
      rw [KirL.perm hp0, KirL.perm hp]
      exact forall₂_congr fun v _ => kirAt_switch θ hne hR v
    · change SFlow _ _ d.strands ↔ SFlow θ _ (List.map _ d.strands)
      rw [SFlow.perm hp0, SFlow.perm hp]
      exact sflow_switch θ d.vertices hR
    · intro _ hf
      change SWt _ _ d.strands = _ * SWt θ _ (List.map _ d.strands)
      rw [SWt.perm _ _ hp0, SWt.perm _ _ hp]
      exact swt_switch θ d.vertices hR ((SFlow.perm hp).1 hf)
  · refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
    change ((List.map (key K d.vertices) (List.map _ d.strands) : List _) :
      Multiset (End × K × End)) = _
    rw [← keys_erase hsm, Multiset.cons_coe, Multiset.coe_eq_coe]
    have := hp.map (key K d.vertices)
    rw [List.map_cons] at this
    have hk : key K d.vertices (s.2.2, s.2.1.reverse, s.1) =
        (s.2.2, chi K d.vertices s, s.1) := by
      unfold key
      rw [chi_rev]
    rwa [hk] at this


open Classical in
/-- The orientation switch preserves `N`. -/
theorem switch_mem (ε : End) {x : Diagram Unit →₀ K} (hx : x ∈ Nc K) :
    termLin K (fun d => if d.Valid then ArrowOp.switch ε d else []) x ∈ Nc K := by
  refine transfer_terms (termLin K _) (fun d => if d.Valid then ArrowOp.switch ε d else [])
    (fun d => termLin_single _ d) (fun d hd => if_neg hd) (fun _ => False)
    (fun d => cls K (d.switch id ε))
    (fun θ d => match (d.strandAt ε).map (key K d.vertices) with
      | some k => swPb θ k.1 k.2.2
      | none => θ) ?_ ?_ ?_ ?_ hx
  · intro d hd _ t ht
    rw [if_pos hd] at ht
    unfold ArrowOp.switch at ht
    cases hs : d.strandAt ε with
    | none =>
      rw [hs] at ht
      simp only [List.mem_singleton] at ht
      rw [ht, switch_of_none ε hs]
    | some s =>
      rw [hs] at ht
      simp only [List.mem_singleton] at ht
      rw [ht]
  · intro θ d hd _
    rw [if_pos hd]
    unfold ArrowOp.switch
    cases hs : d.strandAt ε with
    | none =>
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one, one_mul,
        add_zero, Option.map_none]
    | some s =>
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Option.map_some]
      rw [show (key K d.vertices s).1 = s.1 from rfl,
        show (key K d.vertices s).2.2 = s.2.2 from rfl,
        (switch_spec ε hd hs).1 θ]
      push_cast
      rfl
  · intro θ d hd hz
    exact hz.elim
  · intro d d' hd hd' hc
    refine ⟨Iff.rfl, fun _ => ⟨?_, fun θ => ?_⟩⟩
    · have hk := strandAt_key_congr hd hd' hc ε
      cases hs : d.strandAt ε with
      | none =>
        rw [hs] at hk
        cases hs' : d'.strandAt ε with
        | none =>
          rw [switch_of_none ε hs, switch_of_none ε hs']
          exact hc
        | some s' =>
          rw [hs'] at hk
          cases hk
      | some s =>
        rw [hs] at hk
        cases hs' : d'.strandAt ε with
        | none =>
          rw [hs'] at hk
          cases hk
        | some s' =>
          rw [hs'] at hk
          have hk' : key K d.vertices s = key K d'.vertices s' := Option.some.inj hk
          have e1 : s.1 = s'.1 := congrArg (fun k => k.1) hk'
          have e2 : chi K d.vertices s = chi K d'.vertices s' := congrArg (fun k => k.2.1) hk'
          have e3 : s.2.2 = s'.2.2 := congrArg (fun k => k.2.2) hk'
          rw [(switch_spec ε hd hs).2, (switch_spec ε hd' hs').2, ends_congr hc, nv_congr hc,
            caps_congr hc, keys_congr hc, e1, e2, e3, hk']
    · rw [strandAt_key_congr hd hd' hc ε]

end Switch

/-! ### Wenjugation -/

section Wenjugate

/-- The sign `-1` at the legs of the vertices, `1` at the other ends. -/
def legSgn (K : Type*) [Field K] : End → K
  | End.leg _ _ => -1
  | _ => 1

/-- The sign of the legs squares to `1`. -/
theorem legSgn_mul_self (e : End) : legSgn K e * legSgn K e = 1 := by
  rcases e with i | ⟨v, l⟩ | c
  · simp [legSgn]
  · change (-1 : K) * (-1) = 1
    ring
  · simp [legSgn]

/-- The pair of functions that induces `θ` after wenjugation: the first component changes
sign at the ends that are no legs of vertices. -/
def wjPb (θ : End → K × K) : End → K × K :=
  fun e => (-legSgn K e * (θ e).1, (θ e).2)

/-- The key of a strand after wenjugation. -/
def wjKey (k : End × K × End) : End × K × End :=
  (k.1, legSgn K k.1 * legSgn K k.2.2 * k.2.1, k.2.2)

/-- Exchanging the two types of vertices changes the sign at the legs of the vertices and at no
other end. -/
theorem tau_map_not (vs : List Bool) {e : End} (h : ∀ v l, e = End.leg v l → v < vs.length) :
    tau K (vs.map not) e = legSgn K e * tau K vs e := by
  rcases e with i | ⟨v, l⟩ | c
  · change (1 : K) = 1 * 1
    rw [one_mul]
  · have hv := h v l rfl
    change (if (vs.map not).getD v true then (1 : K) else -1) =
      -1 * (if vs.getD v true then (1 : K) else -1)
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hv), List.getD_eq_getElem _ _ hv,
      List.getElem_map]
    cases vs[v] <;> simp
  · change (1 : K) = 1 * 1
    rw [one_mul]

/-- Exchanging the two types of vertices multiplies the sign of a strand by the signs of the legs
at its two ends. -/
theorem chi_map_not (vs : List Bool) {s : Strand}
    (h1 : ∀ v l, s.1 = End.leg v l → v < vs.length)
    (h2 : ∀ v l, s.2.2 = End.leg v l → v < vs.length) :
    chi K (vs.map not) s = legSgn K s.1 * legSgn K s.2.2 * chi K vs s := by
  unfold chi
  rw [tau_map_not vs h1, tau_map_not vs h2]
  ring

/-- A product of terms with signs `(-1) ^ f s` is the product of the terms times `-1` to the sum
of the exponents. -/
theorem prod_neg_one_pow {α : Type*} (L : List α) (f : α → ℕ) (g : α → K) :
    (L.map fun s => (-1) ^ f s * g s).prod = (-1) ^ (L.map f).sum * (L.map g).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons, List.map_cons,
      List.prod_cons, pow_add]
    ring

open Classical in
/-- Wenjugation of a valid diagram: the weights of the wenjugated diagram are, up to the sign
of the number of tails, weights of the diagram, and its class is given by the class of the
diagram. -/
theorem wenjugate_spec {d : Diagram Unit} (hd : d.Valid) :
    (∀ θ : End → K × K, Vc (wjPb θ) d =
      (-1) ^ (d.marks.countP ArrowOp.isTail) * Vc θ (d.setVertices (d.vertices.map not))) ∧
    cls K (d.setVertices (d.vertices.map not)) = (d.ends, d.vertices.length, d.caps,
      Multiset.map wjKey
        ((d.strands.map (key K d.vertices) : List _) : Multiset (End × K × End))) := by
  have hv : (d.setVertices (d.vertices.map not)).Valid :=
    (valid_setVertices d _ (List.length_map _)).2 hd
  have hlen : (d.setVertices (d.vertices.map not)).vertices.length = d.vertices.length :=
    List.length_map _
  constructor
  · intro θ
    refine Vc_congr_mul _ (iff_of_true hd hv) Iff.rfl Iff.rfl ?_ ?_ ?_
    · rw [hlen]
      change KirL _ _ d.strands ↔ KirL θ _ d.strands
      refine forall₂_congr fun v _ => kirAt_congr fun l => ⟨Iff.rfl, ?_⟩
      change ((- -1 : K) * (θ (End.leg v l)).1, (θ (End.leg v l)).2) = θ (End.leg v l)
      rw [neg_neg, one_mul]
    · change SFlow _ d.vertices d.strands ↔ SFlow θ (d.vertices.map not) d.strands
      unfold SFlow
      refine forall₂_congr fun s hs => and_congr_left fun _ => ?_
      rw [chi_map_not _ (leg_lt_of_valid hd hs).1 (leg_lt_of_valid hd hs).2]
      change -legSgn K s.2.2 * (θ s.2.2).1 = chi K d.vertices s * (-legSgn K s.1 * (θ s.1).1) ↔ _
      have hb := legSgn_mul_self (K := K) s.2.2
      constructor
      · intro h
        linear_combination (-legSgn K s.2.2) * h - ((θ s.2.2).1) * hb
      · intro h
        rw [h]
        linear_combination (-(legSgn K s.1 * chi K d.vertices s * (θ s.1).1)) * hb
    · intro hl _
      change SWt _ d.vertices d.strands = _ * SWt θ (d.vertices.map not) d.strands
      have hl' : d.loops = [] := hl
      have hm : d.marks.countP ArrowOp.isTail =
          (d.strands.map fun s => s.2.1.countP ArrowOp.isTail).sum := by
        unfold marks words
        rw [hl', List.append_nil, List.countP_flatten, List.map_map]
        rfl
      rw [hm]
      unfold SWt
      rw [← prod_neg_one_pow]
      congr 1
      refine List.map_congr_left fun s hs => ?_
      rw [tau_map_not _ (leg_lt_of_valid hd hs).1, ← wordWt_neg_left]
      congr 1
      change -legSgn K s.1 * (θ s.1).1 * tau K d.vertices s.1 = _
      ring
  · refine Prod.ext rfl (Prod.ext hlen (Prod.ext rfl ?_))
    change ((List.map (key K (d.vertices.map not)) d.strands : List _) :
      Multiset (End × K × End)) = _
    rw [Multiset.map_coe, List.map_map]
    congr 1
    refine List.map_congr_left fun s hs => ?_
    unfold key wjKey
    rw [chi_map_not _ (leg_lt_of_valid hd hs).1 (leg_lt_of_valid hd hs).2]
    rfl

open Classical in
/-- Wenjugation preserves `N`. -/
theorem wenjugate_mem {x : Diagram Unit →₀ K} (hx : x ∈ Nc K) :
    termLin K (fun d => if d.Valid then ArrowOp.wenjugate d else []) x ∈ Nc K := by
  refine transfer_terms (termLin K _) (fun d => if d.Valid then ArrowOp.wenjugate d else [])
    (fun d => termLin_single _ d) (fun d hd => if_neg hd) (fun _ => False)
    (fun d => cls K (d.setVertices (d.vertices.map not))) (fun θ _ => wjPb θ) ?_ ?_ ?_ ?_ hx
  · intro d hd _ t ht
    rw [if_pos hd] at ht
    unfold ArrowOp.wenjugate at ht
    simp only [List.mem_singleton] at ht
    rw [ht]
  · intro θ d hd _
    rw [if_pos hd]
    unfold ArrowOp.wenjugate
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [(wenjugate_spec hd).1 θ]
    push_cast
    rfl
  · intro θ d hd hz
    exact hz.elim
  · intro d d' hd hd' hc
    refine ⟨Iff.rfl, fun _ => ⟨?_, fun θ => rfl⟩⟩
    rw [(wenjugate_spec hd).2, (wenjugate_spec hd').2, ends_congr hc, nv_congr hc, caps_congr hc,
      keys_congr hc]

end Wenjugate


/-! ### The deletion of a long strand -/

section Delete

/-- Compacting the chords of a diagram renames the chords in the words of its strands and of its
closed components. -/
theorem compact_strands {σ : Type} (d : Diagram σ) : ∃ f : ℕ → ℕ,
    (compact d).strands = d.strands.map (fun s => (s.1, s.2.1.map (Mark.map f), s.2.2)) ∧
    (compact d).loops = d.loops.map (fun w => w.map (Mark.map f)) :=
  ⟨shiftDown ((List.range d.chords.length).filter
    (fun c => decide (Mark.over c ∉ d.marks ∧ Mark.under c ∉ d.marks))), rfl, rfl⟩

/-- Removing no chord renames the chords in the words of the strands, and the result has a closed
component if and only if the diagram has one. -/
theorem removeChords_nil_strands (d₀ : Diagram Unit) : ∃ f : ℕ → ℕ,
    (removeChords [] d₀).strands =
      d₀.strands.map (fun s => (s.1, s.2.1.map (Mark.map f), s.2.2)) ∧
    ((removeChords [] d₀).loops = [] ↔ d₀.loops = []) := by
  unfold removeChords
  obtain ⟨f, h1, h2⟩ := compact_strands
    ((d₀.setStrands (d₀.strands.map fun s =>
      (s.1, s.2.1.filter fun x => decide (∀ c ∈ ([] : List ℕ), x.chord ≠ some c), s.2.2))).setLoops
      (d₀.loops.map fun w => w.filter fun x => decide (∀ c ∈ ([] : List ℕ), x.chord ≠ some c)))
  refine ⟨f, ?_, ?_⟩
  · rw [h1]
    change List.map _ (List.map _ d₀.strands) = _
    rw [List.map_map]
    refine List.map_congr_left fun s _ => ?_
    simp
  · rw [h2]
    change List.map _ (List.map _ d₀.loops) = [] ↔ _
    rw [List.map_eq_nil_iff, List.map_eq_nil_iff]

/-- The tangle ends among the ends of the skeleton are tangle ends of the diagram. -/
theorem tangle_lt_of_mem {σ : Type} {d : Diagram σ} {i : ℕ} (h : End.tangle i ∈ d.skeletonEnds) :
    i < d.ends := by
  unfold skeletonEnds at h
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap] at h
  rcases h with (⟨k, hk, he⟩ | ⟨v, _, he⟩) | ⟨c, _, he⟩
  · have : k = i := Sum.inl.inj he
    rwa [this] at hk
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with he | he | he <;> cases he
  · cases he

/-- A word of wens alone has weight `1`. -/
theorem wordWt_wens (Φ Γ : K) {w : List Mark} (h : w.length = wenCount w) :
    wordWt Φ Γ w = 1 := by
  induction w generalizing Φ with
  | nil => rfl
  | cons m t ih =>
    have hle : wenCount t ≤ t.length := List.count_le_length
    rcases mark_cases m with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
    · rw [List.length_cons, wenCount_over] at h
      omega
    · rw [List.length_cons, wenCount_under] at h
      omega
    · rw [List.length_cons, wenCount_wen] at h
      rw [wordWt_wen]
      exact ih _ (by omega)

/-- A word with a head or a tail has weight zero for the values zero. -/
theorem wordWt_zero {w : List Mark} (h : w.length ≠ wenCount w) : wordWt (0 : K) 0 w = 0 := by
  induction w with
  | nil => exact absurd rfl h
  | cons m t ih =>
    rcases mark_cases m with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
    · rw [wordWt_over, zero_mul]
    · rw [wordWt_under, zero_mul]
    · rw [List.length_cons, wenCount_wen] at h
      rw [wordWt_wen, neg_zero]
      exact ih (by omega)

/-- A word of wens alone carries no arrow end. -/
theorem filterMap_chord_of_wens {w : List Mark} (h : w.length = wenCount w) :
    w.filterMap Mark.chord = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro a ha
  have := (List.count_eq_length.1 h.symm) a ha
  rw [← this]
  rfl

/-- Rename the chords in the word of a strand. -/
def wmap (f : ℕ → ℕ) (s : Strand) : Strand := (s.1, s.2.1.map (Mark.map f), s.2.2)

/-- Renaming the chords in the word of a strand does not change its key. -/
theorem key_wmap (vs : List Bool) (f : ℕ → ℕ) (s : Strand) :
    key K vs (wmap f s) = key K vs s := by
  unfold key chi wmap
  rw [wenCount_map]

/-- Renaming the chords in the words of the strands does not change the flows along them. -/
theorem sflow_wmap {θ : End → K × K} {vs : List Bool} (f : ℕ → ℕ) (L : List Strand) :
    SFlow θ vs (L.map (wmap f)) ↔ SFlow θ vs L := by
  unfold SFlow
  rw [List.forall_mem_map]
  refine forall₂_congr fun s _ => ?_
  have : chi K vs (wmap f s) = chi K vs s := congrArg (fun k => k.2.1) (key_wmap vs f s)
  rw [this]
  rfl

/-- Renaming the chords in the words of the strands does not change their weight. -/
theorem swt_wmap (θ : End → K × K) (vs : List Bool) (f : ℕ → ℕ) (L : List Strand) :
    SWt θ vs (L.map (wmap f)) = SWt θ vs L := by
  unfold SWt
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  simp only [Function.comp_apply, wmap, wordWt_map]

/-- Renaming the chords in the words of the strands does not change their stops. -/
theorem stops_wmap (f : ℕ → ℕ) (L : List Strand) :
    (L.map (wmap f)).map (fun s => s.2.2) = L.map (fun s => s.2.2) := by
  rw [List.map_map]
  rfl

variable (ε : End)

/-- The deletion of a long strand between two tangle ends has one term if the strand carries only
wens, and none otherwise. -/
theorem arrowDelete_long {d : Diagram Unit} {i j : ℕ} {w : List Mark}
    (hs : d.strandAt ε = some (End.tangle i, w, End.tangle j)) :
    ArrowOp.delete ε d = if w.length = wenCount w then [(1, d.delete ε)] else [] := by
  unfold ArrowOp.delete
  rw [hs]

/-- Deleting the long strand between the tangle ends `i` and `j` of a valid diagram removes the
strand and its chords and renumbers the remaining tangle ends. -/
theorem delete_long {d : Diagram Unit} (hd : d.Valid) {i j : ℕ} {w : List Mark}
    (hs : d.strandAt ε = some (End.tangle i, w, End.tangle j)) :
    d.delete ε = ((removeChords (w.filterMap Mark.chord)
      (d.setStrands (d.strands.erase (End.tangle i, w, End.tangle j)))).mapEnds
        (cSh i j)).setEnds (d.ends - 2) := by
  have hsm := (strandAt_some hs).1
  have hi : i < d.ends :=
    tangle_lt_of_mem ((hd.1.mem_iff).1 (mem_strandEnds.2 ⟨_, hsm, Or.inl rfl⟩))
  have hj : j < d.ends :=
    tangle_lt_of_mem ((hd.1.mem_iff).1 (mem_strandEnds.2 ⟨_, hsm, Or.inr rfl⟩))
  have hij : i ≠ j := fun h => start_ne_stop_of_valid hd hsm hsm (by rw [h])
  unfold Diagram.delete
  rw [hs]
  simp only [if_pos (And.intro hi (And.intro hj hij))]
  rfl

/-- The pair of functions that induces `θ` after the deletion of the long strand between the
tangle ends `i` and `j`: zero at these two ends. -/
def dlPb (θ : End → K × K) (i j : ℕ) : End → K × K :=
  fun e => if e = End.tangle i ∨ e = End.tangle j then 0 else θ (cSh i j e)

open Classical in
/-- The deletion of a long strand of a valid diagram: when the strand carries no arrow end,
the weights of the result are weights of the diagram and its class is given by the class of
the diagram; when it carries an arrow end, these weights of the diagram vanish. -/
theorem delete_spec {d : Diagram Unit} (hd : d.Valid) {i j : ℕ} {w : List Mark}
    (hs : d.strandAt ε = some (End.tangle i, w, End.tangle j)) :
    (w.length = wenCount w → (∀ θ : End → K × K, Vc (dlPb θ i j) d = Vc θ (d.delete ε)) ∧
      cls K (d.delete ε) = (d.ends - 2, d.vertices.length, d.caps,
        Multiset.map (kmap (cSh i j))
          (((d.strands.map (key K d.vertices) : List _) : Multiset (End × K × End)).erase
            (key K d.vertices (End.tangle i, w, End.tangle j))))) ∧
    (w.length ≠ wenCount w → ∀ θ : End → K × K, Vc (dlPb θ i j) d = 0) := by
  have hsm := (strandAt_some hs).1
  obtain ⟨hne, hR⟩ := ends_erase_of_valid hd hsm
  have hp0 := List.perm_cons_erase hsm
  have h0a : ∀ θ : End → K × K, dlPb θ i j (End.tangle i) = 0 := fun θ => if_pos (Or.inl rfl)
  have h0b : ∀ θ : End → K × K, dlPb θ i j (End.tangle j) = 0 := fun θ => if_pos (Or.inr rfl)
  have hRθ : ∀ θ : End → K × K, ∀ t ∈ d.strands.erase (End.tangle i, w, End.tangle j),
      dlPb θ i j t.1 = (θ ∘ cSh i j) t.1 ∧ dlPb θ i j t.2.2 = (θ ∘ cSh i j) t.2.2 :=
    fun θ t ht => ⟨if_neg (fun h => h.elim (hR t ht).1 (hR t ht).2.1),
      if_neg (fun h => h.elim (hR t ht).2.2.1 (hR t ht).2.2.2)⟩
  have hfl : ∀ θ : End → K × K, SFlow (dlPb θ i j) d.vertices d.strands ↔
      SFlow (θ ∘ cSh i j) d.vertices (d.strands.erase (End.tangle i, w, End.tangle j)) := by
    intro θ
    rw [SFlow.perm hp0, sflow_cons, sflow_congr (hRθ θ)]
    simp only [h0a, h0b, Prod.fst_zero, Prod.snd_zero, mul_zero, true_and]
  constructor
  · intro hb
    have hv : (d.delete ε).Valid := Valid.delete hd ε
    rw [delete_long ε hd hs, filterMap_chord_of_wens hb] at hv ⊢
    obtain ⟨f, hf1, hf2⟩ := removeChords_nil_strands
      (d.setStrands (d.strands.erase (End.tangle i, w, End.tangle j)))
    have hXc : (removeChords [] (d.setStrands (d.strands.erase
        (End.tangle i, w, End.tangle j)))).caps = d.caps := caps_removeChords _ _
    have hXv : (removeChords [] (d.setStrands (d.strands.erase
        (End.tangle i, w, End.tangle j)))).vertices = d.vertices := vertices_removeChords _ _
    have hf2' : (removeChords [] (d.setStrands (d.strands.erase
        (End.tangle i, w, End.tangle j)))).loops = [] ↔ d.loops = [] := hf2
    have hf1' : (removeChords [] (d.setStrands (d.strands.erase
        (End.tangle i, w, End.tangle j)))).strands =
        (d.strands.erase (End.tangle i, w, End.tangle j)).map (wmap f) := hf1
    obtain ⟨X, hX⟩ : ∃ X, removeChords [] (d.setStrands (d.strands.erase
        (End.tangle i, w, End.tangle j))) = X := ⟨_, rfl⟩
    rw [hX] at hv hXc hXv hf2' hf1' ⊢
    have hst : ((X.mapEnds (cSh i j)).setEnds (d.ends - 2)).strands =
        ((d.strands.erase (End.tangle i, w, End.tangle j)).map (wmap f)).map (smap (cSh i j)) := by
      change List.map _ X.strands = _
      rw [hf1']
      rfl
    have hvs : ((X.mapEnds (cSh i j)).setEnds (d.ends - 2)).vertices = d.vertices := hXv
    constructor
    · intro θ
      refine Vc_congr (iff_of_true hd hv) ?_
        (by change d.loops = [] ↔ X.loops = []; exact hf2'.symm) ?_ ?_ ?_
      · change CapL (dlPb θ i j) d.caps ↔ CapL θ X.caps
        rw [hXc]
        exact capL_congr fun c _ =>
          if_neg (fun h => h.elim (fun h' => by cases h') (fun h' => by cases h'))
      · rw [hst, hvs]
        refine forall₂_congr fun v _ => kirAt_congr fun l => ⟨?_, ?_⟩
        · rw [stops_smap]
          unfold cSh
          rw [mem_map_endMap_leg, stops_wmap, (hp0.map _).mem_iff]
          simp only [List.map_cons, List.mem_cons]
          constructor
          · rintro (h | h)
            · cases h
            · exact h
          · exact fun h => Or.inr h
        · exact if_neg (fun h => h.elim (fun h' => by cases h') (fun h' => by cases h'))
      · rw [hst, hvs, hfl, sflow_map (fun s _ => ⟨tau_cSh i j _ _, tau_cSh i j _ _⟩), sflow_wmap]
      · rw [hst, hvs, SWt.perm _ _ hp0, swt_cons, swt_congr (fun t ht => (hRθ θ t ht).1),
          swt_map (fun s _ => tau_cSh i j _ _), swt_wmap, h0a]
        simp only [Prod.fst_zero, Prod.snd_zero, wordWt_wens _ _ hb, one_mul]
    · have he : ((X.mapEnds (cSh i j)).setEnds (d.ends - 2)).ends = d.ends - 2 := rfl
      have hcs : ((X.mapEnds (cSh i j)).setEnds (d.ends - 2)).caps = d.caps := hXc
      unfold cls
      refine Prod.ext he (Prod.ext (congrArg List.length hvs) (Prod.ext hcs ?_))
      dsimp only
      rw [hst, hvs, ← keys_erase hsm, Multiset.map_coe, List.map_map, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun s _ => ?_
      simp only [Function.comp_apply]
      rw [key_smap (tau_cSh i j _ _) (tau_cSh i j _ _), key_wmap]
  · intro hb θ
    unfold Vc
    split_ifs with hc
    · rw [SWt.perm _ _ hp0, swt_cons, h0a]
      simp only [Prod.fst_zero, Prod.snd_zero, zero_mul, wordWt_zero hb]
    · rfl

open Classical in
/-- The class of the terms of the deletion, from the class of the diagram and the key of the
strand at the end. -/
noncomputable def dlCls (c : Cls K) : Option (End × K × End) → Cls K
  | some (End.tangle i, x, End.tangle j) =>
    (c.1 - 2, c.2.1, c.2.2.1,
      Multiset.map (kmap (cSh i j)) (c.2.2.2.erase (End.tangle i, x, End.tangle j)))
  | _ => c

/-- The pair of functions that the deletion pulls `θ` back to, from the key of the strand at
the end. -/
def dlPbOf (θ : End → K × K) : Option (End × K × End) → End → K × K
  | some (End.tangle i, _, End.tangle j) => dlPb θ i j
  | _ => θ

open Classical in
/-- The deletion of a long strand preserves `N`. -/
theorem delete_mem {x : Diagram Unit →₀ K} (hx : x ∈ Nc K) :
    termLin K (fun d => if d.Valid then ArrowOp.delete ε d else []) x ∈ Nc K := by
  refine transfer_terms (termLin K _) (fun d => if d.Valid then ArrowOp.delete ε d else [])
    (fun d => termLin_single _ d) (fun d hd => if_neg hd) (fun _ => False)
    (fun d => dlCls (cls K d) ((d.strandAt ε).map (key K d.vertices)))
    (fun θ d => dlPbOf θ ((d.strandAt ε).map (key K d.vertices))) ?_ ?_ ?_ ?_ hx
  · intro d hd _ t ht
    rw [if_pos hd] at ht
    cases hs : d.strandAt ε with
    | none =>
      unfold ArrowOp.delete at ht
      rw [hs] at ht
      simp only [List.mem_singleton] at ht
      rw [ht]
      rfl
    | some s =>
      obtain ⟨a, w, b⟩ := s
      rcases a with i | a | a
      · rcases b with j | b | b
        · rw [arrowDelete_long ε hs] at ht
          by_cases hb : w.length = wenCount w
          · rw [if_pos hb] at ht
            simp only [List.mem_singleton] at ht
            rw [ht, ((delete_spec (K := K) ε hd hs).1 hb).2]
            rfl
          · rw [if_neg hb] at ht
            cases ht
        · unfold ArrowOp.delete at ht
          rw [hs] at ht
          simp only [List.mem_singleton] at ht
          rw [ht]
          rfl
        · unfold ArrowOp.delete at ht
          rw [hs] at ht
          simp only [List.mem_singleton] at ht
          rw [ht]
          rfl
      · unfold ArrowOp.delete at ht
        rw [hs] at ht
        simp only [List.mem_singleton] at ht
        rw [ht]
        rfl
      · unfold ArrowOp.delete at ht
        rw [hs] at ht
        simp only [List.mem_singleton] at ht
        rw [ht]
        rfl
  · intro θ d hd _
    rw [if_pos hd]
    cases hs : d.strandAt ε with
    | none =>
      unfold ArrowOp.delete
      rw [hs]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one, one_mul,
        add_zero]
      rfl
    | some s =>
      obtain ⟨a, w, b⟩ := s
      rcases a with i | a | a
      · rcases b with j | b | b
        · rw [arrowDelete_long ε hs]
          by_cases hb : w.length = wenCount w
          · rw [if_pos hb]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one,
              one_mul, add_zero]
            exact (((delete_spec ε hd hs).1 hb).1 θ).symm
          · rw [if_neg hb]
            exact ((delete_spec ε hd hs).2 hb θ).symm
        · unfold ArrowOp.delete
          rw [hs]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one,
            one_mul, add_zero]
          rfl
        · unfold ArrowOp.delete
          rw [hs]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one,
            one_mul, add_zero]
          rfl
      · unfold ArrowOp.delete
        rw [hs]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one,
          one_mul, add_zero]
        rfl
      · unfold ArrowOp.delete
        rw [hs]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one,
          one_mul, add_zero]
        rfl
  · intro θ d hd hz
    exact hz.elim
  · intro d d' hd hd' hc
    refine ⟨Iff.rfl, fun _ => ⟨?_, fun θ => ?_⟩⟩
    · rw [strandAt_key_congr hd hd' hc ε, hc]
    · rw [strandAt_key_congr hd hd' hc ε]

end Delete

end ArrowFlow

end WFoamB
