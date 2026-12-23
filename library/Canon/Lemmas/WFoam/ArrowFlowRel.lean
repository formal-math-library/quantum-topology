import Canon.Lemmas.WFoam.ArrowFlowDisc
import Canon.Lemmas.WFoam.ArrowCapWen
import Canon.Lemmas.WFoam.WenParity

/-!
# The weights of arrow diagrams and the relations of arrow diagrams

Every relation of arrow diagrams on foam skeleta is the sum of an element of the subspace
`ArrowFlow.Nc` of the combinations whose part in every class has weight zero for every pair
of functions on the ends, and of an element of the span `ArrowSpace.capWenSpan` of the cap
twists (`ArrowFlow.rel_subset`).

The diagrams of one relation other than CW are of one class, and their weights are compared
strand by strand: equal diagrams and renumbered arrows (`fnc_same`, `fnc_renumber`); an
arrow end moved across a neighbouring arrow end, for TC, RI and 4T (`reattach_pair`); the
wen relations that keep the sign (`swapHead_pair`, `dropWens_pair`, `tv_pair`) and the one
that changes it (`swapTail_pair`); VI, where the three weights are the values of the arrow
end next to the three legs of the vertex, whose signed sum vanishes by the law of Kirchhoff
(`vi_term`, `kir_mWt`, `fnc_vi`); and CP, where the arrow head next to the cap has the value
zero (`Vc_cp`, `fnc_cp`). The relation CW, a wen next to a cap removed, is a cap twist
(`wenMoves_mem`).

Over a field in which `2 ≠ 0`, the subspace `ArrowFlow.Nc K` is moreover stable under
disjoint union, the action of wiring diagrams and the auxiliary operations
(`ArrowFlow.stable_Nc`), and so is the span of the cap twists. Hence their sum contains the
subspace that is divided out in the space of arrow diagrams (`ArrowFlow.ideal_le_sup`).

The weights `ArrowFlow.V`, which vanish on the diagrams with caps, vanish on both summands,
hence on the subspace that is divided out (`ArrowFlow.ideal_le_N`): every such weight,
restricted to a class of diagrams, is a linear functional on the space of arrow diagrams
(`ArrowFlow.exists_weight`). A valid diagram on strands, without wens, has weight `1` for
the pair of constant functions `1` (`ArrowFlow.V_const_one`), so its class is not zero.
-/

namespace WFoamB

open Diagram

namespace ArrowFlow

variable {K : Type*} [Field K]

/-! ### Comparing the weights of two diagrams -/

/-- The ends at which the strands of a list stop, read off what flows see of the strands. -/
theorem stops_eq_keys (vs : List Bool) (L : List Strand) :
    L.map (fun s => s.2.2) = (L.map (key K vs)).map fun k => k.2.2 := by
  rw [List.map_map]
  rfl

/-- Being a flow along the strands of a list is a condition on what flows see of the strands. -/
theorem sflow_iff_keys {θ : End → K × K} {vs : List Bool} {L : List Strand} :
    SFlow θ vs L ↔ ∀ k ∈ L.map (key K vs),
      (θ k.2.2).1 = k.2.1 * (θ k.1).1 ∧ (θ k.2.2).2 = (θ k.1).2 := by
  rw [List.forall_mem_map]
  rfl

/-- Two diagrams with the same numbers of tangle ends, vertices and caps and the same strands
as seen by flows are of one class. -/
theorem cls_eq {d d' : Diagram Unit} (he : d'.ends = d.ends)
    (hn : d'.vertices.length = d.vertices.length) (hc : d'.caps = d.caps)
    (hk : d'.strands.map (key K d'.vertices) = d.strands.map (key K d.vertices)) :
    cls K d' = cls K d := by
  unfold cls
  rw [he, hn, hc, hk]

open Classical in
/-- The weight of a diagram whose strands are seen by flows as the strands of a list `L`
are, and whose strands have `c` times the weight of `L`. -/
theorem Vc_of_keys {θ : End → K × K} {d' : Diagram Unit} (c : K) (P : Prop) (vs : List Bool)
    (L : List Strand) (hv : d'.Valid ↔ P) (hn : d'.vertices.length = vs.length)
    (hk : d'.strands.map (key K d'.vertices) = L.map (key K vs))
    (hw : P → d'.loops = [] → SFlow θ vs L → SWt θ d'.vertices d'.strands = c * SWt θ vs L) :
    (P ∧ CapL θ d'.caps ∧ d'.loops = [] ∧ KirL θ vs.length L ∧ SFlow θ vs L →
        Vc θ d' = c * SWt θ vs L) ∧
      (¬ (P ∧ CapL θ d'.caps ∧ d'.loops = [] ∧ KirL θ vs.length L ∧ SFlow θ vs L) →
        Vc θ d' = 0) := by
  have hf : SFlow θ d'.vertices d'.strands ↔ SFlow θ vs L := by
    rw [sflow_iff_keys, sflow_iff_keys, hk]
  have hkir : KirL θ d'.vertices.length d'.strands ↔ KirL θ vs.length L := by
    unfold KirL
    rw [hn, stops_eq_keys (K := K) d'.vertices, stops_eq_keys (K := K) vs, hk]
  unfold Vc
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [if_pos ⟨hv.2 h.1, h.2.1, h.2.2.1, hkir.2 h.2.2.2.1, hf.2 h.2.2.2.2⟩,
      hw h.1 h.2.2.1 h.2.2.2.2]
  · rw [if_neg]
    exact fun h' => h ⟨hv.1 h'.1, h'.2.1, h'.2.2.1, hkir.1 h'.2.2.2.1, hf.1 h'.2.2.2.2⟩

open Classical in
/-- Two diagrams with the same strands as seen by flows have proportional weights as soon as
the weights of their strands are proportional. -/
theorem Vc_eq_mul {θ : End → K × K} {d d' : Diagram Unit} (c : K) (hv : d'.Valid ↔ d.Valid)
    (hn : d'.vertices.length = d.vertices.length) (hc : d'.caps = d.caps)
    (hl : d'.loops = [] ↔ d.loops = [])
    (hk : d'.strands.map (key K d'.vertices) = d.strands.map (key K d.vertices))
    (hw : d.Valid → d.loops = [] → SFlow θ d.vertices d.strands →
      SWt θ d'.vertices d'.strands = c * SWt θ d.vertices d.strands) :
    Vc θ d' = c * Vc θ d := by
  obtain ⟨h1, h2⟩ := Vc_of_keys c d.Valid d.vertices d.strands hv hn hk
    fun a b e => hw a (hl.1 b) e
  by_cases h : d.Valid ∧ CapL θ d.caps ∧ d.loops = [] ∧ KirL θ d.vertices.length d.strands ∧
      SFlow θ d.vertices d.strands
  · rw [h1 ⟨h.1, hc ▸ h.2.1, hl.2 h.2.2.1, h.2.2.2⟩]
    unfold Vc
    rw [if_pos h]
  · rw [h2 fun h' => h ⟨h'.1, hc ▸ h'.2.1, hl.1 h'.2.2.1, h'.2.2.2⟩]
    unfold Vc
    rw [if_neg h, mul_zero]

open Classical in
/-- The difference of two diagrams of one class and of equal weights has weight zero in every
class. -/
theorem fnc_sub_eq_zero {θ : End → K × K} {C : Cls K} {d d' : Diagram Unit}
    (hc : cls K d' = cls K d) (hV : Vc θ d' = Vc θ d) :
    fnc θ C (Finsupp.single d 1 - Finsupp.single d' 1) = 0 := by
  rw [map_sub, fnc_single, fnc_single, hc, hV, sub_self]

open Classical in
/-- The sum of two diagrams of one class and of opposite weights has weight zero in every class. -/
theorem fnc_add_eq_zero {θ : End → K × K} {C : Cls K} {d d' : Diagram Unit}
    (hc : cls K d' = cls K d) (hV : Vc θ d' = -Vc θ d) :
    fnc θ C (Finsupp.single d 1 + Finsupp.single d' 1) = 0 := by
  rw [map_add, fnc_single, fnc_single, hc, hV]
  split_ifs <;> simp

open Classical in
/-- A multiple of a diagram of weight zero has weight zero in every class. -/
theorem fnc_single_eq_zero {θ : End → K × K} {C : Cls K} {d : Diagram Unit} (c : K)
    (hV : Vc θ d = 0) : fnc θ C (Finsupp.single d c) = 0 := by
  rw [fnc_single, hV, ite_self, mul_zero]

/-- The sign of a strand depends on the parity of its number of wens. -/
theorem key_eq_of {vs : List Bool} {s s' : Strand} (h1 : s'.1 = s.1) (h2 : s'.2.2 = s.2.2)
    (h3 : (-1 : K) ^ wenCount s'.2.1 = (-1) ^ wenCount s.2.1) : key K vs s' = key K vs s := by
  unfold key chi
  rw [h1, h2, h3]

/-- A power of `-1` depends only on the parity of the exponent. -/
theorem neg_one_pow_congr {a b : ℕ} (h : a % 2 = b % 2) : (-1 : K) ^ a = (-1) ^ b := by
  rw [neg_one_pow_eq_pow_mod_two, h, ← neg_one_pow_eq_pow_mod_two]

/-! ### Diagrams whose strands carry words of the same weight -/

section Words

variable {d₁ d₂ : Diagram Unit} {L : List Strand} {f₁ f₂ : List Mark → List Mark}

/-- Flows see the same of the strands of a list when their words are changed in two ways that give
the same parity of wens. -/
theorem keys_eq_of_words (vs : List Bool)
    (hp : ∀ w, (-1 : K) ^ wenCount (f₂ w) = (-1) ^ wenCount (f₁ w)) :
    (L.map fun s => (s.1, f₂ s.2.1, s.2.2)).map (key K vs) =
      (L.map fun s => (s.1, f₁ s.2.1, s.2.2)).map (key K vs) := by
  rw [List.map_map, List.map_map]
  exact List.map_congr_left fun s _ => key_eq_of rfl rfl (hp s.2.1)

/-- Two diagrams whose strands are those of a list, with the words changed in two ways that give
the same parity of wens, are of one class. -/
theorem cls_eq_of_words (h₁ : d₁.strands = L.map fun s => (s.1, f₁ s.2.1, s.2.2))
    (h₂ : d₂.strands = L.map fun s => (s.1, f₂ s.2.1, s.2.2)) (he : d₂.ends = d₁.ends)
    (hvs : d₂.vertices = d₁.vertices) (hc : d₂.caps = d₁.caps)
    (hp : ∀ w, (-1 : K) ^ wenCount (f₂ w) = (-1) ^ wenCount (f₁ w)) : cls K d₂ = cls K d₁ := by
  refine cls_eq he (by rw [hvs]) hc ?_
  rw [h₁, h₂, hvs]
  exact keys_eq_of_words _ hp

/-- Two diagrams whose strands are those of a list, with the words changed in two ways that give
the same parity of wens and the same weights, have the same weight. -/
theorem Vc_eq_of_words (θ : End → K × K) (h₁ : d₁.strands = L.map fun s => (s.1, f₁ s.2.1, s.2.2))
    (h₂ : d₂.strands = L.map fun s => (s.1, f₂ s.2.1, s.2.2))
    (hvs : d₂.vertices = d₁.vertices) (hc : d₂.caps = d₁.caps) (hv : d₂.Valid ↔ d₁.Valid)
    (hl : d₂.loops = [] ↔ d₁.loops = [])
    (hp : ∀ w, (-1 : K) ^ wenCount (f₂ w) = (-1) ^ wenCount (f₁ w))
    (hw : ∀ (Φ Γ : K) w, wordWt Φ Γ (f₂ w) = wordWt Φ Γ (f₁ w)) : Vc θ d₂ = Vc θ d₁ := by
  have := Vc_eq_mul (θ := θ) (d := d₁) (d' := d₂) 1 hv (by rw [hvs]) hc hl
    (by rw [h₁, h₂, hvs]; exact keys_eq_of_words _ hp) (fun _ _ _ => by
      rw [h₁, h₂, hvs, one_mul]
      unfold SWt
      rw [List.map_map, List.map_map]
      congr 1
      exact List.map_congr_left fun s _ => hw _ _ _)
  rw [this, one_mul]

end Words

/-- A diagram with the same ends of strands, the same skeleton, the same marks up to order
and as many chords as a valid diagram is valid, and conversely. -/
theorem valid_congr {d d' : Diagram Unit} (h1 : d'.strandEnds = d.strandEnds)
    (h2 : d'.skeletonEnds = d.skeletonEnds) (h3 : d'.marks.Perm d.marks)
    (h4 : d'.chords.length = d.chords.length) : d'.Valid ↔ d.Valid := by
  rw [valid_iff, valid_iff, hasChords_congr h3 h4]
  unfold HasSkeleton
  rw [h1, h2]

/-- The strands of a diagram are its strands with their words unchanged. -/
theorem strands_eq_map_id (d : Diagram Unit) :
    d.strands = d.strands.map fun s => (s.1, id s.2.1, s.2.2) := by
  simp

/-! ### Equal diagrams and renumbered arrows -/

open Classical in
/-- The difference of two valid diagrams that are equal as diagrams on a skeleton has weight zero
in every class. -/
theorem fnc_same (θ : End → K × K) (C : Cls K) {d d' : Diagram Unit} (hd : d.Valid)
    (hd' : d'.Valid) (h : Same d d') :
    fnc θ C (Finsupp.single d 1 - Finsupp.single d' 1) = 0 := by
  obtain ⟨he, hvs, hc, -, hs, hl⟩ := h
  have hl' : d'.loops = [] ↔ d.loops = [] := by
    have hl2 := hl.length_eq
    simp only [List.pure_def, List.bind_eq_flatMap, List.map_id_fun', id_eq, List.length_flatMap,
      List.length_cons, List.length_nil, zero_add, List.map_const', List.sum_replicate,
      smul_eq_mul, mul_one] at hl2
    rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, hl2]
  refine fnc_sub_eq_zero ?_ ?_
  · unfold cls
    rw [he, hvs, hc]
    congr 3
    exact Multiset.coe_eq_coe.2 (hs.map _)
  · refine Vc_congr (iff_of_true hd' hd) (by rw [hc]) hl' ?_ ?_ ?_
    · rw [hvs]
      exact KirL.perm hs
    · rw [hvs]
      exact SFlow.perm hs
    · rw [hvs]
      exact SWt.perm θ _ hs

/-- The difference of a diagram and the same diagram with its arrows renumbered has weight zero in
every class. -/
theorem fnc_renumber (θ : End → K × K) (C : Cls K) {d : Diagram Unit} (σ : ℕ → ℕ)
    (hd : d.Valid) (hd' : (d.mapMarks (Mark.map σ)).Valid) :
    fnc θ C (Finsupp.single d 1 - Finsupp.single (d.mapMarks (Mark.map σ)) 1) = 0 := by
  have hp : ∀ w : List Mark, (-1 : K) ^ wenCount (w.map (Mark.map σ)) = (-1) ^ wenCount (id w) :=
    fun w => by rw [ArrowFlow.wenCount_map]; rfl
  refine fnc_sub_eq_zero ?_ ?_
  · exact cls_eq_of_words (strands_eq_map_id d) rfl rfl rfl rfl hp
  · refine Vc_eq_of_words θ (strands_eq_map_id d) rfl rfl rfl (iff_of_true hd' hd) ?_ hp
      fun Φ Γ w => wordWt_map Φ Γ σ w
    change d.loops.map _ = [] ↔ _
    rw [List.map_eq_nil_iff]

/-! ### An arrow end moved across a neighbouring arrow end -/

open ArrowRel

/-- The weight of a word does not depend on the order of two neighbouring arrow ends. -/
theorem wordWt_swap (Φ Γ : K) {m m' : Mark} (hm : m ≠ Mark.wen) (hm' : m' ≠ Mark.wen)
    (t t' : List Mark) (h : wordWt Φ Γ t = wordWt Φ Γ t') :
    wordWt Φ Γ (m :: m' :: t) = wordWt Φ Γ (m' :: m :: t') := by
  rcases mark_cases m with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
  · rcases mark_cases m' with ⟨c', rfl⟩ | ⟨c', rfl⟩ | rfl
    · simp only [wordWt_over, h]
    · simp only [wordWt_over, wordWt_under, h]
      ring
    · exact absurd rfl hm'
  · rcases mark_cases m' with ⟨c', rfl⟩ | ⟨c', rfl⟩ | rfl
    · simp only [wordWt_over, wordWt_under, h]
      ring
    · simp only [wordWt_under, h]
    · exact absurd rfl hm'
  · exact absurd rfl hm

/-- Two words that have equal weights for all values of tails keep equal weights when one mark is
put in front of both. -/
theorem wordWt_cons_congr {Φ Γ : K} (e : Mark) {t t' : List Mark}
    (h : ∀ Φ : K, wordWt Φ Γ t = wordWt Φ Γ t') :
    wordWt Φ Γ (e :: t) = wordWt Φ Γ (e :: t') := by
  rcases mark_cases e with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
  · simp only [wordWt_over, h]
  · simp only [wordWt_under, h]
  · simp only [wordWt_wen, h]

/-- The letters by which `reattach` replaces a mark. -/
def reF (m m' : Mark) (b : Bool) (e : Mark) : List Mark :=
  if e = m then [] else if e = m' then (if b then [m, m'] else [m', m]) else [e]

/-- The diagram `reattach d m m' b` is `d` with every mark replaced by the letters `reF m m' b`. -/
theorem reattach_eq (d : Diagram Unit) (m m' : Mark) (b : Bool) :
    reattach d m m' b = d.bindMarks (reF m m' b) := rfl

/-- What a substitution of letters leaves: the strands keep their ends, and nothing else but the
loops changes. (Comparing two substitutions field by field by `rfl` is slow in the kernel.) -/
theorem fields_bindMarks (f : Mark → List Mark) (d : Diagram Unit) :
    (d.bindMarks f).strands = d.strands.map (fun s => (s.1, s.2.1.flatMap f, s.2.2)) ∧
      (d.bindMarks f).ends = d.ends ∧ (d.bindMarks f).vertices = d.vertices ∧
        (d.bindMarks f).caps = d.caps ∧ (d.bindMarks f).chords = d.chords ∧
          (d.bindMarks f).skeletonEnds = d.skeletonEnds :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The letters that replace a mark in the two diagrams of a pair agree up to their order. -/
theorem reF_perm (m m' : Mark) (e : Mark) : (reF m m' false e).Perm (reF m m' true e) := by
  unfold reF
  by_cases h1 : e = m
  · simp only [if_pos h1]
    exact List.Perm.refl _
  · by_cases h2 : e = m'
    · simp only [if_neg h1, if_pos h2, Bool.false_eq_true, if_false, if_true]
      exact List.Perm.swap _ _ _
    · simp only [if_neg h1, if_neg h2]
      exact List.Perm.refl _

/-- The two words of a pair, which differ by the order of two neighbouring arrow ends, have the
same weight. -/
theorem wordWt_reF (Φ Γ : K) {m m' : Mark} (hm : m ≠ Mark.wen) (hm' : m' ≠ Mark.wen)
    (w : List Mark) :
    wordWt Φ Γ (w.flatMap (reF m m' false)) = wordWt Φ Γ (w.flatMap (reF m m' true)) := by
  induction w generalizing Φ with
  | nil => rfl
  | cons e t ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    unfold reF
    by_cases h1 : e = m
    · simp only [if_pos h1, List.nil_append]
      exact ih Φ
    · by_cases h2 : e = m'
      · simp only [if_neg h1, if_pos h2, Bool.false_eq_true, if_false, if_true]
        exact wordWt_swap Φ Γ hm' hm _ _ (ih Φ)
      · simp only [if_neg h1, if_neg h2]
        exact wordWt_cons_congr e fun Φ => ih Φ

/-- The two diagrams that differ by the order of two neighbouring arrow ends are of one
class and have the same weight. -/
theorem reattach_pair (θ : End → K × K) (d : Diagram Unit) {m m' : Mark} (hm : m ≠ Mark.wen)
    (hm' : m' ≠ Mark.wen) :
    cls K (reattach d m m' false) = cls K (reattach d m m' true) ∧
      Vc θ (reattach d m m' false) = Vc θ (reattach d m m' true) := by
  have hp : ∀ w : List Mark, (-1 : K) ^ wenCount (w.flatMap (reF m m' false)) =
      (-1) ^ wenCount (w.flatMap (reF m m' true)) := fun w => by
    rw [show wenCount (w.flatMap (reF m m' false)) = wenCount (w.flatMap (reF m m' true)) from
      (List.Perm.flatMap_left w fun e _ => reF_perm m m' e).count_eq _]
  obtain ⟨hsT, heT, hvT, hcT, hchT, hskT⟩ := fields_bindMarks (reF m m' true) d
  obtain ⟨hsF, heF, hvF, hcF, hchF, hskF⟩ := fields_bindMarks (reF m m' false) d
  rw [← reattach_eq] at hsT heT hvT hcT hchT hskT hsF heF hvF hcF hchF hskF
  have hv : (reattach d m m' false).Valid ↔ (reattach d m m' true).Valid := by
    refine valid_congr ?_ (hskF.trans hskT.symm) ?_
      (congrArg List.length (hchF.trans hchT.symm))
    · rw [reattach_eq, reattach_eq, strandEnds_bindMarks, strandEnds_bindMarks]
    · rw [reattach_eq, reattach_eq, marks_bindMarks, marks_bindMarks]
      exact List.Perm.flatMap_left _ fun e _ => reF_perm m m' e
  have hl : (reattach d m m' false).loops = [] ↔ (reattach d m m' true).loops = [] := by
    change d.loops.map _ = [] ↔ d.loops.map _ = []
    rw [List.map_eq_nil_iff, List.map_eq_nil_iff]
  exact ⟨cls_eq_of_words (L := d.strands) (f₁ := fun w => w.flatMap (reF m m' true))
      (f₂ := fun w => w.flatMap (reF m m' false)) hsT hsF (heF.trans heT.symm)
      (hvF.trans hvT.symm) (hcF.trans hcT.symm) hp,
    Vc_eq_of_words (L := d.strands) (f₁ := fun w => w.flatMap (reF m m' true))
      (f₂ := fun w => w.flatMap (reF m m' false)) θ hsT hsF (hvF.trans hvT.symm)
      (hcF.trans hcT.symm) hv hl hp
      fun Φ Γ w => wordWt_reF Φ Γ hm hm' w⟩

open Classical in
/-- Two diagrams of one class and of equal weights, with the signs `1` and `-1`, have weight zero
in every class. -/
theorem fnc_pair (θ : End → K × K) (C : Cls K) {d d' : Diagram Unit}
    (h : cls K d' = cls K d ∧ Vc θ d' = Vc θ d) :
    fnc θ C (ArrowRel.formalSum K [(1, d), (-1, d')]) = 0 := by
  rw [fnc_formalSum]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h.1, h.2]
  split_ifs <;> simp

open Classical in
/-- Two pairs of diagrams of one class and of equal weights, each with the signs `1` and `-1`,
have weight zero in every class. -/
theorem fnc_quad (θ : End → K × K) (C : Cls K) {d d' e e' : Diagram Unit}
    (h : cls K d' = cls K d ∧ Vc θ d' = Vc θ d) (h' : cls K e' = cls K e ∧ Vc θ e' = Vc θ e) :
    fnc θ C (ArrowRel.formalSum K [(1, d), (-1, d'), (1, e), (-1, e')]) = 0 := by
  rw [fnc_formalSum]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h.1, h.2, h'.1, h'.2]
  split_ifs <;> simp

/-- The TC relations have weight zero in every class. -/
theorem fnc_tc (θ : End → K × K) (C : Cls K) (d : Diagram Unit) (a b : ℕ) :
    fnc θ C (ArrowRel.formalSum K (tcTerms d a b)) = 0 :=
  fnc_pair θ C (reattach_pair θ d (over_ne_wen a) (over_ne_wen b))

/-- The RI relations have weight zero in every class. -/
theorem fnc_ri (θ : End → K × K) (C : Cls K) (d : Diagram Unit) (a : ℕ) :
    fnc θ C (ArrowRel.formalSum K (riTerms d a)) = 0 :=
  fnc_pair θ C (reattach_pair θ d (under_ne_wen a) (over_ne_wen a))

/-- The 4T relations have weight zero in every class. -/
theorem fnc_fourT (θ : End → K × K) (C : Cls K) (d : Diagram Unit) (a b : ℕ) :
    fnc θ C (ArrowRel.formalSum K (fourTTerms d a b)) = 0 :=
  fnc_quad θ C (reattach_pair θ d (under_ne_wen a) (over_ne_wen b))
    (reattach_pair θ d (under_ne_wen a) (under_ne_wen b))

/-! ### The wen relations that keep the sign -/

/-- The weight of a word does not change when a wen is moved across a neighbouring arrow head. -/
theorem wordWt_swapAdj_under (Γ : K) (c : ℕ) : ∀ (w : List Mark) (Φ : K),
    wordWt Φ Γ (swapAdj Mark.wen (Mark.under c) w) = wordWt Φ Γ w
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: t, Φ => by
    unfold swapAdj
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      simp only [wordWt_wen, wordWt_under]
    · exact wordWt_cons_congr a fun Φ => wordWt_swapAdj_under Γ c (b :: t) Φ

/-- The weight of a word does not change when two neighbouring wens are removed. -/
theorem wordWt_dropWens (Γ : K) : ∀ (w : List Mark) (Φ : K),
    wordWt Φ Γ (dropWens w) = wordWt Φ Γ w
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: t, Φ => by
    unfold dropWens
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      simp only [wordWt_wen, neg_neg]
    · exact wordWt_cons_congr a fun Φ => wordWt_dropWens Γ (b :: t) Φ

/-- A diagram with its words changed has no closed component exactly when the diagram has none. -/
theorem loops_mapWords_eq_nil (f : List Mark → List Mark) (d : Diagram Unit) :
    (d.mapWords f).loops = [] ↔ d.loops = [] := by
  change d.loops.map _ = [] ↔ _
  rw [List.map_eq_nil_iff]

/-- A wen moved across a neighbouring arrow head. -/
theorem swapHead_pair (θ : End → K × K) {d : Diagram Unit} (c : ℕ) (hd : d.Valid)
    (hd' : (d.mapWords (swapAdj Mark.wen (Mark.under c))).Valid) :
    cls K (d.mapWords (swapAdj Mark.wen (Mark.under c))) = cls K d ∧
      Vc θ (d.mapWords (swapAdj Mark.wen (Mark.under c))) = Vc θ d := by
  have hp : ∀ w : List Mark, (-1 : K) ^ wenCount (swapAdj Mark.wen (Mark.under c) w) =
      (-1) ^ wenCount (id w) := fun w => by rw [wenCount_swapAdj]; rfl
  exact ⟨cls_eq_of_words (strands_eq_map_id d) rfl rfl rfl rfl hp,
    Vc_eq_of_words θ (strands_eq_map_id d) rfl rfl rfl (iff_of_true hd' hd)
      (loops_mapWords_eq_nil _ d) hp fun Φ Γ w => wordWt_swapAdj_under Γ c w Φ⟩

/-- Two neighbouring wens removed. -/
theorem dropWens_pair (θ : End → K × K) {d : Diagram Unit} (hd : d.Valid)
    (hd' : (d.mapWords dropWens).Valid) :
    cls K (d.mapWords dropWens) = cls K d ∧ Vc θ (d.mapWords dropWens) = Vc θ d := by
  have hp : ∀ w : List Mark, (-1 : K) ^ wenCount (dropWens w) = (-1) ^ wenCount (id w) :=
    fun w => neg_one_pow_congr (wenCount_dropWens w)
  exact ⟨cls_eq_of_words (strands_eq_map_id d) rfl rfl rfl rfl hp,
    Vc_eq_of_words θ (strands_eq_map_id d) rfl rfl rfl (iff_of_true hd' hd)
      (loops_mapWords_eq_nil _ d) hp fun Φ Γ w => wordWt_dropWens Γ w Φ⟩

/-! ### Strands with a general sign at the ends -/

/-- What a flow sees of a strand, for arbitrary signs `t` at the ends. -/
def keyT (t : End → K) (s : Strand) : End × K × End :=
  (s.1, t s.1 * (-1) ^ wenCount s.2.1 * t s.2.2, s.2.2)

/-- The weight of a strand, for arbitrary signs `t` at the ends. -/
def wtT (t : End → K) (θ : End → K × K) (s : Strand) : K :=
  wordWt ((θ s.1).1 * t s.1) (θ s.1).2 s.2.1

/-- What a flow sees of a strand is `keyT` for the signs of the types of the vertices. -/
theorem key_eq_keyT (vs : List Bool) : key K vs = keyT (tau K vs) := rfl

/-- The weight of a list of strands is the product of `wtT` for the signs of the types of the
vertices. -/
theorem swt_eq_wtT (θ : End → K × K) (vs : List Bool) (L : List Strand) :
    SWt θ vs L = (L.map (wtT (tau K vs) θ)).prod := rfl

/-- The signs `t` changed at the end `ε`. -/
def flipS (t : End → K) (ε : End) : End → K :=
  fun x => if x = ε then -t x else t x

/-- Removing a wen that is the mark nearest to the end `ε` has the effect, on what flows see
and on the weights, of changing the sign at `ε`. -/
theorem strand_dropAt (t : End → K) (θ : End → K × K) (ε : End) {L : List Strand}
    (hd : (L.flatMap fun s => [s.1, s.2.2]).Nodup)
    (h : ∃ s ∈ L, (s.1 = ε ∧ s.2.1.head? = some Mark.wen) ∨
      (s.2.2 = ε ∧ s.2.1.getLast? = some Mark.wen)) {s : Strand} (hs : s ∈ L) :
    keyT t (if s.1 = ε then (s.1, s.2.1.tail, s.2.2)
        else if s.2.2 = ε then (s.1, s.2.1.dropLast, s.2.2) else s) = keyT (flipS t ε) s ∧
      wtT t θ (if s.1 = ε then (s.1, s.2.1.tail, s.2.2)
        else if s.2.2 = ε then (s.1, s.2.1.dropLast, s.2.2) else s) = wtT (flipS t ε) θ s := by
  obtain ⟨s', hs', h'⟩ := h
  have hne := ends_ne_of_nodup hd hs
  by_cases h1 : s.1 = ε
  · have hss : s = s' := eq_of_common_end hd hs hs' (Or.inl h1) (h'.imp And.left And.left)
    subst hss
    have h2 : s.2.2 ≠ ε := fun h2 => hne (h1.trans h2.symm)
    have hw : s.2.1.head? = some Mark.wen := by
      rcases h' with h' | h'
      · exact h'.2
      · exact absurd h'.1 h2
    obtain ⟨a, w, b⟩ := s
    cases w with
    | nil => simp at hw
    | cons x w =>
      simp only [List.head?_cons, Option.some.injEq] at hw
      subst hw
      simp only at h1 h2
      subst h1
      have h3 : ¬ b = a := h2
      simp only [if_true, List.tail_cons]
      refine ⟨?_, ?_⟩
      · unfold keyT flipS
        simp only [if_true, if_neg h3, wenCount_wen, pow_succ]
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        simp only
        ring
      · unfold wtT flipS
        simp only [if_true, wordWt_wen]
        congr 1
        ring
  · by_cases h2 : s.2.2 = ε
    · have hss : s = s' := eq_of_common_end hd hs hs' (Or.inr h2) (h'.imp And.left And.left)
      subst hss
      have hw : s.2.1.getLast? = some Mark.wen := by
        rcases h' with h' | h'
        · exact absurd h'.1 h1
        · exact h'.2
      obtain ⟨a, w, b⟩ := s
      simp only at h1 h2 hw
      subst h2
      obtain ⟨w, rfl⟩ : ∃ t, w = t ++ [Mark.wen] := by
        rcases List.eq_nil_or_concat w with rfl | ⟨t, x, rfl⟩
        · simp at hw
        · rw [List.concat_eq_append, List.getLast?_append] at hw
          simp at hw
          exact ⟨t, by rw [List.concat_eq_append, hw]⟩
      have h3 : ¬ a = b := h1
      simp only [if_neg h3, if_true, List.dropLast_concat]
      refine ⟨?_, ?_⟩
      · unfold keyT flipS
        simp only [if_true, if_neg h3, wenCount_append, wenCount_wen, wenCount_nil, pow_succ]
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        simp only
        ring
      · unfold wtT flipS
        simp only [if_neg h3, wordWt_append, wordWt_wen, wordWt_nil, mul_one]
    · simp only [if_neg h1, if_neg h2]
      refine ⟨?_, ?_⟩
      · unfold keyT flipS
        simp only [if_neg h1, if_neg h2]
      · unfold wtT flipS
        simp only [if_neg h1]

/-- Removing a wen that is the mark nearest to the end `ε` has the effect, on what flows see of
the strands, of changing the sign at `ε`. -/
theorem keyT_dropAt (t : End → K) (ε : End) (d : Diagram Unit) (hd : d.strandEnds.Nodup)
    (h : NextTo Mark.wen ε d) :
    (dropAt ε d).strands.map (keyT t) = d.strands.map (keyT (flipS t ε)) := by
  change List.map _ (List.map _ d.strands) = List.map _ d.strands
  rw [List.map_map]
  exact List.map_congr_left fun s hs => (strand_dropAt t (fun _ => (0, 0)) ε hd h hs).1

/-- Removing a wen that is the mark nearest to the end `ε` has the effect, on the weights of the
strands, of changing the sign at `ε`. -/
theorem wtT_dropAt (t : End → K) (θ : End → K × K) (ε : End) (d : Diagram Unit)
    (hd : d.strandEnds.Nodup) (h : NextTo Mark.wen ε d) :
    (dropAt ε d).strands.map (wtT t θ) = d.strands.map (wtT (flipS t ε) θ) := by
  change List.map _ (List.map _ d.strands) = List.map _ d.strands
  rw [List.map_map]
  exact List.map_congr_left fun s hs => (strand_dropAt t θ ε hd h hs).2

/-- Changing the type of the vertex `v` changes the sign at its three legs. -/
theorem flipS_tau (vs : List Bool) {v : ℕ} (hv : v < vs.length) :
    flipS (flipS (flipS (tau K (vs.modify v not)) (End.leg v 2)) (End.leg v 1)) (End.leg v 0) =
      tau K vs := by
  funext x
  have hleg : ∀ {v v' : ℕ} {l l' : Leg}, End.leg v l = End.leg v' l' → v = v' ∧ l = l' :=
    fun h => Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))
  rcases x with i | ⟨v', l⟩ | c
  · rfl
  · change flipS (flipS (flipS _ _) _) _ (End.leg v' l) = tau K vs (End.leg v' l)
    by_cases hvv : v' = v
    · subst hvv
      have hget : (Option.map not vs[v']?).getD true = !vs[v']?.getD true := by
        rw [List.getElem?_eq_getElem hv]
        rfl
      have e01 : (End.leg v' 0 : End) ≠ End.leg v' 1 := fun h => absurd (hleg h).2 (by decide)
      have e02 : (End.leg v' 0 : End) ≠ End.leg v' 2 := fun h => absurd (hleg h).2 (by decide)
      have e12 : (End.leg v' 1 : End) ≠ End.leg v' 2 := fun h => absurd (hleg h).2 (by decide)
      fin_cases l
      · simp [flipS, tau_leg, hget, e01, e02]
        cases vs[v']?.getD true <;> simp
      · simp [flipS, tau_leg, hget, e01.symm, e12]
        cases vs[v']?.getD true <;> simp
      · simp [flipS, tau_leg, hget, e02.symm, e12.symm]
        cases vs[v']?.getD true <;> simp
    · have hne : ∀ l', (End.leg v' l : End) ≠ End.leg v l' := fun l' h => hvv (hleg h).1
      have hget : (vs.modify v not)[v']?.getD true = vs[v']?.getD true := by
        rw [List.getElem?_modify]
        simp [Ne.symm hvv]
      simp [flipS, tau_leg, hget, hne]
  · rfl

/-- Three wens around a vertex removed and the type of the vertex changed. -/
theorem tv_pair (θ : End → K × K) {d : Diagram Unit} {v : ℕ} (hd : d.Valid)
    (hv : v < d.vertices.length) (h0 : NextTo Mark.wen (End.leg v 0) d)
    (h1 : NextTo Mark.wen (End.leg v 1) (dropAt (End.leg v 0) d))
    (h2 : NextTo Mark.wen (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d)))
    (hd' : ((dropAt (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d))).setVertices
      (d.vertices.modify v not)).Valid) :
    cls K ((dropAt (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d))).setVertices
        (d.vertices.modify v not)) = cls K d ∧
      Vc θ ((dropAt (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d))).setVertices
        (d.vertices.modify v not)) = Vc θ d := by
  have hn : d.strandEnds.Nodup := (List.Perm.nodup_iff hd.1).2 d.nodup_skeletonEnds
  have hn1 : (dropAt (End.leg v 0) d).strandEnds.Nodup := by rwa [strandEnds_dropAt]
  have hn2 : (dropAt (End.leg v 1) (dropAt (End.leg v 0) d)).strandEnds.Nodup := by
    rwa [strandEnds_dropAt]
  have hk : (dropAt (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d))).strands.map
      (key K (d.vertices.modify v not)) = d.strands.map (key K d.vertices) := by
    rw [key_eq_keyT, keyT_dropAt _ _ _ hn2 h2, keyT_dropAt _ _ _ hn1 h1, keyT_dropAt _ _ _ hn h0,
      flipS_tau _ hv]
    rfl
  have hlen : (d.vertices.modify v not).length = d.vertices.length := List.length_modify _ _ _
  refine ⟨cls_eq rfl hlen rfl hk, ?_⟩
  have := Vc_eq_mul (θ := θ) (d := d) (d' := (dropAt (End.leg v 2) (dropAt (End.leg v 1)
    (dropAt (End.leg v 0) d))).setVertices (d.vertices.modify v not)) 1 (iff_of_true hd' hd)
    hlen rfl Iff.rfl hk (fun _ _ _ => by
      rw [one_mul, swt_eq_wtT, swt_eq_wtT]
      change (List.map (wtT (tau K (d.vertices.modify v not)) θ) (dropAt (End.leg v 2)
        (dropAt (End.leg v 1) (dropAt (End.leg v 0) d))).strands).prod = _
      rw [wtT_dropAt _ _ _ _ hn2 h2, wtT_dropAt _ _ _ _ hn1 h1, wtT_dropAt _ _ _ _ hn h0,
        flipS_tau _ hv])
  rw [this, one_mul]

/-! ### One strand changed -/

/-- The weight of a list of strands when one strand is changed. -/
theorem swt_map_one {θ : End → K × K} {vs : List Bool} {L : List Strand} {s₀ : Strand}
    (hs : s₀ ∈ L) {g h : Strand → Strand} (c : K) (hg : ∀ t ∈ L.erase s₀, g t = h t)
    (h0 : wordWt ((θ (g s₀).1).1 * tau K vs (g s₀).1) (θ (g s₀).1).2 (g s₀).2.1 =
      c * wordWt ((θ (h s₀).1).1 * tau K vs (h s₀).1) (θ (h s₀).1).2 (h s₀).2.1) :
    SWt θ vs (L.map g) = c * SWt θ vs (L.map h) := by
  have hp := List.perm_cons_erase hs
  rw [SWt.perm θ vs (hp.map g), SWt.perm θ vs (hp.map h), List.map_cons, List.map_cons,
    swt_cons, swt_cons, h0, List.map_congr_left hg, mul_assoc]

/-- In a valid diagram an arrow end lies on one strand only. -/
theorem not_mem_of_mem_erase {d : Diagram Unit} (hd : d.Valid) {s t : Strand}
    (hs : s ∈ d.strands) (ht : t ∈ d.strands.erase s) {x : Mark} (hx : x ≠ Mark.wen)
    (hxs : x ∈ s.2.1) : x ∉ t.2.1 := by
  intro hxt
  have hp : d.marks.Perm (s.2.1 ++ marksOf (d.strands.erase s) d.loops) :=
    marksOf_perm (List.perm_cons_erase hs) d.loops
  have h := ((hp.filter fun x => x ≠ Mark.wen).symm.trans hd.2).nodup_iff.2
    (nodup_flatMap_passages List.nodup_range)
  rw [List.filter_append] at h
  have h1 : x ∈ s.2.1.filter fun x => x ≠ Mark.wen := List.mem_filter.2 ⟨hxs, by simpa using hx⟩
  have h2 : x ∈ (marksOf (d.strands.erase s) d.loops).filter fun x => x ≠ Mark.wen :=
    List.mem_filter.2 ⟨List.mem_flatten.2 ⟨t.2.1,
      List.mem_append_left _ (List.mem_map.2 ⟨t, ht, rfl⟩), hxt⟩, by simpa using hx⟩
  exact (List.nodup_append.1 h).2.2 x h1 x h2 rfl

/-- Changing every word of a diagram into a word with the same marks up to order keeps the marks
of the diagram up to order. -/
theorem marks_mapWords_perm {f : List Mark → List Mark} (hf : ∀ w, (f w).Perm w)
    (d : Diagram Unit) : (d.mapWords f).marks.Perm d.marks := by
  have h : ∀ L : List (List Mark), (L.map f).flatten.Perm L.flatten := by
    intro L
    induction L with
    | nil => exact List.Perm.refl _
    | cons a L ih => exact (hf a).append ih
  have hw : (d.mapWords f).words = d.words.map f := by
    change (d.strands.map _).map _ ++ d.loops.map f = (d.strands.map _ ++ d.loops).map f
    rw [List.map_append, List.map_map, List.map_map]
    rfl
  unfold marks
  rw [hw]
  exact h _

/-! ### A wen moved across a neighbouring arrow tail -/

/-- A word in which the mark `y` does not occur is not changed by `swapAdj x y`. -/
theorem swapAdj_of_not_mem (x y : Mark) : ∀ w : List Mark, y ∉ w → swapAdj x y w = w
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: t, h => by
    unfold swapAdj
    have hb : b ≠ y := fun hb => h (hb ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    rw [if_neg (fun hh => hb hh.2),
      swapAdj_of_not_mem x y (b :: t) (fun hm => h (List.mem_cons_of_mem _ hm))]

/-- The weight of a word changes sign when a wen is moved across a neighbouring arrow tail. -/
theorem wordWt_swapAdj_over (Γ : K) (c : ℕ) : ∀ (w : List Mark) (Φ : K),
    [Mark.wen, Mark.over c] <:+: w →
      wordWt Φ Γ (swapAdj Mark.wen (Mark.over c) w) = -wordWt Φ Γ w
  | [], _, h => by simp at h
  | [_], _, h => absurd h.length_le (by simp)
  | a :: b :: t, Φ, h => by
    unfold swapAdj
    split_ifs with hab
    · obtain ⟨rfl, rfl⟩ := hab
      simp only [wordWt_wen, wordWt_over]
      ring
    · have h' : [Mark.wen, Mark.over c] <:+: b :: t := by
        rcases List.infix_cons_iff.1 h with hp | hi
        · exfalso
          obtain ⟨r, hr⟩ := hp
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hr
          exact hab ⟨hr.1.symm, hr.2.1.symm⟩
        · exact hi
      have ih := fun Φ => wordWt_swapAdj_over Γ c (b :: t) Φ h'
      rcases mark_cases a with ⟨c', rfl⟩ | ⟨c', rfl⟩ | rfl
      · simp only [wordWt_over, ih]
        ring
      · simp only [wordWt_under, ih]
        ring
      · simp only [wordWt_wen, ih]

/-- A wen moved across a neighbouring arrow tail: the class is the same and the weight changes
sign. -/
theorem swapTail_pair (θ : End → K × K) {d : Diagram Unit} (c : ℕ) (hd : d.Valid)
    (hb : Before Mark.wen (Mark.over c) d) :
    cls K (d.mapWords (swapAdj Mark.wen (Mark.over c))) = cls K d ∧
      Vc θ (d.mapWords (swapAdj Mark.wen (Mark.over c))) = -Vc θ d := by
  have hp : ∀ w : List Mark, (-1 : K) ^ wenCount (swapAdj Mark.wen (Mark.over c) w) =
      (-1) ^ wenCount (id w) := fun w => by rw [wenCount_swapAdj]; rfl
  have hv : (d.mapWords (swapAdj Mark.wen (Mark.over c))).Valid ↔ d.Valid := by
    refine valid_congr ?_ rfl ?_ rfl
    · change endsOf (d.strands.map _) = endsOf d.strands
      exact endsOf_map id _ d.strands |>.trans (List.map_id _)
    · exact marks_mapWords_perm (fun w => swapAdj_perm _ _ w) d
  have hk : (d.mapWords (swapAdj Mark.wen (Mark.over c))).strands.map (key K d.vertices) =
      d.strands.map (key K d.vertices) := by
    have := keys_eq_of_words (K := K) (L := d.strands) (f₁ := id)
      (f₂ := swapAdj Mark.wen (Mark.over c)) d.vertices hp
    rw [← strands_eq_map_id] at this
    exact this
  refine ⟨cls_eq rfl rfl rfl hk, ?_⟩
  have := Vc_eq_mul (θ := θ) (d := d) (d' := d.mapWords (swapAdj Mark.wen (Mark.over c))) (-1) hv
    rfl rfl (loops_mapWords_eq_nil _ d) hk (fun _ hl _ => by
      obtain ⟨w, hw, hi⟩ := hb
      unfold words at hw
      rw [hl, List.append_nil] at hw
      obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.1 hw
      have hmem : Mark.over c ∈ s₀.2.1 := hi.subset (List.mem_cons_of_mem _ List.mem_cons_self)
      have := swt_map_one (θ := θ) (vs := d.vertices) hs₀
        (g := fun s => (s.1, swapAdj Mark.wen (Mark.over c) s.2.1, s.2.2)) (h := id) (-1)
        (fun t ht => by
          change (t.1, swapAdj Mark.wen (Mark.over c) t.2.1, t.2.2) = t
          rw [swapAdj_of_not_mem _ _ _
            (not_mem_of_mem_erase hd hs₀ ht (over_ne_wen c) hmem)])
        (by
          change wordWt _ _ (swapAdj Mark.wen (Mark.over c) s₀.2.1) = -1 * wordWt _ _ s₀.2.1
          rw [wordWt_swapAdj_over _ _ _ _ hi, neg_one_mul]
          rfl)
      rw [List.map_id] at this
      exact this)
  rw [this, neg_one_mul]

/-! ### An arrow end pushed across a vertex -/

/-- The strand `s` with the mark `m` put next to the end `ε`, if `ε` is an end of `s`. -/
def insS (ε : End) (m : Mark) (s : Strand) : Strand :=
  if s.1 = ε then (s.1, m :: s.2.1, s.2.2)
  else if s.2.2 = ε then (s.1, s.2.1 ++ [m], s.2.2) else s

/-- The strands of a diagram in which a mark is put next to an end. -/
theorem strands_insertAt (ε : End) (m : Mark) (d : Diagram Unit) :
    (insertAt ε m d).strands = d.strands.map (insS ε m) := rfl

/-- Putting a mark on a strand keeps the end where the strand starts. -/
theorem insS_fst (ε : End) (m : Mark) (s : Strand) : (insS ε m s).1 = s.1 := by
  unfold insS
  split_ifs <;> rfl

/-- Putting a mark on a strand keeps the end where the strand stops. -/
theorem insS_snd (ε : End) (m : Mark) (s : Strand) : (insS ε m s).2.2 = s.2.2 := by
  unfold insS
  split_ifs <;> rfl

/-- A strand that neither starts nor stops at the end `ε` is not changed when a mark is put next
to `ε`. -/
theorem insS_of_ne {ε : End} (m : Mark) {s : Strand} (h1 : s.1 ≠ ε) (h2 : s.2.2 ≠ ε) :
    insS ε m s = s := by
  unfold insS
  rw [if_neg h1, if_neg h2]

/-- The marks of a strand with the mark `m` put next to one of its ends are `m` and the marks of
the strand. -/
theorem insS_perm {ε : End} (m : Mark) {s : Strand} (h : s.1 = ε ∨ s.2.2 = ε) :
    (insS ε m s).2.1.Perm (m :: s.2.1) := by
  unfold insS
  by_cases h1 : s.1 = ε
  · rw [if_pos h1]
  · rw [if_neg h1, if_pos (h.resolve_left h1)]
    exact List.perm_append_singleton _ _

/-- Putting an arrow end on a strand keeps the number of its wens. -/
theorem wenCount_insS (ε : End) {m : Mark} (hm : m ≠ Mark.wen) (s : Strand) :
    wenCount (insS ε m s).2.1 = wenCount s.2.1 := by
  unfold insS wenCount
  split_ifs
  · exact List.count_cons_of_ne hm
  · change List.count Mark.wen (s.2.1 ++ [m]) = _
    rw [List.count_append, List.count_cons_of_ne hm, List.count_nil, Nat.add_zero]
  · rfl

/-- Flows see the same of a strand when an arrow end is put on it. -/
theorem key_insS (vs : List Bool) (ε : End) {m : Mark} (hm : m ≠ Mark.wen) (s : Strand) :
    key K vs (insS ε m s) = key K vs s :=
  key_eq_of (insS_fst ε m s) (insS_snd ε m s) (by rw [wenCount_insS ε hm])

/-- The value that a pair of functions gives to an arrow end next to the end `ε`. -/
def mWt (θ : End → K × K) (vs : List Bool) (m : Mark) (ε : End) : K :=
  wordWt ((θ ε).1 * tau K vs ε) (θ ε).2 [m]

/-- The weight of a word that begins with an arrow end is the weight of that end times the weight
of the rest. -/
theorem wordWt_cons_of_ne_wen (Φ Γ : K) {m : Mark} (hm : m ≠ Mark.wen) (w : List Mark) :
    wordWt Φ Γ (m :: w) = wordWt Φ Γ [m] * wordWt Φ Γ w := by
  rcases mark_cases m with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
  · simp only [wordWt_over, wordWt_nil, mul_one]
  · simp only [wordWt_under, wordWt_nil, mul_one]
  · exact absurd rfl hm

/-- The weight of a strand along which `θ` is a flow, with an arrow end put next to one of
its ends. -/
theorem wt_insS {θ : End → K × K} {vs : List Bool} {m : Mark} (hm : m ≠ Mark.wen) {ε : End}
    {x : Strand} (hx : x.1 = ε ∨ x.2.2 = ε)
    (hf : (θ x.2.2).1 = chi K vs x * (θ x.1).1 ∧ (θ x.2.2).2 = (θ x.1).2) :
    wordWt ((θ (insS ε m x).1).1 * tau K vs (insS ε m x).1) (θ (insS ε m x).1).2
        (insS ε m x).2.1 =
      mWt θ vs m ε * wordWt ((θ x.1).1 * tau K vs x.1) (θ x.1).2 x.2.1 := by
  unfold insS mWt
  by_cases h1 : x.1 = ε
  · rw [if_pos h1]
    simp only
    rw [wordWt_cons_of_ne_wen _ _ hm, h1]
  · have h2 : x.2.2 = ε := hx.resolve_left h1
    rw [if_neg h1, if_pos h2]
    simp only
    rw [wordWt_append, mul_comm, ← h2, hf.2]
    congr 2
    rw [hf.1]
    unfold chi
    have := tau_mul_self (K := K) vs x.2.2
    linear_combination (-(tau K vs x.1 * (-1) ^ wenCount x.2.1 * (θ x.1).1)) * this

/-- In a valid diagram, the strand at an end of the skeleton and the other strands. -/
theorem exists_strand_at {d : Diagram Unit} (hd : d.Valid) {ε : End}
    (hε : ∃ s ∈ d.strands, s.1 = ε ∨ s.2.2 = ε) :
    ∃ s₀ ∈ d.strands, (s₀.1 = ε ∨ s₀.2.2 = ε) ∧
      ∀ t ∈ d.strands.erase s₀, t.1 ≠ ε ∧ t.2.2 ≠ ε := by
  obtain ⟨s₀, hs₀, h⟩ := hε
  refine ⟨s₀, hs₀, h, fun t ht => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := (ends_erase_of_valid hd hs₀).2 t ht
  rcases h with h | h
  · exact ⟨h ▸ h1, h ▸ h3⟩
  · exact ⟨h ▸ h2, h ▸ h4⟩

/-- The letters by which the removal of the mark `m` replaces a mark. -/
def rmF (m : Mark) (e : Mark) : List Mark := if e = m then [] else [e]

/-- The strand `s` without the mark `m`. -/
def rmS (m : Mark) (s : Strand) : Strand := (s.1, s.2.1.flatMap (rmF m), s.2.2)

/-- The strands of a diagram from which the mark `m` is removed. -/
theorem strands_bindMarks_rmF (m : Mark) (d : Diagram Unit) :
    (d.bindMarks (rmF m)).strands = d.strands.map (rmS m) := rfl

/-- The marks of a diagram in which an arrow end has been put next to an end of the
skeleton. -/
theorem marks_insertAt_perm {D : Diagram Unit} {ε : End} (m : Mark) {x : Strand}
    {R : List Strand} (hp : D.strands.Perm (x :: R)) (hx : x.1 = ε ∨ x.2.2 = ε)
    (hR : ∀ t ∈ R, t.1 ≠ ε ∧ t.2.2 ≠ ε) : (insertAt ε m D).marks.Perm (m :: D.marks) := by
  have h1 : (insertAt ε m D).marks.Perm ((insS ε m x).2.1 ++ marksOf R D.loops) := by
    change (marksOf (D.strands.map (insS ε m)) D.loops).Perm _
    refine (marksOf_perm (hp.map _) D.loops).trans ?_
    rw [List.map_cons, marksOf_cons, List.map_congr_left fun t ht =>
      insS_of_ne m (hR t ht).1 (hR t ht).2, List.map_id']
  have h2 : D.marks.Perm (x.2.1 ++ marksOf R D.loops) := marksOf_perm hp D.loops
  exact h1.trans (((insS_perm m hx).append_right _).trans (h2.symm.cons m))

/-- The three diagrams of a VI relation: their common class and their weights. -/
theorem vi_term (θ : End → K × K) {d : Diagram Unit} {v : ℕ} {m : Mark} (hd : d.Valid)
    (hv : v < d.vertices.length) (hm : m ≠ Mark.wen) (l : Fin 3) :
    cls K (insertAt (End.leg v l) m (d.bindMarks (rmF m))) = cls K (d.bindMarks (rmF m)) ∧
      ∃ X : K, (X ≠ 0 → KirL θ d.vertices.length (d.bindMarks (rmF m)).strands) ∧
        ∀ l : Fin 3, Vc θ (insertAt (End.leg v l) m (d.bindMarks (rmF m))) =
          mWt θ d.vertices m (End.leg v l) * X := by
  classical
  have hk : ∀ l : Fin 3, (insertAt (End.leg v l) m (d.bindMarks (rmF m))).strands.map
      (key K d.vertices) = (d.bindMarks (rmF m)).strands.map (key K d.vertices) := by
    intro l
    rw [strands_insertAt, List.map_map]
    exact List.map_congr_left fun s _ => key_insS _ _ hm s
  have hat : ∀ l : Fin 3, ∃ s₀ ∈ d.strands, (s₀.1 = End.leg v l ∨ s₀.2.2 = End.leg v l) ∧
      ∀ t ∈ d.strands.erase s₀, t.1 ≠ End.leg v l ∧ t.2.2 ≠ End.leg v l :=
    fun l => exists_strand_at hd (hd.exists_strand_leg hv l)
  have hmarks : ∀ l : Fin 3, (insertAt (End.leg v l) m (d.bindMarks (rmF m))).marks.Perm
      (m :: (d.bindMarks (rmF m)).marks) := by
    intro l
    obtain ⟨s₀, hs₀, h0, hR⟩ := hat l
    refine marks_insertAt_perm (x := rmS m s₀) (R := (d.strands.erase s₀).map (rmS m)) m
      ((List.perm_cons_erase hs₀).map (rmS m)) h0 fun t ht => ?_
    obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
    exact hR t' ht'
  have hvalid : ∀ l : Fin 3, (insertAt (End.leg v l) m (d.bindMarks (rmF m))).Valid ↔
      (insertAt (End.leg v 0) m (d.bindMarks (rmF m))).Valid := by
    intro l
    refine valid_congr ?_ rfl ((hmarks l).trans (hmarks 0).symm) rfl
    have : ∀ ε : End, (insertAt ε m (d.bindMarks (rmF m))).strandEnds =
        (d.bindMarks (rmF m)).strandEnds := by
      intro ε
      change List.flatMap _ (List.map (insS ε m) _) = List.flatMap _ _
      rw [List.flatMap_map]
      exact List.flatMap_congr fun s _ => by rw [insS_fst, insS_snd]
    rw [this, this]
  refine ⟨cls_eq rfl rfl rfl (hk l), ?_⟩
  refine ⟨if (insertAt (End.leg v 0) m (d.bindMarks (rmF m))).Valid ∧ CapL θ d.caps ∧
      (d.bindMarks (rmF m)).loops = [] ∧
      KirL θ d.vertices.length (d.bindMarks (rmF m)).strands ∧
      SFlow θ d.vertices (d.bindMarks (rmF m)).strands then
      SWt θ d.vertices (d.bindMarks (rmF m)).strands else 0, fun hX => ?_, fun l => ?_⟩
  · by_contra hkir
    exact hX (if_neg fun h => hkir h.2.2.2.1)
  · obtain ⟨h1, h2⟩ := Vc_of_keys (θ := θ) (d' := insertAt (End.leg v l) m (d.bindMarks (rmF m)))
      (mWt θ d.vertices m (End.leg v l)) (insertAt (End.leg v 0) m (d.bindMarks (rmF m))).Valid
      d.vertices (d.bindMarks (rmF m)).strands (hvalid l) rfl (hk l) (fun _ _ hf => by
        obtain ⟨s₀, hs₀, h0, hR⟩ := hat l
        change SWt θ d.vertices ((d.strands.map (rmS m)).map (insS (End.leg v l) m)) =
          _ * SWt θ d.vertices (d.strands.map (rmS m))
        rw [List.map_map]
        refine swt_map_one hs₀ _ (fun t ht => insS_of_ne m (hR t ht).1 (hR t ht).2) ?_
        exact wt_insS hm h0 (hf (rmS m s₀) (List.mem_map.2 ⟨s₀, hs₀, rfl⟩)))
    by_cases hQ : (insertAt (End.leg v 0) m (d.bindMarks (rmF m))).Valid ∧ CapL θ d.caps ∧
        (d.bindMarks (rmF m)).loops = [] ∧
        KirL θ d.vertices.length (d.bindMarks (rmF m)).strands ∧
        SFlow θ d.vertices (d.bindMarks (rmF m)).strands
    · rw [if_pos hQ]
      exact h1 hQ
    · rw [if_neg hQ, mul_zero]
      exact h2 hQ

/-- The signed sum of the values of an arrow end next to the three legs of a vertex at which
the law of Kirchhoff holds. -/
theorem kir_mWt {θ : End → K × K} (vs : List Bool) {L : List Strand} {v : ℕ}
    (hk : KirAt θ L v) {m : Mark} (hm : m ≠ Mark.wen) :
    ∑ l : Fin 3, (if End.leg v l ∈ L.map (fun s => s.2.2) then (1 : K) else -1) *
      mWt θ vs m (End.leg v l) = 0 := by
  unfold KirAt at hk
  have h1 := congrArg Prod.fst hk
  have h2 := congrArg Prod.snd hk
  simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul, Prod.fst_zero] at h1
  simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, Prod.snd_zero] at h2
  rcases mark_cases m with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
  · simp only [mWt, wordWt_over, wordWt_nil, mul_one, tau_leg]
    have : ∀ l : Fin 3, (if End.leg v l ∈ L.map (fun s => s.2.2) then (1 : K) else -1) *
        ((θ (End.leg v l)).1 * (if vs.getD v true then (1 : K) else -1)) =
        (if vs.getD v true then (1 : K) else -1) *
          ((if End.leg v l ∈ L.map (fun s => s.2.2) then (1 : K) else -1) *
            (θ (End.leg v l)).1) := fun l => by ring
    simp only [this, ← Finset.mul_sum, h1, mul_zero]
  · simp only [mWt, wordWt_under, wordWt_nil, mul_one]
    exact h2
  · exact absurd rfl hm

open Classical in
/-- The VI relations have weight zero in every class. -/
theorem fnc_vi (θ : End → K × K) (C : Cls K) {d : Diagram Unit} {v : ℕ} {m : Mark}
    (hd : d.Valid) (hv : v < d.vertices.length) (hm : m ≠ Mark.wen) :
    fnc θ C (ArrowRel.formalSum K (viTerms d v m)) = 0 := by
  obtain ⟨X, hX, hV⟩ := (vi_term θ hd hv hm 0).2
  have hcls := fun l : Fin 3 => (vi_term θ hd hv hm l).1
  rw [fnc_formalSum]
  unfold viTerms
  rw [List.map_map, ← Fin.sum_univ_def]
  have hterm : ∀ l : Fin 3, ((fun t : ℤ × Diagram Unit => (t.1 : K) *
      (if cls K t.2 = C then Vc θ t.2 else 0)) ∘ fun l : Fin 3 =>
      ((if d.isOut (End.leg v l) then (1 : ℤ) else -1),
        insertAt (End.leg v l) m (d.bindMarks fun e => if e = m then [] else [e]))) l =
      (if cls K (d.bindMarks (rmF m)) = C then X else 0) *
        ((if End.leg v l ∈ (d.bindMarks (rmF m)).strands.map (fun s => s.2.2) then (1 : K)
          else -1) * mWt θ d.vertices m (End.leg v l)) := by
    intro l
    have hsign : (((if d.isOut (End.leg v l) then (1 : ℤ) else -1) : ℤ) : K) =
        if End.leg v l ∈ (d.bindMarks (rmF m)).strands.map (fun s => s.2.2) then (1 : K)
          else -1 := by
      have : (d.bindMarks (rmF m)).strands.map (fun s => s.2.2) = d.stops := by
        rw [strands_bindMarks_rmF, List.map_map]
        rfl
      rw [this]
      by_cases ho : d.isOut (End.leg v l) = true
      · rw [if_pos ho, if_pos (isOut_iff.1 ho), Int.cast_one]
      · rw [if_neg ho, if_neg (fun h => ho (isOut_iff.2 h)), Int.cast_neg, Int.cast_one]
    change (((if d.isOut (End.leg v l) then (1 : ℤ) else -1) : ℤ) : K) *
      (if cls K (insertAt (End.leg v l) m (d.bindMarks (rmF m))) = C then
        Vc θ (insertAt (End.leg v l) m (d.bindMarks (rmF m))) else 0) = _
    rw [hsign, hcls l, hV l]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun l _ => hterm l, ← Finset.mul_sum]
  by_cases hX0 : X = 0
  · rw [hX0, ite_self, zero_mul]
  · rw [kir_mWt d.vertices (hX hX0 v hv) hm, mul_zero]

/-! ### An arrow head next to a cap -/

/-- A word with an arrow head has weight zero when arrow heads have the value zero. -/
theorem wordWt_eq_zero_of_under {a : ℕ} : ∀ (w : List Mark) (Φ : K), Mark.under a ∈ w →
    wordWt Φ 0 w = 0
  | [], _, h => absurd h List.not_mem_nil
  | m :: t, Φ, h => by
    rcases mark_cases m with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
    · rw [wordWt_over, wordWt_eq_zero_of_under t Φ ((List.mem_cons.1 h).resolve_left
        fun e => Sum.inr_ne_inl (Sum.inl.inj e)), mul_zero]
    · rw [wordWt_under, zero_mul]
    · rw [wordWt_wen]
      exact wordWt_eq_zero_of_under t (-Φ) ((List.mem_cons.1 h).resolve_left (under_ne_wen a))

/-- A diagram with an arrow head next to one of its caps has weight zero: on the capped edge
arrow heads have the value zero. -/
theorem Vc_cp (θ : End → K × K) {d : Diagram Unit} {k : ℕ} (hk : k < d.caps) (a : ℕ) :
    Vc θ (cpTerm d k a) = 0 := by
  classical
  unfold Vc
  split_ifs with h
  · obtain ⟨hv, hcap, -, -, hf⟩ := h
    obtain ⟨s', hs', hends⟩ := mem_strandEnds.1
      (hv.1.mem_iff.2 (cap_mem_skeletonEnds.2 hk) : End.cap k ∈ (cpTerm d k a).strandEnds)
    have hs'' : s' ∈ (insertAt (End.cap k) (Mark.under a)
        (d.bindMarks (rmF (Mark.under a)))).strands := hs'
    rw [strands_insertAt] at hs''
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hs''
    rw [insS_fst, insS_snd] at hends
    have hΓ : (θ (insS (End.cap k) (Mark.under a) s).1).2 = 0 := by
      rcases hends with h1 | h1
      · rw [insS_fst, h1]
        exact hcap k hk
      · rw [← (hf _ hs').2, insS_snd, h1]
        exact hcap k hk
    unfold SWt
    refine List.prod_eq_zero (List.mem_map.2 ⟨_, hs', ?_⟩)
    simp only [hΓ]
    exact wordWt_eq_zero_of_under _ _ ((insS_perm _ hends).mem_iff.2 List.mem_cons_self)
  · rfl

/-- The CP relations have weight zero in every class. -/
theorem fnc_cp (θ : End → K × K) (C : Cls K) {d : Diagram Unit} {k : ℕ} (hk : k < d.caps)
    (a : ℕ) : fnc θ C (Finsupp.single (cpTerm d k a) 1) = 0 :=
  fnc_single_eq_zero 1 (Vc_cp θ hk a)

/-! ### All relations -/

/-- The difference of the two sides of a wen relation that keeps the sign is the sum of a
combination that has weight zero in every class and of a combination of cap twists: the
relations FR for a head, W² and TV have weight zero in every class, and CW is a cap twist. -/
theorem wenMoves_mem {d d' : Diagram Unit} (hd : d.Valid) (hd' : d'.Valid)
    (h : d' ∈ wenMoves d) :
    Finsupp.single d 1 - Finsupp.single d' 1 ∈ Nc K ⊔ ArrowSpace.capWenSpan K := by
  unfold wenMoves at h
  rw [List.mem_append, List.mem_append, List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · obtain ⟨c, -, rfl⟩ := List.mem_map.1 h
    exact Submodule.mem_sup_left (mem_Nc.2 fun θ C =>
      fnc_sub_eq_zero (swapHead_pair θ c hd hd').1 (swapHead_pair θ c hd hd').2)
  · rw [List.mem_singleton] at h
    subst h
    exact Submodule.mem_sup_left (mem_Nc.2 fun θ C =>
      fnc_sub_eq_zero (dropWens_pair θ hd hd').1 (dropWens_pair θ hd hd').2)
  · obtain ⟨k, hk, hsome⟩ := List.mem_filterMap.1 h
    by_cases hnext : NextTo Mark.wen (End.cap k) d
    · rw [if_pos hnext] at hsome
      cases hsome
      exact Submodule.mem_sup_right (ArrowSpace.single_sub_single_dropAt_mem_capWenSpan K hd hd'
        (List.mem_range.1 hk) hnext)
    · rw [if_neg hnext] at hsome
      cases hsome
  · obtain ⟨v, hv, hsome⟩ := List.mem_filterMap.1 h
    by_cases hnext : NextTo Mark.wen (End.leg v 0) d ∧
        NextTo Mark.wen (End.leg v 1) (dropAt (End.leg v 0) d) ∧
        NextTo Mark.wen (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d))
    · rw [if_pos hnext] at hsome
      cases hsome
      obtain ⟨h0, h1, h2⟩ := hnext
      exact Submodule.mem_sup_left (mem_Nc.2 fun θ C =>
        fnc_sub_eq_zero (tv_pair θ hd (List.mem_range.1 hv) h0 h1 h2 hd').1
          (tv_pair θ hd (List.mem_range.1 hv) h0 h1 h2 hd').2)
    · rw [if_neg hnext] at hsome
      cases hsome

/-- The relation FR for an arrow tail has weight zero in every class. -/
theorem fnc_wenTailMoves (θ : End → K × K) (C : Cls K) {d d' : Diagram Unit} (hd : d.Valid)
    (h : d' ∈ wenTailMoves d) : fnc θ C (Finsupp.single d 1 + Finsupp.single d' 1) = 0 := by
  unfold wenTailMoves at h
  obtain ⟨c, -, hsome⟩ := List.mem_filterMap.1 h
  by_cases hb : Before Mark.wen (Mark.over c) d
  · rw [if_pos hb] at hsome
    cases hsome
    exact fnc_add_eq_zero (swapTail_pair θ c hd hb).1 (swapTail_pair θ c hd hb).2
  · rw [if_neg hb] at hsome
    cases hsome

/-- Every relation of arrow diagrams is the sum of a combination that has weight zero in
every class, for every pair of functions on the ends, and of a combination of cap twists. -/
theorem rel_subset (K : Type*) [Field K] (o : Bool) :
    ArrowRel K o ⊆ (Nc K ⊔ ArrowSpace.capWenSpan K : Submodule K (Diagram Unit →₀ K)) := by
  intro r hr
  rw [SetLike.mem_coe]
  unfold ArrowRel at hr
  rcases hr with (((((hr | hr) | hr) | hr) | hr) | hr) | hr
  · obtain ⟨d, d', hd, hd', h, rfl⟩ := hr
    refine Submodule.mem_sup_left (mem_Nc.2 fun θ C => ?_)
    rcases h with h | ⟨σ, rfl⟩
    · exact fnc_same θ C hd hd' h
    · exact fnc_renumber θ C σ hd hd'
  · obtain ⟨d, a, b, -, -, -, -, h⟩ := hr
    refine Submodule.mem_sup_left (mem_Nc.2 fun θ C => ?_)
    rcases h with rfl | rfl
    · exact fnc_tc θ C d a b
    · exact fnc_fourT θ C d a b
  · obtain ⟨-, d, a, -, -, rfl⟩ := hr
    exact Submodule.mem_sup_left (mem_Nc.2 fun θ C => fnc_ri θ C d a)
  · obtain ⟨d, v, m, hd, hv, -, hm, rfl⟩ := hr
    exact Submodule.mem_sup_left (mem_Nc.2 fun θ C => fnc_vi θ C hd (Finset.mem_range.1 hv) hm)
  · obtain ⟨d, k, a, -, hk, -, rfl⟩ := hr
    exact Submodule.mem_sup_left (mem_Nc.2 fun θ C => fnc_cp θ C (Finset.mem_range.1 hk) a)
  · obtain ⟨-, d, d', hd, hd', hmem, rfl⟩ := hr
    exact wenMoves_mem hd hd' hmem
  · obtain ⟨-, d, d', hd, hmem, rfl⟩ := hr
    exact Submodule.mem_sup_left (mem_Nc.2 fun θ C => fnc_wenTailMoves θ C hd hmem)

/-! ### The subspace that is divided out in the space of arrow diagrams -/

/-- The terms of an operation that keeps diagrams valid, kept to valid diagrams. -/
theorem guard_eq {d : Diagram Unit} {ts : List (ℤ × Diagram Unit)}
    (h : d.Valid → ∀ t ∈ ts, t.2.Valid) :
    ArrowSpace.guard d ts = if d.Valid then ts else [] := by
  unfold ArrowSpace.guard
  by_cases hd : d.Valid
  · rw [if_pos hd, if_pos hd, if_pos (h hd)]
  · rw [if_neg hd, if_neg hd]

/-- The linear map of an auxiliary operation is the linear map given by its terms on valid
diagrams. -/
theorem auxLin_eq (i : (End ⊕ End ⊕ End) ⊕ Unit) :
    ArrowSpace.auxLin K i = termLin K fun d => if d.Valid then ArrowOp.aux i d else [] := by
  unfold ArrowSpace.auxLin termLin
  congr 1
  funext d
  rw [guard_eq fun hd t ht => ArrowOp.valid_of_mem_aux hd i ht]

/-- The linear map of a wiring diagram is the linear map of the rewiring operation. -/
theorem rewireLin_eq {ins : List (List Bool)} {out : List Bool} (W : WiringDiagram ins out) :
    ArrowSpace.rewireLin K W = opLin K (rewire W) := by
  unfold ArrowSpace.rewireLin opLin termLin
  congr 1
  funext d
  rw [guard_eq]
  intro hd t ht
  rw [List.mem_singleton] at ht
  rw [ht]
  exact hd.rewire W

/-- The disjoint union with a diagram on the left is the linear map given by one term on valid
diagrams. -/
theorem juxtLin_single (a : Diagram Unit) :
    ArrowSpace.juxtLin K (Finsupp.single a 1) =
      termLin K fun b => if a.Valid ∧ b.Valid then [(1, juxt a b)] else [] := by
  unfold ArrowSpace.juxtLin
  rw [Finsupp.linearCombination_single, one_smul]
  rfl

/-- The disjoint union with a diagram on the right is the linear map given by one term on valid
diagrams. -/
theorem juxtLin_flip_single (a : Diagram Unit) :
    (ArrowSpace.juxtLin K).flip (Finsupp.single a 1) =
      termLin K fun d => if d.Valid ∧ a.Valid then [(1, juxt d a)] else [] := by
  refine Finsupp.lhom_ext' fun d => LinearMap.ext_ring ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.flip_apply,
    termLin_single]
  unfold ArrowSpace.juxtLin
  rw [Finsupp.linearCombination_single, one_smul, Finsupp.linearCombination_single, one_smul]
  rfl

/-- Over a field in which `2 ≠ 0`, the subspace on which all weights vanish is stable under
disjoint union with a valid diagram on either side, under the action of every wiring diagram
and under every auxiliary operation. -/
theorem stable_Nc (h2 : (2 : K) ≠ 0) : ArrowSpace.Stable K (Nc K) := by
  refine ⟨fun a x hx => ?_, fun a x hx => ?_, fun ins out W x hx => ?_, fun i x hx => ?_⟩
  · rw [juxtLin_single]
    exact juxt_left_mem a hx
  · have h := juxt_right_mem a hx
    rw [← juxtLin_flip_single] at h
    exact h
  · rw [rewireLin_eq]
    exact npres_rewire W x hx
  · rw [auxLin_eq]
    rcases i with (ε | ε | ε) | u
    · exact switch_mem ε hx
    · exact unzip_mem h2 ε hx
    · exact delete_mem ε hx
    · exact wenjugate_mem hx

/-- The sum of two stable subspaces is stable. -/
theorem stable_sup {S T : Submodule K (Diagram Unit →₀ K)} (hS : ArrowSpace.Stable K S)
    (hT : ArrowSpace.Stable K T) : ArrowSpace.Stable K (S ⊔ T) := by
  refine ⟨fun a x hx => ?_, fun a x hx => ?_, fun ins out W x hx => ?_, fun i x hx => ?_⟩
  · obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add]
    exact Submodule.add_mem_sup (hS.1 a y hy) (hT.1 a z hz)
  · obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add, LinearMap.add_apply]
    exact Submodule.add_mem_sup (hS.2.1 a y hy) (hT.2.1 a z hz)
  · obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add]
    exact Submodule.add_mem_sup (hS.2.2.1 ins out W y hy) (hT.2.2.1 ins out W z hz)
  · obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add]
    exact Submodule.add_mem_sup (hS.2.2.2 i y hy) (hT.2.2.2 i z hz)

/-- Over a field in which `2 ≠ 0`, every element of the subspace that is divided out in the
space of arrow diagrams is the sum of a combination on which all weights vanish and of a
combination of cap twists. -/
theorem ideal_le_sup (h2 : (2 : K) ≠ 0) (o : Bool) :
    ArrowSpace.ideal K o ≤ Nc K ⊔ ArrowSpace.capWenSpan K :=
  sInf_le ⟨rel_subset K o, stable_sup (stable_Nc h2) (ArrowSpace.stable_capWenSpan K)⟩

/-- The weights that vanish on the diagrams with caps vanish on the cap twists. -/
theorem capWenSpan_le_N (K : Type*) [Field K] : ArrowSpace.capWenSpan K ≤ N K := by
  unfold ArrowSpace.capWenSpan
  refine Submodule.span_le.2 ?_
  rintro _ ⟨e, c, -, hc, rfl⟩
  have h0 : e.caps ≠ 0 := by omega
  exact Submodule.sub_mem _ (single_mem_N_of_caps h0 1)
    (single_mem_N_of_caps (d := e.capWen c) h0 1)

/-- Over a field in which `2 ≠ 0`, the weights that vanish on the diagrams with caps vanish on
the subspace that is divided out in the space of arrow diagrams. -/
theorem ideal_le_N (h2 : (2 : K) ≠ 0) (o : Bool) : ArrowSpace.ideal K o ≤ N K :=
  (ideal_le_sup h2 o).trans (sup_le (Nc_le_N K) (capWenSpan_le_N K))

open Classical in
/-- Over a field in which `2 ≠ 0`, the weight for a pair of functions on the ends, restricted
to a class of diagrams, is well defined on the space of arrow diagrams: there is a linear
functional whose value on the class of a diagram is the weight of the diagram, if the
diagram is of the given class, and zero otherwise. -/
theorem exists_weight (h2 : (2 : K) ≠ 0) (o : Bool) (θ : End → K × K) (C : Cls K) :
    ∃ φ : ArrowSpace.Raw K o →ₗ[K] K, ∀ d : Diagram Unit,
      φ (ArrowSpace.of K o d) = if cls K d = C then V θ d else 0 := by
  have hle : ArrowSpace.ideal K o ≤ LinearMap.ker (fn θ C) :=
    fun x hx => LinearMap.mem_ker.2 (mem_N.1 (ideal_le_N h2 o hx) θ C)
  refine ⟨(ArrowSpace.ideal K o).liftQ (fn θ C) hle, fun d => ?_⟩
  change fn θ C (Finsupp.single d 1) = _
  rw [fn_single, one_mul]

/-- The weight of a valid diagram without vertices, caps, closed components and wens, for
the pair of constant functions `1`, is `1`. -/
theorem V_const_one {d : Diagram Unit} (hd : d.Valid) (hv : d.vertices = []) (hc : d.caps = 0)
    (hl : d.loops = []) (hw : ∀ s ∈ d.strands, wenCount s.2.1 = 0) :
    V (fun _ => ((1 : K), (1 : K))) d = 1 := by
  have hone : ∀ w : List Mark, wenCount w = 0 → wordWt (1 : K) 1 w = 1 := by
    intro w
    induction w with
    | nil => exact fun _ => rfl
    | cons m t ih =>
      intro h
      rcases mark_cases m with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
      · rw [wenCount_over] at h
        rw [wordWt_over, ih h, mul_one]
      · rw [wenCount_under] at h
        rw [wordWt_under, ih h, mul_one]
      · rw [wenCount_wen] at h
        exact absurd h (Nat.succ_ne_zero _)
  have htau : ∀ e : End, tau K d.vertices e = 1 := by
    intro e
    rw [hv]
    rcases e with i | ⟨v, l⟩ | c <;> rfl
  unfold V
  rw [if_pos]
  · unfold SWt
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
    simp only [htau, mul_one]
    exact hone _ (hw s hs)
  · refine ⟨hd, hc, hl, ?_, ?_⟩
    · intro v hv'
      rw [hv] at hv'
      exact absurd hv' (Nat.not_lt_zero _)
    · intro s hs
      unfold chi
      simp only [htau, hw s hs, pow_zero, mul_one, and_self]

end ArrowFlow

end WFoamB
