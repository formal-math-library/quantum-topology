import Canon.Lemmas.WFoam.CappedWheels
import Canon.Lemmas.WFoam.VertexOntoWen
import Canon.Lemmas.WFoam.VertexPushWen

/-!
# Arrow diagrams on the capped strand, with wens

Lemma 4.5 of Bar-Natan and Dancso, *Finite type invariants of w-knotted objects II*, for the
w-tangled foams, whose skeleta carry wens: the space of arrow diagrams on the capped strand is
the space of polynomials in the wheels `w_k` with `k ≥ 2`.

A diagram on the capped strand is a word of arrow ends and wens. By the relation CW a wen next
to the cap is removed, and by the relation FR a wen moves along the strand past an arrow end,
at the price of a sign when the end is a tail. So the class of every valid diagram on the
capped strand is, up to a sign, the class of a diagram without wens
(`WFoamB.CappedStrand.exists_of_cappedMarks_eq_smul`), and every element of the space of arrow
diagrams of degree `m` on the skeleton of the cap is an element of degree `m` of the algebra of
arrow diagrams on one strand, placed on the capped strand
(`WFoamB.ArrowSpace.part_cap_le_map_capPlace_wen`).

The weight of arrow diagrams on the capped strand, with wens
(`WFoamB.ArrowSpace.cappedWeightWen`), sends the class of a diagram on the capped strand to the
weight of the word of its arrow ends with the variable `X 0` set to zero, with the sign `-1`
for every pair of a wen and an arrow tail between this wen and the cap
(`WFoamB.CappedStrand.capExp`). It respects the relations of arrow diagrams on skeleta with
wens (`WFoamB.CappedStrand.capWenLin_eq_zero_of_mem_arrowRel`), it is one to one on the space
of arrow diagrams of every degree on the skeleton of the cap
(`WFoamB.ArrowSpace.injOn_cappedWeightWen_part_cap`), and its values there are the polynomials
in the variables `X 1, X 2, …` that are homogeneous of that degree, the variable `X i`, the
weight of the wheel with `i + 1` spokes, having degree `i + 1`
(`WFoamB.ArrowSpace.map_cappedWeightWen_part_cap`). Hence the space of arrow diagrams of
degree `m` on the capped strand is the image of the part of degree `m` of the algebra of arrow
diagrams on one strand (`WFoamB.ArrowSpace.part_cap_eq_map_capPlace_wen`). The lemma is
assembled in `WFoamB.ArrowSpace.exists_cappedWeight_wen`; in degree one the space is zero
(`WFoamB.ArrowSpace.part_cap_one_wen`) and in degree two it has dimension one
(`WFoamB.ArrowSpace.finrank_part_cap_two_wen`).
-/

namespace WFoamB

open Diagram

namespace CappedStrand

open ArrowWord StrandDiagram VertexPush

variable {d d' : Diagram Unit} {w : List Mark}

/-! ### The sign of a word on the capped strand -/

/-- The exponent of the sign of a word on the capped strand: the number of pairs of a wen and
an arrow tail after it, that is, between the wen and the cap. -/
def capExp (w : List Mark) : ℕ :=
  edgeExp true (tailsWens w).reverse

/-- A wen next to the cap forms no pair. -/
theorem capExp_concat_wen (w : List Mark) : capExp (w ++ [Mark.wen]) = capExp w := by
  unfold capExp
  rw [tailsWens_concat, List.reverse_append, edgeExp_true, edgeExp_true]
  exact Nat.zero_add _

/-- A word without wens has no pair. -/
theorem capExp_map_ofEnd (u : List (ℕ ⊕ ℕ)) : capExp (u.map ofEnd) = 0 := by
  unfold capExp
  rw [edgeExp_true]
  refine wenPairs_eq_zero ?_
  rw [List.count_reverse, count_true_tailsWens]
  exact List.count_eq_zero.2 fun h => by
    obtain ⟨y, -, hy⟩ := List.mem_map.1 h
    exact ofEnd_ne_wen y hy

/-! ### Diagrams on the capped strand and maps of words -/

/-- A map of the words keeps the skeleton. -/
theorem capped_mapWords (g : List Mark → List Mark) (d : Diagram Unit) :
    Capped (d.mapWords g) ↔ Capped d :=
  capped_of_strands (g := fun s => (s.1, g s.2.1, s.2.2)) rfl rfl rfl
    (List.map_eq_nil_iff (f := g)) rfl fun _ => ⟨rfl, rfl⟩

/-- A map of the words of a diagram on the capped strand. -/
theorem OnCap.mapWords (h : OnCap d w) (g : List Mark → List Mark) :
    OnCap (d.mapWords g) (g w) := by
  obtain ⟨he, hv, hc, hl, hs⟩ := h
  refine ⟨he, hv, hc, ?_, ?_⟩
  · change d.loops.map _ = []
    rw [hl]
    rfl
  · change d.strands.map _ = _
    rw [hs]
    rfl

/-- Removing the mark next to an end keeps the skeleton. -/
theorem capped_dropAt (ε : End) (d : Diagram Unit) : Capped (dropAt ε d) ↔ Capped d := by
  refine capped_of_strands (g := fun s => if s.1 = ε then (s.1, s.2.1.tail, s.2.2)
    else if s.2.2 = ε then (s.1, s.2.1.dropLast, s.2.2) else s) rfl rfl rfl Iff.rfl rfl
    fun s => ?_
  split_ifs <;> exact ⟨rfl, rfl⟩

/-- Removing the mark next to the cap of a diagram on the capped strand. -/
theorem OnCap.dropAt_cap (h : OnCap d w) : OnCap (dropAt (End.cap 0) d) w.dropLast := by
  obtain ⟨he, hv, hc, hl, hs⟩ := h
  refine ⟨he, hv, hc, hl, ?_⟩
  change d.strands.map _ = _
  rw [hs]
  rfl

/-- The mark next to the cap of a diagram on the capped strand is the last mark of its word. -/
theorem OnCap.getLast?_of_nextTo (h : OnCap d w) {m : Mark} (hn : NextTo m (End.cap 0) d) :
    w.getLast? = some m := by
  obtain ⟨s, hs, h1⟩ := hn
  rw [h.2.2.2.2, List.mem_singleton] at hs
  subst hs
  rcases h1 with ⟨e, -⟩ | ⟨-, e⟩
  · exact ((by decide : ¬End.tangle 0 = End.cap 0) e).elim
  · exact e

/-- The words of a diagram on the capped strand: its only word is the word of its strand. -/
theorem OnCap.eq_of_mem_words (h : OnCap d w) {u : List Mark} (hu : u ∈ d.words) : u = w := by
  unfold words at hu
  rw [h.2.2.2.1, h.2.2.2.2] at hu
  simpa using hu

/-! ### The signed map -/

variable (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
  (L : ArrowAlgebra K 1 →ₗ[K] V)

/-- The image of a diagram under the signed map of the capped strand given by a linear map `L`
on the algebra of arrow diagrams on one strand: the image under the map without signs, which
leaves out the wens, with the sign `-1` for every pair of a wen and an arrow tail between this
wen and the cap. -/
noncomputable def capWenTerm (d : Diagram Unit) : V :=
  (-1 : K) ^ capExp (wordFrom d (End.tangle 0)) • capTerm K L d

/-- The linear map from the formal combinations of arrow diagrams given by a linear map `L` on
the algebra of arrow diagrams on one strand, with the signs of the wens. -/
noncomputable def capWenLin : (Diagram Unit →₀ K) →ₗ[K] V :=
  Finsupp.linearCombination K (capWenTerm K L)

variable {K} {L}

/-- The image of a valid diagram on the capped strand. -/
theorem capWenTerm_of_onCap (hd : d.Valid) (h : OnCap d w) :
    capWenTerm K L d =
      (-1 : K) ^ capExp w • L (ArrowAlgebra.of K (ofWord fun _ : Fin 1 => arrows w)) := by
  unfold capWenTerm
  rw [wordFrom_of_onCap h, capTerm_of_onCap hd h]

/-- A diagram that does not have the skeleton of the capped strand is sent to zero. -/
theorem capWenTerm_of_not_capped (h : ¬Capped d) : capWenTerm K L d = 0 := by
  unfold capWenTerm
  rw [capTerm_of_not_capped h, smul_zero]

/-- The image of a multiple of a diagram. -/
theorem capWenLin_single (d : Diagram Unit) (r : K) :
    capWenLin K L (Finsupp.single d r) = r • capWenTerm K L d :=
  Finsupp.linearCombination_single K r d

/-- The image of a formal sum of diagrams that all have the same sign: this sign times the
image under the map without signs. -/
theorem capWenLin_formalSum_of (ts : List (ℤ × Diagram Unit)) (c : K)
    (h : ∀ t ∈ ts, capWenTerm K L t.2 = c • capTerm K L t.2) :
    capWenLin K L (ArrowRel.formalSum K ts) = c • capLin K L (ArrowRel.formalSum K ts) := by
  have e : capWenLin K L (ArrowRel.formalSum K ts) =
      (ts.map fun t => (t.1 : K) • capWenTerm K L t.2).sum := by
    unfold ArrowRel.formalSum
    rw [map_list_sum, List.map_map]
    congr 1
    exact List.map_congr_left fun t _ => capWenLin_single t.2 _
  rw [e, capLin_formalSum, List.smul_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  change (t.1 : K) • capWenTerm K L t.2 = c • ((t.1 : K) • capTerm K L t.2)
  rw [h t ht, smul_comm]

/-- Two valid diagrams have images that differ by the factor `ε` as soon as, whenever the first
is a diagram on the capped strand, so is the second, with the same arrow ends and a sign that
differs by `ε`. -/
theorem capWenTerm_eq_smul_of_words (ε : K) (hd : d.Valid) (hd' : d'.Valid)
    (hC : Capped d' → Capped d)
    (h : ∀ w, OnCap d w → ∃ w', OnCap d' w' ∧ arrows w' = arrows w ∧
      (-1 : K) ^ capExp w' = ε * (-1) ^ capExp w) :
    capWenTerm K L d' = ε • capWenTerm K L d := by
  by_cases hCd : Capped d
  · obtain ⟨w, hw⟩ := hCd.exists_onCap
    obtain ⟨w', hw', ea, hs⟩ := h w hw
    rw [capWenTerm_of_onCap hd hw, capWenTerm_of_onCap hd' hw', ea, hs, mul_smul]
  · rw [capWenTerm_of_not_capped hCd, capWenTerm_of_not_capped fun h' => hCd (hC h'), smul_zero]

/-- Diagrams that are equal as diagrams on a skeleton have the same image. -/
theorem capWenTerm_eq_of_same (hd : d.Valid) (hd' : d'.Valid) (h : Same d d') :
    capWenTerm K L d = capWenTerm K L d' := by
  rw [capWenTerm_eq_smul_of_words (1 : K) hd hd' (capped_of_same h).1 fun w hw =>
    ⟨w, hw.of_same h, rfl, (one_mul _).symm⟩, one_smul]

/-- Renumbering the arrows of a diagram does not change its image. -/
theorem capWenTerm_mapMarks (hd : d.Valid) (σ : ℕ → ℕ) (hd' : (d.mapMarks (Mark.map σ)).Valid) :
    capWenTerm K L (d.mapMarks (Mark.map σ)) = capWenTerm K L d := by
  unfold capWenTerm
  rw [wordFrom_of_strands (d := d) (d' := d.mapMarks (Mark.map σ)) (List.map (Mark.map σ)) rfl
    rfl, capTerm_mapMarks hd σ hd']
  unfold capExp
  rw [tailsWens_map]

/-! ### The relations without wens -/

/-- The two diagrams of a relation that moves an arrow end next to another one have the same
sign, when the moved end is a head or both ends are tails. -/
theorem capExp_reattach_congr {m m' : Mark}
    (h : tailWen m ++ tailWen m' = tailWen m' ++ tailWen m) (d : Diagram Unit) :
    capExp (wordFrom (ArrowRel.reattach d m m' false) (End.tangle 0)) =
      capExp (wordFrom (ArrowRel.reattach d m m' true) (End.tangle 0)) := by
  rw [wordFrom_of_strands (d := d) (d' := ArrowRel.reattach d m m' false)
      (fun w => w.flatMap (ArrowFlow.reF m m' false)) rfl rfl,
    wordFrom_of_strands (d := d) (d' := ArrowRel.reattach d m m' true)
      (fun w => w.flatMap (ArrowFlow.reF m m' true)) rfl rfl]
  unfold capExp
  rw [tailsWens_flatMap_reF h]

/-- Moving the head of an arrow next to another arrow end does not change the sign. -/
theorem capExp_reattach_under (a : ℕ) (m' : Mark) (β : Bool) (d : Diagram Unit) :
    capExp (wordFrom (ArrowRel.reattach d (Mark.under a) m' β) (End.tangle 0)) =
      capExp (wordFrom d (End.tangle 0)) := by
  rw [wordFrom_of_strands (d := d) (d' := ArrowRel.reattach d (Mark.under a) m' β)
      (fun w => w.flatMap (ArrowFlow.reF (Mark.under a) m' β)) rfl rfl]
  unfold capExp
  rw [tailsWens_flatMap_reF_under]

/-- The signed map kills the relation TC. -/
theorem capWenLin_tc (hd : d.Valid) {i j : ℕ} (hi : i < d.chords.length)
    (hj : j < d.chords.length) (hij : i ≠ j) :
    capWenLin K L (ArrowRel.formalSum K (ArrowRel.tcTerms d i j)) = 0 := by
  rw [capWenLin_formalSum_of _ ((-1 : K) ^ capExp (wordFrom
    (ArrowRel.reattach d (Mark.over i) (Mark.over j) true) (End.tangle 0))) fun t ht => ?_,
    capLin_tc hd hi hj hij, smul_zero]
  simp only [ArrowRel.tcTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · rfl
  · unfold capWenTerm
    rw [capExp_reattach_congr (m := Mark.over i) (m' := Mark.over j) rfl]

/-- The signed map kills the relation RI. -/
theorem capWenLin_ri (hd : d.Valid) {i : ℕ} (hi : i < d.chords.length) :
    capWenLin K L (ArrowRel.formalSum K (ArrowRel.riTerms d i)) = 0 := by
  rw [capWenLin_formalSum_of _ ((-1 : K) ^ capExp (wordFrom d (End.tangle 0))) fun t ht => ?_,
    capLin_ri hd hi, smul_zero]
  simp only [ArrowRel.riTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;>
    · unfold capWenTerm
      rw [capExp_reattach_under]

/-- The signed map kills the relation 4T. -/
theorem capWenLin_fourT (hd : d.Valid) {i j : ℕ} (hi : i < d.chords.length)
    (hj : j < d.chords.length) (hij : i ≠ j) :
    capWenLin K L (ArrowRel.formalSum K (ArrowRel.fourTTerms d i j)) = 0 := by
  rw [capWenLin_formalSum_of _ ((-1 : K) ^ capExp (wordFrom d (End.tangle 0))) fun t ht => ?_,
    capLin_fourT hd hi hj hij, smul_zero]
  simp only [ArrowRel.fourTTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;>
    · unfold capWenTerm
      rw [capExp_reattach_under]

/-- A diagram with a vertex is sent to zero. -/
theorem capWenTerm_of_vertices_ne (h : d.vertices ≠ []) : capWenTerm K L d = 0 :=
  capWenTerm_of_not_capped fun hC => h hC.2.1

/-- The signed map kills the relation VI: a diagram with a vertex is not on the capped
strand. -/
theorem capWenLin_vi {v : ℕ} (hv : v < d.vertices.length) (m : Mark) :
    capWenLin K L (ArrowRel.formalSum K (ArrowRel.viTerms d v m)) = 0 := by
  rw [capWenLin_formalSum_of _ 0 fun t ht => ?_, zero_smul]
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 ht
  rw [zero_smul]
  refine capWenTerm_of_vertices_ne fun h0 => ?_
  have h1 : d.vertices = [] := h0
  rw [h1] at hv
  exact absurd hv (Nat.not_lt_zero v)

variable (hL : ∀ D : StrandDiagram 1, (∃ (u : List (ℕ ⊕ ℕ)) (a : ℕ), D.1 0 = u ++ [Sum.inr a]) →
  L (ArrowAlgebra.of K D) = 0)

include hL in
/-- The signed map kills the relation CP, when `L` vanishes on the classes of the diagrams on
one strand whose top end is an arrow head. -/
theorem capWenLin_cp {k : ℕ} (hk : k < d.caps) (i : ℕ) :
    capWenLin K L (Finsupp.single (ArrowRel.cpTerm d k i) 1) = 0 := by
  have h := capLin_cp (K := K) hL hk i
  rw [capLin_single, one_smul] at h
  rw [capWenLin_single, one_smul]
  unfold capWenTerm
  rw [h, smul_zero]

omit hL

/-! ### The relations of wens -/

/-- The image of a valid diagram whose words are changed by a map that keeps the arrow ends of
every word, in order: the image of the diagram, up to the factor `ε` by which the signs
differ. -/
theorem capWenTerm_mapWords (ε : K) {g : List Mark → List Mark} (hd : d.Valid)
    (hf : ∀ w, (g w).filter (fun x => x ≠ Mark.wen) = w.filter fun x => x ≠ Mark.wen)
    (hs : ∀ w, OnCap d w → (-1 : K) ^ capExp (g w) = ε * (-1) ^ capExp w) :
    capWenTerm K L (d.mapWords g) = ε • capWenTerm K L d :=
  capWenTerm_eq_smul_of_words ε hd ((valid_mapWords_iff hf).2 hd) (capped_mapWords g d).1
    fun w hw => ⟨g w, hw.mapWords g, arrows_of_filter hf w, hs w hw⟩

/-- A wen moved past the head of an arrow does not change the image. -/
theorem capWenTerm_swapAdj_under (hd : d.Valid) (c : ℕ) :
    capWenTerm K L (d.mapWords (swapAdj Mark.wen (Mark.under c))) = capWenTerm K L d := by
  rw [capWenTerm_mapWords (1 : K) hd (filter_swapAdj_wen _) fun w _ => ?_, one_smul]
  unfold capExp
  rw [tailsWens_swapAdj_under, one_mul]

/-- Removing two neighbouring wens from every word does not change the image. -/
theorem capWenTerm_dropWens (hd : d.Valid) :
    capWenTerm K L (d.mapWords dropWens) = capWenTerm K L d := by
  rw [capWenTerm_mapWords (1 : K) hd filter_dropWens fun w _ => ?_, one_smul]
  rw [one_mul]
  exact neg_one_pow_eq_of_even_add (even_edgeExp_dropWens true w).2

/-- A wen moved past the tail of the arrow after it changes the sign of the image. -/
theorem capWenTerm_swapAdj_over (hd : d.Valid) {c : ℕ}
    (hb : Before Mark.wen (Mark.over c) d) :
    capWenTerm K L (d.mapWords (swapAdj Mark.wen (Mark.over c))) = -capWenTerm K L d := by
  rw [capWenTerm_mapWords (-1 : K) hd (filter_swapAdj_wen _) fun w hw => ?_, neg_one_smul]
  refine neg_one_pow_eq_neg_of_odd_add ?_
  obtain ⟨u, hu, hinf⟩ := hb
  rw [hw.eq_of_mem_words hu] at hinf
  have e := (edgeExp_swapAdj_over true c w).2
  rw [if_pos hinf] at e
  unfold capExp
  rw [Nat.odd_iff]
  omega

/-- A wen next to the cap removed: the image does not change. -/
theorem capWenTerm_dropAt_cap (hd : d.Valid) {k : ℕ} (hk : k < d.caps)
    (hn : NextTo Mark.wen (End.cap k) d) (hd' : (dropAt (End.cap k) d).Valid) :
    capWenTerm K L (dropAt (End.cap k) d) = capWenTerm K L d := by
  rw [capWenTerm_eq_smul_of_words (1 : K) hd hd' (capped_dropAt _ d).1 fun w hw => ?_, one_smul]
  have hk0 : k = 0 := by
    have hc := hw.2.2.1
    omega
  subst hk0
  have hl : w.dropLast ++ [Mark.wen] = w :=
    List.dropLast_append_getLast? _ (hw.getLast?_of_nextTo hn)
  refine ⟨w.dropLast, hw.dropAt_cap, ?_, ?_⟩
  · conv_rhs => rw [← hl, arrows_append]
    exact (List.append_nil _).symm
  · rw [one_mul]
    conv_rhs => rw [← hl, capExp_concat_wen]

include hL in
/-- The signed map kills the relations of arrow diagrams on skeleta with wens, when `L`
vanishes on the classes of the diagrams on one strand whose top end is an arrow head. -/
theorem capWenLin_eq_zero_of_mem_arrowRel {r : Diagram Unit →₀ K} (hr : r ∈ ArrowRel K false) :
    capWenLin K L r = 0 := by
  refine ArrowSpace.forall_mem_arrowRel K false (P := fun r => capWenLin K L r = 0)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hr
  · intro d d' hd hd' h
    rw [map_sub, capWenLin_single, capWenLin_single, capWenTerm_eq_of_same hd hd' h, sub_self]
  · intro d σ hd hd'
    rw [map_sub, capWenLin_single, capWenLin_single, capWenTerm_mapMarks hd σ hd', sub_self]
  · exact fun d a b hd ha hb hab => capWenLin_tc hd ha hb hab
  · exact fun d a b hd ha hb hab => capWenLin_fourT hd ha hb hab
  · exact fun d a hd ha => capWenLin_ri hd ha
  · exact fun d v m _ hv _ _ => capWenLin_vi hv m
  · exact fun d k a _ hk _ => capWenLin_cp hL hk a
  · intro _ d c hd _ _
    rw [map_sub, capWenLin_single, capWenLin_single, capWenTerm_swapAdj_under hd c, sub_self]
  · intro _ d hd _
    rw [map_sub, capWenLin_single, capWenLin_single, capWenTerm_dropWens hd, sub_self]
  · intro _ d k hd hk hn hd'
    rw [map_sub, capWenLin_single, capWenLin_single, capWenTerm_dropAt_cap hd hk hn hd',
      sub_self]
  · intro _ d v _ hv _ _ _ _
    have h0 : d.vertices ≠ [] := fun h => by
      rw [h] at hv
      exact absurd hv (Nat.not_lt_zero v)
    have h1 : d.vertices.modify v not ≠ [] := fun h => by
      have hlen := List.length_modify not d.vertices v
      rw [h] at hlen
      exact h0 (List.length_eq_zero_iff.1 hlen.symm)
    have e1 : capWenTerm K L ((dropAt (End.leg v 2) (dropAt (End.leg v 1)
        (dropAt (End.leg v 0) d))).setVertices (d.vertices.modify v not)) = 0 :=
      capWenTerm_of_vertices_ne h1
    rw [map_sub, capWenLin_single, capWenLin_single, capWenTerm_of_vertices_ne h0, e1, sub_self]
  · intro _ d c hd _ hb
    rw [map_add, capWenLin_single, capWenLin_single, capWenTerm_swapAdj_over hd hb, one_smul,
      one_smul, add_neg_cancel]

omit hL

/-- On a diagram on the capped strand that has no wens the signed map is the map without
signs. -/
theorem capWenTerm_cappedWord (u : List (ℕ ⊕ ℕ)) :
    capWenTerm K L (ArrowSpace.cappedWord u) = capTerm K L (ArrowSpace.cappedWord u) := by
  unfold capWenTerm
  rw [wordFrom_of_onCap (onCap_cappedWord u), capExp_map_ofEnd, pow_zero, one_smul]

/-! ### Diagrams on the capped strand are multiples of diagrams without wens -/

/-- A diagram on the capped strand is the diagram with its word and its number of arrows. -/
theorem OnCap.eq_cappedMarks (h : OnCap d w) : d = cappedMarks w d.chords.length := by
  obtain ⟨he, hv, hc, hl, hs⟩ := h
  have hch : d.chords = List.replicate d.chords.length () :=
    eq_of_length_eq_unit (by rw [List.length_replicate])
  conv_lhs => rw [← mk_eta d, he, hv, hc, hl, hs, hch]
  rfl

/-- A diagram on the capped strand is valid exactly when the arrow ends of its word are the
ends of its arrows. -/
theorem valid_cappedMarks_iff (z : List Mark) (q : ℕ) :
    (cappedMarks z q).Valid ↔ (z.filter fun x => x ≠ Mark.wen).Perm
      ((List.range q).flatMap fun c => [Mark.over c, Mark.under c]) := by
  have h1 : (cappedMarks z q).strandEnds = [End.tangle 0, End.cap 0] := rfl
  have h2 : (cappedMarks z q).skeletonEnds = [End.tangle 0, End.cap 0] := rfl
  have h3 : (cappedMarks z q).marks = z ++ [] := rfl
  have h4 : (cappedMarks z q).chords.length = q := List.length_replicate
  unfold Valid
  rw [h1, h2, h3, h4, List.append_nil]
  exact and_iff_right (List.Perm.refl _)

variable (K) in
/-- **The relation CW on the capped strand**: in the space of arrow diagrams on skeleta with
wens, a valid diagram on the capped strand equals the diagram with one more wen, next to the
cap. -/
theorem of_cappedMarks_concat_wen (z : List Mark) (q : ℕ) (hd : (cappedMarks z q).Valid) :
    ArrowSpace.of K false (cappedMarks (z ++ [Mark.wen]) q) =
      ArrowSpace.of K false (cappedMarks z q) := by
  have hd' : (cappedMarks (z ++ [Mark.wen]) q).Valid := by
    rw [valid_cappedMarks_iff] at hd ⊢
    simpa [List.filter_append] using hd
  have e : dropAt (End.cap 0) (cappedMarks (z ++ [Mark.wen]) q) = cappedMarks z q := by
    change Diagram.mk 1 [] 1 [(End.tangle 0, (z ++ [Mark.wen]).dropLast, End.cap 0)] []
      (List.replicate q ()) = _
    rw [List.dropLast_concat]
    rfl
  have hn : NextTo Mark.wen (End.cap 0) (cappedMarks (z ++ [Mark.wen]) q) :=
    ⟨(End.tangle 0, z ++ [Mark.wen], End.cap 0), List.mem_cons_self,
      Or.inr ⟨rfl, List.getLast?_concat⟩⟩
  refine ArrowSpace.of_eq_of_mem_wenMoves K hd' hd (List.mem_append_left _
    (List.mem_append_right _ (List.mem_filterMap.2 ⟨0, List.mem_range.2 Nat.zero_lt_one, ?_⟩)))
  rw [if_pos hn, e]

variable (K) in
/-- **The wens of a diagram on the capped strand cancel**: in the space of arrow diagrams on
skeleta with wens, a valid diagram on the capped strand is a multiple of the diagram on the
capped strand with the word of its arrow ends. A wen is put next to the cap when the number of
wens is odd (CW); then the wens move along the strand (FR) and cancel in pairs (W²). -/
theorem exists_of_cappedMarks_eq_smul (z : List Mark) (q : ℕ) (hd : (cappedMarks z q).Valid) :
    ∃ c : K, ArrowSpace.of K false (cappedMarks z q) =
      c • ArrowSpace.of K false (ArrowSpace.cappedWord (arrows z)) := by
  have key : ∀ z : List Mark, (cappedMarks z q).Valid → wenCount z % 2 = 0 →
      ∃ c : K, ArrowSpace.of K false (cappedMarks z q) =
        c • ArrowSpace.of K false (ArrowSpace.cappedWord (arrows z)) := by
    intro z hd he
    obtain ⟨c, e⟩ := ArrowSpace.exists_of_eq_smul_mapWords_filter K hd (fun u hu => by
      have hu' : u ∈ [z] ++ [] := hu
      rw [List.append_nil, List.mem_singleton] at hu'
      rw [hu']
      exact he)
    refine ⟨c, ?_⟩
    have hon : OnCap ((cappedMarks z q).mapWords fun w => w.filter fun x => x ≠ Mark.wen)
        (z.filter fun x => x ≠ Mark.wen) := ⟨rfl, rfl, rfl, rfl, rfl⟩
    have hv : ((cappedMarks z q).mapWords fun w => w.filter fun x => x ≠ Mark.wen).Valid :=
      (valid_mapWords_iff fun u => by
        rw [List.filter_filter]
        simp only [Bool.and_self]).2 hd
    have hwf : ((cappedMarks z q).mapWords fun w => w.filter fun x => x ≠ Mark.wen).WenFree := by
      intro hmem
      have hmem' : Mark.wen ∈ (z.filter fun x => x ≠ Mark.wen) ++ [] := hmem
      rw [List.append_nil] at hmem'
      simpa using (List.mem_filter.1 hmem').2
    rw [e, eq_cappedWord_of_onCap hv hwf hon, arrows_filter]
  by_cases he : wenCount z % 2 = 0
  · exact key z hd he
  · have hd' : (cappedMarks (z ++ [Mark.wen]) q).Valid := by
      rw [valid_cappedMarks_iff] at hd ⊢
      simpa [List.filter_append] using hd
    have he' : wenCount (z ++ [Mark.wen]) % 2 = 0 := by
      unfold wenCount at he ⊢
      rw [List.count_append, List.count_singleton_self]
      omega
    obtain ⟨c, e⟩ := key (z ++ [Mark.wen]) hd' he'
    refine ⟨c, ?_⟩
    rw [← of_cappedMarks_concat_wen K z q hd, e, arrows_append]
    exact congrArg (fun u => c • ArrowSpace.of K false (ArrowSpace.cappedWord u))
      (List.append_nil _)

/-- Which diagrams lie on the skeleton of the cap, with wens: an arrow diagram that has the
numbers of tangle ends, of vertices, of caps and of closed components of the cap, and its edge,
has the skeleton of the capped strand; its strand may carry any number of wens. -/
theorem capped_of_counts (hl : d.loops.length = (cap : Diagram Bool).loops.length)
    (he : d.ends = (cap : Diagram Bool).ends)
    (hv : d.vertices.length = (cap : Diagram Bool).vertices.length)
    (hc : d.caps = (cap : Diagram Bool).caps)
    (hp : d.edgeParities.Perm (cap : Diagram Bool).edgeParities) : Capped d := by
  have ha : (d.strands.map fun s => (s.1, s.2.2)).Perm [(End.tangle 0, End.cap 0)] := by
    have h := hp.map fun e : End × Bool × End => (e.1, e.2.2)
    rwa [← arcs_eq_map_edgeParities] at h
  exact ⟨he, List.eq_nil_of_length_eq_zero hv, hc, List.eq_nil_of_length_eq_zero hl,
    List.perm_singleton.1 ha⟩

end CappedStrand

namespace ArrowSpace

open CappedStrand

open WKnot.ArrowSpace (killArrow)

/-! ### The signed map on the space of arrow diagrams -/

section Map

variable (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
  (L : ArrowAlgebra K 1 →ₗ[K] V)
  (hL : ∀ D : StrandDiagram 1, (∃ (u : List (ℕ ⊕ ℕ)) (a : ℕ), D.1 0 = u ++ [Sum.inr a]) →
    L (ArrowAlgebra.of K D) = 0)

/-- The linear map on the space of arrow diagrams on skeleta with wens given by a linear map
`L` on the algebra of arrow diagrams on one strand that vanishes on the classes of the
diagrams whose top end is an arrow head: the class of a valid diagram on the capped strand is
sent to the value of `L` on the class of the diagram of its arrow ends, with the sign `-1` for
every pair of a wen and an arrow tail between this wen and the cap, and the class of every
other diagram to zero. -/
noncomputable def capMapWen : Raw K false →ₗ[K] V :=
  (ideal K false).liftQ (capWenLin K L) (by
    rw [ideal_eq_span]
    exact Submodule.span_le.2 fun r hr =>
      LinearMap.mem_ker.2 (capWenLin_eq_zero_of_mem_arrowRel hL hr))

/-- The value of the signed map of the capped strand on the class of a diagram. -/
theorem capMapWen_of (d : Diagram Unit) :
    capMapWen K L hL (of K false d) = capWenTerm K L d := by
  change capWenLin K L (Finsupp.single d 1) = _
  rw [capWenLin_single, one_smul]

/-- On the class of a diagram without wens on the capped strand, the signed map is the map for
orientable skeleta. -/
theorem capMapWen_of_cappedWord (u : List (ℕ ⊕ ℕ)) :
    capMapWen K L hL (of K false (cappedWord u)) = capMap K L hL (of K true (cappedWord u)) := by
  rw [capMapWen_of, capMap_of, capWenTerm_cappedWord]

end Map

/-! ### The weight of arrow diagrams on the capped strand, with wens -/

/-- The **weight of arrow diagrams on the capped strand**, a linear map on the space of arrow
diagrams on skeleta with wens: the class of a valid diagram on the capped strand is sent to the
weight of the word of its arrow ends with the variable `X 0` set to zero, with the sign `-1`
for every pair of a wen and an arrow tail between this wen and the cap, and the class of every
other diagram to zero. -/
noncomputable def cappedWeightWen : Raw ℚ false →ₗ[ℚ] MvPolynomial ℕ ℚ :=
  capMapWen ℚ capWeight.toLinearMap capWeight_of_head

/-- The weight of the class of a diagram without wens on the capped strand is its weight for
orientable skeleta. -/
theorem cappedWeightWen_of_cappedWord (u : List (ℕ ⊕ ℕ)) :
    cappedWeightWen (of ℚ false (cappedWord u)) = cappedWeight (of ℚ true (cappedWord u)) :=
  capMapWen_of_cappedWord ℚ _ _ u

/-- The weight of an arrow diagram on one strand placed on the capped strand, for skeleta with
wens, is its weight with the variable `X 0` set to zero. -/
theorem cappedWeightWen_capPlace (x : ArrowAlgebra ℚ 1) :
    cappedWeightWen (capPlace ℚ false x) = capWeight x := by
  have key : cappedWeightWen.comp (capPlace ℚ false) = capWeight.toLinearMap := by
    refine ArrowAlgebra.linearMap_ext ℚ fun D => ?_
    rw [LinearMap.comp_apply, capPlace_of, cappedWeightWen_of_cappedWord,
      cappedWeight_of_cappedWord, AlgHom.toLinearMap_apply, capWeight_of]
  exact DFunLike.congr_fun key x

/-- **There are no relations between the wheels on the capped strand, with wens**: the weight
of the wheel with `k + 2` spokes on the capped strand, the alternating sum of the classes of
the diagrams of its `2 ^ (k + 2)` words, is the variable `X (k + 1)`. -/
theorem cappedWeightWen_wheel (k : ℕ) :
    cappedWeightWen (∑ s : Finset (Fin (k + 2)), ((-1) ^ s.card : ℚ) •
      of ℚ false (cappedWord ((WKnot.wheelWord (k + 2) s).map (Sum.map Fin.val Fin.val)))) =
        MvPolynomial.X (k + 1) := by
  rw [← cappedWeight_wheel k, map_sum, map_sum]
  exact Finset.sum_congr rfl fun s _ => by
    rw [map_smul, map_smul, cappedWeightWen_of_cappedWord]

/-- **The weight is one to one on the arrow diagrams placed on the capped strand**, in the
space of arrow diagrams on skeleta with wens. -/
theorem injOn_cappedWeightWen_range_capPlace :
    Set.InjOn cappedWeightWen (LinearMap.range (capPlace ℚ false) : Set (Raw ℚ false)) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
  rw [cappedWeightWen_capPlace, cappedWeightWen_capPlace] at h
  have h0 : capWeight (x - y) = 0 := by rw [map_sub, h, sub_self]
  have h1 := capPlace_eq_zero_of_capWeight_eq_zero false h0
  rw [map_sub, sub_eq_zero] at h1
  exact h1

/-- **The arrow diagrams on the capped strand are arrow diagrams on one strand, with wens**:
every element of the space of arrow diagrams of degree `m` on the skeleton of the cap, for
w-tangled foams, is an element of degree `m` of the algebra of arrow diagrams on one strand,
placed on the capped strand. -/
theorem part_cap_le_map_capPlace_wen (K : Type*) [Field K] (m : ℕ) :
    part K false (wTF.gen (Sum.inl (Sum.inr (Sum.inr ())))).1 m ≤
      (ArrowAlgebra.degreePart K 1 m).map (capPlace K false) := by
  intro x hx
  obtain ⟨y, rfl, hy⟩ := exists_mk_eq_of_mem_part_false_of_mk_eq K _ m hx (e := cap) rfl
  have hsum : mk K false y = ∑ d ∈ y.support, y d • of K false d :=
    map_mk_eq_sum K false LinearMap.id y
  rw [hsum]
  refine Submodule.sum_mem _ fun d hd => Submodule.smul_mem _ _ ?_
  obtain ⟨hv, hm, hl, he, hvl, hc, hp⟩ := hy d hd
  obtain ⟨w, hw⟩ := (capped_of_counts hl he hvl hc hp).exists_onCap
  have hv' := hv
  rw [hw.eq_cappedMarks] at hv'
  obtain ⟨c, e⟩ := exists_of_cappedMarks_eq_smul K w d.chords.length hv'
  rw [← hw.eq_cappedMarks] at e
  rw [e]
  refine Submodule.smul_mem _ _ ⟨ArrowAlgebra.of K (StrandDiagram.ofWord fun _ : Fin 1 =>
    VertexPush.arrows w), Submodule.subset_span ⟨_, (degree_ofWord_arrows hv hw).trans hm, rfl⟩,
    ?_⟩
  rw [capPlace_of, StrandDiagram.ofWord_val (hw.isValid hv).2]

/-- **The weight is one to one on the arrow diagrams on the capped strand, with wens**: two
elements of the space of arrow diagrams of degree `m` on the skeleton of the cap, for
w-tangled foams, with the same weight are equal. -/
theorem injOn_cappedWeightWen_part_cap (m : ℕ) :
    Set.InjOn cappedWeightWen
      (part ℚ false (wTF.gen (Sum.inl (Sum.inr (Sum.inr ())))).1 m : Set (Raw ℚ false)) :=
  injOn_cappedWeightWen_range_capPlace.mono fun x hx => by
    obtain ⟨a, -, rfl⟩ := part_cap_le_map_capPlace_wen ℚ m hx
    exact ⟨a, rfl⟩

/-- The weights of the arrow diagrams of degree `m` on the capped strand, with wens, are
polynomials in the variables `X 1, X 2, …` that are homogeneous of degree `m`, the variable
`X i` having degree `i + 1`. -/
theorem map_cappedWeightWen_part_cap_le (m : ℕ) :
    (part ℚ false (wTF.gen (Sum.inl (Sum.inr (Sum.inr ())))).1 m).map cappedWeightWen ≤
      (MvPolynomial.supported ℚ {i : ℕ | i ≠ 0}).toSubmodule ⊓
        MvPolynomial.weightedHomogeneousSubmodule ℚ (fun i : ℕ => i + 1) m := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨a, ha, rfl⟩ := part_cap_le_map_capPlace_wen ℚ m hx
  rw [cappedWeightWen_capPlace]
  exact capWeight_mem ha

/-- **There is no arrow diagram of degree one on the capped strand but zero, with wens**: the
space of arrow diagrams of degree `1` on the skeleton of the cap, for w-tangled foams, is
zero. -/
theorem part_cap_one_wen : part ℚ false (wTF.gen (Sum.inl (Sum.inr (Sum.inr ())))).1 1 = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  have hmem := map_cappedWeightWen_part_cap_le 1 (Submodule.mem_map_of_mem hx)
  have h0 : cappedWeightWen x = 0 :=
    eq_zero_of_mem_supported_of_isWeightedHomogeneous_one hmem.1 hmem.2
  exact injOn_cappedWeightWen_part_cap 1 hx (Submodule.zero_mem _) (h0.trans (map_zero _).symm)

/-! ### The family of diagrams on the capped strand, with wens -/

section Family

variable (K : Type*) [Field K]

/-- Two valid arrow diagrams on skeleta of w-tangled foams, joined by a wiring diagram with two
inputs, give an arrow diagram on the skeleton of the output, and the numbers of arrows add
up. -/
theorem of_rewire_two_mem_part_wen {i j out : List Bool} (D : WiringDiagram [i, j] out)
    {s t r : skeletonSig.Kind} {p q : ℕ} {x y : Diagram Unit}
    (hx : of K false x ∈ part K false s p) (hy : of K false y ∈ part K false t q)
    (hxv : x.Valid) (hyv : y.Valid)
    (hr : skeletonSig.cod (@Sum.inl (_ × List skeletonSig.Kind)
      ((End ⊕ End ⊕ End) × skeletonSig.Kind) (⟨_, _, D⟩, [s, t])) = r) :
    of K false (Diagram.rewire D (Diagram.juxt x (Diagram.juxt y Diagram.empty))) ∈
      part K false r (p + q) := by
  subst hr
  obtain ⟨a, ha, hax⟩ := Submodule.mem_map.1 hx
  obtain ⟨b, hb, hby⟩ := Submodule.mem_map.1 hy
  have h := rewireLin_mem_combOn K _ _ _ _ _ ⟨_, _, D⟩ [s, t] ![p, q] ![a, b] (by
    intro l
    match l with
    | ⟨0, _⟩ => exact ha
    | ⟨1, _⟩ => exact hb)
  have h1 : (∑ l : Fin [s, t].length, (![p, q] : Fin 2 → ℕ) l) = p + q := Fin.sum_univ_two _
  rw [h1] at h
  have h2 := Submodule.mem_map_of_mem (f := mk K false) h
  have h3 : mk K false (rewireLin K D ((List.ofFn (![a, b] : Fin [s, t].length → _)).foldr
      (fun x z => juxtLin K x z) (Finsupp.single Diagram.empty 1))) =
      of K false (Diagram.rewire D (Diagram.juxt x (Diagram.juxt y Diagram.empty))) := by
    change rewire K false D (juxt K false (mk K false a)
      (juxt K false (mk K false b) (of K false Diagram.empty))) = _
    rw [hax, hby, juxt_of K false hyv valid_empty, juxt_of K false hxv (hyv.juxt valid_empty),
      rewire_of K false D (hxv.juxt (hyv.juxt valid_empty))]
  rw [h3] at h2
  exact h2

end Family

/-- The skeleton of the output of a wiring diagram with two inputs, on skeleta of w-tangled
foams given by valid foam diagrams: it is the skeleton of a valid foam diagram `C` as soon as
the wiring diagram, acting on the two diagrams, gives a diagram with the same edges and wens
as `C`. -/
theorem cod_rewire_two_eq_wen {i j out : List Bool} (D : WiringDiagram [i, j] out)
    {s t r : skeletonSig.Kind} {A B C : Diagram Bool} (hs : s.1 = Quot.mk _ A)
    (ht : t.1 = Quot.mk _ B) (hr : r.1 = Quot.mk _ C) (hA : A.Valid) (hB : B.Valid)
    (hC : C.Valid)
    (hsk : ((Diagram.rewire D (Diagram.juxt A (Diagram.juxt B Diagram.empty))).skeleton :
      Diagram Bool) = C.skeleton) :
    skeletonSig.cod (@Sum.inl (_ × List skeletonSig.Kind)
      ((End ⊕ End ⊕ End) × skeletonSig.Kind) (⟨_, _, D⟩, [s, t])) = r := by
  apply Subtype.ext
  rw [hr]
  change Skeleton.rewire D (Skeleton.juxt s.1 (Skeleton.juxt t.1 (Quot.mk _ Diagram.empty))) = _
  rw [hs, ht]
  change Quot.mk _ (properOp (Diagram.rewire D) (properJuxt A (properJuxt B Diagram.empty))) = _
  have hv := hA.juxt (hB.juxt valid_empty)
  rw [properJuxt_of_valid hB valid_empty, properJuxt_of_valid hA (hB.juxt valid_empty),
    properOp_of_valid hv (hv.rewire D),
    ← mk_skeleton_eq_mk (M := WRel) (u := foamAux) _ (hv.rewire D), hsk,
    mk_skeleton_eq_mk (M := WRel) (u := foamAux) _ hC]

/-- Stacking two diagrams on the skeleton of the crossing gives a diagram on this skeleton. -/
theorem cod_wStack_wen :
    skeletonSig.cod (@Sum.inl (_ × List skeletonSig.Kind)
      ((End ⊕ End ⊕ End) × skeletonSig.Kind)
      (⟨_, _, wStack⟩, [(wTF.gen (Sum.inl (Sum.inl true))).1,
        (wTF.gen (Sum.inl (Sum.inl true))).1])) = (wTF.gen (Sum.inl (Sum.inl true))).1 :=
  cod_rewire_two_eq_wen wStack (A := crossing true) (B := crossing true) (C := crossing true)
    rfl rfl rfl (by decide) (by decide) (by decide) (by decide)

/-- Stacking two diagrams on the skeleton of the crossing, the second one with its strands
exchanged, gives a diagram on this skeleton. -/
theorem cod_wStackX_wen :
    skeletonSig.cod (@Sum.inl (_ × List skeletonSig.Kind)
      ((End ⊕ End ⊕ End) × skeletonSig.Kind)
      (⟨_, _, wStackX⟩, [(wTF.gen (Sum.inl (Sum.inl true))).1,
        (wTF.gen (Sum.inl (Sum.inl true))).1])) = (wTF.gen (Sum.inl (Sum.inl true))).1 :=
  cod_rewire_two_eq_wen wStackX (A := crossing true) (B := crossing true) (C := crossing true)
    rfl rfl rfl (by decide) (by decide) (by decide) (by decide)

/-- Closing a diagram on the skeleton of the crossing onto a diagram on the skeleton of the
cap gives a diagram on the skeleton of the cap. -/
theorem cod_wClose_wen :
    skeletonSig.cod (@Sum.inl (_ × List skeletonSig.Kind)
      ((End ⊕ End ⊕ End) × skeletonSig.Kind)
      (⟨_, _, wClose⟩, [(wTF.gen (Sum.inl (Sum.inl true))).1,
        (wTF.gen (Sum.inl (Sum.inr (Sum.inr ())))).1])) =
          (wTF.gen (Sum.inl (Sum.inr (Sum.inr ())))).1 :=
  cod_rewire_two_eq_wen wClose (A := crossing true) (B := cap) (C := cap)
    rfl rfl rfl (by decide) (by decide) (by decide) (by decide)

section Family

variable (K : Type*) [Field K]

/-- The single arrow between two strands is an arrow diagram of degree `1` on the skeleton of
the crossing, for w-tangled foams. -/
theorem of_crossing_mem_part_wen :
    of K false (crossing ()) ∈ part K false (wTF.gen (Sum.inl (Sum.inl true))).1 1 :=
  Submodule.mem_map_of_mem (gen_mem_combOn K _ foamGen _ _ _ (Sum.inl (Sum.inl true)))

/-- The product of `k + 1` arrows from the first strand to the second is an arrow diagram of
degree `k + 1` on the skeleton of the crossing, for w-tangled foams. -/
theorem of_twoStrands_mem_part_wen (k : ℕ) :
    of K false (twoStrands ((List.range (k + 1)).map Mark.over)
      ((List.range (k + 1)).map Mark.under) (k + 1)) ∈
        part K false (wTF.gen (Sum.inl (Sum.inl true))).1 (k + 1) := by
  have hc : crossing () = twoStrands [Mark.over 0] [Mark.under 0] 1 := rfl
  induction k with
  | zero => exact of_crossing_mem_part_wen K
  | succ k ih =>
    have h1 : [Mark.over 0].map (Mark.map (· + (k + 1))) = [Mark.over (k + 1)] :=
      congrArg (fun n => [Mark.over n]) (Nat.zero_add (k + 1))
    have h2 : [Mark.under 0].map (Mark.map (· + (k + 1))) = [Mark.under (k + 1)] :=
      congrArg (fun n => [Mark.under n]) (Nat.zero_add (k + 1))
    have e : Diagram.rewire wStack (Diagram.juxt
        (twoStrands ((List.range (k + 1)).map Mark.over) ((List.range (k + 1)).map Mark.under)
          (k + 1)) (Diagram.juxt (crossing ()) Diagram.empty)) =
        twoStrands ((List.range (k + 1 + 1)).map Mark.over)
          ((List.range (k + 1 + 1)).map Mark.under) (k + 1 + 1) := by
      rw [hc, rewire_wStack, h1, h2, List.range_succ (n := k + 1), List.map_append,
        List.map_append]
      rfl
    have hcv : (crossing ()).Valid := by decide
    have h3 := of_rewire_two_mem_part_wen K wStack ih (of_crossing_mem_part_wen K)
      (of_twoStrands_mem_part ℚ k).1 hcv cod_wStack_wen
    rw [← e]
    exact h3

/-- The product of `k + 1` arrows from the first strand to the second and of one arrow back
is an arrow diagram of degree `k + 2` on the skeleton of the crossing, for w-tangled foams. -/
theorem of_twoStrands_chain_mem_part_wen (k : ℕ) :
    of K false (twoStrands ((List.range (k + 1)).map Mark.over ++ [Mark.under (k + 1)])
      ((List.range (k + 1)).map Mark.under ++ [Mark.over (k + 1)]) (k + 2)) ∈
        part K false (wTF.gen (Sum.inl (Sum.inl true))).1 (k + 2) := by
  have hc : crossing () = twoStrands [Mark.over 0] [Mark.under 0] 1 := rfl
  have h1 : [Mark.over 0].map (Mark.map (· + (k + 1))) = [Mark.over (k + 1)] :=
    congrArg (fun n => [Mark.over n]) (Nat.zero_add (k + 1))
  have h2 : [Mark.under 0].map (Mark.map (· + (k + 1))) = [Mark.under (k + 1)] :=
    congrArg (fun n => [Mark.under n]) (Nat.zero_add (k + 1))
  have e : Diagram.rewire wStackX (Diagram.juxt
      (twoStrands ((List.range (k + 1)).map Mark.over) ((List.range (k + 1)).map Mark.under)
        (k + 1)) (Diagram.juxt (crossing ()) Diagram.empty)) =
      twoStrands ((List.range (k + 1)).map Mark.over ++ [Mark.under (k + 1)])
        ((List.range (k + 1)).map Mark.under ++ [Mark.over (k + 1)]) (k + 2) := by
    rw [hc, rewire_wStackX, h1, h2]
  have hcv : (crossing ()).Valid := by decide
  have h3 := of_rewire_two_mem_part_wen K wStackX (of_twoStrands_mem_part_wen K k)
    (of_crossing_mem_part_wen K) (of_twoStrands_mem_part ℚ k).1 hcv cod_wStackX_wen
  rw [← e]
  exact h3

/-- **The diagrams of the family are arrow diagrams on the capped strand, with wens**: for a
list `ks` of numbers, the diagram on the capped strand with the word `wheelChains ks` is an
arrow diagram on the skeleton of the cap, for w-tangled foams, whose degree is the sum of the
numbers `k + 2` for `k` in the list. -/
theorem of_cappedWord_wheelChains_mem_part_wen (ks : List ℕ) :
    of K false (cappedWord (wheelChains ks)) ∈
      part K false (wTF.gen (Sum.inl (Sum.inr (Sum.inr ())))).1 (ks.map (· + 2)).sum := by
  induction ks with
  | nil =>
    have e : cappedWord (wheelChains []) = (cap : Diagram Unit) := rfl
    rw [e]
    exact Submodule.mem_map_of_mem
      (gen_mem_combOn K _ foamGen _ _ _ (Sum.inl (Sum.inr (Sum.inr ()))))
  | cons k ks ih =>
    have h3 := of_rewire_two_mem_part_wen K wClose (of_twoStrands_chain_mem_part_wen K k) ih
      (of_twoStrands_chain_mem_part ℚ k).1 (of_cappedWord_wheelChains_mem_part ℚ ks).1
      cod_wClose_wen
    rw [cappedWord_wheelChains_cons, List.map_cons, List.sum_cons]
    exact h3

end Family

/-! ### Lemma 4.5 for the w-tangled foams -/

/-- Every monomial in the variables `X 1, X 2, …` is the weight of an arrow diagram on the
capped strand, for w-tangled foams, of the degree of the monomial. -/
theorem monomial_mem_map_cappedWeightWen (d : ℕ →₀ ℕ) (hd : d 0 = 0) :
    MvPolynomial.monomial d (1 : ℚ) ∈
      (part ℚ false (wTF.gen (Sum.inl (Sum.inr (Sum.inr ())))).1
        (Finsupp.weight (fun i : ℕ => i + 1) d)).map cappedWeightWen := by
  obtain ⟨ks, c, h1, h3⟩ := exists_monomial_eq_smul_cappedWeight d hd
  have hmem := of_cappedWord_wheelChains_mem_part_wen ℚ ks
  rw [h1] at hmem
  rw [h3, ← cappedWeightWen_of_cappedWord]
  exact Submodule.smul_mem _ _ (Submodule.mem_map_of_mem hmem)

/-- **The weights of the arrow diagrams of degree `m` on the capped strand, with wens, are the
polynomials in the wheels of degree `m`**: the polynomials in the variables `X 1, X 2, …` that
are homogeneous of degree `m`, the variable `X i` having degree `i + 1`. -/
theorem map_cappedWeightWen_part_cap (m : ℕ) :
    (part ℚ false (wTF.gen (Sum.inl (Sum.inr (Sum.inr ())))).1 m).map cappedWeightWen =
      (MvPolynomial.supported ℚ {i : ℕ | i ≠ 0}).toSubmodule ⊓
        MvPolynomial.weightedHomogeneousSubmodule ℚ (fun i : ℕ => i + 1) m := by
  refine le_antisymm (map_cappedWeightWen_part_cap_le m)
    (supported_inf_weightedHomogeneousSubmodule_le fun d hd0 hw => ?_)
  rw [← hw]
  exact monomial_mem_map_cappedWeightWen d hd0

/-- **The arrow diagrams of degree `m` on the capped strand, with wens, are the arrow diagrams
of degree `m` on one strand, placed on the capped strand**: the space of arrow diagrams of
degree `m` on the skeleton of the cap, for w-tangled foams, is the image of the part of degree
`m` of the algebra of arrow diagrams on one strand. -/
theorem part_cap_eq_map_capPlace_wen (m : ℕ) :
    part ℚ false (wTF.gen (Sum.inl (Sum.inr (Sum.inr ())))).1 m =
      (ArrowAlgebra.degreePart ℚ 1 m).map (capPlace ℚ false) := by
  refine le_antisymm (part_cap_le_map_capPlace_wen ℚ m) ?_
  rintro _ ⟨a, ha, rfl⟩
  have hmem : capWeight a ∈
      (part ℚ false (wTF.gen (Sum.inl (Sum.inr (Sum.inr ())))).1 m).map cappedWeightWen := by
    rw [map_cappedWeightWen_part_cap]
    exact capWeight_mem ha
  obtain ⟨x, hx, hxa⟩ := hmem
  obtain ⟨b, -, rfl⟩ := part_cap_le_map_capPlace_wen ℚ m hx
  have h := injOn_cappedWeightWen_range_capPlace ⟨b, rfl⟩ ⟨a, rfl⟩
    (hxa.trans (cappedWeightWen_capPlace a).symm)
  rw [← h]
  exact hx

/-- Every arrow diagram on one strand, placed on the capped strand, is an arrow diagram on the
skeleton of the cap for w-tangled foams, of the degree of the diagram. -/
theorem of_cappedWord_mem_part_wen (D : StrandDiagram 1) :
    of ℚ false (cappedWord (D.1 0)) ∈
      part ℚ false (wTF.gen (Sum.inl (Sum.inr (Sum.inr ())))).1 D.degree := by
  rw [part_cap_eq_map_capPlace_wen, ← capPlace_of]
  exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨D, rfl, rfl⟩)

/-- **Lemma 4.5 of Bar-Natan and Dancso, for the w-tangled foams: the arrow diagrams on the
capped strand are the polynomials in the wheels `w_k`, `k ≥ 2`.** There is a linear map on the
space of arrow diagrams on skeleta with wens that sends the class of a diagram on one strand,
placed on the capped strand, to the weight of its word with the variable `X 0` set to zero,
that is one to one on the space of arrow diagrams of every degree `m` on the skeleton of the
cap, that maps this space onto the polynomials in the variables `X 1, X 2, …` that are
homogeneous of degree `m`, the variable `X i` having degree `i + 1`, and that sends the wheel
with `k + 2` spokes to the variable `X (k + 1)`. -/
theorem exists_cappedWeight_wen : ∃ Φ : Raw ℚ false →ₗ[ℚ] MvPolynomial ℕ ℚ,
    (∀ D : StrandDiagram 1, Φ (of ℚ false (cappedWord (D.1 0))) =
      killArrow (WKnot.wordWeight (D.1 0))) ∧
    (∀ m, Set.InjOn Φ (part ℚ false (wTF.gen (Sum.inl (Sum.inr (Sum.inr ())))).1 m)) ∧
    (∀ m, (part ℚ false (wTF.gen (Sum.inl (Sum.inr (Sum.inr ())))).1 m).map Φ =
      (MvPolynomial.supported ℚ {i : ℕ | i ≠ 0}).toSubmodule ⊓
        MvPolynomial.weightedHomogeneousSubmodule ℚ (fun i : ℕ => i + 1) m) ∧
    ∀ k : ℕ, Φ (∑ s : Finset (Fin (k + 2)), ((-1) ^ s.card : ℚ) •
      of ℚ false (cappedWord ((WKnot.wheelWord (k + 2) s).map (Sum.map Fin.val Fin.val)))) =
        MvPolynomial.X (k + 1) :=
  ⟨cappedWeightWen, fun D => (cappedWeightWen_of_cappedWord (D.1 0)).trans
    (cappedWeight_of_cappedWord D), injOn_cappedWeightWen_part_cap,
    map_cappedWeightWen_part_cap, cappedWeightWen_wheel⟩

/-- **The space of arrow diagrams of degree two on the capped strand, with wens, has dimension
one**: it is spanned by the wheel with two spokes. -/
theorem finrank_part_cap_two_wen :
    Module.finrank ℚ (part ℚ false (wTF.gen (Sum.inl (Sum.inr (Sum.inr ())))).1 2) = 1 := by
  have hinj : Function.Injective (cappedWeightWen.domRestrict
      (part ℚ false (wTF.gen (Sum.inl (Sum.inr (Sum.inr ())))).1 2)) := by
    intro x y h
    exact Subtype.ext (injOn_cappedWeightWen_part_cap 2 x.2 y.2 h)
  have hr : LinearMap.range (cappedWeightWen.domRestrict
      (part ℚ false (wTF.gen (Sum.inl (Sum.inr (Sum.inr ())))).1 2)) =
        Submodule.span ℚ {(MvPolynomial.X 1 : MvPolynomial ℕ ℚ)} := by
    rw [LinearMap.range_domRestrict, map_cappedWeightWen_part_cap,
      supported_inf_weightedHomogeneousSubmodule_two]
  rw [← LinearMap.finrank_range_of_inj hinj, hr]
  exact finrank_span_singleton (MvPolynomial.X_ne_zero 1)

end ArrowSpace

end WFoamB
