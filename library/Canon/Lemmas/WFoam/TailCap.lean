import Canon.Lemmas.WFoam.ArrowFlowRel

/-!
# An arrow tail next to a cap survives in the space of arrow diagrams

The diagram on two strands, one of them capped, with one arrow whose tail is on the capped
strand and whose head is on the other strand, has a class different from zero in the space
of arrow diagrams on foam skeleta, over every field of characteristic zero
(`ArrowSpace.of_tail_cap_ne_zero`): the relation CP kills an arrow head next to a cap, not
an arrow tail.

The subspace that is divided out lies in the sum of the subspace `ArrowFlow.Nc` on which
all weights vanish and of the span `ArrowSpace.capWenSpan` of the cap twists
(`ArrowFlow.ideal_le_sup`). A weight is not invariant under a cap twist: the twist at a cap
has, on the weight, the effect of changing the sign of the first component of the pair of
functions at this cap (`ArrowFlow.Vc_capWen`). The sum `ArrowFlow.Ws` of the weights over
all changes of sign at the caps of the diagram is invariant (`ArrowFlow.Ws_capWen`), so the
linear form `ArrowFlow.capForm` that it defines vanishes on both summands
(`ArrowFlow.capForm_eq_zero_of_mem_ideal`). On the diagram above it takes the value `1`
for a suitable pair of functions (`ArrowFlow.Ws_tailCap`).
-/

namespace WFoamB

open Diagram

namespace ArrowFlow

variable {K : Type*} [Field K]

/-! ### Pairs of functions with the sign changed at some caps -/

/-- The sign `-1` at the caps whose numbers are in `S`, and `1` at the other ends. -/
def capSign (K : Type*) [Field K] (S : Finset ℕ) : End → K
  | End.tangle _ => 1
  | End.leg _ _ => 1
  | End.cap c => if c ∈ S then -1 else 1

/-- The sign at the caps squares to `1`. -/
theorem capSign_mul_self (S : Finset ℕ) (e : End) : capSign K S e * capSign K S e = 1 := by
  rcases e with i | ⟨v, l⟩ | c
  · exact one_mul 1
  · exact one_mul 1
  · change (if c ∈ S then (-1 : K) else 1) * (if c ∈ S then (-1 : K) else 1) = 1
    split_ifs <;> simp

/-- The sign for the symmetric difference of two sets of caps is the product of the signs. -/
theorem capSign_symmDiff (S T : Finset ℕ) (e : End) :
    capSign K (symmDiff S T) e = capSign K S e * capSign K T e := by
  rcases e with i | ⟨v, l⟩ | c
  · exact (one_mul 1).symm
  · exact (one_mul 1).symm
  · change (if c ∈ symmDiff S T then (-1 : K) else 1) =
      (if c ∈ S then (-1 : K) else 1) * (if c ∈ T then (-1 : K) else 1)
    by_cases hS : c ∈ S <;> by_cases hT : c ∈ T <;> simp [Finset.mem_symmDiff, hS, hT]

/-- The sign for one cap: `-1` at this cap and `1` at the other ends. -/
theorem capSign_singleton (c : ℕ) (e : End) :
    capSign K {c} e = if e = End.cap c then -1 else 1 := by
  rcases e with i | ⟨v, l⟩ | c'
  · exact (if_neg (fun h => by cases h)).symm
  · exact (if_neg (fun h => by cases h)).symm
  · change (if c' ∈ ({c} : Finset ℕ) then (-1 : K) else 1) =
      if End.cap c' = End.cap c then -1 else 1
    by_cases h : c' = c
    · rw [if_pos (Finset.mem_singleton.2 h), if_pos (by rw [h])]
    · rw [if_neg fun h' => h (Finset.mem_singleton.1 h'), if_neg fun h' => h (End.cap_inj.1 h')]

/-- The sign for no cap is `1`. -/
theorem capSign_empty (e : End) : capSign K ∅ e = 1 := by
  rcases e with i | ⟨v, l⟩ | c
  · rfl
  · rfl
  · change (if c ∈ (∅ : Finset ℕ) then (-1 : K) else 1) = 1
    rw [if_neg (Finset.notMem_empty c)]

/-- The pair of functions `θ` with the sign of the first component changed at the caps whose
numbers are in `S`. -/
def flipCaps (S : Finset ℕ) (θ : End → K × K) (e : End) : K × K :=
  (capSign K S e * (θ e).1, (θ e).2)

/-- Changing the sign at the caps of `S` and then at the caps of `T` is changing it at the
caps of their symmetric difference. -/
theorem flipCaps_flipCaps (S T : Finset ℕ) (θ : End → K × K) :
    flipCaps T (flipCaps S θ) = flipCaps (symmDiff S T) θ := by
  funext e
  refine Prod.ext ?_ rfl
  change capSign K T e * (capSign K S e * (θ e).1) = capSign K (symmDiff S T) e * (θ e).1
  rw [capSign_symmDiff]
  ring

/-- Changing the sign at no cap does not change the pair of functions. -/
theorem flipCaps_empty (θ : End → K × K) : flipCaps ∅ θ = θ := by
  funext e
  unfold flipCaps
  rw [capSign_empty, one_mul]

/-- Changing the sign at caps does not change the values at the legs of the vertices. -/
theorem flipCaps_leg (S : Finset ℕ) (θ : End → K × K) (v : ℕ) (l : Leg) :
    flipCaps S θ (End.leg v l) = θ (End.leg v l) :=
  Prod.ext (one_mul _) rfl

/-! ### The weight of a cap twist -/

/-- The parity of the number of wens of a twisted strand. -/
theorem neg_one_pow_wenCount_capWenStrand (c : ℕ) (s : Strand) :
    (-1 : K) ^ wenCount (capWenStrand c s).2.1 =
      capSign K {c} s.1 * capSign K {c} s.2.2 * (-1) ^ wenCount s.2.1 := by
  have e : ∀ p : Prop, [Decidable p] →
      (-1 : K) ^ wenCount (if p then [Mark.wen] else []) = if p then -1 else 1 := by
    intro p _
    split_ifs
    · rw [wenCount_wen, wenCount_nil, zero_add, pow_one]
    · rw [wenCount_nil, pow_zero]
  rw [capSign_singleton, capSign_singleton]
  unfold capWenStrand
  rw [wenCount_append, wenCount_append, pow_add, pow_add, e, e]
  ring

/-- The sign of a twisted strand. -/
theorem chi_capWenStrand (vs : List Bool) (c : ℕ) (s : Strand) :
    chi K vs (capWenStrand c s) = capSign K {c} s.1 * capSign K {c} s.2.2 * chi K vs s := by
  unfold chi
  rw [neg_one_pow_wenCount_capWenStrand]
  change tau K vs s.1 * _ * tau K vs s.2.2 = _
  ring

/-- A wen at the end of a word does not change its weight. -/
theorem wordWt_append_wen (Φ Γ : K) (w : List Mark) :
    wordWt Φ Γ (w ++ [Mark.wen]) = wordWt Φ Γ w := by
  rw [wordWt_append, wordWt_wen, wordWt_nil, mul_one]

/-- The weight of the word of a twisted strand. -/
theorem wordWt_capWenStrand (Φ Γ : K) (c : ℕ) (s : Strand) :
    wordWt Φ Γ (capWenStrand c s).2.1 = wordWt (capSign K {c} s.1 * Φ) Γ s.2.1 := by
  rw [capSign_singleton]
  unfold capWenStrand
  by_cases h1 : s.1 = End.cap c <;> by_cases h2 : s.2.2 = End.cap c
  · simp only [if_pos h1, if_pos h2]
    rw [wordWt_append_wen, List.singleton_append, wordWt_wen, neg_one_mul]
  · simp only [if_pos h1, if_neg h2, List.append_nil]
    rw [List.singleton_append, wordWt_wen, neg_one_mul]
  · simp only [if_neg h1, if_pos h2, List.nil_append]
    rw [wordWt_append_wen, one_mul]
  · simp only [if_neg h1, if_neg h2, List.nil_append, List.append_nil]
    rw [one_mul]

/-- A pair of functions is a flow along twisted strands exactly when the pair with the sign
changed at the cap is a flow along the strands. -/
theorem sflow_capWen {θ : End → K × K} {vs : List Bool} (c : ℕ) (L : List Strand) :
    SFlow θ vs (L.map (capWenStrand c)) ↔ SFlow (flipCaps {c} θ) vs L := by
  unfold SFlow
  rw [List.forall_mem_map]
  refine forall₂_congr fun s _ => and_congr ?_ Iff.rfl
  rw [chi_capWenStrand]
  change (θ s.2.2).1 = _ * (θ s.1).1 ↔
    capSign K {c} s.2.2 * (θ s.2.2).1 = chi K vs s * (capSign K {c} s.1 * (θ s.1).1)
  have h := capSign_mul_self (K := K) {c} s.2.2
  constructor
  · intro e
    rw [e]
    linear_combination (chi K vs s * capSign K {c} s.1 * (θ s.1).1) * h
  · intro e
    linear_combination (capSign K {c} s.2.2) * e - (θ s.2.2).1 * h

/-- The weight of twisted strands is the weight of the strands for the pair of functions with
the sign changed at the cap. -/
theorem swt_capWen (θ : End → K × K) (vs : List Bool) (c : ℕ) (L : List Strand) :
    SWt θ vs (L.map (capWenStrand c)) = SWt (flipCaps {c} θ) vs L := by
  unfold SWt
  rw [List.map_map]
  refine congrArg List.prod (List.map_congr_left fun s _ => ?_)
  change wordWt ((θ s.1).1 * tau K vs s.1) (θ s.1).2 (capWenStrand c s).2.1 =
    wordWt (capSign K {c} s.1 * (θ s.1).1 * tau K vs s.1) (θ s.1).2 s.2.1
  rw [wordWt_capWenStrand, mul_assoc]

/-- The law of Kirchhoff holds for twisted strands exactly when it holds for the strands and
the pair of functions with the sign changed at the cap. -/
theorem kirL_capWen {θ : End → K × K} (n c : ℕ) (L : List Strand) :
    KirL θ n (L.map (capWenStrand c)) ↔ KirL (flipCaps {c} θ) n L := by
  unfold KirL
  rw [List.map_map]
  simp only [flipCaps_leg]
  rfl

/-- The weight of the twist of a diagram at a cap is the weight of the diagram for the pair
of functions with the sign changed at this cap. -/
theorem Vc_capWen (θ : End → K × K) (c : ℕ) (e : Diagram Unit) :
    Vc θ (e.capWen c) = Vc (flipCaps {c} θ) e :=
  Vc_congr (valid_capWen c e) Iff.rfl Iff.rfl (kirL_capWen _ c e.strands)
    (sflow_capWen c e.strands) (swt_capWen θ e.vertices c e.strands)

/-! ### The sum of the weights over the changes of sign at the caps -/

/-- The sum of the weights of a diagram for the pairs of functions obtained from `θ` by
changing the sign at some of the caps of the diagram. -/
noncomputable def Ws (θ : End → K × K) (d : Diagram Unit) : K :=
  ∑ S ∈ (Finset.range d.caps).powerset, Vc (flipCaps S θ) d

/-- The sum of the weights over the changes of sign at the caps is invariant under the twist
at a cap of the diagram. -/
theorem Ws_capWen (θ : End → K × K) {c : ℕ} {e : Diagram Unit} (hc : c < e.caps) :
    Ws θ (e.capWen c) = Ws θ e := by
  have hmem : ∀ S ∈ (Finset.range e.caps).powerset,
      symmDiff S {c} ∈ (Finset.range e.caps).powerset := by
    intro S hS
    rw [Finset.mem_powerset] at hS ⊢
    exact symmDiff_le_sup.trans
      (sup_le hS (Finset.singleton_subset_iff.2 (Finset.mem_range.2 hc)))
  unfold Ws
  change ∑ S ∈ (Finset.range e.caps).powerset, Vc (flipCaps S θ) (e.capWen c) = _
  refine Finset.sum_nbij' (fun S => symmDiff S {c}) (fun S => symmDiff S {c}) hmem hmem
    (fun S _ => symmDiff_symmDiff_cancel_right _ _)
    (fun S _ => symmDiff_symmDiff_cancel_right _ _) fun S _ => ?_
  rw [Vc_capWen, flipCaps_flipCaps]

/-- The linear form on the combinations of diagrams whose value on a diagram is the sum of
its weights over the changes of sign at its caps. -/
noncomputable def capForm (θ : End → K × K) : (Diagram Unit →₀ K) →ₗ[K] K :=
  Finsupp.linearCombination K (Ws θ)

/-- The linear form on a multiple of a diagram. -/
theorem capForm_single (θ : End → K × K) (d : Diagram Unit) (c : K) :
    capForm θ (Finsupp.single d c) = c * Ws θ d := by
  unfold capForm
  rw [Finsupp.linearCombination_single, smul_eq_mul]

open Classical in
/-- The linear form vanishes on the combinations whose part in every class has weight zero
for every pair of functions: the diagrams of one class have the same number of caps. -/
theorem capForm_eq_zero_of_mem_Nc (θ : End → K × K) {x : Diagram Unit →₀ K}
    (hx : x ∈ Nc K) : capForm θ x = 0 := by
  unfold capForm
  rw [Finsupp.linearCombination_apply, Finsupp.sum,
    ← Finset.sum_fiberwise_of_maps_to (g := cls K) (t := x.support.image (cls K))
      (fun d hd => Finset.mem_image_of_mem _ hd)]
  refine Finset.sum_eq_zero fun C _ => ?_
  have h : ∀ d ∈ x.support.filter (fun d => cls K d = C), x d • Ws θ d =
      ∑ S ∈ (Finset.range C.2.2.1).powerset, x d * Vc (flipCaps S θ) d := by
    intro d hd
    have hC := (Finset.mem_filter.1 hd).2
    unfold Ws
    rw [smul_eq_mul, Finset.mul_sum, ← hC]
    rfl
  rw [Finset.sum_congr rfl h, Finset.sum_comm]
  refine Finset.sum_eq_zero fun S _ => ?_
  have h0 := mem_Nc.1 hx (flipCaps S θ) C
  unfold fnc at h0
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at h0
  rw [Finset.sum_filter]
  refine Eq.trans (Finset.sum_congr rfl fun d _ => ?_) h0
  split_ifs <;> simp

/-- The linear form vanishes on the span of the cap twists. -/
theorem capForm_eq_zero_of_mem_capWenSpan (θ : End → K × K) {x : Diagram Unit →₀ K}
    (hx : x ∈ ArrowSpace.capWenSpan K) : capForm θ x = 0 := by
  have hle : ArrowSpace.capWenSpan K ≤ LinearMap.ker (capForm θ) := by
    unfold ArrowSpace.capWenSpan
    refine Submodule.span_le.2 ?_
    rintro _ ⟨e, c, -, hc, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, capForm_single, capForm_single,
      Ws_capWen θ hc, sub_self]
  exact LinearMap.mem_ker.1 (hle hx)

/-- Over a field in which `2 ≠ 0`, the linear form vanishes on the subspace that is divided
out in the space of arrow diagrams. -/
theorem capForm_eq_zero_of_mem_ideal (h2 : (2 : K) ≠ 0) (o : Bool) (θ : End → K × K)
    {x : Diagram Unit →₀ K} (hx : x ∈ ArrowSpace.ideal K o) : capForm θ x = 0 := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (ideal_le_sup h2 o hx)
  rw [map_add, capForm_eq_zero_of_mem_Nc θ hy, capForm_eq_zero_of_mem_capWenSpan θ hz,
    add_zero]

/-! ### An arrow with its tail on a capped strand -/

/-- The diagram on a capped strand and another strand with one arrow, whose tail is on the
capped strand and whose head is on the other strand. -/
def tailCap : Diagram Unit :=
  Diagram.mk 3 [] 1 [(End.tangle 0, [Mark.over 0], End.cap 0),
    (End.tangle 1, [Mark.under 0], End.tangle 2)] [] [()]

/-- A pair of functions for which the arrow with its tail on the capped strand has weight
`1`: tails have the value `1` and heads the value `0` on the capped strand, and tails have
the value `0` and heads the value `1` elsewhere. -/
def tailCapFlow (K : Type*) [Field K] : End → K × K
  | End.tangle 0 => (1, 0)
  | End.tangle _ => (0, 1)
  | End.leg _ _ => (0, 1)
  | End.cap _ => (1, 0)

/-- The pair of functions at the first tangle end. -/
theorem tailCapFlow_tangle_zero : tailCapFlow K (End.tangle 0) = (1, 0) := rfl

/-- The pair of functions at the other tangle ends. -/
theorem tailCapFlow_tangle_succ (i : ℕ) : tailCapFlow K (End.tangle (i + 1)) = (0, 1) := rfl

/-- The pair of functions at the caps. -/
theorem tailCapFlow_cap (c : ℕ) : tailCapFlow K (End.cap c) = (1, 0) := rfl

/-- The weight of the arrow with its tail on the capped strand is `1`. -/
theorem Vc_tailCap : Vc (tailCapFlow K) tailCap = 1 := by
  unfold Vc
  rw [if_pos]
  · change wordWt ((tailCapFlow K (End.tangle 0)).1 * tau K [] (End.tangle 0))
        (tailCapFlow K (End.tangle 0)).2 [Mark.over 0] *
      (wordWt ((tailCapFlow K (End.tangle (0 + 1))).1 * tau K [] (End.tangle 1))
        (tailCapFlow K (End.tangle (0 + 1))).2 [Mark.under 0] * 1) = 1
    rw [tailCapFlow_tangle_zero, tailCapFlow_tangle_succ]
    simp
  · refine ⟨by decide, fun c _ => rfl, rfl, fun v hv => absurd hv (Nat.not_lt_zero v), ?_⟩
    intro s hs
    have hs' : s = (End.tangle 0, [Mark.over 0], End.cap 0) ∨
        s = (End.tangle (0 + 1), [Mark.under 0], End.tangle (1 + 1)) := by
      simpa [tailCap] using hs
    rcases hs' with rfl | rfl
    · simp [chi, tailCapFlow_tangle_zero, tailCapFlow_cap]
    · simp [chi, tailCapFlow_tangle_succ]

/-- Over a field in which `2 ≠ 0`, the weight of the arrow with its tail on the capped strand
is zero once the sign is changed at the cap. -/
theorem Vc_flipCaps_tailCap (h2 : (2 : K) ≠ 0) :
    Vc (flipCaps {0} (tailCapFlow K)) tailCap = 0 := by
  unfold Vc
  rw [if_neg]
  rintro ⟨-, -, -, -, hf⟩
  have h := (hf (End.tangle 0, [Mark.over 0], End.cap 0) List.mem_cons_self).1
  have h1 : (flipCaps {0} (tailCapFlow K) (End.cap 0)).1 = -1 := by
    simp [flipCaps, capSign, tailCapFlow_cap]
  have h3 : (flipCaps {0} (tailCapFlow K) (End.tangle 0)).1 = 1 := by
    simp [flipCaps, capSign, tailCapFlow_tangle_zero]
  have h4 : chi K tailCap.vertices (End.tangle 0, [Mark.over 0], End.cap 0) = 1 := by
    simp [chi]
  rw [h4, one_mul] at h
  change (flipCaps {0} (tailCapFlow K) (End.cap 0)).1 =
    (flipCaps {0} (tailCapFlow K) (End.tangle 0)).1 at h
  rw [h1, h3] at h
  exact h2 (by linear_combination -h)

/-- Over a field in which `2 ≠ 0`, the sum of the weights of the arrow with its tail on the
capped strand, over the changes of sign at the cap, is `1`. -/
theorem Ws_tailCap (h2 : (2 : K) ≠ 0) : Ws (tailCapFlow K) tailCap = 1 := by
  have hp : (Finset.range 1).powerset = {∅, {0}} := by decide
  unfold Ws
  change ∑ S ∈ (Finset.range 1).powerset, Vc (flipCaps S (tailCapFlow K)) tailCap = 1
  rw [hp, Finset.sum_pair (Finset.singleton_ne_empty 0).symm, flipCaps_empty, Vc_tailCap,
    Vc_flipCaps_tailCap h2, add_zero]

end ArrowFlow

namespace ArrowSpace

open ArrowFlow

/-- Over a field of characteristic zero, the arrow whose tail is on a capped strand, next to
the cap, and whose head is on another strand is not zero in the space of arrow diagrams. -/
theorem of_tail_cap_ne_zero (K : Type*) [Field K] [CharZero K] (o : Bool) :
    ArrowSpace.of K o (Diagram.mk 3 [] 1 [(End.tangle 0, [Mark.over 0], End.cap 0),
      (End.tangle 1, [Mark.under 0], End.tangle 2)] [] [()]) ≠ 0 := by
  intro h
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hmem : Finsupp.single tailCap (1 : K) ∈ ArrowSpace.ideal K o :=
    (Submodule.Quotient.mk_eq_zero _).1 h
  have h0 := capForm_eq_zero_of_mem_ideal h2 o (tailCapFlow K) hmem
  rw [capForm_single, one_mul, Ws_tailCap h2] at h0
  exact one_ne_zero h0

end ArrowSpace

end WFoamB
