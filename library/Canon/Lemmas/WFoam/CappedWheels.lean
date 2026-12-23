import Canon.Lemmas.WFoam.CappedPlace
import Canon.Lemmas.WFoam.CappedFamily
import Canon.Lemmas.WFoam.ArrowWenFree
import Canon.Lemmas.WFoam.SkeletonLoops

/-!
# Arrow diagrams on the capped strand are polynomials in the wheels

Lemma 4.5 of Bar-Natan and Dancso, *Finite type invariants of w-knotted objects II*: the space
of arrow diagrams on the capped strand is the space of polynomials in the wheels `w_k` with
`k ≥ 2`, for the orientable w-tangled foams.

Every element of the space of arrow diagrams of degree `m` on the skeleton of the cap is the
class of a combination of diagrams on one strand with `m` arrows, placed on the capped strand
(`WFoamB.ArrowSpace.part_cap_le_map_capPlace`): a diagram on this skeleton has one tangle end,
no vertex, one cap, one edge from the tangle end to the cap, no closed component and no wen.
Hence the weight of arrow diagrams on the capped strand is one to one on this space
(`WFoamB.ArrowSpace.injOn_cappedWeight_part_cap`), and there is no arrow diagram of degree one
on the capped strand but zero (`WFoamB.ArrowSpace.part_cap_one`).

The weights of the arrow diagrams of degree `m` on the capped strand are all the polynomials in
the variables `X 1, X 2, …` that are homogeneous of degree `m`, the variable `X i`, the weight
of the wheel with `i + 1` spokes, having degree `i + 1`
(`WFoamB.ArrowSpace.map_cappedWeight_part_cap`): every monomial is, up to a sign, the weight of
a diagram of the family of `WFoamB.ArrowSpace.of_cappedWord_wheelChains_mem_part`. Hence the
space of arrow diagrams of degree `m` on the capped strand is the image of the part of degree
`m` of the algebra of arrow diagrams on one strand
(`WFoamB.ArrowSpace.part_cap_eq_map_capPlace`). The lemma is assembled in
`WFoamB.ArrowSpace.exists_cappedWeight`; in degree two the space has dimension one
(`WFoamB.ArrowSpace.finrank_part_cap_two`).
-/

namespace WFoamB

open Diagram

namespace CappedStrand

open ArrowWord StrandDiagram VertexPush

variable {d : Diagram Unit} {w : List Mark}

/-- A diagram whose skeleton has the class of the cap has the skeleton of the capped strand:
one tangle end, no vertex, one cap, no closed component and one edge, from the tangle end to
the cap. -/
theorem capped_of_mk_skeleton_eq
    (hs : (Quot.mk _ (d.skeleton : Diagram Bool) : Skeleton ORel ofoamAux) = Quot.mk _ cap) :
    Capped d := by
  obtain ⟨h1, h2, h3, h4⟩ := Skeleton.parityEq_of_mk_eq_orientable hs
  have hl := Skeleton.loops_length_eq_of_mk_eq_orientable hs
  rw [loops_length_skeleton] at hl
  refine ⟨h1, List.length_eq_zero_iff.1 h2, h3, List.length_eq_zero_iff.1 hl, ?_⟩
  have h5 := List.perm_singleton.1 (h4.map fun e => (e.1, e.2.2))
  rw [← h5]
  unfold Diagram.edgeParities edgeParitiesOf
  rw [List.map_map]
  change _ = (d.strands.map _).map _
  rw [List.map_map]
  rfl

/-- A valid diagram without wens on the capped strand is the diagram on the capped strand
with the word of its arrow ends. -/
theorem eq_cappedWord_of_onCap (hd : d.Valid) (hw : d.WenFree) (h : OnCap d w) :
    d = ArrowSpace.cappedWord (arrows w) := by
  have hm : d.marks = w ++ [] := by
    rw [marks_eq, h.2.2.2.1, h.2.2.2.2]
    rfl
  have hww : Mark.wen ∉ w := by
    intro hmem
    apply hw
    rw [hm, List.append_nil]
    exact hmem
  have hdeg : (arrows w).length / 2 = d.chords.length := by
    have e : ends (fun _ : Fin 1 => arrows w) = arrows w ++ [] := rfl
    have h1 := (h.isValid hd).1
    unfold ArrowWord.degree at h1
    rwa [e, List.append_nil] at h1
  obtain ⟨he, hv, hc, hl, hs⟩ := h
  have hch : d.chords = List.replicate ((arrows w).length / 2) () :=
    eq_of_length_eq_unit (by rw [List.length_replicate, hdeg])
  rw [← mk_eta d, he, hv, hc, hl, hs, hch]
  change _ = Diagram.mk 1 [] 1 [(End.tangle 0, (arrows w).map ofEnd, End.cap 0)] []
    (List.replicate ((arrows w).length / 2) ())
  rw [map_ofEnd_arrows hww]

end CappedStrand

namespace ArrowSpace

open CappedStrand

open WKnot.ArrowSpace (killArrow)

section Field

variable (K : Type*) [Field K]

/-- **The arrow diagrams on the capped strand are arrow diagrams on one strand**: every
element of the space of arrow diagrams of degree `m` on the skeleton of the cap is an element
of degree `m` of the algebra of arrow diagrams on one strand, placed on the capped strand. -/
theorem part_cap_le_map_capPlace (m : ℕ) :
    part K true (wTFo.gen (Sum.inr (Sum.inr ()))).1 m ≤
      (ArrowAlgebra.degreePart K 1 m).map (capPlace K true) := by
  intro x hx
  obtain ⟨y, rfl, hy⟩ := exists_wenFree_of_mem_part_true K _ m hx
  have hsum := map_mk_eq_sum K true (LinearMap.id : Raw K true →ₗ[K] Raw K true) y
  rw [LinearMap.id_apply] at hsum
  rw [hsum]
  refine Submodule.sum_mem _ fun d hd => Submodule.smul_mem _ _ ?_
  obtain ⟨hv, hm, hw, hs⟩ := hy d hd
  obtain ⟨u, hu⟩ := (capped_of_mk_skeleton_eq hs).exists_onCap
  have hval := hu.isValid hv
  rw [LinearMap.id_apply, eq_cappedWord_of_onCap hv hw hu]
  refine ⟨ArrowAlgebra.of K (StrandDiagram.ofWord fun _ : Fin 1 => VertexPush.arrows u),
    Submodule.subset_span ⟨_, (degree_ofWord_arrows hv hu).trans hm, rfl⟩, ?_⟩
  rw [capPlace_of, StrandDiagram.ofWord_val hval.2]

end Field

/-- **The weight is one to one on the arrow diagrams on the capped strand**: two elements of
the space of arrow diagrams of degree `m` on the skeleton of the cap with the same weight are
equal. -/
theorem injOn_cappedWeight_part_cap (m : ℕ) :
    Set.InjOn cappedWeight
      (part ℚ true (wTFo.gen (Sum.inr (Sum.inr ()))).1 m : Set (Raw ℚ true)) :=
  injOn_cappedWeight_range_capPlace.mono fun x hx => by
    obtain ⟨a, -, rfl⟩ := part_cap_le_map_capPlace ℚ m hx
    exact ⟨a, rfl⟩

/-- A polynomial in the variables `X 1, X 2, …` that is homogeneous of degree one, the
variable `X i` having degree `i + 1`, is zero. -/
theorem eq_zero_of_mem_supported_of_isWeightedHomogeneous_one {p : MvPolynomial ℕ ℚ}
    (h1 : p ∈ MvPolynomial.supported ℚ {i : ℕ | i ≠ 0})
    (h2 : MvPolynomial.IsWeightedHomogeneous (fun i : ℕ => i + 1) p 1) : p = 0 := by
  by_contra hne
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hne
  have hw : Finsupp.weight (fun i : ℕ => i + 1) d = 1 := h2 hd
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [map_zero] at hw
    exact zero_ne_one hw
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 hd0
  have hi0 : i ≠ 0 := MvPolynomial.mem_supported.1 h1
    (Finset.mem_coe.2 ((MvPolynomial.mem_vars_iff_mem_support i).2
      ⟨d, MvPolynomial.mem_support_iff.2 hd, hi⟩))
  have hle := Finsupp.le_weight_of_ne_zero' (w := fun i : ℕ => i + 1)
    (Finsupp.mem_support_iff.1 hi)
  rw [hw] at hle
  exact hi0 (by omega)

/-- **There is no arrow diagram of degree one on the capped strand but zero**: the space of
arrow diagrams of degree `1` on the skeleton of the cap is zero, since the single arrow on
the capped strand vanishes by CP and RI. -/
theorem part_cap_one : part ℚ true (wTFo.gen (Sum.inr (Sum.inr ()))).1 1 = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  have hmem := cappedWeight_mem_of_mem_part _ 1 hx
  have h0 : cappedWeight x = 0 :=
    eq_zero_of_mem_supported_of_isWeightedHomogeneous_one hmem.1 hmem.2
  exact injOn_cappedWeight_part_cap 1 hx (Submodule.zero_mem _) (h0.trans (map_zero _).symm)

/-! ### The weights of the family -/

/-- The words of the family are words of diagrams on one strand. -/
theorem isValid_wheelChains (ks : List ℕ) :
    ArrowWord.IsValid (fun _ : Fin 1 => wheelChains ks) := by
  have h := ((onCap_cappedWord (wheelChains ks)).isValid
    (of_cappedWord_wheelChains_mem_part ℚ ks).1).2
  rwa [VertexPush.arrows_map_ofEnd] at h

/-- The weight of a word of the family, with the variable `X 0` set to zero: the product of
the weights `(-1) ^ (k + 1) * X (k + 1)` of its chains. -/
theorem killArrow_wordWeight_wheelChains (ks : List ℕ) :
    killArrow (WKnot.wordWeight (wheelChains ks)) =
      (ks.map fun k => (-1 : MvPolynomial ℕ ℚ) ^ (k + 1) * MvPolynomial.X (k + 1)).prod := by
  induction ks with
  | nil =>
    have h : WKnot.wordWeight (wheelChains []) = 1 := WKnot.cycleSum_empty _ _
    rw [h, map_one]
    rfl
  | cons k ks ih =>
    have hk : wheelChains [k] = WKnot.chainWord (k + 1) := List.append_nil _
    have hv := isValid_wheelChains [k]
    rw [hk] at hv
    let D : StrandDiagram 1 := ⟨fun _ : Fin 1 => WKnot.chainWord (k + 1), hv⟩
    let E : StrandDiagram 1 := ⟨fun _ : Fin 1 => wheelChains ks, isValid_wheelChains ks⟩
    have hdeg : StrandDiagram.degree D = k + 2 := by
      have e : ArrowWord.ends (fun _ : Fin 1 => WKnot.chainWord (k + 1)) =
          WKnot.chainWord (k + 1) ++ [] := rfl
      change (ArrowWord.ends (fun _ : Fin 1 => WKnot.chainWord (k + 1))).length / 2 = k + 2
      rw [e, List.append_nil, length_chainWord]
      omega
    have hmul : (D * E).1 0 = wheelChains (k :: ks) := by
      change (StrandDiagram.stack D E).1 0 = _
      rw [StrandDiagram.stack_val, hdeg]
      rfl
    have hD : D.1 0 = WKnot.chainWord (k + 1) := rfl
    have hE : E.1 0 = wheelChains ks := rfl
    rw [← hmul, ← capWeight_of, ArrowAlgebra.of_mul, map_mul, capWeight_of, capWeight_of, hD, hE,
      WKnot.killArrow_wordWeight_chainWord, List.map_cons, List.prod_cons, ← ih]

/-- The product of the weights of chains is, up to a sign, the product of the variables. -/
theorem prod_map_neg_one_pow_mul (ks : List ℕ) :
    (ks.map fun k => (-1 : MvPolynomial ℕ ℚ) ^ (k + 1) * MvPolynomial.X (k + 1)).prod =
      (-1) ^ (ks.map (· + 1)).sum * (ks.map fun k => (MvPolynomial.X (k + 1) :
        MvPolynomial ℕ ℚ)).prod := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons, List.map_cons,
      List.prod_cons, pow_add]
    ring

/-- Every monomial in the variables `X 1, X 2, …` is a product of variables `X (k + 1)` for
the numbers `k` of a list, and its degree, the variable `X i` having degree `i + 1`, is the
sum of the numbers `k + 2`. -/
theorem exists_list_prod_eq_monomial (d : ℕ →₀ ℕ) (hd : d 0 = 0) :
    ∃ ks : List ℕ, (ks.map (· + 2)).sum = Finsupp.weight (fun i : ℕ => i + 1) d ∧
      (ks.map fun k => (MvPolynomial.X (k + 1) : MvPolynomial ℕ ℚ)).prod =
        MvPolynomial.monomial d 1 := by
  induction d using Finsupp.induction with
  | zero => exact ⟨[], by simp, by simp⟩
  | single_add a b f ha hb ih =>
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [Finsupp.add_apply, Finsupp.single_eq_same] at hd
      exact hb (by omega)
    have hf0 : f 0 = 0 := by
      rw [Finsupp.add_apply] at hd
      omega
    obtain ⟨ks, h1, h2⟩ := ih hf0
    obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha0
    refine ⟨List.replicate b a' ++ ks, ?_, ?_⟩
    · rw [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate, h1, map_add,
        Finsupp.weight_single]
    · rw [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate, h2,
        MvPolynomial.monomial_single_add]

/-- Every monomial in the variables `X 1, X 2, …` is, up to a sign, the weight of a diagram of
the family whose number of arrows is the degree of the monomial. -/
theorem exists_monomial_eq_smul_cappedWeight (d : ℕ →₀ ℕ) (hd : d 0 = 0) :
    ∃ (ks : List ℕ) (c : ℚ), (ks.map (· + 2)).sum = Finsupp.weight (fun i : ℕ => i + 1) d ∧
      MvPolynomial.monomial d (1 : ℚ) =
        c • cappedWeight (of ℚ true (cappedWord (wheelChains ks))) := by
  obtain ⟨ks, h1, h2⟩ := exists_list_prod_eq_monomial d hd
  have hw : cappedWeight (of ℚ true (cappedWord (wheelChains ks))) =
      (-1) ^ (ks.map (· + 1)).sum * MvPolynomial.monomial d 1 := by
    have h := cappedWeight_of_cappedWord ⟨_, isValid_wheelChains ks⟩
    rw [h, killArrow_wordWeight_wheelChains, prod_map_neg_one_pow_mul, h2]
  have hC : (MvPolynomial.C ((-1 : ℚ) ^ (ks.map (· + 1)).sum) : MvPolynomial ℕ ℚ) =
      (-1) ^ (ks.map (· + 1)).sum := by simp
  refine ⟨ks, (-1 : ℚ) ^ (ks.map (· + 1)).sum, h1, ?_⟩
  rw [hw, MvPolynomial.smul_eq_C_mul, hC, ← mul_assoc, ← pow_add, ← two_mul, pow_mul,
    neg_one_sq, one_pow, one_mul]

/-- Every monomial in the variables `X 1, X 2, …` is the weight of an arrow diagram on the
capped strand, of the degree of the monomial. -/
theorem monomial_mem_map_cappedWeight (d : ℕ →₀ ℕ) (hd : d 0 = 0) :
    MvPolynomial.monomial d (1 : ℚ) ∈
      (part ℚ true (wTFo.gen (Sum.inr (Sum.inr ()))).1
        (Finsupp.weight (fun i : ℕ => i + 1) d)).map cappedWeight := by
  obtain ⟨ks, c, h1, h3⟩ := exists_monomial_eq_smul_cappedWeight d hd
  have hmem := (of_cappedWord_wheelChains_mem_part ℚ ks).2
  rw [h1] at hmem
  rw [h3]
  exact Submodule.smul_mem _ _ (Submodule.mem_map_of_mem hmem)

/-- A subspace of the polynomials that contains every monomial of degree `m` in the variables
`X 1, X 2, …`, the variable `X i` having degree `i + 1`, contains all the polynomials in these
variables that are homogeneous of degree `m`. -/
theorem supported_inf_weightedHomogeneousSubmodule_le {N : Submodule ℚ (MvPolynomial ℕ ℚ)}
    {m : ℕ} (h : ∀ d : ℕ →₀ ℕ, d 0 = 0 → Finsupp.weight (fun i : ℕ => i + 1) d = m →
      MvPolynomial.monomial d (1 : ℚ) ∈ N) :
    (MvPolynomial.supported ℚ {i : ℕ | i ≠ 0}).toSubmodule ⊓
      MvPolynomial.weightedHomogeneousSubmodule ℚ (fun i : ℕ => i + 1) m ≤ N := by
  rintro p ⟨hp1, hp2⟩
  rw [← MvPolynomial.support_sum_monomial_coeff p]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hc : MvPolynomial.coeff d p ≠ 0 := MvPolynomial.mem_support_iff.1 hd
  have hw : Finsupp.weight (fun i : ℕ => i + 1) d = m := hp2 hc
  have hd0 : d 0 = 0 := by
    by_contra h0
    exact MvPolynomial.mem_supported.1 hp1 (Finset.mem_coe.2
      ((MvPolynomial.mem_vars_iff_mem_support 0).2 ⟨d, hd, Finsupp.mem_support_iff.2 h0⟩)) rfl
  have hm : MvPolynomial.monomial d (MvPolynomial.coeff d p) =
      MvPolynomial.coeff d p • MvPolynomial.monomial d (1 : ℚ) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hm]
  exact Submodule.smul_mem _ _ (h d hd0 hw)

/-- **The weights of the arrow diagrams of degree `m` on the capped strand are the polynomials
in the wheels of degree `m`**: the polynomials in the variables `X 1, X 2, …` that are
homogeneous of degree `m`, the variable `X i` having degree `i + 1`. -/
theorem map_cappedWeight_part_cap (m : ℕ) :
    (part ℚ true (wTFo.gen (Sum.inr (Sum.inr ()))).1 m).map cappedWeight =
      (MvPolynomial.supported ℚ {i : ℕ | i ≠ 0}).toSubmodule ⊓
        MvPolynomial.weightedHomogeneousSubmodule ℚ (fun i : ℕ => i + 1) m := by
  refine le_antisymm ?_ (supported_inf_weightedHomogeneousSubmodule_le fun d hd0 hw => ?_)
  · rintro _ ⟨x, hx, rfl⟩
    exact cappedWeight_mem_of_mem_part _ m hx
  · rw [← hw]
    exact monomial_mem_map_cappedWeight d hd0

/-- **The arrow diagrams of degree `m` on the capped strand are the arrow diagrams of degree
`m` on one strand, placed on the capped strand**: the space of arrow diagrams of degree `m` on
the skeleton of the cap is the image of the part of degree `m` of the algebra of arrow
diagrams on one strand. -/
theorem part_cap_eq_map_capPlace (m : ℕ) :
    part ℚ true (wTFo.gen (Sum.inr (Sum.inr ()))).1 m =
      (ArrowAlgebra.degreePart ℚ 1 m).map (capPlace ℚ true) := by
  refine le_antisymm (part_cap_le_map_capPlace ℚ m) ?_
  rintro _ ⟨a, ha, rfl⟩
  have hmem : capWeight a ∈
      (part ℚ true (wTFo.gen (Sum.inr (Sum.inr ()))).1 m).map cappedWeight := by
    rw [map_cappedWeight_part_cap]
    exact capWeight_mem ha
  obtain ⟨x, hx, hxa⟩ := hmem
  obtain ⟨b, -, rfl⟩ := part_cap_le_map_capPlace ℚ m hx
  have h := injOn_cappedWeight_range_capPlace ⟨b, rfl⟩ ⟨a, rfl⟩
    (hxa.trans (cappedWeight_capPlace a).symm)
  rw [← h]
  exact hx

/-- Every arrow diagram on one strand, placed on the capped strand, is an arrow diagram on the
skeleton of the cap, of the degree of the diagram. -/
theorem of_cappedWord_mem_part (D : StrandDiagram 1) :
    of ℚ true (cappedWord (D.1 0)) ∈ part ℚ true (wTFo.gen (Sum.inr (Sum.inr ()))).1 D.degree := by
  rw [part_cap_eq_map_capPlace, ← capPlace_of]
  exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨D, rfl, rfl⟩)

/-- **Lemma 4.5 of Bar-Natan and Dancso, for the orientable w-tangled foams: the arrow
diagrams on the capped strand are the polynomials in the wheels `w_k`, `k ≥ 2`.** There is a
linear map on the space of arrow diagrams that sends the class of a diagram on one strand,
placed on the capped strand, to the weight of its word with the variable `X 0` set to zero,
that is one to one on the space of arrow diagrams of every degree `m` on the skeleton of the
cap, that maps this space onto the polynomials in the variables `X 1, X 2, …` that are
homogeneous of degree `m`, the variable `X i` having degree `i + 1`, and that sends the wheel
with `k + 2` spokes to the variable `X (k + 1)`. -/
theorem exists_cappedWeight : ∃ Φ : Raw ℚ true →ₗ[ℚ] MvPolynomial ℕ ℚ,
    (∀ D : StrandDiagram 1, Φ (of ℚ true (cappedWord (D.1 0))) =
      killArrow (WKnot.wordWeight (D.1 0))) ∧
    (∀ m, Set.InjOn Φ (part ℚ true (wTFo.gen (Sum.inr (Sum.inr ()))).1 m)) ∧
    (∀ m, (part ℚ true (wTFo.gen (Sum.inr (Sum.inr ()))).1 m).map Φ =
      (MvPolynomial.supported ℚ {i : ℕ | i ≠ 0}).toSubmodule ⊓
        MvPolynomial.weightedHomogeneousSubmodule ℚ (fun i : ℕ => i + 1) m) ∧
    ∀ k : ℕ, Φ (∑ s : Finset (Fin (k + 2)), ((-1) ^ s.card : ℚ) •
      of ℚ true (cappedWord ((WKnot.wheelWord (k + 2) s).map (Sum.map Fin.val Fin.val)))) =
        MvPolynomial.X (k + 1) :=
  ⟨cappedWeight, cappedWeight_of_cappedWord, injOn_cappedWeight_part_cap,
    map_cappedWeight_part_cap, cappedWeight_wheel⟩

/-- The polynomials in the variables `X 1, X 2, …` that are homogeneous of degree `2`, the
variable `X i` having degree `i + 1`, are the multiples of `X 1`. -/
theorem supported_inf_weightedHomogeneousSubmodule_two :
    (MvPolynomial.supported ℚ {i : ℕ | i ≠ 0}).toSubmodule ⊓
      MvPolynomial.weightedHomogeneousSubmodule ℚ (fun i : ℕ => i + 1) 2 =
        Submodule.span ℚ {(MvPolynomial.X 1 : MvPolynomial ℕ ℚ)} := by
  refine le_antisymm ?_ ?_
  · rintro p ⟨hp1, hp2⟩
    rw [← MvPolynomial.support_sum_monomial_coeff p]
    refine Submodule.sum_mem _ fun d hd => ?_
    have hc : MvPolynomial.coeff d p ≠ 0 := MvPolynomial.mem_support_iff.1 hd
    have hw : Finsupp.weight (fun i : ℕ => i + 1) d = 2 := hp2 hc
    have hd0 : d 0 = 0 := by
      by_contra h0
      exact MvPolynomial.mem_supported.1 hp1 (Finset.mem_coe.2
        ((MvPolynomial.mem_vars_iff_mem_support 0).2 ⟨d, hd, Finsupp.mem_support_iff.2 h0⟩)) rfl
    have hs : d.support ⊆ {1} := by
      intro i hi
      have hle := Finsupp.le_weight_of_ne_zero' (w := fun i : ℕ => i + 1)
        (Finsupp.mem_support_iff.1 hi)
      rw [hw] at hle
      have hi0 : i ≠ 0 := by
        rintro rfl
        exact Finsupp.mem_support_iff.1 hi hd0
      exact Finset.mem_singleton.2 (by omega)
    obtain ⟨b, rfl⟩ := Finsupp.support_subset_singleton'.1 hs
    rw [Finsupp.weight_single] at hw
    have hb : b = 1 := by
      simp only [smul_eq_mul] at hw
      omega
    subst hb
    have hm : MvPolynomial.monomial (Finsupp.single 1 1)
        (MvPolynomial.coeff (Finsupp.single 1 1) p) =
          MvPolynomial.coeff (Finsupp.single 1 1) p • (MvPolynomial.X 1 : MvPolynomial ℕ ℚ) := by
      rw [MvPolynomial.X, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hm]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · refine (Submodule.span_singleton_le_iff_mem _ _).2 ⟨?_, ?_⟩
    · exact MvPolynomial.X_mem_supported.2 (by simp)
    · exact MvPolynomial.isWeightedHomogeneous_X ℚ _ 1

/-- **The space of arrow diagrams of degree two on the capped strand has dimension one**: it
is spanned by the wheel with two spokes. -/
theorem finrank_part_cap_two :
    Module.finrank ℚ (part ℚ true (wTFo.gen (Sum.inr (Sum.inr ()))).1 2) = 1 := by
  have hinj : Function.Injective
      (cappedWeight.domRestrict (part ℚ true (wTFo.gen (Sum.inr (Sum.inr ()))).1 2)) := by
    intro x y h
    exact Subtype.ext (injOn_cappedWeight_part_cap 2 x.2 y.2 h)
  have hr : LinearMap.range
      (cappedWeight.domRestrict (part ℚ true (wTFo.gen (Sum.inr (Sum.inr ()))).1 2)) =
        Submodule.span ℚ {(MvPolynomial.X 1 : MvPolynomial ℕ ℚ)} := by
    rw [LinearMap.range_domRestrict, map_cappedWeight_part_cap,
      supported_inf_weightedHomogeneousSubmodule_two]
  rw [← LinearMap.finrank_range_of_inj hinj, hr]
  exact finrank_span_singleton (MvPolynomial.X_ne_zero 1)

end ArrowSpace

end WFoamB
