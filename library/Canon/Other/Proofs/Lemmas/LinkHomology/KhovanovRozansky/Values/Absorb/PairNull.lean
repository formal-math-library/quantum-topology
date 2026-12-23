import Canon.Other.Proofs.Lemmas.Floer.SubstitutionIdeal
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.MorseSaddle
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Absorb.Sliding

/-!
# Null maps out of two arcs

Where inside the first diagram are two arcs with four different marks at their ends and nothing
else, a map that commutes with the factorizations and kills the product of the two arcs is
null-homotopic: the two differences of ends form a regular sequence, so its values on the arcs are
their multiples of one chain, which is the homotopy at the empty product.

## Main definitions

* `LinkHomology.KhovanovRozansky.DiagramMatching.HasPair`: two arcs inside and nothing else.

## Main results

* `LinkHomology.KhovanovRozansky.DiagramMatching.HasPair.isNullHomotopic`.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open Outside MvPolynomial

section Degree

variable {ι : Type}

/-- Without external variables the total degree is twice the degree. -/
lemma hasTotalDegree_two_mul_iff {P : MvPolynomial ι (MvPolynomial (Fin 0) ℚ)} {k : ℕ} :
    HasTotalDegree P (2 * k) ↔ P.IsHomogeneous k := by
  constructor
  · intro h a ha
    obtain ⟨b, hb⟩ := exists_coeff_ne_zero ha
    have e := h a b hb
    rw [show b = 0 from Subsingleton.elim _ _, map_zero, Nat.cast_zero, add_zero] at e
    show Finsupp.weight (fun _ => 1) a = k
    rw [← Finsupp.degree_eq_weight_one]
    omega
  · intro h a b hab
    have hne : P.coeff a ≠ 0 := fun e => hab (by simp [e])
    have e : Finsupp.weight (fun _ => 1) a = k := h hne
    rw [← Finsupp.degree_eq_weight_one] at e
    rw [show b = 0 from Subsingleton.elim _ _, map_zero, Nat.cast_zero, add_zero, e]

/-- A polynomial that vanishes at `X a = X b` is a multiple of `X a - X b`, with a cofactor of one
degree less. -/
lemma exists_mul_eq_of_substitution {a b : ι} (hab : a ≠ b)
    {P : MvPolynomial ι (MvPolynomial (Fin 0) ℚ)} (h : Canon.substitution {a} (X b) P = 0) :
    ∃ Q, (X a - X b) * Q = P ∧ ∀ d, HasTotalDegree P d → HasTotalDegree Q (d - 2) := by
  have hmem := (mem_substitutionIdeal_iff (S := {a})
    (substitution_X_of_notMem _ _ (by simpa using hab.symm))).2 h
  rw [substitutionIdeal, Finset.coe_singleton, Set.image_singleton,
    Ideal.mem_span_singleton'] at hmem
  obtain ⟨Q, hQ⟩ := hmem
  rw [mul_comm] at hQ
  refine ⟨Q, hQ, fun d hd => ?_⟩
  have hr : (X a - X b : MvPolynomial ι (MvPolynomial (Fin 0) ℚ)).IsHomogeneous 1 :=
    (isHomogeneous_X _ a).sub (isHomogeneous_X _ b)
  have hr0 : (X a - X b : MvPolynomial ι (MvPolynomial (Fin 0) ℚ)) ≠ 0 :=
    sub_ne_zero.2 fun e => hab (X_injective e)
  by_cases hP : P = 0
  · obtain rfl : Q = 0 := (mul_eq_zero.1 (hQ.trans hP)).resolve_left hr0
    exact hasTotalDegree_zero _
  obtain ⟨u, hu⟩ := exists_coeff_ne_zero hP
  obtain ⟨v, hv⟩ := exists_coeff_ne_zero hu
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, d = 2 * k :=
    ⟨u.degree + v.degree, by rw [← hd u v hv, Nat.cast_add]⟩
  have hk := hasTotalDegree_two_mul_iff.1 hd
  rw [← hQ] at hk
  rcases k with _ | k
  · rw [eq_zero_of_mul_isHomogeneous_zero hr hr0 hk]
    exact hasTotalDegree_zero _
  · exact (hasTotalDegree_two_mul_iff.2 (isHomogeneous_of_mul hr hr0 hk)).congr (by push_cast; ring)

end Degree

namespace DiagramMatching

variable {D D' : LinkDiagram}

/-- Inside the first diagram are the two arcs `j`, from `x 3` to `x 0` and from `x 1` to `x 2`,
with different ends, and nothing else. -/
structure HasPair (L : DiagramMatching D D') (j : Fin 2 → Fin L.marking.arcs.length)
    (x : Fin 4 → L.marking.InternalMark) : Prop where
  crossings : ∀ c, L.crossings c ≠ none
  marks : ∀ m, L.marks m ≠ none
  arcs : ∀ i, L.arcs i = none ↔ i = j 0 ∨ i = j 1
  injective : Function.Injective x
  get_zero : L.marking.arcs.get (j 0) = (X (x 0), X (x 3))
  get_one : L.marking.arcs.get (j 1) = (X (x 2), X (x 1))

variable {L : DiagramMatching D D'} {j : Fin 2 → Fin L.marking.arcs.length}
  {x : Fin 4 → L.marking.InternalMark}

namespace HasPair

variable (h : L.HasPair j x)
include h

lemma arcs_ne : j 0 ≠ j 1 := fun e => by
  have := (congrArg Prod.fst (h.get_zero.symm.trans (e ▸ h.get_one)))
  exact absurd (h.injective (X_injective this)) (by decide)

open scoped Classical in
lemma innerRows_eq :
    L.innerRows = {Fin.natAdd _ (j 0), Fin.natAdd _ (j 1)} := by
  rw [DiagramMatching.innerRows_eq h.crossings {j 0, j 1} fun i => by simp [h.arcs i]]
  simp

/-- The factorization inside is that of the two arcs. -/
lemma innerTotal_eq (n : ℕ) : L.innerTotal n = L.marking.rowTerm n (Fin.natAdd _ (j 0)) +
    L.marking.rowTerm n (Fin.natAdd _ (j 1)) := by
  classical
  rw [innerTotal, h.innerRows_eq, Finset.sum_pair ((Fin.natAdd_injective _ _).ne h.arcs_ne)]

/-- A semilinear map is zero on the chains free of the outside if it is on the four products of
the arcs. -/
lemma eq_zero_of_words (g : L.marking.Chain →ₗ[ℚ] L.marking'.Chain)
    (hg : ∀ (P : L.marking.Ring) v, g (P • v) = L.markHom P • g v)
    (h₀ : g L.marking.baseChain = 0) (h₁ : g (L.marking.addArc (j 0) L.marking.baseChain) = 0)
    (h₂ : g (L.marking.addArc (j 1) L.marking.baseChain) = 0)
    (h₁₂ : g (L.marking.addArc (j 1) (L.marking.addArc (j 0) L.marking.baseChain)) = 0)
    {v : L.marking.Chain} (hv : v ∈ L.outerFree) : g v = 0 := by
  classical
  rw [eq_sum_cell h.crossings hv, map_sum]
  refine Finset.sum_eq_zero fun S hS => ?_
  rw [← mul_one (v ∅ S), LinkMarking.cell_smul, hg]
  suffices g (L.marking.cell ∅ S 1) = 0 by rw [this, smul_zero]
  rw [Finset.mem_powerset, h.innerRows_eq] at hS
  rcases eq_of_subset_pair hS with rfl | rfl | rfl | rfl
  · exact h₀
  · rw [LinkMarking.cell_singleton]
    exact h₁
  · rw [LinkMarking.cell_singleton]
    exact h₂
  · obtain ⟨q, -, e⟩ := L.marking.cell_eq_smul_word h.arcs_ne
    rw [e]
    exact (map_smul g q _).trans ((congrArg (q • ·) h₁₂).trans (smul_zero q))

/-- **A map that kills the product of the two arcs is null-homotopic.** -/
theorem isNullHomotopic {n : ℕ} {p : ZMod 2} {q : ℤ}
    {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain} (hf : L.IsOutsideLinear p 0 f)
    (hq : L.IsHomogeneous n p 0 q f)
    (hd : L.marking'.totalDifferential n ∘ₗ f =
      (-1 : ℚ) ^ p.val • f ∘ₗ L.marking.totalDifferential n)
    (h₁₂ : f (L.marking.addArc (j 1) (L.marking.addArc (j 0) L.marking.baseChain)) = 0) :
    L.IsNullHomotopic n p q f := by
  classical
  have hcomm := hf.totalDifferential_comp_iff.1 hd
  obtain ⟨y, hy⟩ : ∃ y : Fin 4 → L.marking'.InternalMark, ∀ i, y i ∈ L.marks (x i) :=
    ⟨_, fun i => (Option.ne_none_iff_exists'.1 (h.marks (x i))).choose_spec⟩
  have hyi : Function.Injective y := fun a b e => h.injective (L.marks.inj (hy a) (e ▸ hy b))
  have hX : ∀ i k, L.markHom (X (x i) - X (x k)) = X (y i) - X (y k) := fun i k => by
    rw [map_sub, L.markHom_X (hy i), L.markHom_X (hy k)]
  set s : L.marking'.Ring := algebraMap ℚ L.marking'.Ring ((-1 : ℚ) ^ p.val) with hsdef
  have hs : s * s = 1 := by rw [hsdef, ← map_mul, ← mul_pow]; simp
  have hs' : ∀ v : L.marking'.Chain, (-1 : ℚ) ^ p.val • v = s • v :=
    fun v => (algebraMap_smul _ _ v).symm
  have hsmul : ∀ P v, f (P • v) = L.markHom P • f v := hf.map_smul_markHom h.marks
  have hT' : ∀ (P : L.marking'.Ring) v, L.innerTotal' n (P • v) = P • L.innerTotal' n v :=
    fun P v => by
      simp only [innerTotal', LinearMap.sum_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl fun r _ => funext fun t =>
        map_smul (koszulTerm (L.marking'.first n t) (L.marking'.second t) r) P (v t)
  obtain ⟨t₀, t₁, t₂, t₁₂⟩ := L.marking.twoTerms_apply n h.arcs_ne
  simp only [← h.innerTotal_eq n, h.get_zero, h.get_one] at t₀ t₁ t₂ t₁₂
  set w := L.marking.baseChain with hw
  set w₁ := L.marking.addArc (j 0) w
  set w₂ := L.marking.addArc (j 1) w
  set w₁₂ := L.marking.addArc (j 1) w₁
  have hfw : w ∈ L.outerFree := baseChain_mem_outerFree
  have hfw₁ : w₁ ∈ L.outerFree := addArc_mem_outerFree ((h.arcs _).2 (.inl rfl)) hfw
  have hfw₁₂ : w₁₂ ∈ L.outerFree := addArc_mem_outerFree ((h.arcs _).2 (.inr rfl)) hfw₁
  -- the values on the two arcs are the differences of their ends times one chain
  set B₁ : L.marking'.Ring := X (y 0) - X (y 3) with hB₁
  set B₂ : L.marking'.Ring := X (y 2) - X (y 1) with hB₂
  have hB₁0 : B₁ ≠ 0 := sub_ne_zero.2 fun e => absurd (hyi (X_injective e)) (by decide)
  have heq : B₂ • f w₁ = B₁ • f w₂ := by
    have e := hcomm w₁₂ hfw₁₂
    rw [h₁₂, map_zero, t₁₂, map_sub, hsmul, hsmul, hX, hX, hs'] at e
    have e' := congrArg (s • ·) e.symm
    simp only [smul_zero, smul_smul, hs, one_smul] at e'
    exact sub_eq_zero.1 e'
  have hdiv : ∀ t S, ∃ Q, B₁ * Q = f w₁ t S ∧
      ∀ d, HasTotalDegree (f w₁ t S) d → HasTotalDegree Q (d - 2) := fun t S => by
    refine exists_mul_eq_of_substitution (hyi.ne (by decide)) ?_
    have e := congrArg (Canon.substitution {y 0} (X (y 3))) (congrFun (congrFun heq t) S)
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, hB₁, hB₂, map_sub,
      substitution_X_of_mem _ _ (Finset.mem_singleton_self (y 0)),
      substitution_X_of_notMem _ _ (Finset.notMem_singleton.2
          (hyi.ne (by decide : (3 : Fin 4) ≠ 0))),
      substitution_X_of_notMem _ _ (Finset.notMem_singleton.2
          (hyi.ne (by decide : (2 : Fin 4) ≠ 0))),
      substitution_X_of_notMem _ _ (Finset.notMem_singleton.2
          (hyi.ne (by decide : (1 : Fin 4) ≠ 0))),
      sub_self, zero_mul] at e
    exact (mul_eq_zero.1 e).resolve_left
      (sub_ne_zero.2 fun e' => absurd (hyi (X_injective e')) (by decide))
  choose u hu hud using hdiv
  have hu₁ : f w₁ = B₁ • u := funext fun t => funext fun S => (hu t S).symm
  have cancel : ∀ {v v' : L.marking'.Chain}, B₁ • v = B₁ • v' → v = v' := fun {v v'} e =>
    funext fun t => funext fun S => mul_left_cancel₀ hB₁0 (congrFun (congrFun e t) S)
  have hu₂ : f w₂ = B₂ • u := cancel (by
    rw [← heq, hu₁, smul_smul, smul_smul, mul_comm])
  have hufree : u ∈ L.symm.outerFree := fun t S hts => by
    have e := hf.apply_mem hfw₁ t S hts
    rw [← hu t S] at e
    exact (mul_eq_zero.1 e).resolve_left hB₁0
  -- the homotopy
  have hdeg : u ∈ L.marking'.part n (p + 1) 0
      (resolutionShift n D ∅ + (q - (n + 1))) := by
    have hm := hq _ _ _ (L.marking.addArc_mem_part n (j 0) (L.marking.baseChain_mem_part n))
    rw [L.marking'.mem_part_iff_hasTotalDegree] at hm ⊢
    intro t S
    refine ⟨fun hne => ?_, (hud t S _ (hm t S).2).congr (by ring)⟩
    obtain ⟨hp, hi⟩ := (hm t S).1 (by rw [← hu t S]; exact mul_ne_zero hB₁0 hne)
    exact ⟨hp.trans (by abel), hi.trans (add_zero 0)⟩
  let val : Finset (Fin L.marking.numRows) → L.marking'.Chain := fun S =>
    if S = ∅ then s • u else 0
  have hval : ∀ S, val S ∈ L.symm.outerFree := fun S => by
    simp only [val]
    split_ifs
    exacts [Submodule.smul_mem _ _ hufree, zero_mem _]
  obtain ⟨K, hK, hKv⟩ := L.exists_isOutsideLinear_of_values (p + 1)
    (L.markHom.toLinearMap.restrictScalars ℚ)
    (fun m m' hm P => by simp [L.markHom_X hm]) val fun S _ => hval S
  have hKq : L.IsHomogeneous n (p + 1) 0 (q - (n + 1)) K := by
    refine hK.isHomogeneous_of_values h.crossings (d := 0)
      (L.markHom.toLinearMap.restrictScalars ℚ)
      (fun P k hP => .inr ⟨k, L.isHomogeneous_markHom hP, (add_zero _).symm⟩) val hKv
      fun S _ => ?_
    simp only [val]
    split_ifs with hS
    · subst hS
      rw [hsdef, algebraMap_smul, Finset.card_empty, Nat.cast_zero, Nat.cast_zero, zero_mul,
        zero_add, zero_add, sub_zero]
      exact L.marking'.smul_mem_part n _ hdeg
    · exact L.marking'.zero_mem_part n
  have hKs : ∀ P v, K (P • v) = L.markHom P • K v := hK.map_smul_markHom h.marks
  have hr : ∀ {i}, L.arcs i = none → Fin.natAdd _ i ∈ L.innerRows :=
    fun hi => (L.natAdd_mem_innerRows _).2 hi
  have hK₀ : K w = s • u := by
    rw [hw, L.marking.baseChain_eq, hKv _ (Finset.empty_subset _) 1]
    simp [val]
  have hKarc : ∀ {i}, L.arcs i = none → K (L.marking.addArc i w) = 0 := fun {i} hi => by
    rw [hw, ← L.marking.cell_singleton i, hKv _ (Finset.singleton_subset_iff.2 (hr hi)) 1]
    simp [val]
  have hK₁₂ : K w₁₂ = 0 := by
    simp only [w₁₂, w₁, hw]
    rw [L.marking.cell_pair h.arcs_ne.symm, hKs, hKv _ (fun r hr' => by
      rcases Finset.mem_insert.1 hr' with rfl | hr'
      · exact hr ((h.arcs _).2 (.inr rfl))
      · exact Finset.mem_singleton.1 hr' ▸ hr ((h.arcs _).2 (.inl rfl))) 1]
    simp [val]
  refine ⟨0, K, isOutsideLinear_zero _ _ _, fun _ _ _ v _ => L.marking'.zero_mem_part n,
    by rw [LinearMap.comp_zero, LinearMap.zero_comp, smul_zero], hK, hKq,
    (hf.nullHomotopy_iff (isOutsideLinear_zero _ _ _) hK).2 fun v hv => ?_⟩
  simp only [LinearMap.zero_apply, map_zero, zero_add, hs']
  let g : L.marking.Chain →ₗ[ℚ] L.marking'.Chain :=
    f - (L.innerTotal' n ∘ₗ K + (-1 : ℚ) ^ p.val • K ∘ₗ L.innerTotal n)
  have hgv : ∀ v, g v = f v - (L.innerTotal' n (K v) + s • K (L.innerTotal n v)) := fun v => by
    simp [g, hs']
  have hgs : ∀ (P : L.marking.Ring) v, g (P • v) = L.markHom P • g v := fun P v => by
    rw [hgv, hgv, hsmul, hKs, hT', (L.inner_smul n P v).1, hKs, smul_sub, smul_add,
      smul_comm s (L.markHom P)]
  have hK₁ : K w₁ = 0 := hKarc ((h.arcs _).2 (.inl rfl))
  have hK₂ : K w₂ = 0 := hKarc ((h.arcs _).2 (.inr rfl))
  refine sub_eq_zero.1 ((hgv v).symm.trans
    (h.eq_zero_of_words g hgs ?_ ?_ ?_ ?_ hv))
  · rw [hgv, hK₀, hT', t₀, map_add, hKs, hKs, hK₁, hK₂, smul_zero, smul_zero, add_zero,
      smul_zero, add_zero, sub_eq_zero]
    refine cancel ?_
    have e := hcomm w₁ hfw₁
    rw [t₁, map_add, hsmul, hsmul, h₁₂, smul_zero, add_zero, hX, hu₁, hT', hs'] at e
    rw [smul_comm B₁ s, e, smul_smul, hs, one_smul]
  · rw [hgv, hK₁, map_zero, zero_add, t₁, map_add, hKs, hKs, hK₀, hK₁₂, smul_zero, add_zero,
      hX, ← hB₁, hu₁, smul_smul, smul_smul, mul_right_comm, hs, one_mul, sub_self]
  · rw [hgv, hK₂, map_zero, zero_add, t₂, map_sub, hKs, hKs, hK₀, hK₁₂, smul_zero, sub_zero,
      hX, ← hB₂, hu₂, smul_smul, smul_smul, mul_right_comm, hs, one_mul, sub_self]
  · rw [hgv, h₁₂, hK₁₂, map_zero, zero_add, t₁₂, map_sub, hKs, hKs, hK₁, hK₂, smul_zero,
      smul_zero, sub_zero, smul_zero, sub_zero]

end HasPair

end DiagramMatching

end Canon.LinkHomology.KhovanovRozansky

end
