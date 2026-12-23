import Canon.Lemmas.SUnitEquation.Chain
import Canon.Lemmas.SUnitEquation.CompoundGauge
import Canon.Lemmas.SUnitEquation.Minkowski
import Canon.Lemmas.SUnitEquation.MinkowskiSecond

/-!
# Mahler's lemma on the last two minima of a compound

Let `x 0, x 1, …` be a minimal chain of a box `A` for a system of forms `L` in `M = p + q`
coordinates, with the successive minima `μ 0 ≤ μ 1 ≤ …`. The wedges of `q` points of the chain
are linearly independent `S`-integral points of the compound space, of gauge at most `(q!) ^ 2`
times the product of the corresponding minima in the `q`-th compound box. All of them except the
wedge of the last `q` points span a hyperplane `H`, and by the determinant bound for the
compound system and the weak form of Minkowski's second theorem for `L` every `S`-integral point
outside `H` has gauge at least a constant times the product of the last `q` minima. Hence the
last two minima `ν`, `ν'` of the compound box satisfy `ν / ν' ≤ C * (μ (p - 1) / μ p)`, and if
`μ (p - 1) / μ p` is small then all points but the last of a minimal chain of the compound box
span `H`, which contains every wedge whose first vector lies in the span of
`x 0, …, x (p - 1)`.

* `SUnitEquation.exists_compound_gap_of`: Mahler's lemma, from the weak form of Minkowski's
  second theorem.
* `SUnitEquation.exists_compound_gap`: Mahler's lemma.
-/

open NumberField

namespace SUnitEquation

section Core

variable {K : Type*} [Field K] [NumberField K] {S : Finset (FinitePlace K)}
  {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- For an increasing sequence of non-negative reals, the product over a set of indices is at
most the product over the final segment with the same number of indices. -/
private theorem prod_le_prod_Ioi {M : ℕ} {μ : Fin M → ℝ} (hμ : Monotone μ) (h0 : ∀ i, 0 ≤ μ i)
    (k' : Fin M) (U : Finset (Fin M)) (hU : U.card = (Finset.Ioi k').card) :
    ∏ i ∈ U, μ i ≤ ∏ i ∈ Finset.Ioi k', μ i := by
  classical
  rw [← Finset.prod_inter_mul_prod_sdiff U (Finset.Ioi k'),
    ← Finset.prod_inter_mul_prod_sdiff (Finset.Ioi k') U, Finset.inter_comm (Finset.Ioi k') U]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ => h0 i)
  calc ∏ i ∈ U \ Finset.Ioi k', μ i ≤ ∏ _i ∈ U \ Finset.Ioi k', μ k' :=
        Finset.prod_le_prod (fun i _ => h0 i) fun i hi =>
          hμ (not_lt.mp fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_Ioi.mpr h))
    _ = μ k' ^ (U \ Finset.Ioi k').card := Finset.prod_const _
    _ = μ k' ^ (Finset.Ioi k' \ U).card := by rw [Finset.card_sdiff_comm hU]
    _ = ∏ _i ∈ Finset.Ioi k' \ U, μ k' := (Finset.prod_const _).symm
    _ ≤ ∏ i ∈ Finset.Ioi k' \ U, μ i :=
        Finset.prod_le_prod (fun _ _ => h0 k') fun i hi =>
          hμ (Finset.mem_Ioi.mp (Finset.mem_sdiff.mp hi).1).le

/-- **Mahler's lemma on the last two minima of a compound**, from the weak form of Minkowski's
second theorem for the system `L` (`hN4`). Let `p + q` be the number of coordinates. If the
minima of index `p - 1` and `p` of a box are far apart, then in the `q`-th compound box the last
two minima are far apart by the same ratio up to a constant, and every wedge of `q` points the
first of which lies in the span of the first `p` points of the chain lies in the span of all but
the last point of a minimal chain of the compound. -/
theorem exists_compound_gap_of (L : Place K S → Matrix ι ι ℤ) (hL : ∀ v, (L v).det ≠ 0)
    {p q : ℕ} (hq : 0 < q) (hpq : p + q = Fintype.card ι)
    (k k' : Fin (Fintype.card ι)) (hk : (k : ℕ) + 1 = p) (hk' : (k' : ℕ) = p)
    (hN4 : ∃ C₂ : ℝ, ∀ (A : Place K S → ι → ℝ), (∀ v i, 0 < A v i) → ∀ c : MinimalChain L A,
      (∏ k, c.mu k) ^ Fintype.card (Place K S) * ∏ v, ∏ i, A v i ≤ C₂) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, ∀ (A : Place K S → ι → ℝ), (∀ v i, 0 < A v i) →
      ∀ c : MinimalChain L A, c.mu k < κ * c.mu k' →
        ∀ (c' : MinimalChain (fun v => compound q (L v)) (compoundBox q A))
          (j j' : Fin (Fintype.card (Sub ι q))), (j : ℕ) + 2 = Fintype.card (Sub ι q) →
          (j' : ℕ) + 1 = Fintype.card (Sub ι q) →
          c'.mu j * c.mu k' ≤ C * (c'.mu j' * c.mu k) ∧
          ∀ y : Fin q → ι → K, y ⟨0, hq⟩ ∈ c.flag p → wedge q y ∈ c'.flag j' := by
  classical
  obtain ⟨c₁, hc₁, h1⟩ := exists_pos_le_of_linearIndependent (K := K) (S := S)
    (fun v => compound q (L v)) (fun v => det_compound_ne_zero (hL v) q)
  obtain ⟨C₂, h4⟩ := hN4
  obtain ⟨v₀⟩ : Nonempty (Place K S) := ⟨Sum.inl (Classical.arbitrary (InfinitePlace K))⟩
  have hs0 : Fintype.card (Place K S) ≠ 0 := Fintype.card_ne_zero
  set F : ℝ := (q.factorial : ℝ) ^ 2 with hF
  have hF1 : 1 ≤ F :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero q))
  have hF0 : 0 < F := lt_of_lt_of_le one_pos hF1
  set B : ℕ := (Fintype.card ι - 1).choose (q - 1) with hB
  set E : ℝ := F ^ ((Fintype.card (Sub ι q) - 1) * Fintype.card (Place K S)) * max C₂ 1 ^ B
    with hE
  have hE0 : 0 < E := by positivity
  set c₄ : ℝ := (c₁ / E) ^ ((Fintype.card (Place K S) : ℝ)⁻¹) with hc₄
  have hc₄0 : 0 < c₄ := Real.rpow_pos_of_pos (div_pos hc₁ hE0) _
  have hc₄s : c₄ ^ Fintype.card (Place K S) = c₁ / E :=
    Real.rpow_inv_natCast_pow (div_pos hc₁ hE0).le hs0
  refine ⟨c₄ / F, div_pos hc₄0 hF0, F / c₄, ?_⟩
  intro A hA c hgap c' j j' hj hj'
  have hAc : ∀ v (s' : Sub ι q), 0 < compoundBox q A v s' := fun v s' =>
    Finset.prod_pos fun i _ => hA v i
  have hμmono : Monotone c.mu := c.mu_mono
  obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.1 (lt_of_le_of_lt (Nat.zero_le _) k.2)
  obtain ⟨s₀⟩ : Nonempty (Sub ι q) := Fintype.card_pos_iff.1 (lt_of_le_of_lt (Nat.zero_le _) j.2)
  have hμ0 : ∀ i, 0 ≤ c.mu i := fun i => (c.inBox i).nonneg v₀ (hA v₀ i₀)
  have hμk' : 0 < c.mu k' := by
    by_contra hcon
    have h2 : c₄ / F * c.mu k' ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (div_pos hc₄0 hF0).le (not_lt.mp hcon)
    linarith [hμ0 k]
  set G : ℝ := ∏ i ∈ Finset.Ioi k', c.mu i with hG
  have hG0 : 0 < G := Finset.prod_pos fun i hi =>
    lt_of_lt_of_le hμk' (hμmono (Finset.mem_Ioi.mp hi).le)
  -- the wedges of the points of the chain
  set X : Sub (Fin (Fintype.card ι)) q → Sub ι q → K := fun σ =>
    wedge q fun a => c.pt (σ.1.orderEmbOfFin σ.2 a) with hX
  have hXind : LinearIndependent K X := linearIndependent_wedge c.pt c.linearIndependent
  have hXbox : ∀ σ : Sub (Fin (Fintype.card ι)) q,
      InBox (fun v => compound q (L v)) (compoundBox q A) (F * ∏ i ∈ σ.1, c.mu i) (X σ) := by
    exact fun σ => c.inBox_wedge hA σ
  -- the subset of the last `q` indices
  have hcardIci : (Finset.Ici k').card = q := by
    rw [Fin.card_Ici]
    omega
  set σ₀ : Sub (Fin (Fintype.card ι)) q := ⟨Finset.Ici k', hcardIci⟩ with hσ₀
  have hπ₀ : ∏ i ∈ σ₀.1, c.mu i = c.mu k' * G := (Finset.mul_prod_Ioi_eq_prod_Ici k').symm
  have hπ₀nn : 0 ≤ c.mu k' * G := mul_nonneg hμk'.le hG0.le
  have hπ : ∀ σ : Sub (Fin (Fintype.card ι)) q, σ ≠ σ₀ → ∏ i ∈ σ.1, c.mu i ≤ c.mu k * G := by
    intro σ hσ
    obtain ⟨m, hmσ, hmk⟩ : ∃ m ∈ σ.1, m ≤ k := by
      by_contra hcon
      push Not at hcon
      refine hσ (Subtype.ext (Finset.eq_of_subset_of_card_le (fun m hm => Finset.mem_Ici.mpr ?_)
        (by rw [σ.2]; exact hcardIci.le)))
      have h2 := Fin.lt_def.mp (hcon m hm)
      exact Fin.le_def.mpr (by omega)
    rw [← Finset.mul_prod_erase σ.1 _ hmσ]
    refine mul_le_mul (hμmono hmk) (prod_le_prod_Ioi hμmono hμ0 k' _ ?_)
      (Finset.prod_nonneg fun i _ => hμ0 i) (hμ0 k)
    rw [Finset.card_erase_of_mem hmσ, σ.2, Fin.card_Ioi]
    omega
  -- the hyperplane spanned by the wedges other than the last one
  set H : Submodule K (Sub ι q → K) := Submodule.span K (X '' {σ | σ ≠ σ₀}) with hH
  have hXσ₀ : X σ₀ ∉ H := hXind.notMem_span_image fun h => h rfl
  have hcardSub : Fintype.card (Sub (Fin (Fintype.card ι)) q) = Fintype.card (Sub ι q) := by
    rw [Fintype.card_finset_len, Fintype.card_finset_len, Fintype.card_fin]
  have hcardO : Fintype.card {σ : Sub (Fin (Fintype.card ι)) q // σ ≠ σ₀} =
      Fintype.card (Sub ι q) - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcardSub]
  -- a point outside the hyperplane has large gauge
  have key : ∀ (ω : Sub ι q → K) (t : ℝ),
      InBox (fun v => compound q (L v)) (compoundBox q A) t ω → ω ∉ H →
      c₄ * (c.mu k' * G) ≤ t := by
    intro ω t hω hωH
    have ht0 : 0 ≤ t := hω.nonneg v₀ (hAc v₀ s₀)
    have hOind : LinearIndependent K (fun o : Option {σ : Sub (Fin (Fintype.card ι)) q // σ ≠ σ₀} =>
        Option.casesOn' o ω fun σ => X σ.1) := by
      rw [linearIndependent_option']
      refine ⟨hXind.comp _ Subtype.val_injective, ?_⟩
      rw [hH, Set.image_eq_range] at hωH
      exact hωH
    have hcardOpt : Fintype.card (Option {σ : Sub (Fin (Fintype.card ι)) q // σ ≠ σ₀}) =
        Fintype.card (Sub ι q) := by
      rw [Fintype.card_option, hcardO]
      omega
    set e : Fin (Fintype.card (Sub ι q)) ≃
        Option {σ : Sub (Fin (Fintype.card ι)) q // σ ≠ σ₀} :=
      (Fintype.equivFinOfCardEq hcardOpt).symm with he
    set T : Option {σ : Sub (Fin (Fintype.card ι)) q // σ ≠ σ₀} → ℝ := fun o =>
      Option.casesOn' o t fun σ => F * ∏ i ∈ σ.1.1, c.mu i with hT
    have h2 := h1 (compoundBox q A) hAc
      (fun a => Option.casesOn' (e a) ω fun σ => X σ.1) (fun a => T (e a))
      (hOind.comp e e.injective) (fun a => by
        rcases e a with _ | σ
        · exact hω
        · exact hXbox σ.1)
    set P : ℝ := ∏ σ : {σ : Sub (Fin (Fintype.card ι)) q // σ ≠ σ₀}, ∏ i ∈ σ.1.1, c.mu i with hP
    have h3 : ∏ a, T (e a) = t * (F ^ (Fintype.card (Sub ι q) - 1) * P) := by
      rw [Equiv.prod_comp e T, Fintype.prod_option]
      simp only [hT, Option.casesOn'_none, Option.casesOn'_some]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcardO]
    have hPπ : P * (c.mu k' * G) = (∏ i, c.mu i) ^ B := by
      have h5 := prod_sub_prod (ι := Fin (Fintype.card ι)) (fun i => c.mu i) hq
      rw [Fintype.card_fin] at h5
      rw [← h5, ← hπ₀, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ σ₀), mul_comm]
      congr 1
      exact (Finset.prod_subtype (p := fun σ => σ ≠ σ₀) (Finset.univ.erase σ₀) (by simp)
        fun σ : Sub (Fin (Fintype.card ι)) q => ∏ i ∈ σ.1, c.mu i).symm
    have hvol : ∏ v, ∏ s' : Sub ι q, compoundBox q A v s' = (∏ v, ∏ i, A v i) ^ B :=
      prod_compoundBox A hq
    rw [h3, hvol] at h2
    have h6 : ((∏ i, c.mu i) ^ Fintype.card (Place K S) * ∏ v, ∏ i, A v i) ^ B ≤ max C₂ 1 ^ B :=
      pow_le_pow_left₀ (mul_nonneg (pow_nonneg (Finset.prod_nonneg fun i _ => hμ0 i) _)
        (Finset.prod_nonneg fun v _ => Finset.prod_nonneg fun i _ => (hA v i).le))
        ((h4 A hA c).trans (le_max_left _ _)) B
    have h7 : ((∏ i, c.mu i) ^ Fintype.card (Place K S) * ∏ v, ∏ i, A v i) ^ B =
        (P * (c.mu k' * G)) ^ Fintype.card (Place K S) * (∏ v, ∏ i, A v i) ^ B := by
      rw [mul_pow, ← pow_mul, mul_comm (Fintype.card (Place K S)) B, pow_mul, hPπ]
    have h8 : c₁ * (c.mu k' * G) ^ Fintype.card (Place K S) ≤
        t ^ Fintype.card (Place K S) * E :=
      calc c₁ * (c.mu k' * G) ^ Fintype.card (Place K S)
          ≤ (t * (F ^ (Fintype.card (Sub ι q) - 1) * P)) ^ Fintype.card (Place K S) *
              (∏ v, ∏ i, A v i) ^ B * (c.mu k' * G) ^ Fintype.card (Place K S) :=
            mul_le_mul_of_nonneg_right h2 (pow_nonneg hπ₀nn _)
        _ = t ^ Fintype.card (Place K S) *
              F ^ ((Fintype.card (Sub ι q) - 1) * Fintype.card (Place K S)) *
              ((∏ i, c.mu i) ^ Fintype.card (Place K S) * ∏ v, ∏ i, A v i) ^ B := by
            rw [h7]
            ring
        _ ≤ t ^ Fintype.card (Place K S) *
              F ^ ((Fintype.card (Sub ι q) - 1) * Fintype.card (Place K S)) * max C₂ 1 ^ B :=
            mul_le_mul_of_nonneg_left h6 (by positivity)
        _ = t ^ Fintype.card (Place K S) * E := by
            rw [hE]
            ring
    have h9 : (c₄ * (c.mu k' * G)) ^ Fintype.card (Place K S) ≤ t ^ Fintype.card (Place K S) := by
      rw [mul_pow, hc₄s, div_mul_eq_mul_div, div_le_iff₀ hE0]
      exact h8
    exact (pow_le_pow_iff_left₀ (mul_nonneg hc₄0.le hπ₀nn) ht0 hs0).mp h9
  -- the minimum of index `R - 2` of the compound
  have hνj : c'.mu j ≤ F * (c.mu k * G) := by
    have hcardO' : Fintype.card {σ : Sub (Fin (Fintype.card ι)) q // σ ≠ σ₀} = (j : ℕ) + 1 := by
      rw [hcardO]
      omega
    set e : Fin ((j : ℕ) + 1) ≃ {σ : Sub (Fin (Fintype.card ι)) q // σ ≠ σ₀} :=
      (Fintype.equivFinOfCardEq hcardO').symm with he
    refine c'.mu_le_of_linearIndependent j (fun a => X (e a).1)
      (hXind.comp _ (Subtype.val_injective.comp e.injective)) fun a => ?_
    exact (hXbox (e a).1).mono (fun v s' => (hAc v s').le)
      (mul_le_mul_of_nonneg_left (hπ _ (e a).2) hF0.le)
  -- the last minimum of the compound
  obtain ⟨i, hi⟩ : ∃ i, c'.pt i ∉ H := by
    by_contra hcon
    push Not at hcon
    have htop : Submodule.span K (Set.range c'.pt) = ⊤ :=
      c'.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)
    exact hXσ₀ (Submodule.span_le.mpr (Set.range_subset_iff.mpr hcon) (htop ▸ Submodule.mem_top))
  have hνj' : c₄ * (c.mu k' * G) ≤ c'.mu j' :=
    (key _ _ (c'.inBox i) hi).trans (c'.mu_mono (Fin.le_def.mpr (by have := i.2; omega)))
  refine ⟨?_, fun y hy => ?_⟩
  · calc c'.mu j * c.mu k' ≤ F * (c.mu k * G) * c.mu k' :=
          mul_le_mul_of_nonneg_right hνj hμk'.le
      _ = F / c₄ * (c₄ * (c.mu k' * G) * c.mu k) := by
          field_simp
      _ ≤ F / c₄ * (c'.mu j' * c.mu k) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hνj' (hμ0 k))
            (div_pos hF0 hc₄0).le
  · -- all points but the last of the chain of the compound span the hyperplane
    have hflagH : c'.flag j' = H := by
      have hle' : c'.flag j' ≤ H := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨i, hi, rfl⟩
        by_contra hnot
        have hi' : (i : ℕ) < j' := hi
        have h9 := key _ _ (c'.inBox i) hnot
        have h10 : c'.mu i ≤ c'.mu j := c'.mu_mono (Fin.le_def.mpr (by omega))
        have h11 : F * (c.mu k * G) < c₄ * (c.mu k' * G) :=
          calc F * (c.mu k * G) < F * (c₄ / F * c.mu k' * G) :=
                mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hgap hG0) hF0
            _ = c₄ * (c.mu k' * G) := by
                field_simp
        linarith
      refine Submodule.eq_of_le_of_finrank_le hle' ?_
      have h12 : Module.finrank K H ≤ j' := by
        have h12a : H = Submodule.span K (Set.range
            fun σ : {σ : Sub (Fin (Fintype.card ι)) q // σ ≠ σ₀} => X σ.1) := by
          rw [hH, Set.image_eq_range]
          rfl
        rw [h12a]
        refine (finrank_range_le_card _).trans ?_
        rw [hcardO]
        omega
      have h13 : Module.finrank K (c'.flag j') = j' := c'.finrank_flag j' j'.2.le
      omega
    rw [hflagH]
    have hspan : Submodule.span K (Set.range c.pt) = ⊤ :=
      c.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)
    have h14 := wedge_mem_span_of_mem_span c.pt hspan {i | (i : ℕ) < p} y ⟨0, hq⟩ hy
    refine Submodule.span_mono ?_ h14
    rintro _ ⟨σ, ⟨m, hmσ, hmp⟩, rfl⟩
    refine ⟨σ, ?_, rfl⟩
    rintro rfl
    have h15 := Fin.le_def.mp (Finset.mem_Ici.mp hmσ)
    have h16 : (m : ℕ) < p := hmp
    omega

end Core

section Compound

variable {K : Type*} [Field K] [NumberField K] {S : Finset (FinitePlace K)}
  {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]

/-- (CP-1) **Mahler's lemma on the last two minima of a compound.** Let `p + q` be the number
of coordinates. If the minima of index `p - 1` and `p` of a box are far apart, then in the
`q`-th compound box the last two minima are far apart by the same ratio up to a constant, and
every wedge of `q` points the first of which lies in the span of the first `p` points of the
chain lies in the span of all but the last point of a minimal chain of the compound. -/
theorem exists_compound_gap (L : Place K S → Matrix ι ι ℤ) (hL : ∀ v, (L v).det ≠ 0)
    {p q : ℕ} (hq : 0 < q) (hpq : p + q = Fintype.card ι)
    (k k' : Fin (Fintype.card ι)) (hk : (k : ℕ) + 1 = p) (hk' : (k' : ℕ) = p) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, ∀ (A : Place K S → ι → ℝ), (∀ v i, 0 < A v i) →
      ∀ c : MinimalChain L A, c.mu k < κ * c.mu k' →
        ∀ (c' : MinimalChain (fun v => compound q (L v)) (compoundBox q A))
          (j j' : Fin (Fintype.card (Sub ι q))), (j : ℕ) + 2 = Fintype.card (Sub ι q) →
          (j' : ℕ) + 1 = Fintype.card (Sub ι q) →
          c'.mu j * c.mu k' ≤ C * (c'.mu j' * c.mu k) ∧
          ∀ y : Fin q → ι → K, y ⟨0, hq⟩ ∈ c.flag p → wedge q y ∈ c'.flag j' := by
  obtain ⟨C₁, hC₁⟩ := exists_ne_zero_inBox L hL
  exact exists_compound_gap_of L (fun v => by convert hL v) hq hpq k k' hk hk'
    (exists_prod_mu_le_of_forall_exists_ne_zero_inBox L hL hC₁)

end Compound

end SUnitEquation
