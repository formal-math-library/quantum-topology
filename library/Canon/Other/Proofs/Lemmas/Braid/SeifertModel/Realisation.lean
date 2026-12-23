import Canon.Other.Proofs.Lemmas.Braid.SeifertModel.ChainRings
import Canon.Other.Proofs.Lemmas.Braid.SeifertModel.HandlesBase
import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy

/-!
# The model of a Seifert manifold realised in space

The closure of the model braid is the link of the round circle, the chains in blocks over discs
about points of the circle of radius one half and the ellipses of the handles in further blocks,
with the framing numbers of the model.

## Main results

* `Canon.exists_isSeifertModel_pieces`
-/

noncomputable section

open Set Metric Function Complex Topology Filter

namespace Canon

/-- In radii small enough the discs about the centres of the blocks are those of a placing and
miss the rays through one another. -/
theorem exists_radius_blockCentre (N : ℕ) :
    ∃ ρ : ℝ, IsBlockPlacing (fun i : Fin N => blockCentre N i) ρ ∧
      ∀ i j : Fin N, i ≠ j → ∀ t ∈ Icc (1 : ℝ) (1 / ‖blockCentre N i‖),
        (t : ℂ) * blockCentre N i ∉ closedBall (blockCentre N j) (2 * ρ) := by
  have hn : ∀ i : ℕ, ‖blockCentre N i‖ = 1 / 2 := fun i => by
    rw [blockCentre, norm_div, Complex.norm_exp_ofReal_mul_I, Complex.norm_ofNat]
  have hinj : ∀ i j : Fin N, blockCentre N i = blockCentre N j → i = j := fun i j e => by
    have hN : (0 : ℝ) < N := by exact_mod_cast i.pos
    simp only [blockCentre, div_left_inj' (two_ne_zero' ℂ)] at e
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
    have hk' : ((i : ℕ) : ℝ) - (j : ℕ) = k * N := by
      have h1 := congrArg Complex.im hk
      simp at h1
      field_simp at h1
      nlinarith [Real.pi_pos]
    have hk'' : ((i : ℕ) : ℤ) - (j : ℕ) = k * N := by exact_mod_cast hk'
    have h0 : k = 0 := by
      rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
      · nlinarith [i.isLt, j.isLt]
      · exact hk0
      · nlinarith [i.isLt, j.isLt]
    subst h0
    exact Fin.ext (by omega)
  suffices h : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), IsBlockPlacing (fun i : Fin N => blockCentre N i) ρ ∧
      ∀ i j : Fin N, i ≠ j → ∀ t ∈ Icc (1 : ℝ) (1 / ‖blockCentre N i‖),
        (t : ℂ) * blockCentre N i ∉ closedBall (blockCentre N j) (2 * ρ) from h.exists
  have hsmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 4 * ρ < ε := fun ε hε =>
    nhdsWithin_le_nhds ((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)
      |>.eventually (gt_mem_nhds hε))
  have hsep : ∀ i j : Fin N, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), i ≠ j →
      4 * ρ < ‖blockCentre N i - blockCentre N j‖ := fun i j => by
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => absurd hij h
    · filter_upwards [hsmall _ (norm_pos_iff.2 (sub_ne_zero.2 fun e => hij (hinj i j e)))] with
        ρ hρ _ using hρ
  have hline : ∀ i j : Fin N, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), i ≠ j →
      ∀ t ∈ Icc (1 : ℝ) (1 / ‖blockCentre N i‖),
        4 * ρ < ‖(t : ℂ) * blockCentre N i - blockCentre N j‖ := fun i j => by
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => absurd hij h
    have hne : (Icc (1 : ℝ) (1 / ‖blockCentre N i‖)).Nonempty := by
      rw [hn, nonempty_Icc]; norm_num
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne
      (f := fun t : ℝ => ‖(t : ℂ) * blockCentre N i - blockCentre N j‖) (by fun_prop)
    have hpos : 0 < ‖(t₀ : ℂ) * blockCentre N i - blockCentre N j‖ := by
      refine norm_pos_iff.2 (sub_ne_zero.2 fun e => hij (hinj i j ?_))
      have h1 := congrArg norm e
      rw [norm_mul, hn, hn, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans ht₀.1)] at h1
      rw [show (t₀ : ℝ) = 1 by linarith, ofReal_one, one_mul] at e
      exact e
    filter_upwards [hsmall _ hpos] with ρ hρ _ t ht
    exact hρ.trans_le (hmin ht)
  filter_upwards [self_mem_nhdsWithin, hsmall (1 / 2) one_half_pos,
    eventually_all.2 fun i => eventually_all.2 (hsep i),
    eventually_all.2 fun i => eventually_all.2 (hline i)] with ρ (hρ : 0 < ρ) h1 h2 h3
  refine ⟨⟨hρ, fun i j hij => Set.disjoint_left.2 fun v hi hj => ?_, fun i hi => ?_,
    fun i v hv => ?_⟩, fun i j hij t ht hm => ?_⟩
  · rw [mem_closedBall_iff_norm] at hi hj
    have := h2 i j hij
    have h4 := norm_sub_le_norm_sub_add_norm_sub (blockCentre N i) v (blockCentre N j)
    rw [norm_sub_rev (blockCentre N i) v] at h4
    linarith
  · rw [mem_closedBall_iff_norm, zero_sub, norm_neg, hn] at hi
    linarith
  · rw [mem_closedBall_iff_norm] at hv
    rw [mem_ball_zero_iff]
    have h4 := norm_le_norm_add_norm_sub' v (blockCentre N i)
    rw [hn] at h4
    linarith
  · rw [mem_closedBall_iff_norm] at hm
    linarith [h3 i j hij t ht]

private theorem sum_length_eq (cs : List (List ℤ)) :
    ∑ i ∈ Finset.range cs.length, (cs.getD i []).length = cs.flatten.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.length_cons, Finset.sum_range_succ', List.getD_cons_succ, List.getD_cons_zero,
      ih, List.flatten_cons, List.length_append]
    omega

private theorem flatten_getD : ∀ (cs : List (List ℤ)) (i k : ℕ), k < (cs.getD i []).length →
    cs.flatten.getD ((∑ j ∈ Finset.range i, (cs.getD j []).length) + k) 0 = (cs.getD i []).getD k 0
  | [], i, k, h => by simp at h
  | c :: cs, 0, k, h => by
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, List.flatten_cons,
      List.getD_cons_zero] at h ⊢
    rw [List.getD_append _ _ _ _ h]
  | c :: cs, i + 1, k, h => by
    simp only [List.getD_cons_succ, Finset.sum_range_succ', List.getD_cons_zero,
      List.flatten_cons] at h ⊢
    rw [List.getD_append_right _ _ _ _ (by omega),
      show (∑ j ∈ Finset.range i, (cs.getD j []).length) + c.length + k - c.length =
        (∑ j ∈ Finset.range i, (cs.getD j []).length) + k by omega, flatten_getD cs i k h]

private theorem memberSets_getD {y : ℕ → ℂ} {ρ : ℝ} {len : ℕ → ℕ} {i k : ℕ} (hk : k < len i) :
    ∀ m, i < m → (memberSets y ρ len m).getD ((∑ j ∈ Finset.range i, len j) + k) ∅ =
      memberCore (y i) ρ k
  | 0, h => absurd h (Nat.not_lt_zero _)
  | m + 1, h => by
    rw [memberSets_succ]
    rcases (Nat.le_of_lt_succ h).lt_or_eq with hlt | rfl
    · rw [List.getD_append, memberSets_getD hk m hlt]
      rw [length_memberSets]
      have := Finset.sum_le_sum_of_subset (f := len) (Finset.range_subset_range.2 hlt)
      rw [Finset.sum_range_succ] at this
      omega
    · rw [List.getD_append_right _ _ _ _ (by rw [length_memberSets]; omega), length_memberSets,
        Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_map,
        List.getElem_range]

/-- The pieces of the model are a realisation of it. -/
theorem exists_isSeifertModel_pieces (cs : List (List ℤ)) (h : ℕ) :
    ∃ (y : Fin (cs.length + 1 + h) → ℂ) (ρ : ℝ), IsBlockPlacing y ρ ∧
      ∃ (L : SpatialFramedLink) (e : Fin (seifertStrands cs h) ≃ Fin L.numComponents),
        L.IsSeifertModel cs h e ∧ ∃ π : SeifertPiece cs h ≃ Fin L.numComponents,
          ∀ x, range (L.curve (π x)) = pieceCore y ρ x ∧
            L.framingNumber (π x) = pieceFraming x := by
  classical
  set N := cs.length + 1 + h + 1
  obtain ⟨ρ, hy, hray⟩ := exists_radius_blockCentre N
  refine ⟨fun i => blockCentre N i, ρ,
    ⟨hy.pos, fun i j hij => hy.disjoint (i := i.castSucc) (j := j.castSucc)
      (fun e => hij (Fin.castSucc_injective _ e)), fun i => hy.ne_zero i.castSucc,
      fun i => hy.subset_ball i.castSucc⟩, ?_⟩
  set B : List (Set (EuclideanSpace ℝ (Fin 3))) := List.ofFn fun q : Fin (2 * h) =>
    handlePattern (blockCentre N (cs.length + 1 + (q : ℕ) / 2)) ρ
      ⟨(q : ℕ) % 2, Nat.mod_lt _ two_pos⟩ with hBdef
  have hB : ∀ X ∈ B, ∀ v ∈ X, ∃ j : Fin N, cs.length ≤ (j : ℕ) ∧
      SphereThree.firstCoord (toSphereThree v) ∈ closedBall (blockCentre N j) (2 * ρ) := by
    intro X hX v hv
    obtain ⟨q, rfl⟩ := List.mem_ofFn.1 hX
    obtain ⟨z, rfl⟩ := hv
    refine ⟨⟨cs.length + 1 + (q : ℕ) / 2, by have := q.isLt; omega⟩,
      by simp only; omega, hy.firstCoord_mem_closedBall ⟨_, _⟩ ?_⟩
    rw [SeifertHandle.placing_apply, norm_mul, norm_inv, Complex.norm_ofNat]
    have := SeifertHandle.norm_tube_fst_le ⟨(q : ℕ) % 2, Nat.mod_lt _ two_pos⟩ (z, (0 : ℂ))
    rw [norm_zero, mul_zero, add_zero] at this
    show (4 : ℝ)⁻¹ * ‖(SeifertHandle.curve _ z).1‖ ≤ 2
    have : ‖(SeifertHandle.curve ⟨(q : ℕ) % 2, Nat.mod_lt _ two_pos⟩ z).1‖ ≤ 1 := this
    linarith
  set len : ℕ → ℕ := fun i => (cs.getD i []).length with hlen
  have base' : (BraidGroup.handlesBraid (2 * h + 1) h 0).IsClosureOn
      fun q => (range roundCircle :: B).getD q ∅ := by
    refine (isClosureOn_handlesBraid (N := N) (s := cs.length + 1) (by omega) hy).congr fun q => ?_
    cases q using Fin.cases with
    | zero => simp
    | succ q => simp [B, List.getD_eq_getElem?_getD]
  have hl : (memberSets (blockCentre N) ρ len cs.length).length = cs.flatten.length := by
    rw [length_memberSets, sum_length_eq]
  have hclos := IsBlockPlacing.isClosureOn_chains (len := len) hy hray (by omega) hB base'
    cs.length le_rfl (seifertStrands cs h) (by rw [hl]; rfl)
  rw [hl, ← chainsBraid_eq_claspProd] at hclos
  obtain ⟨F, f, hF, hf, hS⟩ := hclos
  set e : Fin (seifertStrands cs h) ≃ Fin F.numComponents := Equiv.ofBijective f hf
  obtain ⟨v, hv, hn⟩ := SpatialFramedLink.exists_framingNumber_eq_apply F.toLink
    fun i => seifertFraming cs (e.symm i)
  let pos : SeifertPiece cs h → ℕ := Sum.elim (fun _ => 0) (Sum.elim
    (fun x => (∑ j ∈ Finset.range x.1, len j) + x.2 + 1)
    fun x => cs.flatten.length + 2 * x.1 + x.2 + 1)
  have hget : ∀ i : Fin cs.length, cs.getD i [] = cs.get i := fun i => by
    simp
  have hchain : ∀ x : Σ i : Fin cs.length, Fin (cs.get i).length,
      (∑ j ∈ Finset.range x.1, len j) + x.2 < cs.flatten.length := fun x => by
    have h1 := Finset.sum_le_sum_of_subset (f := len)
      (Finset.range_subset_range.2 (show (x.1 : ℕ) + 1 ≤ cs.length from x.1.isLt))
    rw [Finset.sum_range_succ] at h1
    have h2 : (x.2 : ℕ) < len x.1 := by simp only [len, hget]; exact x.2.isLt
    rw [sum_length_eq] at h1
    omega
  have hpos : ∀ x, pos x < seifertStrands cs h := fun x => by
    rcases x with u | x | ⟨j, a⟩
    · simp [pos, seifertStrands]
    · have := hchain x
      simp only [pos, Sum.elim_inr, Sum.elim_inl, seifertStrands]; omega
    · have := a.isLt
      have := j.isLt
      simp only [pos, Sum.elim_inr, seifertStrands]; omega
  have hinj : Injective fun x => (⟨pos x, hpos x⟩ : Fin (seifertStrands cs h)) := by
    intro x x' e'
    simp only [Fin.mk.injEq] at e'
    rcases x with u | x | ⟨j, a⟩ <;> rcases x' with u' | x' | ⟨j', a'⟩ <;>
      simp only [pos, Sum.elim_inl, Sum.elim_inr] at e' <;> try omega
    · rfl
    · obtain ⟨i, k⟩ := x
      obtain ⟨i', k'⟩ := x'
      simp only at e'
      have hk : (k : ℕ) < len i := by simp only [len, hget]; exact k.isLt
      have hk' : (k' : ℕ) < len i' := by simp only [len, hget]; exact k'.isLt
      have hii : i = i' := by
        rcases lt_trichotomy i i' with hlt | rfl | hlt
        · have h1 := Finset.sum_le_sum_of_subset (f := len)
            (Finset.range_subset_range.2 (show (i : ℕ) + 1 ≤ i' from hlt))
          rw [Finset.sum_range_succ] at h1; omega
        · rfl
        · have h1 := Finset.sum_le_sum_of_subset (f := len)
            (Finset.range_subset_range.2 (show (i' : ℕ) + 1 ≤ i from hlt))
          rw [Finset.sum_range_succ] at h1; omega
      subst hii
      obtain rfl : k = k' := Fin.ext (by omega)
      rfl
    · have := hchain x; omega
    · have := hchain x'; omega
    · obtain rfl : j = j' := Fin.ext (by omega)
      obtain rfl : a = a' := Fin.ext (by omega)
      rfl
  have hcard : Fintype.card (SeifertPiece cs h) = Fintype.card (Fin (seifertStrands cs h)) := by
    have hsum : ∑ i : Fin cs.length, (cs.get i).length = cs.flatten.length := by
      rw [← sum_length_eq, ← Fin.sum_univ_eq_sum_range]
      simp
    rw [Fintype.card_fin (seifertStrands cs h), seifertStrands, ← hsum]
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_sigma, Fintype.card_prod,
      Fintype.card_fin]
    ring
  let π : SeifertPiece cs h ≃ Fin F.numComponents :=
    (Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, hcard⟩)).trans e
  refine ⟨⟨F.toLink, v, hv⟩, e, ⟨⟨F.framing, F.isFraming, hF⟩,
    fun p => (hn _).trans (by rw [e.symm_apply_apply])⟩, π, fun x => ⟨?_, ?_⟩⟩
  · show range (F.curve (f ⟨pos x, hpos x⟩)) = _
    rw [hS]
    rcases x with u | x | ⟨j, a⟩
    · exact range_roundCircle
    · simp only [pos, Sum.elim_inr, Sum.elim_inl, List.getD_cons_succ]
      rw [List.getD_append _ _ _ _ (by rw [hl]; exact hchain x),
        memberSets_getD (by simp only [len, hget]; exact x.2.isLt) _ x.1.isLt]
      simp [pieceCore, memberCore]
    · simp only [pos, Sum.elim_inr, List.getD_cons_succ]
      have hlt : 2 * (j : ℕ) + a < 2 * h := by have := a.isLt; have := j.isLt; omega
      rw [List.getD_append_right _ _ _ _ (by omega), hl,
        show cs.flatten.length + 2 * (j : ℕ) + a - cs.flatten.length = 2 * j + a by omega,
        List.getD_eq_getElem _ _ (by simpa [B] using hlt)]
      have hd : (2 * (j : ℕ) + a) / 2 = j := by have := a.isLt; omega
      have hm : (⟨(2 * (j : ℕ) + a) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = a :=
        Fin.ext (by have := a.isLt; simp only; omega)
      simp only [B, List.getElem_ofFn, hd, hm, handlePattern]
      simp [pieceCore]
  · refine (hn _).trans ?_
    show seifertFraming cs ((e.symm (e ⟨pos x, hpos x⟩)) : ℕ) = _
    rw [e.symm_apply_apply]
    rcases x with u | x | ⟨j, a⟩
    · rfl
    · simp only [pos, Sum.elim_inr, Sum.elim_inl, seifertFraming, List.getD_cons_succ]
      rw [flatten_getD cs _ _ (by rw [hget]; exact x.2.isLt), hget]
      simp [pieceFraming]
    · simp only [pos, Sum.elim_inr, seifertFraming, List.getD_cons_succ]
      rw [List.getD_eq_default _ _ (by omega)]
      rfl

end Canon

end
