import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.VertFrame

/-!
# Existence of vertical frames

Between frames of the rows `0` and `1` there is a vertical frame as soon as every vertical edge
has a non-zero corner at the depth of its vertex in the row `1` and the weights of the vertical
neighbours of a vertex of the row `1` add up to the modulus times its weight.

## Main definitions

* `SmallIndexSubfactors.IsVertShape F E V`: these hypotheses.

## Main results

* `SmallIndexSubfactors.exists_vertFrame`.
-/

noncomputable section

namespace SmallIndexSubfactors

open LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄} {G H : GradedShape} {F : RowFrame L 0 G} {E : RowFrame L 1 H}
  {V : VertShape G H}

/-- The rows `0` and `1` are joined by the vertical edges `V`. -/
structure IsVertShape (F : RowFrame L 0 G) (E : RowFrame L 1 H) (V : VertShape G H) : Prop where
  sum_weight : ∀ c, ∑ a, (if V.vadj a c then G.weight a else 0) = L.modulus * H.weight c
  corner : ∀ a c, V.vadj a c → ∃ x ∈ L.alg 0 (0 + (H.depth c + 1)),
    E.proj c (H.depth c) * x * F.proj a (H.depth c + 1) ≠ 0

/-- A vertical edge carries a partial isometry at the depth of its vertex in the row `1`. -/
theorem IsVertShape.exists_edge (h : IsVertShape F E V) {a : G.V} {c : H.V} (hac : V.vadj a c) :
    ∃ v ∈ L.alg 0 (0 + (H.depth c + 1)),
      star v * v = F.proj a (H.depth c + 1) ∧ E.proj c (H.depth c) * v = v := by
  have hc := GradedShape.at_depth c
  have ha := V.at_succ hac hc
  set j := H.depth c
  obtain ⟨x, hx, hne⟩ := h.corner a c hac
  have hq : E.proj c j ∈ L.alg 0 (0 + (j + 1)) := mem_zero_of_mem_one (E.proj_mem c j hc)
  have hz : E.proj c j * x * F.proj a (j + 1) ∈ L.alg 0 (0 + (j + 1)) :=
    mul_mem (mul_mem hq hx) (F.proj_mem a (j + 1) ha)
  obtain ⟨t, ht⟩ := F.sandwich a (j + 1) ha (star x * E.proj c j * x)
    (mul_mem (mul_mem (star_mem hx) hq) hx)
  have hs : star (E.proj c j * x * F.proj a (j + 1)) * (E.proj c j * x * F.proj a (j + 1)) =
      t • F.proj a (j + 1) := by
    rw [← ht, star_mul, star_mul, F.star_proj ha, E.star_proj hc]
    simp only [mul_assoc]
    rw [← mul_assoc (E.proj c j) (E.proj c j), E.proj_mul_proj hc]
  have hp0 : F.proj a (j + 1) ≠ 0 := fun h0 =>
    F.tr_proj_ne_zero ha (by rw [h0, map_zero])
  obtain ⟨α, hα⟩ :=
    L.exists_real_mul_self_mul_eq_one (F.isStarProjection_proj a (j + 1) ha) hp0 hne hs
  refine ⟨(α : ℂ) • (E.proj c j * x * F.proj a (j + 1)), StarSubalgebra.smul_mem _ hz _, ?_, ?_⟩
  · rw [star_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_smul_comm, hs, smul_smul, hα,
      one_smul]
  · rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, E.proj_mul_proj hc]

open Classical in
/-- **Existence of vertical frames.** -/
theorem exists_vertFrame (h : IsVertShape F E V) : Nonempty (VertFrame F E V) := by
  let v : G.V → H.V → 𝔄 := fun a c =>
    if hac : V.vadj a c then (h.exists_edge hac).choose else 0
  let w : G.V → H.V → ℕ → 𝔄 := fun a c => reflectAt L 1 (H.depth c) (v a c)
  have hspec : ∀ a c j, V.vadj a c → H.At c j → w a c j ∈ L.alg 0 (0 + (j + 1)) ∧
      star (w a c j) * w a c j = F.proj a (j + 1) ∧ E.proj c j * w a c j = w a c j := by
    intro a c j hac hj
    refine GradedShape.At.induction (P := fun j => w a c j ∈ L.alg 0 (0 + (j + 1)) ∧
      star (w a c j) * w a c j = F.proj a (j + 1) ∧ E.proj c j * w a c j = w a c j) ?_ ?_ hj
    · have hv : w a c (H.depth c) = (h.exists_edge hac).choose := by
        simp only [w, v, reflectAt_self _ rfl, dif_pos hac]
      rw [hv]
      exact (h.exists_edge hac).choose_spec
    · rintro k hk ⟨hm, hs, hl⟩
      have hw : w a c (k + 2) = w a c k * L.e (k + 2) := by
        simp only [w]
        rw [reflectAt_add_two _ hk.1, show 1 + k + 1 = k + 2 by omega]
      have hee : L.e (k + 2) * L.e (k + 2) = L.e (k + 2) :=
        (L.e_isStarProjection (k + 2) (by omega)).isIdempotentElem.eq
      have hse : star (L.e (k + 2)) = L.e (k + 2) :=
        (L.e_isStarProjection (k + 2) (by omega)).isSelfAdjoint.star_eq
      have hcomm : L.e (k + 2) * w a c k = w a c k * L.e (k + 2) :=
        L.e_mul_comm_of_mem (by omega) hm
      have ha := V.at_succ hac hk
      rw [hw, show k + 2 + 1 = k + 1 + 2 by omega, F.proj_succ_succ a (k + 1) ha,
        E.proj_succ_succ c k hk, show 0 + (k + 1) + 1 = k + 2 by omega,
        show 1 + k + 1 = k + 2 by omega]
      refine ⟨mul_mem (mem_row_of_le (by omega) hm)
        (L.alg_mono _ _ _ _ (by omega) (by omega) (L.e_mem (k + 2) (by omega))), ?_, ?_⟩
      · rw [star_mul, hse, mul_assoc (L.e (k + 2)), ← mul_assoc (star (w a c k)), hs,
          ← mul_assoc, L.e_mul_comm_of_mem (by omega) (F.proj_mem a (k + 1) ha), mul_assoc, hee]
      · rw [mul_assoc, ← mul_assoc (L.e (k + 2)), hcomm, mul_assoc, hee, ← mul_assoc, hl]
  refine ⟨⟨w, fun a c j hac hj => (hspec a c j hac hj).1,
    fun a c j hac hj => (hspec a c j hac hj).2.1,
    fun a c j hac hj => (hspec a c j hac hj).2.2, fun c j hj => ?_, fun a c j hac hj => ?_⟩⟩
  · refine sum_mul_star_eq (L := L) _ _ (fun a => F.proj a (j + 1))
      (E.isStarProjection_proj c j hj)
      (fun a ha => F.isStarProjection_proj a (j + 1) (V.at_succ ha hj))
      (fun a ha => (hspec a c j ha hj).2.2) (fun a ha => (hspec a c j ha hj).2.1)
      (fun a b ha hb hab => ?_) ?_
    · have h1 := L.mul_eq_self_of_star_mul_self
        (F.isStarProjection_proj a (j + 1) (V.at_succ ha hj)) (hspec a c j ha hj).2.1
      have h1' := congrArg star h1
      rw [star_mul, F.star_proj (V.at_succ ha hj)] at h1'
      have h2 := L.mul_eq_self_of_star_mul_self
        (F.isStarProjection_proj b (j + 1) (V.at_succ hb hj)) (hspec b c j hb hj).2.1
      exact F.eq_zero_of_ne hab (V.at_succ ha hj) (V.at_succ hb hj)
        (mul_mem (star_mem (hspec a c j ha hj).1) (hspec b c j hb hj).1)
        (by rw [← mul_assoc, h1']) (by rw [mul_assoc, h2])
    · have hb : ∀ a, (if V.vadj a c then L.tr (F.proj a (j + 1)) else 0) =
          (((if V.vadj a c then G.weight a else 0) / L.modulus ^ (j + 1) : ℝ) : ℂ) := by
        intro a
        split_ifs with ha
        · rw [F.tr_proj a (j + 1) (V.at_succ ha hj)]
        · simp
      rw [Finset.sum_congr rfl fun a _ => hb a, E.tr_proj c j hj, ← Complex.ofReal_sum,
        ← Finset.sum_div, h.sum_weight c, pow_succ]
      have hd0 := L.modulus_pos
      congr 1
      field_simp
  · simp only [w]
    rw [reflectAt_add_two _ hj.1, show 1 + j + 1 = j + 2 by omega]

end SmallIndexSubfactors

end
