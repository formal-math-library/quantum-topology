import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.QuadrupleSquare

/-!
# The light branch of `2221`

Of the vertices of the level three of a row with the graph `2221` one has another weight than the
others, and it is reached by one path. So a row has exactly one minimal projection of that level
with that trace, the product of the strand along the path with its adjoint.

## Main definitions

* `SmallIndexSubfactors.IsLightBranch`: minimal with the trace of the light branch.

## Main results

* `SmallIndexSubfactors.IsLightBranch.eq_strand`: the uniqueness.
-/

noncomputable section

namespace SmallIndexSubfactors

open LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄} {i : ℕ}

/-- A minimal projection of `A i (i + 3)` with the trace of the short branch of `2221`. -/
def IsLightBranch (L : LambdaLattice 𝔄) (i : ℕ) (p : 𝔄) : Prop :=
  IsMinimalProjection (L.alg i (i + 3)) p ∧
    L.tr p = ((q2221Centre / q2221Modulus / q2221Modulus ^ 3 : ℝ) : ℂ)

namespace RowFrame

variable {G : GradedShape} (F : RowFrame L i G)

/-- A minimal projection of a level that meets a partial isometry ending at a vertex has the
trace of the vertex. -/
theorem tr_eq_of_mul_ne_zero {a : G.V} {j : ℕ} (ha : G.At a j) {p s : 𝔄}
    (hp : IsMinimalProjection (L.alg i (i + j)) p) (hs : s ∈ L.alg i (i + j))
    (hss : star s * s = F.proj a j) (h0 : p * s ≠ 0) : L.tr p = L.tr (F.proj a j) := by
  have hps := hp.2.1.isSelfAdjoint.star_eq
  have hsP : s * F.proj a j = s :=
    L.mul_eq_self_of_star_mul_self (F.isStarProjection_proj a j ha) hss
  have hPs : F.proj a j * star s = star s := by
    conv_rhs => rw [← hsP, star_mul, F.star_proj ha]
  have h1 := F.eq_smul_proj ha (x := star (p * s) * (p * s))
    (mul_mem (star_mem (mul_mem hp.1 hs)) (mul_mem hp.1 hs))
    (by simp only [star_mul, ← mul_assoc, hPs])
    (by rw [mul_assoc, mul_assoc, hsP])
  obtain ⟨c', hc'⟩ := hp.2.2.2 (s * star s) (mul_mem hs (star_mem hs))
  have h2 : p * s * star (p * s) = c' • p := by
    rw [← hc', star_mul, hps]
    simp only [mul_assoc]
  set c := L.tr (star (p * s) * (p * s)) / L.tr (F.proj a j)
  have h3 : c • (p * s) = c' • (p * s) := by
    calc c • (p * s) = p * s * (c • F.proj a j) := by rw [mul_smul_comm, mul_assoc p s, hsP]
      _ = p * s * star (p * s) * (p * s) := by rw [← h1]; simp only [mul_assoc]
      _ = c' • (p * s) := by
          rw [h2, smul_mul_assoc, ← mul_assoc p p, hp.2.1.isIdempotentElem.eq]
  have hcc : c = c' := by
    by_contra hne
    rw [← sub_eq_zero, ← sub_smul] at h3
    exact h0 ((smul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hne))
  have hc0 : c ≠ 0 := fun h =>
    h0 (L.eq_zero_of_tr_star_mul_self (by rw [h1, h, zero_smul, map_zero]))
  have h4 := L.tr_mul_comm (p * s) (star (p * s))
  rw [h1, h2, ← hcc, map_smul, map_smul] at h4
  exact mul_left_cancel₀ hc0 (by simpa only [smul_eq_mul] using h4)

/-- The range of a partial isometry splits along the edges at its end. -/
theorem strand_mul_star {a : G.V} {j : ℕ} (ha : G.At a j) {s : 𝔄} (hs : s * F.proj a j = s) :
    s * star s =
      ∑ b, (if G.adj a b then s * F.hop a b j * star (s * F.hop a b j) else 0) := by
  conv_lhs => arg 1; rw [← hs, ← F.sum_hop a j ha, Finset.mul_sum]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · simp only [star_mul, mul_assoc]
  · simp

/-- A partial isometry onto a vertex is continued along an edge. -/
theorem star_mul_hop_self {a b : G.V} {j : ℕ} (hab : G.adj a b) (ha : G.At a j) {s : 𝔄}
    (hs : star s * s = F.proj a j) :
    star (s * F.hop a b j) * (s * F.hop a b j) = F.proj b (j + 1) := by
  rw [star_mul, mul_assoc, ← mul_assoc (star s), hs, F.proj_mul_hop a b j hab ha,
    F.star_hop_mul_hop a b j hab ha]

end RowFrame

variable (F : RowFrame L i q2221Graded.topShape)

/-- The partial isometry along the path to a branch of level three. -/
def q2221Strand (y : Fin 4) : 𝔄 :=
  F.hop (.inl 0) (.inr 0) 0 * F.hop (.inr 0) (.inl 1) 1 * F.hop (.inl 1) (.inr y) 2

/-- The partial isometry along the path back to the first vertex and up again. -/
def q2221Return : 𝔄 :=
  F.hop (.inl 0) (.inr 0) 0 * F.hop (.inr 0) (.inl 0) 1 * F.hop (.inl 0) (.inr 0) 2

/-- The five paths of length three exhaust the row. -/
theorem q2221_one_eq_sum :
    1 = q2221Return F * star (q2221Return F) +
      ∑ y, q2221Strand F y * star (q2221Strand F y) := by
  have ha : F.hop (.inl 0) (.inr 0) 0 * F.proj (.inr 0) 1 = F.hop (.inl 0) (.inr 0) 0 :=
    F.hop_mul_proj (by decide) (by decide)
  have h := F.strand_mul_star (a := .inl 0) (j := 0) (by decide) (s := 1)
    (by rw [one_mul]; exact F.proj_base)
  rw [star_one, one_mul, Fintype.sum_sum_type] at h
  simp +decide [Fin.sum_univ_four] at h
  rw [h, F.strand_mul_star (a := .inr 0) (j := 1) (by decide) ha, Fintype.sum_sum_type]
  simp +decide [Fin.sum_univ_four, -star_mul]
  rw [F.strand_mul_star (a := .inl 0) (j := 2) (by decide)
      (s := F.hop (.inl 0) (.inr 0) 0 * F.hop (.inr 0) (.inl 0) 1)
      (by rw [mul_assoc, F.hop_mul_proj (by decide) (by decide)]),
    F.strand_mul_star (a := .inl 1) (j := 2) (by decide)
      (s := F.hop (.inl 0) (.inr 0) 0 * F.hop (.inr 0) (.inl 1) 1)
      (by rw [mul_assoc, F.hop_mul_proj (by decide) (by decide)]),
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp +decide [q2221Return, q2221Strand, Fin.sum_univ_four, -star_mul]

/-- The strands are partial isometries onto the branches. -/
theorem star_q2221Strand_mul_self (y : Fin 4) :
    star (q2221Strand F y) * q2221Strand F y = F.proj (.inr y) 3 := by
  have hy : q2221Graded.topShape.adj (.inl 1) (.inr y) :=
    (show ∀ y, q2221Top 1 y = true by decide) y
  rw [q2221Strand, F.star_mul_hop_self hy (by decide)]
  exact F.star_mul_hop_self (by decide) (by decide)
    (F.star_hop_mul_hop _ _ 0 (by decide) (by decide))

/-- A strand lies in the level three. -/
theorem q2221Strand_mem (y : Fin 4) : q2221Strand F y ∈ L.alg i (i + 3) :=
  mul_mem (mul_mem (mem_row_of_le (by omega) (F.hop_mem _ _ 0 (by decide) (by decide)))
    (mem_row_of_le (by omega) (F.hop_mem _ _ 1 (by decide) (by decide))))
    (F.hop_mem _ _ 2 ((show ∀ y, q2221Top 1 y = true by decide) y) (by decide))

/-- The strand to the short branch has the range of a light branch. -/
theorem isLightBranch_strand (hd : L.modulus = q2221Modulus) :
    IsLightBranch L i (q2221Strand F 3 * star (q2221Strand F 3)) := by
  set s := q2221Strand F 3 with hs
  have hss := star_q2221Strand_mul_self F 3
  rw [← hs] at hss
  have hsm : s ∈ L.alg i (i + 3) := q2221Strand_mem F 3
  have hsP : s * F.proj (.inr 3) 3 = s :=
    L.mul_eq_self_of_star_mul_self (F.isStarProjection_proj _ _ (by decide)) hss
  have htr : L.tr (s * star s) =
      ((q2221Centre / q2221Modulus / q2221Modulus ^ 3 : ℝ) : ℂ) := by
    rw [L.tr_mul_comm, hss, ← hd]
    exact (F.tr_proj (.inr 3) 3 (by decide)).trans (by rw [hd]; rfl)
  refine ⟨⟨mul_mem hsm (star_mem hsm), ⟨?_, by simp [IsSelfAdjoint]⟩, fun h0 => ?_,
    fun x hx => ?_⟩, htr⟩
  · change s * star s * (s * star s) = s * star s
    rw [mul_assoc, ← mul_assoc (star s), hss, ← mul_assoc, hsP]
  · rw [h0, map_zero] at htr
    have := q2221Centre_pos
    have := q2221Modulus_spec.1
    exact (by positivity : (0 : ℝ) < q2221Centre / q2221Modulus / q2221Modulus ^ 3).ne'
      (by exact_mod_cast htr.symm)
  · obtain ⟨c, hc⟩ := F.sandwich (.inr 3) 3 (by decide) (star s * x * s)
      (mul_mem (mul_mem (star_mem hsm) hx) hsm)
    refine ⟨c, ?_⟩
    calc s * star s * x * (s * star s) =
        s * F.proj (.inr 3) 3 * (star s * x * s) * (F.proj (.inr 3) 3 * star s) := by
          rw [hsP, ← F.star_proj (a := .inr 3) (j := 3) (by decide), ← star_mul, hsP]
          simp only [mul_assoc]
      _ = s * (F.proj (.inr 3) 3 * (star s * x * s) * F.proj (.inr 3) 3) * star s := by
          simp only [mul_assoc]
      _ = c • (s * star s) := by rw [hc, mul_smul_comm, hsP, smul_mul_assoc]

/-- **The light branch is unique.** -/
theorem IsLightBranch.eq_strand (hd : L.modulus = q2221Modulus) {p : 𝔄}
    (hp : IsLightBranch L i p) :
    p = q2221Strand F 3 * star (q2221Strand F 3) := by
  have hd0 := q2221Modulus_spec.1
  -- the other four paths do not meet it
  have hkill : ∀ (y : Fin 4) (s : 𝔄), y ≠ 3 → s ∈ L.alg i (i + 3) →
      star s * s = F.proj (.inr y) 3 → p * s = 0 := by
    intro y s hy hs hss
    by_contra h0
    have hAt : q2221Graded.topShape.At (.inr y) 3 := by
      fin_cases y <;> decide
    have h := (hp.2.symm.trans (F.tr_eq_of_mul_ne_zero hAt hp.1 hs hss h0)).trans
      (F.tr_proj _ 3 hAt)
    rw [Complex.ofReal_inj, hd, div_left_inj' (pow_ne_zero 3 hd0.ne')] at h
    refine q2221_short_ne (h.trans ?_)
    fin_cases y <;> simp at hy <;> rfl
  have hr : p * q2221Return F = 0 := hkill 0 _ (by decide)
    (mul_mem (mul_mem (mem_row_of_le (by omega) (F.hop_mem _ _ 0 (by decide) (by decide)))
      (mem_row_of_le (by omega) (F.hop_mem _ _ 1 (by decide) (by decide))))
      (F.hop_mem _ _ 2 (by decide) (by decide))) (by
    rw [q2221Return, F.star_mul_hop_self (by decide) (by decide)]
    exact F.star_mul_hop_self (by decide) (by decide)
      (F.star_hop_mul_hop _ _ 0 (by decide) (by decide)))
  set s := q2221Strand F 3 with hs
  have hsm : s ∈ L.alg i (i + 3) := q2221Strand_mem F 3
  have hps : p * (s * star s) = p := by
    conv_rhs => rw [← mul_one p, q2221_one_eq_sum F, mul_add, ← mul_assoc, hr, zero_mul, zero_add,
      Finset.mul_sum, Finset.sum_eq_single 3 (fun y _ hy => by
        rw [← mul_assoc, hkill y _ hy (q2221Strand_mem F y) (star_q2221Strand_mul_self F y),
          zero_mul]) (by simp), ← hs]
  obtain ⟨c, hc⟩ := (isLightBranch_strand F hd).1.2.2.2 p hp.1.1
  rw [← hs] at hc
  have hsp : s * star s * p = p := by
    have := congrArg star hps
    rwa [star_mul, star_mul, star_star, hp.1.2.1.isSelfAdjoint.star_eq] at this
  rw [hsp, hps] at hc
  have hq := (isLightBranch_strand F hd).1
  rw [← hs] at hq
  have hi := hp.1.2.1.isIdempotentElem.eq
  rw [hc, smul_mul_smul_comm, hq.2.1.isIdempotentElem.eq] at hi
  have hc1 : c * c = c := by
    by_contra hne
    rw [← sub_eq_zero, ← sub_smul] at hi
    exact hq.2.2.1 ((smul_eq_zero.1 hi).resolve_left (sub_ne_zero.2 hne))
  have hc0 : c ≠ 0 := fun h => hp.1.2.2.1 (by rw [hc, h, zero_smul])
  rw [hc, mul_right_cancel₀ hc0 (hc1.trans (one_mul c).symm), one_smul]

end SmallIndexSubfactors

end
