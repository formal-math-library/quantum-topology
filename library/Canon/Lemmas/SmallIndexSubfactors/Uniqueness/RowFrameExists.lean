import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.RowFrame

/-!
# Existence of frames

A row of a λ-lattice has a frame along a graded graph as soon as every vertex has a minimal
projection at its depth, orthogonal to the reflected part and to the other vertices of that depth,
with the weight as trace, and every ascending edge has a non-zero corner. Nothing is assumed about
the other corners: that the edges exhaust a vertex follows from the eigenvector equation of the
weights and the faithfulness of the trace.

## Main definitions

* `SmallIndexSubfactors.IsRowShape L i G p`: these hypotheses.

## Main results

* `SmallIndexSubfactors.exists_rowFrame`: a frame with the given projections at the depths.
-/

noncomputable section

namespace SmallIndexSubfactors

open LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄} {i : ℕ} {G : GradedShape} {p : G.V → 𝔄}

/-- The row `i` of `L` has the graph `G`, with the projections `p` at the depths. -/
structure IsRowShape (L : LambdaLattice 𝔄) (i : ℕ) (G : GradedShape) (p : G.V → 𝔄) : Prop where
  sum_weight : ∀ a, ∑ b, (if G.adj a b then G.weight b else 0) = L.modulus * G.weight a
  proj_base : p G.base = 1
  proj_mem : ∀ a, p a ∈ L.alg i (i + G.depth a)
  isStarProjection_proj : ∀ a, IsStarProjection (p a)
  sandwich : ∀ a, ∀ x ∈ L.alg i (i + G.depth a), ∃ c : ℂ, p a * x * p a = c • p a
  tr_proj : ∀ a, L.tr (p a) = ((G.weight a / L.modulus ^ G.depth a : ℝ) : ℂ)
  ortho : ∀ a b, a ≠ b → G.depth a = G.depth b → ∀ x ∈ L.alg i (i + G.depth a),
    p a * x * p b = 0
  ortho_e : ∀ a k, G.depth a = k + 2 → ∀ x ∈ L.alg i (i + (k + 2)),
    p a * x * L.e (i + k + 1) = 0
  corner : ∀ a b, G.adj a b → G.depth b = G.depth a + 1 →
    ∃ x ∈ L.alg i (i + G.depth b), p a * x * p b ≠ 0

/-- An element given at the level `k` of the row `i`, then reflected by the Jones projections. -/
def reflectAt (L : LambdaLattice 𝔄) (i k : ℕ) (v : 𝔄) : ℕ → 𝔄
  | 0 => v
  | 1 => v
  | j + 2 => if k = j + 2 then v else reflectAt L i k v j * L.e (i + j + 1)

/-- At its level the reflected element is the given one. -/
theorem reflectAt_self {k j : ℕ} (v : 𝔄) (h : k = j) : reflectAt L i k v j = v := by
  match j with
  | 0 => rfl
  | 1 => rfl
  | j + 2 => rw [reflectAt, if_pos h]

/-- Above its level an element is reflected from two levels below. -/
theorem reflectAt_add_two {k j : ℕ} (v : 𝔄) (h : k ≤ j) :
    reflectAt L i k v (j + 2) = reflectAt L i k v j * L.e (i + j + 1) := by
  rw [reflectAt, if_neg (by omega)]

/-- The projection of a vertex at a level: the given one at the depth, then reflected. -/
abbrev projAt (L : LambdaLattice 𝔄) (i : ℕ) (G : GradedShape) (p : G.V → 𝔄) (a : G.V) :
    ℕ → 𝔄 :=
  reflectAt L i (G.depth a) (p a)

/-- At the depth of a vertex its projection is the given one. -/
theorem projAt_depth (a : G.V) {j : ℕ} (h : G.depth a = j) : projAt L i G p a j = p a :=
  reflectAt_self _ h

/-- Above the depth the projection is reflected from two levels below. -/
theorem projAt_add_two {a : G.V} {j : ℕ} (ha : G.At a j) :
    projAt L i G p a (j + 2) = projAt L i G p a j * L.e (i + j + 1) :=
  reflectAt_add_two _ ha.1

/-- Induction along the levels at which a vertex occurs. -/
theorem GradedShape.At.induction {P : ℕ → Prop} {a : G.V} (h0 : P (G.depth a))
    (hs : ∀ j, G.At a j → P j → P (j + 2)) {j : ℕ} (ha : G.At a j) : P j := by
  obtain ⟨s, rfl⟩ := ha.exists_eq
  clear ha
  induction s with
  | zero => exact h0
  | succ s ih => exact hs _ ⟨Nat.le_add_right _ _, by simp⟩ ih

/-- Partial isometries with orthogonal ranges below a projection exhaust it as soon as the traces
add up. -/
theorem sum_mul_star_eq {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P] (v r : ι → 𝔄)
    {q : 𝔄} (hq : IsStarProjection q) (hrp : ∀ b, P b → IsStarProjection (r b))
    (hl : ∀ b, P b → q * v b = v b) (hv : ∀ b, P b → star (v b) * v b = r b)
    (ho : ∀ b c, P b → P c → b ≠ c → star (v b) * v c = 0)
    (ht : ∑ b, (if P b then L.tr (r b) else 0) = L.tr q) :
    ∑ b, (if P b then v b * star (v b) else 0) = q := by
  set S := ∑ b, (if P b then v b * star (v b) else 0)
  have hsS : star S = S := by
    rw [star_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  have hqS : q * S = S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with hb
    · rw [← mul_assoc, hl b hb]
    · rw [mul_zero]
  have hSv : ∀ b, P b → S * v b = v b := by
    intro b hb
    rw [Finset.sum_mul, Finset.sum_eq_single b]
    · rw [if_pos hb, mul_assoc, hv b hb, L.mul_eq_self_of_star_mul_self (hrp b hb) (hv b hb)]
    · intro c _ hcb
      split_ifs with hc
      · rw [mul_assoc, ho c b hc hb hcb, mul_zero]
      · rw [zero_mul]
    · exact fun h => absurd (Finset.mem_univ b) h
  have hSS : S * S = S := by
    nth_rewrite 2 [show S = ∑ b, (if P b then v b * star (v b) else 0) from rfl]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with hb
    · rw [← mul_assoc, hSv b hb]
    · rw [mul_zero]
  have hSq : S * q = S := by
    have := congrArg star hqS
    rwa [star_mul, hsS, hq.isSelfAdjoint.star_eq] at this
  have hSt : L.tr S = L.tr q := by
    rw [map_sum, ← ht]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with hb
    · rw [L.tr_mul_comm, hv b hb]
    · exact map_zero _
  have h0 : L.tr (star (q - S) * (q - S)) = 0 := by
    rw [star_sub, hq.isSelfAdjoint.star_eq, hsS, sub_mul, mul_sub, mul_sub,
      hq.isIdempotentElem.eq, hqS, hSq, hSS, sub_self, sub_zero, map_sub, hSt, sub_self]
  exact (sub_eq_zero.1 (L.eq_zero_of_tr_star_mul_self h0)).symm

section Projections

variable (H : IsRowShape L i G p)
include H

/-- The reflected projections lie in their levels. -/
theorem projAt_mem {a : G.V} {j : ℕ} (ha : G.At a j) :
    projAt L i G p a j ∈ L.alg i (i + j) := by
  refine GradedShape.At.induction (P := fun j => projAt L i G p a j ∈ L.alg i (i + j)) ?_ ?_ ha
  · rw [projAt_depth a rfl]; exact H.proj_mem a
  · intro j hj ih
    rw [projAt_add_two hj]
    exact mul_mem (mem_row_of_le (by omega) ih) (e_mem_row j)

/-- The reflected projections are projections. -/
theorem isStarProjection_projAt {a : G.V} {j : ℕ} (ha : G.At a j) :
    IsStarProjection (projAt L i G p a j) := by
  refine GradedShape.At.induction (P := fun j => IsStarProjection (projAt L i G p a j)) ?_ ?_ ha
  · rw [projAt_depth a rfl]; exact H.isStarProjection_proj a
  · intro j hj ih
    rw [projAt_add_two hj]
    have he := L.e_isStarProjection (i + j + 1) (by omega)
    have hc := e_mul_comm_row j (projAt_mem H hj)
    exact ih.mul he (show Commute _ _ from hc.symm)

/-- The corners of the reflected projections are scalars. -/
theorem sandwich_projAt {a : G.V} {j : ℕ} (ha : G.At a j) :
    ∀ x ∈ L.alg i (i + j), ∃ c : ℂ,
      projAt L i G p a j * x * projAt L i G p a j = c • projAt L i G p a j := by
  refine GradedShape.At.induction (P := fun j => ∀ x ∈ L.alg i (i + j), ∃ c : ℂ,
      projAt L i G p a j * x * projAt L i G p a j = c • projAt L i G p a j) ?_ ?_ ha
  · rw [projAt_depth a rfl]; exact H.sandwich a
  · intro j hj ih x hx
    rw [projAt_add_two hj]
    have hc := e_mul_comm_row j (projAt_mem H hj)
    obtain ⟨y, hy, hye⟩ := exists_mem_row_e_mul_mul_e j hx
    obtain ⟨c, hc'⟩ := ih y hy
    refine ⟨c, ?_⟩
    set q := projAt L i G p a j
    set e := L.e (i + j + 1)
    calc q * e * x * (q * e) = q * e * x * (e * q) := by rw [hc]
      _ = q * (e * x * e) * q := by simp only [mul_assoc]
      _ = q * y * (e * q) := by rw [hye]; simp only [mul_assoc]
      _ = q * y * q * e := by rw [hc, ← mul_assoc]
      _ = c • (q * e) := by rw [hc', smul_mul_assoc]

/-- The traces of the reflected projections are the weights over the powers of the modulus. -/
theorem tr_projAt {a : G.V} {j : ℕ} (ha : G.At a j) :
    L.tr (projAt L i G p a j) = ((G.weight a / L.modulus ^ j : ℝ) : ℂ) := by
  refine GradedShape.At.induction
    (P := fun j => L.tr (projAt L i G p a j) = ((G.weight a / L.modulus ^ j : ℝ) : ℂ)) ?_ ?_ ha
  · rw [projAt_depth a rfl]; exact H.tr_proj a
  · intro j hj ih
    rw [projAt_add_two hj, tr_mul_e_row j (projAt_mem H hj), ih, L.inv_modulus_sq_eq_ofReal,
      ← Complex.ofReal_mul]
    congr 1
    rw [pow_add, inv_pow]
    field_simp

/-- Different vertices of one level have orthogonal corners. -/
theorem ortho_projAt : ∀ (j : ℕ) (a b : G.V), a ≠ b → G.At a j → G.At b j →
    ∀ x ∈ L.alg i (i + j), projAt L i G p a j * x * projAt L i G p b j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro a b hab ha hb x hx
    by_cases hda : G.depth a = j
    · rw [projAt_depth a hda]
      by_cases hdb : G.depth b = j
      · rw [projAt_depth b hdb]
        exact H.ortho a b hab (hda.trans hdb.symm) x (hda ▸ hx)
      · obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by obtain ⟨h₁, h₂⟩ := hb; omega⟩
        have hb' := hb.of_add_two hdb
        rw [projAt_add_two hb', ← mul_assoc, mul_assoc (p a)]
        exact H.ortho_e a k hda _
          (mul_mem hx (mem_row_of_le (Nat.le_add_right k 2) (projAt_mem H hb')))
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by obtain ⟨h₁, h₂⟩ := ha; omega⟩
      have ha' := ha.of_add_two hda
      by_cases hdb : G.depth b = k + 2
      · rw [projAt_depth b hdb, projAt_add_two ha', ← e_mul_comm_row k (projAt_mem H ha')]
        have h := congrArg star (H.ortho_e b k hdb _
          (mul_mem (star_mem hx) (mem_row_of_le (Nat.le_add_right k 2) (projAt_mem H ha'))))
        simpa [star_mul, (L.e_isStarProjection (i + k + 1) (by omega)).isSelfAdjoint.star_eq,
          (H.isStarProjection_proj b).isSelfAdjoint.star_eq,
          (isStarProjection_projAt H ha').isSelfAdjoint.star_eq, mul_assoc] using h
      · have hb' := hb.of_add_two hdb
        obtain ⟨y, hy, hye⟩ := exists_mem_row_e_mul_mul_e k hx
        have hqb := e_mul_comm_row k (projAt_mem H hb')
        rw [projAt_add_two ha', projAt_add_two hb', ← hqb]
        calc projAt L i G p a k * L.e (i + k + 1) * x * (L.e (i + k + 1) * projAt L i G p b k)
            = projAt L i G p a k * (L.e (i + k + 1) * x * L.e (i + k + 1)) *
                projAt L i G p b k := by simp only [mul_assoc]
          _ = projAt L i G p a k * y * projAt L i G p b k * L.e (i + k + 1) := by
              rw [hye]; simp only [mul_assoc]; rw [hqb]
          _ = 0 := by rw [ih k (by omega) a b hab ha' hb' y hy, zero_mul]

/-- An ascending edge carries a partial isometry between the two given projections. -/
theorem exists_edge {a b : G.V} (hab : G.adj a b) (hd : G.depth b = G.depth a + 1) :
    ∃ v ∈ L.alg i (i + G.depth b), star v * v = p b ∧ p a * v = v := by
  obtain ⟨x, hx, hne⟩ := H.corner a b hab hd
  have hpa : p a ∈ L.alg i (i + G.depth b) := mem_row_of_le (by omega) (H.proj_mem a)
  have hz : p a * x * p b ∈ L.alg i (i + G.depth b) := mul_mem (mul_mem hpa hx) (H.proj_mem b)
  obtain ⟨c, hc⟩ := H.sandwich b (star x * p a * x) (mul_mem (mul_mem (star_mem hx) hpa) hx)
  have hs : star (p a * x * p b) * (p a * x * p b) = c • p b := by
    rw [← hc, star_mul, star_mul, (H.isStarProjection_proj b).isSelfAdjoint.star_eq,
      (H.isStarProjection_proj a).isSelfAdjoint.star_eq]
    simp only [mul_assoc]
    rw [← mul_assoc (p a) (p a), (H.isStarProjection_proj a).isIdempotentElem.eq]
  have hb0 : p b ≠ 0 := fun h => by
    have := H.tr_proj b
    rw [h, map_zero, eq_comm, Complex.ofReal_eq_zero] at this
    exact (div_pos (G.weight_pos b) (pow_pos L.modulus_pos _)).ne' this
  obtain ⟨α, hα⟩ := L.exists_real_mul_self_mul_eq_one (H.isStarProjection_proj b) hb0 hne hs
  refine ⟨(α : ℂ) • (p a * x * p b), StarSubalgebra.smul_mem _ hz _, ?_, ?_⟩
  · rw [star_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_smul_comm, hs, smul_smul, hα,
      one_smul]
  · rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, (H.isStarProjection_proj a).isIdempotentElem.eq]

end Projections

open Classical in
/-- A chosen partial isometry of an ascending edge. -/
def edgeVec (L : LambdaLattice 𝔄) (i : ℕ) (G : GradedShape) (p : G.V → 𝔄) (a b : G.V) : 𝔄 :=
  if h : ∃ v ∈ L.alg i (i + G.depth b), star v * v = p b ∧ p a * v = v then h.choose else 0

/-- The partial isometries of the edges: chosen upwards at the depth, reflected above it. -/
def hopAt (L : LambdaLattice 𝔄) (i : ℕ) (G : GradedShape) (p : G.V → 𝔄) : G.V → G.V → ℕ → 𝔄
  | a, b, 0 => edgeVec L i G p a b
  | a, b, j + 1 =>
    if G.depth b = G.depth a + 1 ∧ j + 1 = G.depth a then edgeVec L i G p a b
    else G.foldRatio L.modulus b a • (star (hopAt L i G p b a j) * L.e (i + j + 1))

/-- The ascending edge at the depth is the chosen one. -/
theorem hopAt_depth {a b : G.V} (hd : G.depth b = G.depth a + 1) {j : ℕ} (hj : G.depth a = j) :
    hopAt L i G p a b j = edgeVec L i G p a b := by
  match j with
  | 0 => rw [hopAt]
  | j + 1 => rw [hopAt, if_pos ⟨hd, hj.symm⟩]

/-- The defining recursion of the reflected edges. -/
theorem hopAt_down {a b : G.V} {j : ℕ} (ha : G.At a j) :
    hopAt L i G p b a (j + 1) =
      G.foldRatio L.modulus a b • (star (hopAt L i G p a b j) * L.e (i + j + 1)) := by
  rw [hopAt, if_neg]
  rintro ⟨h₁, h₂⟩
  have := ha.1
  omega

section Edges

variable (H : IsRowShape L i G p)
include H

/-- The partial isometries of the frame: membership, supports and normalisation. -/
theorem hopAt_spec : ∀ (j : ℕ) (a b : G.V), G.adj a b → G.At a j →
    hopAt L i G p a b j ∈ L.alg i (i + (j + 1)) ∧
      star (hopAt L i G p a b j) * hopAt L i G p a b j = projAt L i G p b (j + 1) ∧
      projAt L i G p a j * hopAt L i G p a b j = hopAt L i G p a b j := by
  intro j
  induction j with
  | zero =>
    intro a b hab ha
    have ha0 := ha.depth_eq Nat.zero_lt_two
    have hd : G.depth b = G.depth a + 1 := by rcases G.depth_adj hab with h | h <;> omega
    obtain ⟨v, hv, hvv, hpv⟩ : ∃ v, hopAt L i G p a b 0 = v ∧ v ∈ L.alg i (i + G.depth b) ∧
        (star v * v = p b ∧ p a * v = v) := by
      refine ⟨_, rfl, ?_⟩
      rw [hopAt_depth hd ha0, edgeVec, dif_pos (exists_edge H hab hd)]
      exact (exists_edge H hab hd).choose_spec
    rw [hv, projAt_depth b (by omega), projAt_depth a ha0]
    exact ⟨by rw [show 0 + 1 = G.depth b by omega]; exact hvv, hpv⟩
  | succ j ih =>
    intro a b hab ha
    by_cases hc : G.depth b = G.depth a + 1 ∧ j + 1 = G.depth a
    · obtain ⟨v, hv, hvv, hpv⟩ : ∃ v, hopAt L i G p a b (j + 1) = v ∧
          v ∈ L.alg i (i + G.depth b) ∧ (star v * v = p b ∧ p a * v = v) := by
        refine ⟨_, rfl, ?_⟩
        rw [hopAt_depth hc.1 hc.2.symm, edgeVec, dif_pos (exists_edge H hab hc.1)]
        exact (exists_edge H hab hc.1).choose_spec
      rw [hv, projAt_depth b (by omega), projAt_depth a hc.2.symm]
      exact ⟨by rw [show j + 1 + 1 = G.depth b by omega]; exact hvv, hpv⟩
    · have hba := G.adj_symm hab
      have hb : G.At b j := by
        obtain ⟨h₁, h₂⟩ := ha
        rcases G.depth_adj hab with h | h
        · exact ⟨by omega, by omega⟩
        · exact ⟨by omega, by omega⟩
      obtain ⟨hm, hvv, hpv⟩ := ih b a hba hb
      rw [hopAt_down hb, projAt_add_two hb]
      set v := hopAt L i G p b a j with hvdef
      set e := L.e (i + j + 1) with hedef
      have he : star e = e := (L.e_isStarProjection _ (by omega)).isSelfAdjoint.star_eq
      have hq := projAt_mem H hb
      have hqq := isStarProjection_projAt H hb
      refine ⟨StarSubalgebra.smul_mem _ (mul_mem (mem_row_of_le (Nat.le_succ _) (star_mem hm))
        (e_mem_row j)) _, ?_, ?_⟩
      · have hvs : v * star v ∈ L.alg i (i + (j + 1)) := mul_mem hm (star_mem hm)
        obtain ⟨t, ht⟩ := sandwich_projAt H hb _ (L.cond_mem i (i + j) (v * star v))
        rw [← L.cond_mul_of_mem_left hq, ← L.cond_mul_of_mem_right _ hq, ← mul_assoc, hpv,
          mul_assoc, show star v * projAt L i G p b j = star v by
            conv_rhs => rw [← hpv, star_mul, hqq.isSelfAdjoint.star_eq]] at ht
        have htr := congrArg L.tr ht
        rw [L.tr_cond, L.tr_mul_comm, hvv, tr_projAt H (hb.succ hba), map_smul, smul_eq_mul,
          tr_projAt H hb] at htr
        rw [star_smul, GradedShape.star_foldRatio, smul_mul_smul_comm, star_mul, star_star, he,
          show e * v * (star v * e) = e * (v * star v) * e by simp only [mul_assoc], hedef,
          e_mul_mul_e_row j hvs, ht, smul_mul_assoc, smul_smul]
        convert one_smul ℂ _
        have hb0 := G.weight_pos b
        have ha0 := G.weight_pos a
        have hd0 := L.modulus_pos
        have ht' : t = ((G.weight a / (L.modulus * G.weight b) : ℝ) : ℂ) := by
          have h1 : ((G.weight b / L.modulus ^ j : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.2 (div_pos hb0 (pow_pos hd0 j)).ne'
          apply mul_right_cancel₀ h1
          rw [← htr, ← Complex.ofReal_mul]
          congr 1
          rw [pow_succ]
          field_simp
        rw [ht', GradedShape.foldRatio, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (by positivity), ← Complex.ofReal_one]
        congr 1
        field_simp
      · rw [mul_smul_comm, ← mul_assoc]
        congr 2
        have h := congrArg star (L.mul_eq_self_of_star_mul_self
          (isStarProjection_projAt H (hb.succ hba)) hvv)
        rwa [star_mul, (isStarProjection_projAt H (hb.succ hba)).isSelfAdjoint.star_eq] at h

/-- The edges out of a vertex exhaust it. -/
theorem sum_hopAt {a : G.V} {j : ℕ} (ha : G.At a j) :
    ∑ b, (if G.adj a b then hopAt L i G p a b j * star (hopAt L i G p a b j) else 0) =
      projAt L i G p a j := by
  refine sum_mul_star_eq (L := L) _ _ (fun b => projAt L i G p b (j + 1))
    (isStarProjection_projAt H ha) (fun b hb => isStarProjection_projAt H (ha.succ hb))
    (fun b hb => (hopAt_spec H j a b hb ha).2.2) (fun b hb => (hopAt_spec H j a b hb ha).2.1)
    (fun b c hb hc hbc => ?_) ?_
  · have h0 := ortho_projAt H (j + 1) b c hbc (ha.succ hb) (ha.succ hc) _
      (mul_mem (star_mem (hopAt_spec H j a b hb ha).1) (hopAt_spec H j a c hc ha).1)
    have hb' := L.mul_eq_self_of_star_mul_self (isStarProjection_projAt H (ha.succ hb))
      (hopAt_spec H j a b hb ha).2.1
    have hc' := L.mul_eq_self_of_star_mul_self (isStarProjection_projAt H (ha.succ hc))
      (hopAt_spec H j a c hc ha).2.1
    have h1 := congrArg star hb'
    rw [star_mul, (isStarProjection_projAt H (ha.succ hb)).isSelfAdjoint.star_eq] at h1
    rwa [← mul_assoc (projAt L i G p b (j + 1)), h1, mul_assoc, hc'] at h0
  · have hb : ∀ b, (if G.adj a b then L.tr (projAt L i G p b (j + 1)) else 0) =
        (((if G.adj a b then G.weight b else 0) / L.modulus ^ (j + 1) : ℝ) : ℂ) := by
      intro b
      split_ifs with hb
      · rw [tr_projAt H (ha.succ hb)]
      · simp
    rw [Finset.sum_congr rfl fun b _ => hb b, tr_projAt H ha, ← Complex.ofReal_sum,
      ← Finset.sum_div, H.sum_weight a, pow_succ]
    have hd0 := L.modulus_pos
    congr 1
    field_simp

/-- **Existence of frames**: a row of that shape has a frame with these projections. -/
theorem exists_rowFrame :
    ∃ F : RowFrame L i G, ∀ a, F.proj a (G.depth a) = p a :=
  ⟨{ proj := projAt L i G p
     hop := hopAt L i G p
     proj_base := by rw [projAt_depth G.base G.depth_base, H.proj_base]
     proj_mem := fun _ _ ha => projAt_mem H ha
     isStarProjection_proj := fun _ _ ha => isStarProjection_projAt H ha
     proj_succ_succ := fun _ _ ha => projAt_add_two ha
     sandwich := fun _ _ ha => sandwich_projAt H ha
     ortho := fun a b j hab ha hb => ortho_projAt H j a b hab ha hb
     tr_proj := fun _ _ ha => tr_projAt H ha
     hop_mem := fun a b j hab ha => (hopAt_spec H j a b hab ha).1
     star_hop_mul_hop := fun a b j hab ha => (hopAt_spec H j a b hab ha).2.1
     proj_mul_hop := fun a b j hab ha => (hopAt_spec H j a b hab ha).2.2
     sum_hop := fun _ _ ha => sum_hopAt H ha
     hop_down := fun _ _ _ _ ha => hopAt_down ha },
    fun a => projAt_depth a rfl⟩

end Edges

end SmallIndexSubfactors

end
