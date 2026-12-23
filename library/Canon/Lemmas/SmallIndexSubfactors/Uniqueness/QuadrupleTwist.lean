import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.LightBranch
import Canon.Lemmas.LambdaLattice.Shift

/-!
# The twist number of a λ-lattice with the graphs `2221`

The trace pairing of the two light branches of the level three through the word `e 1 e 2 e 3` is
one number. Along the paths of the frames it is a product of six cells, and biunitarity makes its
imaginary part a positive multiple of that of the chirality of the cells.

## Main definitions

* `SmallIndexSubfactors.HasTwistNumber`: the number.

## Main results

* `SmallIndexSubfactors.q2221_exists_twistNumber`: its imaginary part.
-/

open scoped ComplexConjugate

noncomputable section

namespace SmallIndexSubfactors

open LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- The two light branches pair through `e 1 e 2 e 3` to the number `c`. -/
def HasTwistNumber (L : LambdaLattice 𝔄) (c : ℂ) : Prop :=
  (∃ p q, IsLightBranch L 0 p ∧ IsLightBranch L 1 q) ∧
    ∀ p q, IsLightBranch L 0 p → IsLightBranch L 1 q → L.tr (q * L.asc 0 3 * p) = c

/-- The number is one. -/
theorem HasTwistNumber.unique {c c' : ℂ} (h : HasTwistNumber L c) (h' : HasTwistNumber L c') :
    c = c' := by
  obtain ⟨p, q, hp, hq⟩ := h.1
  rw [← h.2 p q hp hq, ← h'.2 p q hp hq]

/-- The normalisation of a reflected edge is a positive number. -/
theorem GradedShape.exists_foldRatio_eq_pos (G : GradedShape) {d : ℝ} (hd : 0 < d) (a b : G.V) :
    ∃ r : ℝ, 0 < r ∧ G.foldRatio d a b = r :=
  ⟨_, Real.sqrt_pos.2 (div_pos (mul_pos hd (G.weight_pos a)) (G.weight_pos b)), rfl⟩

namespace RowFrame

variable {i : ℕ} {G : GradedShape} (F : RowFrame L i G)

/-- The Jones projection turns an edge into the adjoint of the reflected edge. -/
theorem e_mul_hop {a b : G.V} {j : ℕ} (hab : G.adj a b) (ha : G.At a j) :
    L.e (i + j + 1) * F.hop a b j =
      (G.foldRatio L.modulus a b)⁻¹ • star (F.hop b a (j + 1)) := by
  rw [F.hop_down a b j hab ha, star_smul, star_mul, star_star,
    (L.e_isStarProjection (i + j + 1) (by omega)).isSelfAdjoint.star_eq,
    GradedShape.star_foldRatio, smul_smul,
    inv_mul_cancel₀ (GradedShape.foldRatio_ne_zero L.modulus_pos a b), one_smul]

/-- A reflected edge absorbs its Jones projection. -/
theorem hop_succ_mul_e {a b : G.V} {j : ℕ} (hab : G.adj a b) (ha : G.At a j) :
    F.hop b a (j + 1) * L.e (i + j + 1) = F.hop b a (j + 1) := by
  rw [F.hop_down a b j hab ha, smul_mul_assoc, mul_assoc,
    (L.e_isStarProjection (i + j + 1) (by omega)).isIdempotentElem.eq]

end RowFrame

namespace VertFrame

variable {G H : GradedShape} {F : RowFrame L 0 G} {E : RowFrame L 1 H} {S : VertShape G H}
  (U : VertFrame F E S)

/-- An edge of the row `1` moved across a square. -/
theorem star_hop_mul_star_vert_mul_hop {a b : G.V} {c d : H.V} {j : ℕ}
    (hs : S.IsSquare a b c d) (hc : H.At c j) :
    star (F.hop a b (j + 1)) * (star (U.vert a c j) * E.hop c d j) =
      U.cell a b c d • star (U.vert b d (j + 1)) := by
  obtain ⟨hab, hcd, hac, hbd⟩ := id hs
  rw [← U.cellAt_eq_cell hs hc, ← mul_assoc, ← star_mul, U.vert_mul_hop_eq_sum hc hac hab,
    star_sum, Finset.sum_mul, Finset.sum_eq_single d]
  · rw [if_pos ⟨hcd, hbd⟩, star_smul, smul_mul_assoc, star_mul, mul_assoc,
      E.star_hop_mul_hop c d j hcd hc, Complex.star_def, Complex.conj_conj,
      ← E.star_proj (hc.succ hcd), ← star_mul, U.proj_mul_vert b d (j + 1) hbd (hc.succ hcd)]
  · intro d' _ hne
    split_ifs with h
    · rw [star_smul, smul_mul_assoc, star_mul, mul_assoc,
        E.star_hop_mul_hop_ne h.1 hcd hne hc, mul_zero, smul_zero]
    · simp
  · exact fun h => absurd (Finset.mem_univ d) h

end VertFrame

section

variable (F : RowFrame L 0 q2221Graded.topShape)

/-- The word `e 1 e 2 e 3` at the light branch runs back along the other path. -/
theorem q2221_asc_mul_strand :
    ∃ K : ℝ, 0 < K ∧ L.asc 0 3 * q2221Strand F 3 =
      (K : ℂ) • (q2221Return F * F.hop (.inr 0) (.inl 1) 3 *
        star (F.hop (.inr 3) (.inl 1) 3)) := by
  have hpos := fun a b =>
    GradedShape.exists_foldRatio_eq_pos q2221Graded.topShape L.modulus_pos a b
  obtain ⟨f0, hf0, ef0⟩ := hpos (.inl 0) (.inr 0)
  obtain ⟨g0, hg0, eg0⟩ := hpos (.inr 0) (.inl 0)
  obtain ⟨g1, hg1, eg1⟩ := hpos (.inr 0) (.inl 1)
  obtain ⟨f3, hf3, ef3⟩ := hpos (.inl 1) (.inr 3)
  obtain ⟨f1, hf1, ef1⟩ := hpos (.inl 1) (.inr 0)
  set a := F.hop (.inl 0) (.inr 0) 0 with hadef
  set b0 := F.hop (.inr 0) (.inl 0) 1
  set b1 := F.hop (.inr 0) (.inl 1) 1
  set h0 := F.hop (.inl 0) (.inr 0) 2
  set h1 := F.hop (.inl 1) (.inr 0) 2
  set k0 := F.hop (.inr 0) (.inl 1) 3
  set k3 := F.hop (.inr 3) (.inl 1) 3
  have ha1 : a * star a = 1 := by
    have h := F.strand_mul_star (a := .inl 0) (j := 0) (by decide) (s := 1)
      (by rw [one_mul]; exact F.proj_base)
    rw [star_one, one_mul, Fintype.sum_sum_type] at h
    simp +decide [Fin.sum_univ_four, -star_mul] at h
    exact h.symm
  have hae : L.e 2 * a = a * L.e 2 :=
    L.e_mul_comm_of_mem (i := 0) (j := 0 + (0 + 1)) le_rfl
      (F.hop_mem (.inl 0) (.inr 0) 0 (by decide) (by decide))
  have habe : L.e 3 * (a * b1) = a * b1 * L.e 3 :=
    L.e_mul_comm_of_mem (i := 0) (j := 0 + (1 + 1)) le_rfl
      (mul_mem (mem_row_of_le (show 0 + 1 ≤ 1 + 1 by omega)
        (F.hop_mem (.inl 0) (.inr 0) 0 (by decide) (by decide)))
        (F.hop_mem (.inr 0) (.inl 1) 1 (by decide) (by decide)))
  -- the five reflections
  have r3 : L.e 3 * F.hop (.inl 1) (.inr 3) 2 = ((f3 : ℂ))⁻¹ • star k3 :=
    ef3 ▸ F.e_mul_hop (j := 2) (by decide) (by decide)
  have r2 : L.e 2 * b1 = ((g1 : ℂ))⁻¹ • star h1 :=
    eg1 ▸ F.e_mul_hop (j := 1) (by decide) (by decide)
  have r2' : L.e 2 * b0 = ((g0 : ℂ))⁻¹ • star h0 :=
    eg0 ▸ F.e_mul_hop (j := 1) (by decide) (by decide)
  have r1 : L.e 1 * a = ((f0 : ℂ))⁻¹ • star b0 :=
    ef0 ▸ F.e_mul_hop (j := 0) (by decide) (by decide)
  have r3' : L.e 3 * h1 = ((f1 : ℂ))⁻¹ • star k0 :=
    ef1 ▸ F.e_mul_hop (j := 2) (by decide) (by decide)
  have hse : ∀ n, 1 ≤ n → star (L.e n) = L.e n := fun n hn =>
    (L.e_isStarProjection n hn).isSelfAdjoint.star_eq
  -- the middle
  have hmid : star b0 * star h1 = ((g0 : ℂ))⁻¹ • (h0 * star h1) := by
    have h : h1 * b0 = ((g0 : ℂ))⁻¹ • (h1 * star h0) := by
      conv_lhs => rw [show h1 = h1 * L.e 2 from
        (F.hop_succ_mul_e (a := .inr 0) (b := .inl 1) (j := 1) (by decide) (by decide)).symm,
        mul_assoc, r2', mul_smul_comm]
    have := congrArg star h
    rwa [star_mul, star_smul, star_mul, star_star, Complex.star_def, ← Complex.ofReal_inv,
      Complex.conj_ofReal, Complex.ofReal_inv] at this
  have htail : star h1 * star k3 = ((f1 : ℂ))⁻¹ • (k0 * star k3) := by
    conv_lhs => rw [show k3 = k3 * L.e 3 from
      (F.hop_succ_mul_e (a := .inl 1) (b := .inr 3) (j := 2) (by decide) (by decide)).symm,
      star_mul, ← mul_assoc, hse 3 (by omega), ← hse 3 (by omega), ← star_mul, r3', star_smul,
      star_star, Complex.star_def, ← Complex.ofReal_inv, Complex.conj_ofReal, smul_mul_assoc]
    rw [Complex.ofReal_inv]
  -- the prefix
  have hpre : h0 = ((f0 : ℂ))⁻¹ • q2221Return F := by
    have hb : b0 = (f0 : ℂ) • (star a * L.e 1) :=
      ef0 ▸ F.hop_down (.inl 0) (.inr 0) 0 (by decide) (by decide)
    have he : L.e 1 * h0 = h0 := by
      have h := F.proj_mul_hop (.inl 0) (.inr 0) 2 (by decide) (by decide)
      rwa [F.proj_succ_succ (.inl 0) 0 (by decide), show F.proj (.inl 0) 0 = 1 from F.proj_base,
        one_mul] at h
    rw [q2221Return, ← hadef, show F.hop (.inr 0) (.inl 0) 1 = b0 from rfl, hb, mul_smul_comm,
      ← mul_assoc, ha1, one_mul, smul_mul_assoc, he, smul_smul,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hf0.ne'), one_smul]
  refine ⟨(f3 * g1 * f0 * g0 * f1 * f0)⁻¹, by positivity, ?_⟩
  calc L.asc 0 3 * q2221Strand F 3
      = L.e 1 * (L.e 2 * (L.e 3 * (a * b1) * F.hop (.inl 1) (.inr 3) 2)) := by
        simp [q2221Strand, asc, mul_assoc]
        rfl
    _ = ((f3 : ℂ))⁻¹ • (L.e 1 * ((L.e 2 * a) * b1 * star k3)) := by
        rw [habe, mul_assoc (a * b1), r3]
        simp only [mul_smul_comm, mul_assoc]
    _ = (((f3 : ℂ))⁻¹ * ((g1 : ℂ))⁻¹ * ((f0 : ℂ))⁻¹) • (star b0 * star h1 * star k3) := by
        rw [hae, mul_assoc a, r2]
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
        rw [← mul_assoc (L.e 1), ← mul_assoc (L.e 1), r1]
        simp only [smul_mul_assoc, smul_smul]
    _ = _ := by
        rw [hmid, smul_mul_assoc, mul_assoc h0, htail, mul_smul_comm, hpre, smul_mul_assoc,
          mul_assoc (q2221Return F)]
        simp only [smul_smul]
        congr 1
        push_cast
        field_simp

end

variable {F : RowFrame L 0 q2221Graded.topShape} {E : RowFrame L 1 q2221Graded.bottomShape}
  (V : VertFrame F E q2221Graded.sideShape)

/-- A cell read from the other side is the conjugate value, up to a positive factor. -/
theorem q2221_exists_cell_eq {x : Fin 4} {u : Fin 4} {z : Fin 4} {y : Fin 4}
    (h : q2221Square.IsCell x u z y) :
    ∃ r : ℝ, 0 < r ∧ V.cell (.inl x) (.inr y) (.inr z) (.inl u) =
      (r : ℂ) * conj (q2221Graded.values V x u z y) := by
  obtain ⟨f, hf, ef⟩ :=
    q2221Graded.topShape.exists_foldRatio_eq_pos L.modulus_pos (.inl x) (.inr y)
  obtain ⟨g, hg, eg⟩ :=
    q2221Graded.bottomShape.exists_foldRatio_eq_pos L.modulus_pos (.inr z) (.inl u)
  refine ⟨f / g, div_pos hf hg, ?_⟩
  rw [q2221Graded.values_eq V h, ef, eg, map_mul, Complex.conj_conj, ← Complex.ofReal_div,
    Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
    show f / g * (g / f) = 1 by field_simp, Complex.ofReal_one, one_mul]

/-- The pairing of a path of the row `0` with the path to the light branch of the row `1`. -/
theorem q2221_exists_star_path_mul {x y : Fin 4} (h1 : q2221Square.IsCell x 0 0 0)
    (h2 : q2221Square.IsCell x 1 0 y) (h3 : q2221Square.IsCell 1 1 3 y) {t : Circle}
    (ht : V.vert (.inr 0) (.inl 0) 0 = (t : ℂ) • F.hop (.inl 0) (.inr 0) 0) :
    star (F.hop (.inl 0) (.inr 0) 0 * F.hop (.inr 0) (.inl x) 1 * F.hop (.inl x) (.inr y) 2 *
        F.hop (.inr y) (.inl 1) 3) * (q2221Strand E 3 * V.vert (.inl 1) (.inr 3) 3) =
      ((t : ℂ) * (q2221Graded.values V x 0 0 0 * V.cell (.inl x) (.inr y) (.inr 0) (.inl 1) *
        q2221Graded.values V 1 1 3 y)) • F.proj (.inl 1) 4 := by
  have hAy : q2221Graded.topShape.At (.inr y) 3 := by
    revert h3; fin_cases y <;> decide
  have hAx : q2221Graded.topShape.At (.inl x) 2 := by
    revert h1; fin_cases x <;> decide
  have s1 := V.star_hop_mul_star_vert_mul_hop (j := 0)
    ((q2221Graded.isSquare_iff).2 h1) GradedShape.at_base
  have s2 := V.star_hop_mul_star_vert_mul_hop (j := 1)
    ((q2221Graded.isSquare_iff).2 h2).flip (show q2221Graded.bottomShape.At (.inr 0) 1 by decide)
  have s3 := V.star_hop_mul_star_vert_mul_hop (j := 2)
    ((q2221Graded.isSquare_iff).2 h3) (show q2221Graded.bottomShape.At (.inl 1) 2 by decide)
  have s4 := V.star_vert_mul_vert (.inl 1) (.inr 3) 3 (by decide) (by decide)
  have hsa : star (F.hop (.inl 0) (.inr 0) 0) = (t : ℂ) • star (V.vert (.inr 0) (.inl 0) 0) := by
    rw [ht, star_smul, smul_smul, Complex.star_def, mul_comm, conj_coe_circle_mul, one_smul]
  unfold q2221Strand
  rw [star_mul, star_mul, star_mul, hsa]
  simp only [mul_smul_comm, smul_mul_assoc, mul_assoc] at s1 s2 s3 ⊢
  rw [← mul_assoc (star (V.vert (.inr 0) (.inl 0) 0)), ← mul_assoc (star (F.hop (.inr 0) _ 1)),
    s1, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
    ← mul_assoc (star (V.vert (.inl x) (.inr 0) _)),
    ← mul_assoc (star (F.hop (.inl x) (.inr y) 2)), s2, smul_mul_assoc, mul_smul_comm,
    ← mul_assoc (star (V.vert (.inr y) (.inl 1) _)),
    ← mul_assoc (star (F.hop (.inr y) (.inl 1) 3)), s3, smul_mul_assoc, s4, smul_smul, smul_smul,
    smul_smul]
  congr 1
  simp only [GradedSquare.values]
  ring

/-- **The twist number** has the imaginary part of the chirality, up to a positive factor. -/
theorem q2221_exists_twistNumber (hd : L.modulus = q2221Modulus) :
    ∃ (c : ℂ) (k : ℝ), HasTwistNumber L c ∧ 0 < k ∧
      c.im = k * (q2221Chirality (q2221Graded.values V)).im := by
  obtain ⟨-, t, ht⟩ := V.exists_vert_base_eq (a := .inr 0) (by decide)
  obtain ⟨K, hK, hasc⟩ := q2221_asc_mul_strand F
  obtain ⟨r0, hr0, e0⟩ := q2221_exists_cell_eq V (x := 0) (u := 1) (z := 0) (y := 0) (by decide)
  obtain ⟨r1, hr1, e1⟩ := q2221_exists_cell_eq V (x := 1) (u := 1) (z := 0) (y := 3) (by decide)
  have i0 := q2221_exists_star_path_mul V (x := 0) (y := 0) (by decide) (by decide) (by decide) ht
  have i1 := q2221_exists_star_path_mul V (x := 1) (y := 3) (by decide) (by decide) (by decide) ht
  rw [e0] at i0
  rw [e1] at i1
  have hW : q2221Square.IsBiunitary (q2221Graded.values V) := q2221Graded.isBiunitary_values V
  generalize hWd : q2221Graded.values V = W at i0 i1 hW ⊢
  set P := F.proj (.inl 1) 4
  set S := q2221Strand E 3 * V.vert (.inl 1) (.inr 3) 3
  have hAt : q2221Graded.topShape.At (.inl 1) 4 := by decide
  obtain ⟨w, hw, hwP⟩ : ∃ w : ℝ, 0 < w ∧ L.tr P = w :=
    ⟨_, div_pos q2221Centre_pos (pow_pos L.modulus_pos 4), F.tr_proj _ 4 hAt⟩
  have hq : q2221Strand E 3 * star (q2221Strand E 3) = S * star S := by
    have hv : V.vert (.inl 1) (.inr 3) 3 * star (V.vert (.inl 1) (.inr 3) 3) =
        E.proj (.inr 3) 3 := by
      have h := V.sum_vert (.inr 3) 3 (by decide)
      rw [Fintype.sum_sum_type] at h
      simpa +decide [Fin.sum_univ_four, -star_mul] using h
    rw [show S = q2221Strand E 3 * V.vert (.inl 1) (.inr 3) 3 from rfl, star_mul,
      mul_assoc, ← mul_assoc (V.vert _ _ _), hv, ← mul_assoc,
      L.mul_eq_self_of_star_mul_self (E.isStarProjection_proj (.inr 3) 3 (by decide))
        (star_q2221Strand_mul_self E 3)]
  set P₀ := q2221Return F * F.hop (.inr 0) (.inl 1) 3
  set P₁ := q2221Strand F 3 * F.hop (.inr 3) (.inl 1) 3
  set α₀ := (t : ℂ) * (W 0 0 0 0 * ((r0 : ℂ) * conj (W 0 1 0 0)) * W 1 1 3 0)
  set α₁ := (t : ℂ) * (W 1 0 0 0 * ((r1 : ℂ) * conj (W 1 1 0 3)) * W 1 1 3 3)
  have h0 : star S * P₀ = conj α₀ • P := by
    have := congrArg star (i0 : star P₀ * S = α₀ • P)
    rwa [star_mul, star_star, star_smul, F.star_proj hAt, Complex.star_def] at this
  have h1 : star P₁ * S = α₁ • P := i1
  set c := (K : ℂ) * (conj α₀ * α₁ * w) with hc
  have hval : L.tr ((S * star S) * L.asc 0 3 * (q2221Strand F 3 * star (q2221Strand F 3))) = c := by
    have h2 : L.asc 0 3 * (q2221Strand F 3 * star (q2221Strand F 3)) =
        (K : ℂ) • (P₀ * star P₁) := by
      rw [← mul_assoc, hasc, smul_mul_assoc, mul_assoc, ← star_mul]
    rw [mul_assoc (S * star S), h2, mul_smul_comm, map_smul, mul_assoc S, ← mul_assoc (star S), h0,
      smul_mul_assoc, mul_smul_comm, map_smul, L.tr_mul_comm S, mul_assoc, h1, mul_smul_comm,
      map_smul, F.proj_mul_proj hAt, hwP, hc]
    simp only [smul_eq_mul]
    ring
  have hhas : HasTwistNumber L c := by
    refine ⟨⟨_, _, isLightBranch_strand F hd, isLightBranch_strand E hd⟩, fun p q hp hq' => ?_⟩
    rw [hp.eq_strand F hd, hq'.eq_strand E hd, hq, hval]
  refine ⟨c, K * (r0 * r1 * q2221Centre * w), hhas,
    mul_pos hK (mul_pos (mul_pos (mul_pos hr0 hr1) q2221Centre_pos) hw), ?_⟩
  -- biunitarity turns the six cells into the chirality
  have n0 : W 0 0 0 0 * conj (W 0 0 0 0) = 1 := by
    have h := hW.sum_Y 0 0 0 0 (by decide) (by decide) (by decide) (by decide)
    simpa (disch := decide) [Fin.sum_univ_four, hW.eq_zero] using h
  have n1 : W 0 1 0 0 * conj (W 0 1 0 0) = 1 := by
    have h := hW.sum_Y 0 1 0 0 (by decide) (by decide) (by decide) (by decide)
    simpa (disch := decide) [Fin.sum_univ_four, hW.eq_zero] using h
  have hU : W 1 0 0 0 * conj (W 0 0 0 0) +
      (q2221Centre : ℂ) * (W 1 1 0 0 * conj (W 0 1 0 0)) = 0 := by
    have h := hW.sum_U 0 0 1 0 (by decide) (by decide) (by decide) (by decide)
    simpa (disch := decide) [q2221Square, Fin.sum_univ_four, hW.eq_zero] using h
  have hY : W 1 1 0 0 * conj (W 1 1 3 0) + W 1 1 0 1 * conj (W 1 1 3 1) +
      W 1 1 0 2 * conj (W 1 1 3 2) + W 1 1 0 3 * conj (W 1 1 3 3) = 0 := by
    have h := hW.sum_Y 1 1 0 3 (by decide) (by decide) (by decide) (by decide)
    simpa (disch := decide) [Fin.sum_univ_four] using h
  have hkey : conj α₀ * α₁ = ((r0 * r1 * q2221Centre : ℝ) : ℂ) *
      (q2221Chirality W + ((Complex.normSq (W 1 1 0 3) * Complex.normSq (W 1 1 3 3) : ℝ) : ℂ)) := by
    simp only [α₀, α₁, q2221Chirality, map_mul, Complex.conj_conj, Complex.conj_ofReal,
      Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]
    linear_combination
      (r0 : ℂ) * r1 * (conj (W 0 0 0 0) * W 0 1 0 0 * conj (W 1 1 3 0) * W 1 0 0 0 *
        conj (W 1 1 0 3) * W 1 1 3 3) * conj_coe_circle_mul t +
      (r0 : ℂ) * r1 * W 0 1 0 0 * conj (W 1 1 3 0) * conj (W 1 1 0 3) * W 1 1 3 3 * hU -
      (r0 : ℂ) * r1 * q2221Centre * W 1 1 0 0 * conj (W 1 1 3 0) * conj (W 1 1 0 3) * W 1 1 3 3 *
        n1 -
      (r0 : ℂ) * r1 * q2221Centre * conj (W 1 1 0 3) * W 1 1 3 3 * hY
  rw [hc, hkey]
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, Complex.add_im,
    Complex.add_re]
  ring

end SmallIndexSubfactors

end
