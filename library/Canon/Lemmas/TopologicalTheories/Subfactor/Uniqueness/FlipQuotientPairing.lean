import Canon.Lemmas.TopologicalTheories.Subfactor.Uniqueness.FlipQuotientBranches

/-!
# The click between the branches of the quotient with `k = 2`

The word between a branch of the row `0` and the first branch of the row `1` is a positive number
times the conjugate of the phase of the square at one branch and its negative at the other; with
the other vertices of depth four of the row `1` over the same edges it vanishes.

## Main results

* `FarTopology.Subfactor.FlipQuotient.exists_tr_asc_eq`: the pairing.
* `FarTopology.Subfactor.FlipQuotient.tr_asc_eq_zero`: the two vanishing pairings.
-/

open scoped ComplexConjugate

noncomputable section

namespace FarTopology.Subfactor.FlipQuotient

open LambdaLattice SmallIndexSubfactors

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄}

/-- The product of cells that is the phase, at a vertex `a` of depth four of the row `0`. -/
def branchPhase (W : Cells (Fin 5) (Fin 4) (Fin 4) (Fin 8)) (a : Fin 5) : ℂ :=
  W 0 0 0 0 * conj (W 0 2 0 0) * conj (W 2 0 0 0) * W 2 2 0 2 * W 2 2 2 0 * conj (W 2 4 2 2) *
    conj (W a 2 2 2) * W a 4 2 2

/-- At the first branch it is the phase, at the second its negative. -/
theorem branchPhase_eq {W : Cells (Fin 5) (Fin 4) (Fin 4) (Fin 8)}
    (hW : flipQuotientGraded.toSquare.IsBiunitary W) :
    branchPhase W 3 = flipQuotientPhase W ∧ branchPhase W 4 = -flipQuotientPhase W := by
  refine ⟨rfl, ?_⟩
  rw [← flipQuotientPhase_comp hW]
  simp [branchPhase, flipQuotientPhase, flipQuotientSwap, GradedSquare.Symmetry.comp,
    Equiv.swap_apply_def]

variable {F : RowFrame L 0 flipQuotientGraded.topShape}
  {E : RowFrame L 1 flipQuotientGraded.bottomShape}
  (V : VertFrame F E flipQuotientGraded.sideShape) (hd : L.modulus = q4442Modulus)
include hd

omit hd in
/-- A cell on top of an odd vertex of the row `1` from the values. -/
theorem top_cell {x : Fin 5} {u : Fin 8} {z y : Fin 4}
    (h : flipQuotientGraded.IsCell x u z y) :
    V.cell (.inl x) (.inr y) (.inr z) (.inl u) = conj (flipQuotientGraded.values V x u z y) *
      (flipQuotientGraded.topShape.foldRatio L.modulus (.inl x) (.inr y) /
        flipQuotientGraded.bottomShape.foldRatio L.modulus (.inr z) (.inl u)) := by
  have hG := GradedShape.foldRatio_ne_zero (G := flipQuotientGraded.topShape) L.modulus_pos
    (.inl x) (.inr y)
  have hH := GradedShape.foldRatio_ne_zero (G := flipQuotientGraded.bottomShape) L.modulus_pos
    (.inr z) (.inl u)
  rw [flipQuotientGraded.values_eq V h, map_mul, map_div₀, Complex.conj_conj,
    show conj (flipQuotientGraded.bottomShape.foldRatio L.modulus (.inr z) (.inl u)) = _ from
      GradedShape.star_foldRatio L.modulus _ _,
    show conj (flipQuotientGraded.topShape.foldRatio L.modulus (.inl x) (.inr y)) = _ from
      GradedShape.star_foldRatio L.modulus _ _]
  field_simp

omit hd in
/-- The unit values and the vanishing one. -/
theorem values_facts :
    let W := flipQuotientGraded.values V
    conj (W 0 0 0 0) * W 0 0 0 0 = 1 ∧ conj (W 2 0 0 0) * W 2 0 0 0 = 1 ∧ W 2 2 2 2 = 0 := by
  intro W
  have hW := flipQuotientGraded.isBiunitary_values V
  obtain ⟨N, ⟨g, hg⟩, -, -, hv⟩ := exists_flipQuotient_normal hW
  have n : ∀ {x u z y}, flipQuotientGraded.left x z = true →
      flipQuotientGraded.bottom z u = true →
      (∀ y', flipQuotientGraded.IsCell x u z y' → y' = y) → conj (W x u z y) * W x u z y = 1 :=
    fun {x u z y} a b c => by
      rw [mul_comm, Complex.mul_conj', hW.norm_eq_one a b c]
      simp
  refine ⟨n (by decide) (by decide) (by decide), n (by decide) (by decide) (by decide), ?_⟩
  have h := hv ((2, 2, 2, 2), 0) (by simp [flipQuotientValues])
  rw [← hg] at h
  simpa [act] using h

omit hd in
/-- A branch of the row `0` cuts away the vertical edges from other vertices. -/
theorem proj_mul_vert_eq_zero {a x : Fin 5} {z : Fin 4} (ha : a = 3 ∨ a = 4) (hne : x ≠ a)
    (hx : flipQuotientGraded.left x z = true)
    (hz : flipQuotientGraded.bottomShape.At (.inr z) 3) :
    F.proj (.inl a) 4 * V.vert (.inl x) (.inr z) 3 = 0 := by
  have hv : flipQuotientGraded.sideShape.vadj (.inl x) (.inr z) := hx
  obtain ⟨c, hc⟩ := ((unique_top F).2.2.2 a ha).mul_proj (star_mem (V.vert_mem _ _ 3 hv hz))
  have hc' := congrArg star hc
  rw [star_mul, star_star, F.star_proj ((unique_top F).2.2.2 a ha).1, star_smul,
    F.star_proj ((unique_top F).2.2.2 a ha).1] at hc'
  have hxa : flipQuotientGraded.topShape.At (.inl x) 4 :=
    flipQuotientGraded.sideShape.at_succ hv hz
  have h0 := F.ortho (.inl a) (.inl x) 4 (fun e => hne (Sum.inl.inj e).symm)
    ((unique_top F).2.2.2 a ha).1 hxa 1 (one_mem _)
  rw [mul_one] at h0
  rw [← V.vert_mul_proj hv hz, ← mul_assoc, hc', smul_mul_assoc, h0, smul_zero]

omit hd in
/-- The reflected edge at a branch cuts away the vertical edges at the other vertices of the
level five. -/
theorem star_hop_mul_vert_eq_zero {a : Fin 5} {b : Fin 8} {y : Fin 4} (ha : a = 3 ∨ a = 4)
    (hb : flipQuotientGraded.bottomShape.At (.inl b) 4) (hy : y ≠ 2)
    (hv : flipQuotientGraded.right y b = true) :
    star (F.hop (.inl a) (.inr 2) 4) * V.vert (.inr y) (.inl b) 4 = 0 := by
  have hay : flipQuotientGraded.topShape.adj (.inl a) (.inr 2) := by
    rcases ha with rfl | rfl <;> decide
  have hv' : flipQuotientGraded.sideShape.vadj (.inr y) (.inl b) := hv
  have hat := ((unique_top F).2.2.2 a ha).1
  refine F.eq_zero_of_ne (fun e => hy (Sum.inr.inj e).symm) (hat.succ hay)
    (flipQuotientGraded.sideShape.at_succ hv' hb)
    (mul_mem (star_mem (F.hop_mem _ _ 4 hay hat)) (V.vert_mem _ _ 4 hv' hb))
    (by rw [← mul_assoc, F.proj_mul_star_hop hay hat])
    (by rw [mul_assoc, V.vert_mul_proj hv' hb])

omit hd in
/-- The Jones projection at a branch turns its projection into the reflected edge. -/
theorem exists_e_mul_proj {a : Fin 5} (ha : a = 3 ∨ a = 4) :
    ∃ t : ℂ, conj t * t = 1 ∧ F.hop (.inr 2) (.inl a) 3 = t • F.proj (.inl a) 4 ∧
      L.e 4 * F.proj (.inl a) 4 =
        (conj t / flipQuotientGraded.topShape.foldRatio L.modulus (.inr 2) (.inl a)) •
          star (F.hop (.inl a) (.inr 2) 4) := by
  obtain ⟨-, -, h3, h4⟩ := unique_top F
  have hya : flipQuotientGraded.topShape.adj (.inr 2) (.inl a) := by
    rcases ha with rfl | rfl <;> decide
  obtain ⟨t, ht, ht'⟩ := exists_eq_smul_of_absorb (h4 a ha) (F.hop_mem _ _ 3 hya h3.1)
    (F.hop_mul_proj hya h3.1) (F.star_hop_mul_hop _ _ 3 hya h3.1)
  refine ⟨t, ht, ht', ?_⟩
  rw [F.hop_down _ _ 3 hya h3.1, star_smul, star_mul, star_star,
    (L.e_isStarProjection _ (by omega)).isSelfAdjoint.star_eq, GradedShape.star_foldRatio,
    smul_smul, div_mul_cancel₀ _ (GradedShape.foldRatio_ne_zero L.modulus_pos _ _), ht',
    mul_smul_comm, smul_smul, ht, one_smul]

omit hd in
/-- The middle edge at the level four is reflected twice. -/
theorem hop_four_middle {η : ℂ}
    (hη : F.hop (.inl 2) (.inr 2) 2 = η • F.proj (.inr 2) 3) :
    F.hop (.inl 2) (.inr 2) 4 =
      (flipQuotientGraded.topShape.foldRatio L.modulus (.inr 2) (.inl 2) *
        flipQuotientGraded.topShape.foldRatio L.modulus (.inl 2) (.inr 2) * η) •
          (L.e 3 * F.proj (.inr 2) 3 * L.e 4) := by
  have hxy : flipQuotientGraded.topShape.adj (.inl 2) (.inr 2) := by decide
  have hx := ((unique_top F).2.1 2 (.inr (.inr rfl))).1
  rw [F.hop_down _ _ 3 (by decide) (hx.succ hxy), F.hop_down _ _ 2 hxy hx, hη]
  simp only [star_smul, star_mul, star_star, F.star_proj (unique_top F).2.2.1.1,
    (L.e_isStarProjection (0 + 2 + 1) (by omega)).isSelfAdjoint.star_eq,
    GradedShape.star_foldRatio, smul_mul_assoc, smul_smul, Nat.reduceAdd]
  congr 1
  ring

omit hd in
/-- The edge out of the hub at the level three is reflected twice. -/
theorem hop_three_hub {t : ℂ}
    (ht : F.hop (.inr 0) (.inl 2) 1 = t • F.proj (.inl 2) 2) :
    F.hop (.inr 0) (.inl 2) 3 =
      (flipQuotientGraded.topShape.foldRatio L.modulus (.inl 2) (.inr 0) *
        flipQuotientGraded.topShape.foldRatio L.modulus (.inr 0) (.inl 2) * t) •
          (L.e 2 * F.proj (.inl 2) 2 * L.e 3) := by
  have hxy : flipQuotientGraded.topShape.adj (.inr 0) (.inl 2) := by decide
  have hx := (unique_top F).1.1
  rw [F.hop_down _ _ 2 (by decide) (hx.succ hxy), F.hop_down _ _ 1 hxy hx, ht]
  simp only [star_smul, star_mul, star_star,
    F.star_proj ((unique_top F).2.1 2 (.inr (.inr rfl))).1,
    (L.e_isStarProjection (0 + 1 + 1) (by omega)).isSelfAdjoint.star_eq,
    GradedShape.star_foldRatio, smul_mul_assoc, smul_smul, Nat.reduceAdd]
  congr 1
  ring

omit hd in
/-- The square over the middle edge of the row `1`. -/
theorem smul_vert_three {ρ : ℂ} (hρ : E.hop (.inl 2) (.inr 2) 2 = ρ • E.proj (.inr 2) 3)
    {x : Fin 5} (hx : flipQuotientGraded.left x 2 = true) :
    ρ • V.vert (.inl x) (.inr 2) 3 = ∑ y : Fin 4,
      if flipQuotientGraded.right y 2 = true ∧ flipQuotientGraded.top x y = true then
        flipQuotientGraded.values V x 2 2 y •
          (V.vert (.inr y) (.inl 2) 2 * F.hop (.inr y) (.inl x) 3) else 0 := by
  obtain ⟨-, g2, -, g3, -⟩ := unique_bottom E
  have hu2 := g2 2 (.inr (.inr rfl))
  have hz2 : flipQuotientGraded.bottomShape.adj (.inl 2) (.inr 2) := by decide
  have hv : flipQuotientGraded.sideShape.vadj (.inl x) (.inr 2) := hx
  have h := V.hop_mul_vert_eq_sum (j := 2) hu2.1 hz2 hv
  rw [hρ, smul_mul_assoc, V.proj_mul_vert _ _ 3 hv g3.1, Fintype.sum_sum_type] at h
  rw [h, Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin 5)))
    fun a _ => if_neg fun h => Bool.false_ne_true h.1, zero_add]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hc : flipQuotientGraded.right y 2 = true ∧ flipQuotientGraded.top x y = true
  · rw [if_pos hc]
    refine (if_pos hc).trans ?_
    rw [V.cellAt_eq_cell (show flipQuotientGraded.sideShape.IsSquare (Sum.inr y) (Sum.inl x)
      (Sum.inl 2) (Sum.inr 2) from ⟨hc.2, hz2, hc.1, hv⟩) hu2.1]
    rfl
  · rw [if_neg hc]
    exact if_neg hc

/-- The middle vertical edge of the level three after the ascending word. -/
theorem star_vert_mul_asc {ρ t : ℂ} {k : Fin 5 → ℂ}
    (hρ : E.hop (.inl 2) (.inr 2) 2 = ρ • E.proj (.inr 2) 3) (hρ1 : conj ρ * ρ = 1)
    (ht : F.hop (.inr 0) (.inl 2) 1 = t • F.proj (.inl 2) 2)
    (hv : V.vert (.inr 0) (.inl 2) 2 =
      ∑ x ∈ ({0, 1, 2} : Finset (Fin 5)), k x • (F.proj (.inl x) 2 * L.e 2)) :
    star (V.vert (.inl 2) (.inr 2) 3) * L.asc 0 3 =
      (ρ * conj (flipQuotientGraded.values V 2 2 2 0) *
        (flipQuotientGraded.topShape.foldRatio L.modulus (.inl 2) (.inr 0) *
          flipQuotientGraded.topShape.foldRatio L.modulus (.inr 0) (.inl 2) * conj t) *
        conj (k 0) * ((L.modulus : ℂ)⁻¹ ^ 2) ^ 2) • (F.proj (.inl 2) 2 * L.e 3) := by
  have es : ∀ j, 1 ≤ j → star (L.e j) = L.e j := fun j hj =>
    (L.e_isStarProjection j hj).isSelfAdjoint.star_eq
  have ei : ∀ j, 1 ≤ j → L.e j * L.e j = L.e j := fun j hj =>
    (L.e_isStarProjection j hj).isIdempotentElem.eq
  obtain ⟨-, h2, -, -⟩ := unique_top F
  have hx := h2 2 (.inr (.inr rfl))
  have hx0 := h2 0 (.inl rfl)
  have h := smul_vert_three V hρ (x := 2) (by decide)
  simp +decide only [Fin.sum_univ_four, flipQuotientGraded, flipQuotientTop, if_true, if_false,
    add_zero] at h
  rw [(values_facts V).2.2, zero_smul, add_zero, hop_three_hub ht, hv] at h
  rw [show V.vert (.inl 2) (.inr 2) 3 = conj ρ • (ρ • V.vert (.inl 2) (.inr 2) 3) by
    rw [smul_smul, hρ1, one_smul], h]
  set p := F.proj (.inl 2) 2 with hp
  have hc : L.e 3 * p = p * L.e 3 := L.e_mul_comm_of_mem le_rfl (F.proj_mem _ 2 hx.1)
  have hP : ∀ x : Fin 5, x = 1 ∨ x = 2 → F.proj (.inl x) 2 * L.e 1 = 0 := fun x hx' => by
    have h := F.ortho (.inl x) (.inl 0) 2 (by rcases hx' with rfl | rfl <;> decide)
      (h2 x (by tauto)).1 hx0.1 1 (one_mem _)
    rwa [mul_one, (top_levels F hd).2.1] at h
  have hterm : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 →
      star (F.proj (.inl x) 2 * L.e 2 * (L.e 2 * p * L.e 3)) * L.asc 0 3 =
        L.e 3 * p * L.e 2 * L.e 2 * (F.proj (.inl x) 2 * L.e 1) * L.e 2 * L.e 3 := fun x hx' => by
    simp only [star_mul, es 2 (by omega), es 3 (by omega), F.star_proj (h2 x hx').1, hp,
      F.star_proj hx.1, asc_succ, show L.asc 0 0 = 1 from rfl, one_mul, Nat.reduceAdd, mul_assoc]
  simp only [Finset.sum_mul, smul_mul_assoc, mul_smul_comm, Finset.smul_sum, smul_smul,
    star_sum, star_smul]
  rw [Finset.sum_eq_single (0 : Fin 5)]
  · rw [hterm 0 (.inl rfl), (top_levels F hd).2.1, ei 1 le_rfl, mul_assoc (L.e 3 * p) (L.e 2),
      ei 2 (by omega), mul_assoc _ (L.e 2) (L.e 1), mul_assoc _ (L.e 2 * L.e 1),
      show L.e 2 * L.e 1 * L.e 2 = ((L.modulus : ℂ)⁻¹ ^ 2) • L.e 2 from
        L.e_succ_mul_e_mul_e_succ 1 le_rfl, mul_smul_comm, smul_mul_assoc, hc, mul_assoc p,
      mul_assoc p, show L.e 3 * L.e 2 * L.e 3 = ((L.modulus : ℂ)⁻¹ ^ 2) • L.e 3 from
        L.e_succ_mul_e_mul_e_succ 2 (by omega), mul_smul_comm, smul_smul, smul_smul]
    congr 1
    simp only [Complex.star_def, map_mul, Complex.conj_conj,
      show ∀ a b, conj (flipQuotientGraded.topShape.foldRatio L.modulus a b) = _ from
        GradedShape.star_foldRatio L.modulus]
    ring
  · intro x hx' hne
    have hx12 : x = 1 ∨ x = 2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
      tauto
    rw [hterm x (by tauto), hP x hx12]
    simp only [mul_zero, zero_mul, smul_zero]
  · simp

omit hd in
/-- The middle edge of the level four against the result. -/
theorem tr_star_hop_mul {η : ℂ}
    (hη : F.hop (.inl 2) (.inr 2) 2 = η • F.proj (.inr 2) 3) :
    L.tr (star (F.hop (.inl 2) (.inr 2) 4) * (F.proj (.inl 2) 2 * L.e 3)) =
      flipQuotientGraded.topShape.foldRatio L.modulus (.inr 2) (.inl 2) *
        flipQuotientGraded.topShape.foldRatio L.modulus (.inl 2) (.inr 2) * conj η *
        ((L.modulus : ℂ)⁻¹ ^ 2) ^ 2 * L.tr (F.proj (.inr 2) 3) := by
  obtain ⟨-, h2, h3, -⟩ := unique_top F
  have hx := h2 2 (.inr (.inr rfl))
  set p₃ := F.proj (.inr 2) 3 with hp₃
  set p₂ := F.proj (.inl 2) 2 with hp₂
  have h23 : p₃ * p₂ = p₃ := by
    have := congrArg star (hx.proj_mul_proj_succ (show flipQuotientGraded.topShape.adj (.inl 2)
      (.inr 2) by decide) (by decide))
    rwa [star_mul, F.star_proj h3.1, F.star_proj hx.1] at this
  have hc : L.e 3 * p₂ = p₂ * L.e 3 := L.e_mul_comm_of_mem le_rfl (F.proj_mem _ 2 hx.1)
  have hm3 : p₃ ∈ L.alg 0 3 := F.proj_mem _ 3 h3.1
  have hmem : p₃ * L.e 3 * (p₂ * L.e 3) ∈ L.alg 0 4 :=
    mul_mem (mul_mem (L.mem_alg_zero_of_le (by omega) hm3)
      (L.alg_mono _ _ _ _ (by omega) (by omega) (L.e_mem 3 (by omega))))
      (mul_mem (L.mem_alg_zero_of_le (by omega) (F.proj_mem _ 2 hx.1))
        (L.alg_mono _ _ _ _ (by omega) (by omega) (L.e_mem 3 (by omega))))
  have htr : L.tr (L.e 4 * (p₃ * L.e 3) * (p₂ * L.e 3)) =
      (L.modulus : ℂ)⁻¹ ^ 2 * ((L.modulus : ℂ)⁻¹ ^ 2 * L.tr p₃) := by
    rw [mul_assoc, L.tr_mul_comm, L.tr_mul_e (by omega) hmem]
    congr 1
    rw [← hc, ← mul_assoc, mul_assoc p₃ (L.e 3) (L.e 3),
      (L.e_isStarProjection 3 (by omega)).isIdempotentElem.eq, mul_assoc, hc, ← mul_assoc, h23]
    exact L.tr_mul_e (by omega) hm3
  rw [hop_four_middle hη]
  simp only [star_smul, star_mul, (L.e_isStarProjection 3 (by omega)).isSelfAdjoint.star_eq,
    (L.e_isStarProjection 4 (by omega)).isSelfAdjoint.star_eq, F.star_proj h3.1, hp₃,
    smul_mul_assoc, map_smul, smul_eq_mul, Complex.star_def,
    show ∀ a b, conj (flipQuotientGraded.topShape.foldRatio L.modulus a b) = _ from
      GradedShape.star_foldRatio L.modulus]
  rw [← hp₃, htr]
  ring

omit hd in
/-- The vertical edge over the first branch of the row `1` as a sum of its squares. -/
theorem smul_vert_four {τ : ℂ} (hτ : E.hop (.inr 2) (.inl 4) 3 = τ • E.proj (.inl 4) 4) :
    τ • V.vert (.inr 2) (.inl 4) 4 = ∑ x : Fin 5,
      if flipQuotientGraded.left x 2 = true ∧ flipQuotientGraded.top x 2 = true then
        V.cell (.inl x) (.inr 2) (.inr 2) (.inl 4) •
          (V.vert (.inl x) (.inr 2) 3 * F.hop (.inl x) (.inr 2) 4) else 0 := by
  obtain ⟨-, -, -, g3, g4⟩ := unique_bottom E
  have hzb : flipQuotientGraded.bottomShape.adj (.inr 2) (.inl 4) := by decide
  have hyb : flipQuotientGraded.sideShape.vadj (.inr 2) (.inl 4) := by decide
  have h := V.hop_mul_vert_eq_sum (j := 3) g3.1 hzb hyb
  rw [hτ, smul_mul_assoc, V.proj_mul_vert _ _ 4 hyb (g4 4 (.inr (.inl rfl))).1,
    Fintype.sum_sum_type] at h
  rw [h, Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin 4)))
    fun a _ => if_neg fun h => Bool.false_ne_true h.1, add_zero]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hc : flipQuotientGraded.left x 2 = true ∧ flipQuotientGraded.top x 2 = true
  · rw [if_pos hc]
    refine (if_pos hc).trans ?_
    rw [V.cellAt_eq_cell (show flipQuotientGraded.sideShape.IsSquare (Sum.inl x) (Sum.inr 2)
      (Sum.inr 2) (Sum.inl 4) from ⟨hc.2, hzb, hc.1, hyb⟩) g3.1]
  · rw [if_neg hc]
    exact if_neg hc

/-- The edge over the first branch of the row `1` after the ascending word. -/
theorem star_vert_four_mul_asc {τ : ℂ}
    (hτ : E.hop (.inr 2) (.inl 4) 3 = τ • E.proj (.inl 4) 4) (hτ1 : conj τ * τ = 1) :
    star (V.vert (.inr 2) (.inl 4) 4) * L.asc 0 3 =
      (τ * conj (V.cell (.inl 2) (.inr 2) (.inr 2) (.inl 4))) •
        (star (F.hop (.inl 2) (.inr 2) 4) *
          (star (V.vert (.inl 2) (.inr 2) 3) * L.asc 0 3)) := by
  obtain ⟨-, -, -, h4⟩ := unique_top F
  obtain ⟨-, -, -, g3, -⟩ := unique_bottom E
  have hlow : ∀ x : Fin 5, x = 3 ∨ x = 4 →
      star (V.vert (.inl x) (.inr 2) 3) * L.asc 0 3 = 0 := fun x hx' => by
    have hvx : flipQuotientGraded.sideShape.vadj (.inl x) (.inr 2) := by
      rcases hx' with rfl | rfl <;> decide
    have h := congrArg star ((branch_facts F hd hx').2.2.2 1 le_rfl (by omega))
    rw [star_mul, F.star_proj (h4 x hx').1,
      (L.e_isStarProjection 1 le_rfl).isSelfAdjoint.star_eq, star_zero] at h
    rw [show L.asc 0 3 = L.e 1 * (L.e 2 * L.e 3) by simp [asc_succ, mul_assoc]]
    obtain ⟨κ, -, hκ⟩ := exists_eq_smul_of_absorb (h4 x hx') (V.vert_mem _ _ 3 hvx g3.1)
      (V.vert_mul_proj hvx g3.1) (V.star_vert_mul_vert _ _ 3 hvx g3.1)
    rw [hκ, star_smul, F.star_proj (h4 x hx').1, smul_mul_assoc, ← mul_assoc, h, zero_mul,
      smul_zero]
  conv_lhs => rw [show V.vert (.inr 2) (.inl 4) 4 = conj τ • (τ • V.vert (.inr 2) (.inl 4) 4) by
    rw [smul_smul, hτ1, one_smul], smul_vert_four V hτ]
  simp +decide only [Fin.sum_univ_five, flipQuotientGraded, flipQuotientTop, if_true, if_false,
    add_zero, zero_add]
  simp only [star_smul, star_add, star_mul, add_mul, smul_mul_assoc, mul_assoc,
    hlow 3 (.inl rfl), hlow 4 (.inr rfl), mul_zero, smul_zero, add_zero, smul_smul,
    Complex.star_def, Complex.conj_conj, smul_add]
  rw [mul_comm τ]

omit hd in
/-- The reflected edge at a branch against the edge over the first branch of the row `1`. -/
theorem star_hop_mul_vert_four {τ κ : ℂ} {a : Fin 5} (ha : a = 3 ∨ a = 4)
    (hτ : E.hop (.inr 2) (.inl 4) 3 = τ • E.proj (.inl 4) 4) (hτ1 : conj τ * τ = 1)
    (hκ : V.vert (.inl a) (.inr 2) 3 = κ • F.proj (.inl a) 4) :
    star (F.hop (.inl a) (.inr 2) 4) * V.vert (.inr 2) (.inl 4) 4 =
      (conj τ * (V.cell (.inl a) (.inr 2) (.inr 2) (.inl 4) * κ)) • F.proj (.inr 2) 5 := by
  obtain ⟨-, -, -, h4⟩ := unique_top F
  obtain ⟨-, -, -, g3, -⟩ := unique_bottom E
  have hay : flipQuotientGraded.topShape.adj (.inl a) (.inr 2) := by
    rcases ha with rfl | rfl <;> decide
  have hgP : star (F.hop (.inl a) (.inr 2) 4) * F.proj (.inl a) 4 =
      star (F.hop (.inl a) (.inr 2) 4) := by
    conv_rhs => rw [← F.proj_mul_hop _ _ 4 hay (h4 a ha).1, star_mul, F.star_proj (h4 a ha).1]
  rw [show V.vert (.inr 2) (.inl 4) 4 = conj τ • (τ • V.vert (.inr 2) (.inl 4) 4) by
    rw [smul_smul, hτ1, one_smul], smul_vert_four V hτ, mul_smul_comm, Finset.mul_sum,
    Finset.sum_eq_single a]
  · rw [if_pos (by rcases ha with rfl | rfl <;> decide), hκ, smul_mul_assoc, mul_smul_comm,
      mul_smul_comm, ← mul_assoc, hgP, F.star_hop_mul_hop _ _ 4 hay (h4 a ha).1, smul_smul,
      smul_smul, mul_assoc]
  · intro x _ hne
    split_ifs with hc
    · rw [mul_smul_comm, ← hgP, mul_assoc, ← mul_assoc (F.proj (.inl a) 4),
        proj_mul_vert_eq_zero V ha hne hc.1 g3.1, zero_mul, mul_zero, smul_zero]
    · rw [mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The scalar of the vertical edge over a branch of the row `0`. -/
theorem vert_ratio {ρ η t κ l : ℂ} {a : Fin 5} (ha : a = 3 ∨ a = 4)
    (hρ : E.hop (.inl 2) (.inr 2) 2 = ρ • E.proj (.inr 2) 3)
    (hη : F.hop (.inl 2) (.inr 2) 2 = η • F.proj (.inr 2) 3)
    (ht : F.hop (.inr 2) (.inl a) 3 = t • F.proj (.inl a) 4)
    (hl : V.vert (.inr 2) (.inl 2) 2 = l • F.hop (.inl 2) (.inr 2) 2)
    (hκ : V.vert (.inl a) (.inr 2) 3 = κ • F.proj (.inl a) 4) :
    ρ * κ = flipQuotientGraded.values V a 2 2 2 * l * η * t := by
  have hat := ((unique_top F).2.2.2 a ha).1
  have hP0 : F.proj (.inl a) 4 ≠ 0 := fun h0 => F.tr_proj_ne_zero hat (by rw [h0, map_zero])
  have h := smul_vert_three V hρ (x := a) (by rcases ha with rfl | rfl <;> decide)
  rw [hκ, smul_smul, Finset.sum_eq_single (2 : Fin 4) (fun y _ hy => if_neg fun hc => hy
      (by obtain ⟨hc1, hc2⟩ := hc; rcases ha with rfl | rfl <;> revert hc1 hc2 <;>
        fin_cases y <;> decide)) (fun h => absurd (Finset.mem_univ _) h),
    if_pos (by rcases ha with rfl | rfl <;> decide), hl, hη, ht, smul_smul,
    smul_mul_smul_comm, smul_smul, (branch_facts F hd ha).2.1] at h
  rw [smul_left_injective ℂ hP0 h]
  ring

include V in
/-- **The pairing of the first branch of the row `1`.** It is a positive number times the
conjugate of the product of cells at the branch of the row `0`. -/
theorem exists_tr_asc_eq :
    ∃ K : ℝ, 0 < K ∧ ∀ a : Fin 5, a = 3 ∨ a = 4 →
      L.tr (E.proj (.inl 4) 4 * L.asc 0 4 * F.proj (.inl a) 4) =
        K * conj (branchPhase (flipQuotientGraded.values V) a) := by
  obtain ⟨-, h2, h3, h4⟩ := unique_top F
  obtain ⟨-, g2, -, g3, g4⟩ := unique_bottom E
  obtain ⟨n00, n20, -⟩ := values_facts V
  obtain ⟨s, β, c, hs, hc, hv0, hbase, κ, t₂, hβ₂, ht₂, hhop₂, hv2⟩ := exists_base_vert hd V
  have pos : ∀ (G : GradedShape) (a b : G.V), ∃ r : ℝ, 0 < r ∧ G.foldRatio L.modulus a b = r :=
    fun G a b => ⟨_, Real.sqrt_pos.2 (div_pos (mul_pos L.modulus_pos (G.weight_pos a))
      (G.weight_pos b)), rfl⟩
  obtain ⟨fa, hfa, efa⟩ := pos flipQuotientGraded.topShape (.inl 2) (.inr 0)
  obtain ⟨fb, -, efb⟩ := pos flipQuotientGraded.topShape (.inr 0) (.inl 2)
  obtain ⟨fc, hfc, efc⟩ := pos flipQuotientGraded.topShape (.inr 2) (.inl 2)
  obtain ⟨fd, hfd, efd⟩ := pos flipQuotientGraded.topShape (.inl 2) (.inr 2)
  obtain ⟨f0, hf0, ef0⟩ := pos flipQuotientGraded.topShape (.inl 0) (.inr 0)
  obtain ⟨fA, hfA, efA₀⟩ := pos flipQuotientGraded.topShape (.inl 3) (.inr 2)
  obtain ⟨fB, hfB, efB₀⟩ := pos flipQuotientGraded.topShape (.inr 2) (.inl 3)
  obtain ⟨g, hg, eg⟩ := pos flipQuotientGraded.bottomShape (.inr 2) (.inl 4)
  obtain ⟨gz₀, hgz₀, egz₀⟩ := pos flipQuotientGraded.bottomShape (.inr 0) (.inl 0)
  obtain ⟨gz, hgz, egz⟩ := pos flipQuotientGraded.bottomShape (.inr 0) (.inl 2)
  have efA : ∀ a : Fin 5, a = 3 ∨ a = 4 →
      flipQuotientGraded.topShape.foldRatio L.modulus (.inl a) (.inr 2) = (fA : ℂ) :=
    fun a ha => by rcases ha with rfl | rfl <;> exact efA₀
  have efB : ∀ a : Fin 5, a = 3 ∨ a = 4 →
      flipQuotientGraded.topShape.foldRatio L.modulus (.inr 2) (.inl a) = (fB : ℂ) :=
    fun a ha => by rcases ha with rfl | rfl <;> exact efB₀
  have hz2 : flipQuotientGraded.bottomShape.adj (.inl 2) (.inr 2) := by decide
  have hx2 : flipQuotientGraded.topShape.adj (.inl 2) (.inr 2) := by decide
  have hzb : flipQuotientGraded.bottomShape.adj (.inr 2) (.inl 4) := by decide
  have hyb : flipQuotientGraded.sideShape.vadj (.inr 2) (.inl 4) := by decide
  have hu2 := g2 2 (.inr (.inr rfl))
  have hu4 := g4 4 (.inr (.inl rfl))
  have hx := h2 2 (.inr (.inr rfl))
  obtain ⟨ρ, hρ, hρE⟩ := exists_eq_smul_of_absorb g3 (E.hop_mem _ _ 2 hz2 hu2.1)
    (E.hop_mul_proj hz2 hu2.1) (E.star_hop_mul_hop _ _ 2 hz2 hu2.1)
  obtain ⟨η, hη, hηF⟩ := exists_eq_smul_of_absorb h3 (F.hop_mem _ _ 2 hx2 hx.1)
    (F.hop_mul_proj hx2 hx.1) (F.star_hop_mul_hop _ _ 2 hx2 hx.1)
  obtain ⟨τ, hτ, hτE⟩ := exists_eq_smul_of_absorb hu4 (E.hop_mem _ _ 3 hzb g3.1)
    (E.hop_mul_proj hzb g3.1) (E.star_hop_mul_hop _ _ 3 hzb g3.1)
  set K : ℝ := fA * fd ^ 3 * fc * gz₀ ^ 2 / (fB * g ^ 2 * gz ^ 2) * ((L.modulus⁻¹ ^ 2) ^ 4) *
    (flipQuotientGraded.topShape.weight (.inr 2) / L.modulus ^ 3) with hK
  have hK0 : 0 < K := by
    have := L.modulus_pos
    have := flipQuotientGraded.topShape.weight_pos (.inr 2)
    positivity
  refine ⟨K, hK0, fun a ha => ?_⟩
  obtain ⟨t, ht, hhop, heP⟩ := exists_e_mul_proj (F := F) ha
  have hva : flipQuotientGraded.sideShape.vadj (.inl a) (.inr 2) := by
    rcases ha with rfl | rfl <;> decide
  obtain ⟨κa, -, hκaV⟩ := exists_eq_smul_of_absorb (h4 a ha) (V.vert_mem _ _ 3 hva g3.1)
    (V.vert_mul_proj hva g3.1) (V.star_vert_mul_vert _ _ 3 hva g3.1)
  have hQ : E.proj (.inl 4) 4 = V.vert (.inr 2) (.inl 4) 4 *
      star (V.vert (.inr 2) (.inl 4) 4) := by
    rw [← V.sum_vert _ 4 hu4.1, Fintype.sum_sum_type]
    simp +decide [Fin.sum_univ_four, GradedSquare.crossRel]
  have hratio := vert_ratio V hd ha hρE hηF hhop hv2 hκaV
  have hmain : L.tr (E.proj (.inl 4) 4 * L.asc 0 4 * F.proj (.inl a) 4) =
      conj t / flipQuotientGraded.topShape.foldRatio L.modulus (.inr 2) (.inl a) *
        (conj τ * (V.cell (.inl a) (.inr 2) (.inr 2) (.inl 4) * κa) *
          L.tr (star (V.vert (.inr 2) (.inl 4) 4) * L.asc 0 3)) := by
    have hp5 : F.proj (.inr 2) 5 * star (V.vert (.inr 2) (.inl 4) 4) =
        star (V.vert (.inr 2) (.inl 4) 4) := V.proj_mul_star_vert hyb hu4.1
    rw [show L.asc 0 4 = L.asc 0 3 * L.e 4 by rw [LambdaLattice.asc_succ], ← mul_assoc,
      mul_assoc _ (L.e 4), heP, mul_smul_comm, map_smul, smul_eq_mul, hQ,
      L.tr_mul_comm, ← mul_assoc, ← mul_assoc, star_hop_mul_vert_four V ha hτE hτ hκaV,
      smul_mul_assoc, hp5, smul_mul_assoc, map_smul, smul_eq_mul]
  have hcell : ∀ x u y, flipQuotientGraded.IsCell x u 0 y → base V x y u =
      conj (flipQuotientGraded.values V x u 0 y) *
        (flipQuotientGraded.topShape.foldRatio L.modulus (.inl x) (.inr y) /
          flipQuotientGraded.bottomShape.foldRatio L.modulus (.inr 0) (.inl u)) :=
    fun x u y h => top_cell V h
  have hβ0 := hbase 0 (.inl rfl)
  have hβ2 := hbase 2 (.inr (.inr rfl))
  rw [hcell 0 0 0 (by decide), ef0, egz₀] at hβ0
  rw [hcell 2 0 0 (by decide), efa, egz₀, hβ₂, efb] at hβ2
  rw [hcell 2 2 2 (by decide), efd, egz] at hratio
  rw [hmain, star_vert_four_mul_asc V hd hτE hτ,
    star_vert_mul_asc V hd hρE hρ hhop₂ (hv0 2 (.inr (.inr rfl))), mul_smul_comm, smul_smul,
    map_smul, smul_eq_mul, tr_star_hop_mul hηF, hcell 0 2 0 (by decide), ef0, egz, efa, efb,
    efc, efd, efB a ha, F.tr_proj _ 3 h3.1,
    top_cell V (show flipQuotientGraded.IsCell a 4 2 2 by rcases ha with rfl | rfl <;> decide),
    top_cell V (show flipQuotientGraded.IsCell 2 4 2 2 by decide), efA a ha, efd, eg]
  set W := flipQuotientGraded.values V
  simp only [map_mul, map_div₀, Complex.conj_conj, Complex.conj_ofReal]
  have hgz₀' : (gz₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hgz₀.ne'
  have hf0' : (f0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hf0.ne'
  have hκ2 : κ * conj t₂ * ((fa : ℂ) * fb) = c * s 0 * W 2 0 0 0 * gz₀ := by
    field_simp at hβ2
    linear_combination (s 0 * W 2 0 0 0) * hβ2 -
      (fa : ℂ) * fb * κ * conj t₂ * (conj (W 2 0 0 0) * W 2 0 0 0) * hs 0 -
      (fa : ℂ) * fb * κ * conj t₂ * n20
  have hβ0' : conj (β 0) * (f0 : ℂ) = conj c * conj (s 0) * conj (W 0 0 0 0) * gz₀ := by
    have h := congrArg conj hβ0
    simp only [map_mul, map_div₀, Complex.conj_conj, Complex.conj_ofReal] at h
    field_simp at h
    linear_combination (conj (s 0) * conj (W 0 0 0 0)) * h -
      conj (β 0) * (f0 : ℂ) * (W 0 0 0 0 * conj (W 0 0 0 0)) * hs 0 -
      conj (β 0) * (f0 : ℂ) * n00
  set w : ℂ := ((flipQuotientGraded.topShape.weight (.inr 2) / L.modulus ^ 3 : ℝ) : ℂ) with hw
  set qq : ℂ := (L.modulus : ℂ)⁻¹ ^ 2
  set A : ℂ := (fA : ℂ) * fd ^ 2 * fc / (fB * g ^ 2) * qq ^ 4 * w *
    (conj (W a 4 2 2) * W 2 4 2 2 * conj (W 2 2 2 0) * W 0 2 0 0 / gz)
  calc
    _ = A * (conj t * conj η * s 2 * (conj τ * τ)) * (ρ * κa) * ((fa : ℂ) * fb * conj t₂) *
        (conj (β 0) * f0) := by simp only [A]; ring
    _ = A * ((conj t * t) * (conj η * η) * (conj (s 2) * s 2) * (conj τ * τ)) *
        (W a 2 2 2 * (conj (W 2 2 0 2) * ((fd : ℂ) / gz))) *
        (κ * conj t₂ * ((fa : ℂ) * fb)) * (conj c * conj (s 0) * conj (W 0 0 0 0) * gz₀) := by
      rw [hratio, hβ0']; ring
    _ = A * (W a 2 2 2 * (conj (W 2 2 0 2) * ((fd : ℂ) / gz))) *
        ((conj c * c) * (conj (s 0) * s 0) * W 2 0 0 0 * conj (W 0 0 0 0) * gz₀ ^ 2) := by
      rw [hκ2, ht, hη, hτ, hs 2]; ring
    _ = _ := by
      rw [hc, hs 0]
      simp only [A, qq, w, hK, branchPhase, map_mul, Complex.conj_conj, Complex.ofReal_mul,
        Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_inv]
      ring

omit hd in
include V in
/-- The two vertices of depth four of the row `1` that pair with no branch. -/
theorem tr_asc_eq_zero {a : Fin 5} (ha : a = 3 ∨ a = 4) {b : Fin 8} (hb : b = 3 ∨ b = 6) :
    L.tr (E.proj (.inl b) 4 * L.asc 0 4 * F.proj (.inl a) 4) = 0 := by
  obtain ⟨-, -, -, h4⟩ := unique_top F
  obtain ⟨-, -, g31, -, g4⟩ := unique_bottom E
  have hub := g4 b (by tauto)
  obtain ⟨t, -, -, heP⟩ := exists_e_mul_proj (F := F) ha
  rw [show L.asc 0 4 = L.asc 0 3 * L.e 4 by rw [LambdaLattice.asc_succ], ← mul_assoc,
    mul_assoc _ (L.e 4), heP, mul_smul_comm, map_smul, ← V.sum_vert _ 4 hub.1, Finset.sum_mul,
    Finset.sum_mul, map_sum, Finset.sum_eq_zero, smul_zero]
  intro y _
  split_ifs with hy
  swap
  · rw [zero_mul, zero_mul, map_zero]
  obtain ⟨y, rfl⟩ : ∃ y', y = Sum.inr y' := by
    rcases y with x | y
    · exact (Bool.false_ne_true hy).elim
    · exact ⟨y, rfl⟩
  rw [L.tr_mul_comm, ← mul_assoc, ← mul_assoc,
    show star (F.hop (.inl a) (.inr 2) 4) * V.vert (.inr y) (.inl b) 4 = 0 from ?_, zero_mul,
    zero_mul, map_zero]
  by_cases hy2 : y = 2
  swap
  · exact star_hop_mul_vert_eq_zero V ha hub.1 hy2 hy
  subst hy2
  obtain rfl : b = 3 := by
    rcases hb with rfl | rfl
    · rfl
    · exact absurd hy (by decide)
  have hzb : flipQuotientGraded.bottomShape.adj (.inr 1) (.inl 3) := by decide
  have hay : flipQuotientGraded.topShape.adj (.inl a) (.inr 2) := by
    rcases ha with rfl | rfl <;> decide
  obtain ⟨τ, hτ, hτE⟩ := exists_eq_smul_of_absorb hub (E.hop_mem _ _ 3 hzb g31.1)
    (E.hop_mul_proj hzb g31.1) (E.star_hop_mul_hop _ _ 3 hzb g31.1)
  have h := V.hop_mul_vert_eq_sum (j := 3) g31.1 hzb hy
  rw [hτE, smul_mul_assoc, V.proj_mul_vert _ _ 4 hy hub.1] at h
  have h' := congrArg (fun z => conj τ • (star (F.hop (.inl a) (.inr 2) 4) * z)) h
  simp only [mul_smul_comm, smul_smul, hτ, one_smul, Finset.mul_sum] at h'
  rw [h', Finset.sum_eq_zero, smul_zero]
  intro x _
  split_ifs with hx
  · obtain ⟨x, rfl⟩ : ∃ x', x = Sum.inl x' := by
      rcases x with x | y
      · exact ⟨x, rfl⟩
      · exact (Bool.false_ne_true hx.1).elim
    have hxa : x ≠ a := by
      rintro rfl
      rcases ha with rfl | rfl <;> exact absurd hx.1 (by decide)
    rw [mul_smul_comm, ← F.proj_mul_hop _ _ 4 hay (h4 a ha).1, star_mul,
      F.star_proj (h4 a ha).1, mul_assoc, ← mul_assoc (F.proj (.inl a) 4),
      proj_mul_vert_eq_zero V ha hxa hx.1 g31.1, zero_mul, mul_zero, smul_zero]
  · rw [mul_zero]

end FarTopology.Subfactor.FlipQuotient

end
