import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.AffineSquare
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.AffineTurn
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.FrameGeneration

/-!
# Uniqueness for the principal graphs of `ℤ/4 < AGL(1,5)`

In frames along the square the overlaps `tr (q i p j e 3 e 2 e 1)` of the projections at the depth
`3` are the conjugates of the corner, over `500`. So a standard λ-lattice satisfies the turn
condition, and two of them matched with the square are isomorphic.

## Main results

* `SmallIndexSubfactors.affine_turn`: the turn condition for the values of a frame.
* `SmallIndexSubfactors.affineGraded_isomorphic`: the uniqueness.
-/

open LambdaLattice
open scoped ComplexConjugate

noncomputable section

namespace SmallIndexSubfactors

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄}

/-- An even vertex of the graph. -/
abbrev affineEven (x : Fin 5) : affineGraded.topShape.V := Sum.inl x

/-- An odd vertex of the graph. -/
abbrev affineOdd (y : Fin 4) : affineGraded.topShape.V := Sum.inr y

/-- The middle vertex is joined to all odd vertices. -/
theorem affineAdj_one : ∀ y, affineAdj 1 y = true := by decide

/-- A branch starts at the depth `3`, above the middle vertex. -/
theorem affine_at_branch : ∀ j : Fin 3,
    affineGraded.topShape.At (affineOdd j.succ) 3 := by decide

/-- The reflections out of the vertices of the chain and of the three branches. -/
theorem affine_foldRatio :
    affineGraded.topShape.foldRatio √5 (affineOdd 0) (affineEven 0) = ((√5 : ℝ) : ℂ) ∧
    affineGraded.topShape.foldRatio √5 (affineOdd 0) (affineEven 1) = ((√5 / 2 : ℝ) : ℂ) ∧
    affineGraded.topShape.foldRatio √5 (affineEven 0) (affineOdd 0) = 1 ∧
    ∀ y, affineGraded.topShape.foldRatio √5 (affineEven 1) (affineOdd y) = 2 := by
  have h5 : √5 * √5 = (5 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have h0 : (√5 : ℝ) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, fun y => ?_⟩ <;>
    simp only [GradedShape.foldRatio, affineSquare,
      Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [div_one, h5]
  · rw [h5, Real.sqrt_div (by norm_num), show √(4 : ℝ) = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  · rw [mul_one, div_self h0, Real.sqrt_one, Complex.ofReal_one]
  · rw [mul_comm √5, mul_div_assoc, div_self h0, mul_one,
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    norm_num

section Row

variable {i : ℕ} (F : RowFrame L i affineGraded.topShape) (hm : L.modulus = √5)
include hm

/-- The first two levels of a row. -/
theorem affineRow_levels :
    F.proj (affineOdd 0) 1 = 1 ∧ F.proj (affineEven 0) 2 = L.e (i + 1) ∧
      L.e (i + 1) + F.proj (affineEven 1) 2 = 1 := by
  have hv : affineGraded.topShape.adj affineGraded.topShape.base (affineOdd 0) := by decide
  have hw : affineGraded.topShape.weight (affineOdd 0) = L.modulus := hm.symm
  have he : F.proj (affineEven 0) 2 = L.e (i + 1) := by
    change F.proj affineGraded.topShape.base (0 + 2) = _
    rw [F.proj_succ_succ _ 0 GradedShape.at_base, F.proj_base, one_mul, Nat.add_zero]
  refine ⟨F.proj_one_eq_one hv hw, he, ?_⟩
  have h := F.sum_proj_two hv hw
  rw [Fintype.sum_sum_type] at h
  simpa [GradedSquare.crossRel, affineSquare, affineAdj, Fin.sum_univ_five, he] using h

/-- A vertex at the depth `3` lies below the vertex at the depth `2`. -/
theorem affineRow_absorb (j : Fin 3) :
    F.proj (affineEven 1) 2 * F.proj (affineOdd j.succ) 3 = F.proj (affineOdd j.succ) 3 := by
  obtain ⟨h1, he, hs⟩ := affineRow_levels F hm
  have hjd : affineGraded.topShape.At (affineOdd j.succ) 3 := affine_at_branch j
  have h03 : affineGraded.topShape.At (affineOdd 0) 3 := by decide
  have h01 : affineGraded.topShape.At (affineOdd 0) 1 := by decide
  have hne : affineOdd j.succ ≠ affineOdd 0 := fun h => Fin.succ_ne_zero j (Sum.inr.inj h)
  have he2 : F.proj (affineOdd 0) 3 = L.e (i + 2) := by
    change F.proj (affineOdd 0) (1 + 2) = _
    rw [F.proj_succ_succ _ 1 h01, h1, one_mul, add_assoc]
  have hem : L.e (i + 1) ∈ L.alg i (i + 3) :=
    L.alg_mono _ _ _ _ (by omega) (by omega) (L.e_mem (i + 1) (by omega))
  have h : F.proj (affineOdd j.succ) 3 * L.e (i + 1) = 0 := by
    have hl : (L.modulus : ℂ)⁻¹ ^ 2 ≠ 0 := L.inv_modulus_sq_ne_zero
    have hz : F.proj (affineOdd j.succ) 3 * L.e (i + 1) * L.e (i + 2) = 0 := by
      rw [← he2]
      exact F.ortho _ _ 3 hne hjd h03 _ hem
    have := congrArg (· * L.e (i + 1)) hz
    simp only [zero_mul, mul_assoc] at this
    rw [show L.e (i + 1) * (L.e (i + 2) * L.e (i + 1)) =
      ((L.modulus : ℂ)⁻¹ ^ 2) • L.e (i + 1) by
        rw [← mul_assoc]; exact L.e_mul_e_succ_mul_e (i + 1) (by omega), mul_smul_comm,
      smul_eq_zero] at this
    exact this.resolve_left hl
  have h' : L.e (i + 1) * F.proj (affineOdd j.succ) 3 = 0 := by
    simpa [star_mul, F.star_proj hjd, (L.e_isStarProjection (i + 1)
      (by omega)).isSelfAdjoint.star_eq] using congrArg star h
  rw [eq_sub_of_add_eq' hs, sub_mul, one_mul, h', sub_zero]

/-- The three vertices at the depth `3` give a family of branches. -/
theorem affineRow_family :
    IsFifthFamily L (L.alg i (i + 3)) fun j => F.proj (affineOdd j.succ) 3 := by
  have hd : ∀ j : Fin 3, affineGraded.topShape.At (affineOdd j.succ) 3 := by decide
  refine ⟨fun j => F.proj_mem _ 3 (hd j), fun j => F.star_proj (hd j), fun a b => ?_, fun j => ?_⟩
  · split_ifs with hab
    · subst hab; exact F.proj_mul_proj (hd a)
    · simpa using F.ortho _ _ 3
        (fun h => hab (Fin.succ_injective _ (Sum.inr.inj h))) (hd a) (hd b) 1 (one_mem _)
  · rw [F.tr_proj _ 3 (hd j), hm,
      show affineGraded.topShape.weight (affineOdd j.succ) = √5 from rfl,
      show √5 / √5 ^ 3 = (1 / 5 : ℝ) by
        have h0 : (√5 : ℝ) ≠ 0 := by positivity
        field_simp
        rw [Real.sq_sqrt (by norm_num)]]
    norm_num

/-- The edges of a row up to the branches are the projections at their ends, up to phases. -/
theorem affineRow_edges :
    (∃ c : ℂ, star c * c = 1 ∧
      F.hop (affineOdd 0) (affineEven 0) 1 = c • L.e (i + 1)) ∧
    (∃ c : ℂ, star c * c = 1 ∧
      F.hop (affineOdd 0) (affineEven 1) 1 = c • F.proj (affineEven 1) 2) ∧
    ∀ j : Fin 3, ∃ c : ℂ, star c * c = 1 ∧
      F.hop (affineEven 1) (affineOdd j.succ) 2 = c • F.proj (affineOdd j.succ) 3 := by
  obtain ⟨h1, he, -⟩ := affineRow_levels F hm
  refine ⟨?_, F.exists_hop_eq_smul (by decide) (by decide) (by rw [h1, one_mul]), fun j => ?_⟩
  · obtain ⟨c, hc, h⟩ := F.exists_hop_eq_smul (a := affineOdd 0) (b := affineEven 0) (j := 1)
      (by decide) (by decide) (by rw [h1, one_mul])
    exact ⟨c, hc, by rw [h, he]⟩
  · exact F.exists_hop_eq_smul (by decide) (affineAdj_one j.succ) (affineRow_absorb F hm j)

end Row

/-- The paths of the row `0` from the first level to the middle vertex at the level four. -/
def affinePath (F : RowFrame L 0 affineGraded.topShape) (x : Fin 5) (y : Fin 4) : 𝔄 :=
  F.hop (affineOdd 0) (affineEven x) 1 *
    (F.hop (affineEven x) (affineOdd y) 2 * F.hop (affineOdd y) (affineEven 1) 3)

section Frames

variable (F : RowFrame L 0 affineGraded.topShape)

/-- The paths are orthonormal. -/
theorem star_affinePath_mul {x x' : Fin 5} {y y' : Fin 4}
    (hx : affineAdj x 0 = true) (hx' : affineAdj x' 0 = true) (hxy : affineAdj x y = true)
    (hxy' : affineAdj x' y' = true) :
    star (affinePath F x y) * affinePath F x' y' =
      if x = x' ∧ y = y' then F.proj (affineEven 1) 4 else 0 := by
  have ha : affineGraded.topShape.At (affineOdd 0) 1 := by decide
  have e1 : ∀ {x : Fin 5}, affineAdj x 0 = true →
      affineGraded.topShape.adj (affineOdd 0) (affineEven x) := fun h => h
  have e2 : ∀ {x : Fin 5} {y : Fin 4}, affineAdj x y = true →
      affineGraded.topShape.adj (affineEven x) (affineOdd y) := fun h => h
  have e3 : ∀ y : Fin 4, affineGraded.topShape.adj (affineOdd y) (affineEven 1) := by decide
  have hb : ∀ {x : Fin 5}, affineAdj x 0 = true → affineGraded.topShape.At (affineEven x) 2 :=
    fun h => ha.succ (e1 h)
  have hc : ∀ {x : Fin 5} {y : Fin 4}, affineAdj x 0 = true → affineAdj x y = true →
      affineGraded.topShape.At (affineOdd y) 3 := fun h h' => (hb h).succ (e2 h')
  rw [affinePath, affinePath, star_mul, mul_assoc,
    ← mul_assoc (star (F.hop (affineOdd 0) (affineEven x) 1))]
  rcases eq_or_ne x x' with rfl | hne
  · rw [F.star_hop_mul_hop _ _ 1 (e1 hx) ha, ← mul_assoc (F.proj (affineEven x) 2),
      F.proj_mul_hop _ _ 2 (e2 hxy') (hb hx), star_mul, mul_assoc,
      ← mul_assoc (star (F.hop (affineEven x) (affineOdd y) 2))]
    rcases eq_or_ne y y' with rfl | hne'
    · rw [F.star_hop_mul_hop _ _ 2 (e2 hxy) (hb hx), F.proj_mul_hop _ _ 3 (e3 y) (hc hx hxy),
        F.star_hop_mul_hop _ _ 3 (e3 y) (hc hx hxy), if_pos ⟨rfl, rfl⟩]
    · rw [F.star_hop_mul_hop_ne (e2 hxy) (e2 hxy') (fun h => hne' (Sum.inr.inj h)) (hb hx),
        zero_mul, mul_zero, if_neg fun h => hne' h.2]
  · rw [F.star_hop_mul_hop_ne (e1 hx) (e1 hx') (fun h => hne (Sum.inl.inj h)) ha, zero_mul,
      mul_zero, if_neg fun h => hne h.1]

/-- A branch times the descending word is a product of two paths. -/
theorem affineBranch_mul_word (hm : L.modulus = √5) (j : Fin 3) :
    F.proj (affineOdd j.succ) 3 * (L.e 3 * L.e 2 * L.e 1) =
      (10 : ℂ)⁻¹ • (affinePath F 1 j.succ * star (affinePath F 0 0)) := by
  obtain ⟨⟨c₀, hc₀, h₀⟩, ⟨c₁, hc₁, h₁⟩, hj⟩ := affineRow_edges F hm
  obtain ⟨cj, hcj, hhj⟩ := hj j
  obtain ⟨f₀, f₁, -, f₂⟩ := affine_foldRatio
  have hab := affineRow_absorb F hm j
  rw [show (0 + 1 : ℕ) = 1 from rfl] at h₀
  set p2 := F.proj (affineEven 1) 2 with hp2
  set pj := F.proj (affineOdd j.succ) 3 with hpj
  have hj3 : affineGraded.topShape.At (affineOdd j.succ) 3 := affine_at_branch j
  have h12 : affineGraded.topShape.At (affineEven 1) 2 := by decide
  have hs : ∀ n, 1 ≤ n → star (L.e n) = L.e n := fun n hn =>
    (L.e_isStarProjection n hn).isSelfAdjoint.star_eq
  have hp : ∀ n, 1 ≤ n → L.e n * L.e n = L.e n := fun n hn =>
    (L.e_isStarProjection n hn).isIdempotentElem.eq
  have hp2s : star p2 = p2 := F.star_proj h12
  have hpjs : star pj = pj := F.star_proj hj3
  have hcomm : L.e 3 * p2 = p2 * L.e 3 := L.e_mul_comm_of_mem le_rfl (F.proj_mem _ 2 h12)
  have hba : pj * p2 = pj := by simpa [star_mul, hp2s, hpjs] using congrArg star hab
  have d0 : F.hop (affineEven 0) (affineOdd 0) 2 = ((√5 : ℝ) * star c₀ : ℂ) • (L.e 1 * L.e 2) := by
    rw [F.hop_down (affineOdd 0) (affineEven 0) 1 (by decide) (by decide), hm, f₀, h₀, star_smul,
      hs 1 le_rfl, smul_mul_assoc, smul_smul]
  have d1 : F.hop (affineEven 1) (affineOdd 0) 2 =
      ((√5 / 2 : ℝ) * star c₁ : ℂ) • (p2 * L.e 2) := by
    rw [F.hop_down (affineOdd 0) (affineEven 1) 1 (by decide) (by decide), hm, f₁, h₁, star_smul,
      hp2s, smul_mul_assoc, smul_smul]
  have d2 : F.hop (affineOdd 0) (affineEven 1) 3 =
      ((√5 : ℝ) * c₁ : ℂ) • (L.e 2 * p2 * L.e 3) := by
    rw [F.hop_down (affineEven 1) (affineOdd 0) 2 (by decide) (by decide), hm, f₂, d1, star_smul,
      star_mul p2, hs 2 one_le_two, hp2s, smul_mul_assoc, smul_smul]
    congr 1
    simp only [star_mul', RCLike.star_def, Complex.conj_ofReal]
    simp only [Complex.conj_conj]
    push_cast
    ring
  have d3 : F.hop (affineOdd j.succ) (affineEven 1) 3 = (2 * star cj : ℂ) • (pj * L.e 3) := by
    rw [F.hop_down (affineEven 1) (affineOdd j.succ) 2 (affineAdj_one j.succ) h12, hm, f₂, hhj,
      star_smul, hpjs, smul_mul_assoc, smul_smul]
  have hP0 : affinePath F 0 0 = (5 * c₁) • (L.e 1 * L.e 2 * p2 * L.e 3) := by
    rw [affinePath, h₀, d0, d2]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    · have h5 : ((√5 : ℝ) : ℂ) * ((√5 : ℝ) : ℂ) = 5 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      linear_combination (c₁ * (star c₀ * c₀)) * h5 + 5 * c₁ * hc₀
    · simp only [← mul_assoc, hp 1 le_rfl]
      rw [mul_assoc (L.e 1) (L.e 2) (L.e 2), hp 2 one_le_two]
  have hPj : affinePath F 1 j.succ = (2 * c₁) • (pj * L.e 3) := by
    rw [affinePath, h₁, hhj, d3]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    · linear_combination 2 * c₁ * hcj
    · rw [← mul_assoc pj, F.proj_mul_proj hj3, ← mul_assoc, hab]
  rw [hP0, hPj, star_smul, smul_mul_smul_comm, smul_smul,
    show (10 : ℂ)⁻¹ * (2 * c₁ * star (5 * c₁)) = 1 by
      rw [star_mul', star_ofNat]; linear_combination hc₁, one_smul]
  simp only [star_mul, hs 1 le_rfl, hs 2 one_le_two, hs 3 (by omega : 1 ≤ 3), hp2s]
  rw [
    show pj * L.e 3 * (L.e 3 * (p2 * (L.e 2 * L.e 1))) =
      pj * (L.e 3 * L.e 3 * p2) * (L.e 2 * L.e 1) by simp only [mul_assoc],
    hp 3 (by omega), hcomm, ← mul_assoc pj p2, hba]
  simp only [mul_assoc]

variable {E : RowFrame L 1 affineGraded.bottomShape} (V : VertFrame F E affineGraded.sideShape)

/-- The cell of a square with an even vertex in the row `0`, from the values. -/
theorem affine_cell_flipped (hm : L.modulus = √5) {x : Fin 5} {y : Fin 4}
    (hx : affineAdj x 0 = true) (hxy : affineAdj x y = true) :
    V.cellAt (affineEven x) (affineOdd y) (Sum.inr 0) (Sum.inl 1) 1 =
      affineGraded.topShape.foldRatio √5 (affineEven x) (affineOdd y) * (2 / (√5 : ℝ) : ℂ) *
        conj (affineGraded.values V x 1 0 y) := by
  have hcell : affineSquare.IsCell x 1 0 y := by
    change (affineAdj x 0 && affineAdj 1 0 && affineAdj x y && affineAdj 1 y) = true
    rw [hx, hxy, affineAdj_one y]; rfl
  have hs := (affineGraded.isSquare_iff).2 hcell
  rw [V.cellAt_eq_cell hs.flip (by decide), affineGraded.values_eq V hcell]
  have hb : affineGraded.bottomShape.foldRatio L.modulus (Sum.inr 0) (Sum.inl 1) =
      ((√5 / 2 : ℝ) : ℂ) := by
    rw [hm]; exact affine_foldRatio.2.1
  have h0 : ((√5 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have hne := GradedShape.foldRatio_ne_zero (G := affineGraded.topShape) L.modulus_pos
    (affineEven x) (affineOdd y)
  rw [hb, map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_conj]
  rw [hm] at hne ⊢
  rw [show conj (affineGraded.topShape.foldRatio √5 (Sum.inl x) (Sum.inr y)) =
    affineGraded.topShape.foldRatio √5 (Sum.inl x) (Sum.inr y) from
      GradedShape.star_foldRatio _ _ _]
  push_cast
  field_simp

/-- The third edge of the row `1` moved to the row `0`. -/
theorem affine_hop_two_mul_vert (i : Fin 3) :
    E.hop (Sum.inl 1) (Sum.inr i.succ) 2 * V.vert (affineEven 1) (Sum.inr i.succ) 3 =
      ∑ y, affineGraded.values V 1 1 i.succ y •
        (V.vert (affineOdd y) (Sum.inl 1) 2 * F.hop (affineOdd y) (affineEven 1) 3) := by
  rw [V.hop_mul_vert_eq_sum (b := affineEven 1) (c := Sum.inl 1) (d := Sum.inr i.succ) (j := 2)
    (by decide) (affineAdj_one i.succ) (affineAdj_one i.succ), Fintype.sum_sum_type]
  rw [Finset.sum_eq_zero fun a _ => if_neg fun h => Bool.false_ne_true h.1, zero_add]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [if_pos ⟨affineAdj_one y, affineAdj_one y⟩]
  congr 1
  refine V.cellAt_eq_cell ?_ (by decide)
  exact (affineGraded.isSquare_iff).2 (show affineSquare.IsCell 1 1 i.succ y by
    change (affineAdj 1 i.succ && affineAdj 1 i.succ && affineAdj 1 y && affineAdj 1 y) = true
    rw [affineAdj_one, affineAdj_one]; rfl)

/-- The second edge of the row `1` moved to the row `0`. -/
theorem affine_hop_one_mul_vert (hm : L.modulus = √5) (y : Fin 4) :
    E.hop (Sum.inr 0) (Sum.inl 1) 1 * V.vert (affineOdd y) (Sum.inl 1) 2 =
      ∑ x, (if affineAdj x 0 = true ∧ affineAdj x y = true then
        (affineGraded.topShape.foldRatio √5 (affineEven x) (affineOdd y) * (2 / (√5 : ℝ) : ℂ) *
          conj (affineGraded.values V x 1 0 y)) •
          (V.vert (affineEven x) (Sum.inr 0) 1 * F.hop (affineEven x) (affineOdd y) 2)
        else 0) := by
  rw [V.hop_mul_vert_eq_sum (b := affineOdd y) (c := Sum.inr 0) (d := Sum.inl 1) (j := 1)
    (by decide) (by decide) (affineAdj_one y), Fintype.sum_sum_type]
  conv_lhs => rw [add_comm, Finset.sum_eq_zero fun a _ => if_neg fun h => Bool.false_ne_true h.1,
    zero_add]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : affineAdj x 0 = true ∧ affineAdj x y = true
  · rw [if_pos h, if_pos (show affineGraded.sideShape.vadj (Sum.inl x) (Sum.inr 0) ∧
      affineGraded.topShape.adj (Sum.inl x) (affineOdd y) from h),
      affine_cell_flipped F V hm h.1 h.2]
  · rw [if_neg h]
    exact if_neg h

/-- The first edge of the row `1` moved to the row `0`. -/
theorem affine_hop_zero_mul_vert {s : ℂ} (hs : V.vert (affineOdd 0) (Sum.inl 0) 0 = s • 1)
    {x : Fin 5} (hx : affineAdj x 0 = true) :
    E.hop (Sum.inl 0) (Sum.inr 0) 0 * V.vert (affineEven x) (Sum.inr 0) 1 =
      (affineGraded.values V x 0 0 0 * s) • F.hop (affineOdd 0) (affineEven x) 1 := by
  rw [V.hop_mul_vert_eq_sum (b := affineEven x) (c := Sum.inl 0) (d := Sum.inr 0) (j := 0)
    (by decide) (by decide) hx, Fintype.sum_sum_type]
  rw [Finset.sum_eq_zero fun a _ => if_neg fun h => Bool.false_ne_true h.1, zero_add,
    Finset.sum_eq_single 0 (fun y _ hy => if_neg fun h => hy (by
      exact (show ∀ y, affineAdj 0 y = true → y = 0 by decide) y h.1)) (by simp),
    if_pos ⟨by decide, hx⟩, hs, smul_mul_assoc, one_mul, smul_smul,
    V.cellAt_eq_cell ((affineGraded.isSquare_iff).2
      (show affineSquare.IsCell x 0 0 0 by
        change (affineAdj x 0 && affineAdj 0 0 && affineAdj x 0 && affineAdj 0 0) = true
        rw [hx]; rfl)) (by decide)]
  rfl

/-- The projection of a branch of the row `1` at the middle vertex, in the paths of the row `0`. -/
theorem exists_affine_expansion (hm : L.modulus = √5) (i : Fin 3) :
    ∃ t : ℂ, star t * t = 1 ∧
      ∀ x y, affineAdj x 0 = true → affineAdj x y = true →
        star (affinePath F x y) * V.vert (affineEven 1) (Sum.inr i.succ) 3 =
          (t * (affineGraded.values V 1 1 i.succ y *
            (affineGraded.topShape.foldRatio √5 (affineEven x) (affineOdd y) *
              (2 / (√5 : ℝ) : ℂ) * conj (affineGraded.values V x 1 0 y)) *
            affineGraded.values V x 0 0 0)) • F.proj (affineEven 1) 4 := by
  have hE := affineRow_edges (i := 1) E hm
  obtain ⟨-, ⟨c₁, hc₁, h₁⟩, hj⟩ := hE
  obtain ⟨c₂, hc₂, h₂⟩ := hj i
  obtain ⟨c₀, hc₀, h₀⟩ := RowFrame.exists_hop_eq_smul E (a := Sum.inl 0) (b := Sum.inr 0) (j := 0)
    (by decide) (by decide)
    (by rw [show E.proj (Sum.inl 0) 0 = 1 from E.proj_base, one_mul])
  obtain ⟨hone, -, -⟩ := affineRow_levels (i := 1) E hm
  have hone' : E.proj (Sum.inr 0) (0 + 1) = 1 := hone
  rw [hone'] at h₀
  have habs := affineRow_absorb (i := 1) E hm i
  have hi3 : affineGraded.bottomShape.At (Sum.inr i.succ) 3 := affine_at_branch i
  have hvi : affineGraded.sideShape.vadj (affineEven 1) (Sum.inr i.succ) :=
    affineAdj_one i.succ
  set v := V.vert (affineEven 1) (Sum.inr i.succ) 3 with hv
  obtain ⟨s, hs⟩ : ∃ s : ℂ, V.vert (affineOdd 0) (Sum.inl 0) 0 = s • 1 := by
    have hb := F.alg_one_eq_bot (v := affineOdd 0) (by decide) hm.symm
    have hmem := V.vert_mem (affineOdd 0) (Sum.inl 0) 0 (by decide) (by decide)
    rw [Nat.zero_add] at hmem
    rw [hb, StarSubalgebra.mem_bot] at hmem
    obtain ⟨s, hs⟩ := hmem
    exact ⟨s, by rw [← hs, Algebra.algebraMap_eq_smul_one]⟩
  have hs1 : star s * s = 1 := by
    have h := V.star_vert_mul_vert (affineOdd 0) (Sum.inl 0) 0 (by decide) (by decide)
    rw [hs, star_smul, star_one, smul_mul_smul_comm, one_mul,
      (affineRow_levels F hm).1] at h
    have h' := congrArg L.tr h
    rwa [map_smul, L.tr_one, smul_eq_mul, mul_one] at h'
  have key : (c₀ * c₁ * c₂) • v =
      E.hop (Sum.inl 0) (Sum.inr 0) 0 * (E.hop (Sum.inr 0) (Sum.inl 1) 1 *
        (E.hop (Sum.inl 1) (Sum.inr i.succ) 2 * v)) := by
    rw [h₀, h₁, h₂]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, ← mul_assoc]
    rw [habs, V.proj_mul_vert _ _ 3 hvi hi3]
    congr 1
    ring
  refine ⟨star (c₀ * c₁ * c₂) * s, ?_, fun x y hx hxy => ?_⟩
  · rw [star_mul', star_star, star_mul', star_mul']
    linear_combination (star s * s) * (star c₁ * c₁ * (star c₂ * c₂)) * hc₀ +
      (star s * s) * (star c₂ * c₂) * hc₁ + (star s * s) * hc₂ + hs1
  · have hexp : (c₀ * c₁ * c₂) • v = ∑ y, ∑ x, (if affineAdj x 0 = true ∧ affineAdj x y = true then
        (affineGraded.values V 1 1 i.succ y *
          (affineGraded.topShape.foldRatio √5 (affineEven x) (affineOdd y) *
            (2 / (√5 : ℝ) : ℂ) * conj (affineGraded.values V x 1 0 y)) *
          (affineGraded.values V x 0 0 0 * s)) • affinePath F x y else 0) := by
      rw [key, affine_hop_two_mul_vert F V i, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [mul_smul_comm, mul_smul_comm, ← mul_assoc (E.hop (Sum.inr 0) (Sum.inl 1) 1),
        affine_hop_one_mul_vert F V hm,
        Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with h
      · rw [smul_mul_assoc, mul_smul_comm, ← mul_assoc, ← mul_assoc,
          affine_hop_zero_mul_vert F V hs h.1, smul_mul_assoc, smul_mul_assoc, smul_smul, smul_smul,
          mul_assoc (F.hop (affineOdd 0) (affineEven x) 1)]
        rfl
      · rw [zero_mul, mul_zero, smul_zero]
    have hu : star (c₀ * c₁ * c₂) * (c₀ * c₁ * c₂) = 1 := by
      rw [star_mul', star_mul']
      linear_combination (star c₁ * c₁ * (star c₂ * c₂)) * hc₀ + (star c₂ * c₂) * hc₁ + hc₂
    conv_lhs => rw [← one_smul ℂ v, ← hu, ← smul_smul, hexp, mul_smul_comm]
    simp only [Finset.mul_sum, mul_ite, mul_zero, mul_smul_comm]
    rw [Finset.sum_eq_single y, Finset.sum_eq_single x]
    · rw [if_pos ⟨hx, hxy⟩, star_affinePath_mul F hx hx hxy hxy, if_pos ⟨rfl, rfl⟩, smul_smul]
      congr 1
      ring
    · intro x' _ hne
      split_ifs with h
      · rw [star_affinePath_mul F hx h.1 hxy h.2, if_neg fun e => hne e.1.symm, smul_zero]
      · rfl
    · simp
    · intro y' _ hne
      refine Finset.sum_eq_zero fun x' _ => ?_
      split_ifs with h
      · rw [star_affinePath_mul F hx h.1 hxy h.2, if_neg fun e => hne e.2.symm, smul_zero]
      · rfl
    · simp

/-- **The overlaps of the branches of the two rows are the corner.** -/
theorem affine_tr_overlap (hm : L.modulus = √5) (i j : Fin 3) :
    L.tr (E.proj (Sum.inr i.succ) 3 *
        (F.proj (affineOdd j.succ) 3 * (L.e 3 * L.e 2 * L.e 1))) =
      conj (affineCorner (affineGraded.values V) i j) / 500 := by
  obtain ⟨t, ht, hexp⟩ := exists_affine_expansion F V hm i
  have hi3 : affineGraded.bottomShape.At (Sum.inr i.succ) 3 := affine_at_branch i
  have h4 : affineGraded.topShape.At (affineEven 1) 4 := by decide
  have hsum := V.sum_vert (Sum.inr i.succ) 3 hi3
  rw [affineBranch_mul_word F hm, mul_smul_comm, map_smul, ← mul_assoc, L.tr_mul_comm,
    ← hsum, Finset.sum_mul, Finset.mul_sum, map_sum]
  have hP : ∀ x y, affineAdj x 0 = true → affineAdj x y = true →
      affinePath F x y * F.proj (affineEven 1) 4 = affinePath F x y ∧
        affinePath F x y ∈ L.alg 0 (0 + 4) := fun x y hx hxy => by
    have e1 : affineGraded.topShape.adj (affineOdd 0) (affineEven x) := hx
    have e2 : affineGraded.topShape.adj (affineEven x) (affineOdd y) := hxy
    have e3 : affineGraded.topShape.adj (affineOdd y) (affineEven 1) := affineAdj_one y
    have a1 : affineGraded.topShape.At (affineOdd 0) 1 := by decide
    refine ⟨?_, mul_mem (mem_row_of_le (by omega) (F.hop_mem _ _ 1 e1 a1))
      (mul_mem (mem_row_of_le (by omega) (F.hop_mem _ _ 2 e2 (a1.succ e1)))
        (F.hop_mem _ _ 3 e3 ((a1.succ e1).succ e2)))⟩
    rw [affinePath, mul_assoc, mul_assoc, F.hop_mul_proj e3 ((a1.succ e1).succ e2)]
  obtain ⟨hj1, hjm⟩ := hP 1 j.succ (by decide) (affineAdj_one _)
  rw [Finset.sum_eq_single (affineEven 1)]
  · rw [if_pos (show affineGraded.sideShape.vadj (affineEven 1) (Sum.inr i.succ) by
      exact affineAdj_one i.succ)]
    have e0 := hexp 0 0 (by decide) (by decide)
    have ej := congrArg star (hexp 1 j.succ (by decide) (affineAdj_one _))
    rw [star_mul, star_star, star_smul, F.star_proj h4] at ej
    rw [show star (affinePath F 0 0) * ((V.vert (affineEven 1) (Sum.inr i.succ) 3 *
        star (V.vert (affineEven 1) (Sum.inr i.succ) 3)) * affinePath F 1 j.succ) =
      (star (affinePath F 0 0) * V.vert (affineEven 1) (Sum.inr i.succ) 3) *
        (star (V.vert (affineEven 1) (Sum.inr i.succ) 3) * affinePath F 1 j.succ) by
        simp only [mul_assoc], e0, ej, smul_mul_smul_comm, F.proj_mul_proj h4, map_smul,
      F.tr_proj _ 4 h4, hm, show affineGraded.topShape.weight (affineEven 1) = 4 from rfl,
      affine_foldRatio.2.2.1, affine_foldRatio.2.2.2]
    have h4' : (4 / √5 ^ 4 : ℝ) = 4 / 25 := by
      rw [show √5 ^ 4 = (√5 ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]; norm_num
    have h5 : ((2 : ℂ) / ((√5 : ℝ) : ℂ)) * ((2 : ℂ) / ((√5 : ℝ) : ℂ)) = 4 / 5 := by
      rw [div_mul_div_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [h4']
    simp only [affineCorner, RCLike.star_def, map_mul, map_div₀, map_ofNat, Complex.conj_ofReal,
      Complex.conj_conj, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_ofNat] at ht ⊢
    set a := affineGraded.values V 1 1 i.succ 0
    set b := conj (affineGraded.values V 1 1 i.succ j.succ)
    set c := affineGraded.values V 1 1 0 j.succ
    linear_combination
      (10 : ℂ)⁻¹ * (4 / 25) * (a * conj (affineGraded.values V 0 1 0 0) *
        affineGraded.values V 0 0 0 0 * b * c * conj (affineGraded.values V 1 0 0 0)) *
        (2 * (2 / ((√5 : ℝ) : ℂ)) * (2 / ((√5 : ℝ) : ℂ))) * ht +
      (10 : ℂ)⁻¹ * (4 / 25) * 2 * (a * conj (affineGraded.values V 0 1 0 0) *
        affineGraded.values V 0 0 0 0 * b * c * conj (affineGraded.values V 1 0 0 0)) * h5
  · intro a _ hne
    split_ifs with hva
    · have hz : star (V.vert a (Sum.inr i.succ) 3) * affinePath F 1 j.succ = 0 := by
        refine F.eq_zero_of_ne hne (affineGraded.sideShape.at_succ hva hi3) h4
          (mul_mem (star_mem (V.vert_mem a _ 3 hva hi3)) hjm) ?_ ?_
        · rw [← mul_assoc, V.proj_mul_star_vert hva hi3]
        · rw [mul_assoc, hj1]
      rw [mul_assoc (V.vert a (Sum.inr i.succ) 3), hz, mul_zero, mul_zero, map_zero]
    · rw [zero_mul, mul_zero, map_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- **The turn condition for the values of a frame of a standard lattice.** -/
theorem affine_turn (hst : L.IsStandard) (hm : L.modulus = √5) (i : Fin 3) :
    ∃ n : ℤ, 3 * ∑ a, ∑ b, affineCorner (affineGraded.values V) i a *
      affineCorner (affineGraded.values V) b a * affineCorner (affineGraded.values V) b i =
        1 + 64 * (n : ℂ) :=
  AffineTurnData.turn (L := L) (p := fun j => F.proj (affineOdd j.succ) 3)
    (q := fun j => E.proj (Sum.inr j.succ) 3)
    { standard := hst
      modulus_sq := by rw [hm, Real.sq_sqrt (by norm_num)]
      left := by simpa only [Nat.zero_add] using affineRow_family F hm
      right := affineRow_family (i := 1) E hm
      shape := isAffineShape_affineCorner (affineGraded.isBiunitary_values V)
      tr_overlap := affine_tr_overlap F V hm } i

end Frames

/-- A lattice matched with the square has modulus `√5`. -/
theorem affine_modulus_eq {p : affineGraded.topShape.V → 𝔄}
    (h : IsRowShape L 0 affineGraded.topShape p) : L.modulus = √5 := by
  have h' := h.sum_weight (affineEven 0)
  rw [Fintype.sum_sum_type] at h'
  simpa [GradedSquare.crossRel, affineSquare, affineAdj, Fin.sum_univ_four] using h'.symm

/-- **Uniqueness for `ℤ/4 < AGL(1,5)`.** Two standard λ-lattices whose graphs are matched with the
square are isomorphic. -/
theorem affineGraded_isomorphic {𝔅 : Type*} [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
    {L' : LambdaLattice 𝔅} (hst : L.IsStandard) (hst' : L'.IsStandard)
    {f : affineGraded.topShape.V ≃ L.PrincipalVertex}
    {g : affineGraded.bottomShape.V ≃ L.dual.PrincipalVertex}
    {f' : affineGraded.topShape.V ≃ L'.PrincipalVertex}
    {g' : affineGraded.bottomShape.V ≃ L'.dual.PrincipalVertex}
    (h : IsShapeMatching L affineGraded.topShape affineGraded.bottomShape affineGraded.sideShape
      f g)
    (h' : IsShapeMatching L' affineGraded.topShape affineGraded.bottomShape affineGraded.sideShape
      f' g') : L.Isomorphic L' := by
  have hm := affine_modulus_eq (isRowShape_zero f h.depth_left h.adj_left h.wt_left)
  have hm' := affine_modulus_eq (isRowShape_zero f' h'.depth_left h'.adj_left h'.wt_left)
  obtain ⟨F, E, -, -, ⟨V⟩⟩ := h.exists_frames
  obtain ⟨F', E', -, -, ⟨V'⟩⟩ := h'.exists_frames
  obtain ⟨σ, hσ⟩ := affineGraded_rigid_of_turn (affineGraded.isBiunitary_values V)
    (affineGraded.isBiunitary_values V') (affine_turn F V hst hm) (affine_turn F' V' hst' hm')
  exact affineGraded.isomorphic_of_gaugeEq (hm.trans hm'.symm) (by decide) V V' σ hσ

end SmallIndexSubfactors

end
