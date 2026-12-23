import Canon.Lemmas.SmallIndexSubfactors.Obstructions.SelfPairedSpoke.Rotation
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.GHJPairings

/-!
# The pair of graphs `3311` determines the lattice up to two classes

Four clicks at the branch are the rotation, which fixes the long branch and permutes the short
ones, so two turns of their difference through the corner of the cells vanish at the long branch.
Hence of three standard λ-lattices matched with the square of `3311` two are isomorphic.

## Main results

* `SmallIndexSubfactors.ghjTwoTurns_corner_values`: the equation for the cells of a standard
  lattice.
* `SmallIndexSubfactors.ghj_isomorphic_of_three`.
-/

open scoped ComplexConjugate

noncomputable section

namespace SmallIndexSubfactors

open LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- A combination of orthogonal elements pairs with one of them by its coefficient. -/
private theorem tr_sum_smul {μ : Fin 3 → ℂ} {R : Fin 3 → 𝔄}
    (hR : ∀ i j, L.tr (R i * R j) = if i = j then μ i else 0) (c : Fin 3 → ℂ) (j : Fin 3) :
    L.tr ((∑ i, c i • R i) * R j) = c j * μ j := by
  simp [Finset.sum_mul, hR]

/-- Four clicks read through a matrix are two turns. -/
private theorem clicks_eq_turns {P Q : Fin 3 → 𝔄} {F G : 𝔄 →ₗ[ℂ] 𝔄} {m K : ℂ}
    {w : Fin 3 → ℂ} {M : Fin 3 → Fin 3 → ℂ} (hm : m ≠ 0) (hw : ∀ i, w i ≠ 0)
    (hP : ∀ i j, L.tr (P i * P j) = if i = j then m * w i else 0)
    (hQ : ∀ i j, L.tr (Q i * Q j) = if i = j then m * w i else 0)
    (hF : ∀ c : Fin 3 → ℂ, ∑ i, w i * c i = 0 →
      ∃ r : Fin 3 → ℂ, ∑ i, w i * r i = 0 ∧ F (∑ j, c j • Q j) = ∑ i, r i • P i)
    (hG : ∀ c : Fin 3 → ℂ, ∑ i, w i * c i = 0 →
      ∃ r : Fin 3 → ℂ, ∑ i, w i * r i = 0 ∧ G (∑ i, c i • P i) = ∑ j, r j • Q j)
    (hFM : ∀ a b, L.tr (F (Q b) * P a) = K * (w a * w b * M a b))
    (hGM : ∀ a b, L.tr (G (P a) * Q b) = K * (w a * w b * M a b))
    (c : Fin 3 → ℂ) (hc : ∑ i, w i * c i = 0) :
    L.tr (F (G (F (G (∑ i, c i • P i)))) * P 0) =
      (K / m) ^ 4 * ghjTurn w M (ghjTurn w M c) 0 * (m * w 0) := by
  have turn : ∀ c : Fin 3 → ℂ, ∑ i, w i * c i = 0 →
      F (G (∑ i, c i • P i)) = ∑ i, ((K / m) ^ 2 * ghjTurn w M c i) • P i ∧
        ∑ i, w i * ((K / m) ^ 2 * ghjTurn w M c i) = 0 := by
    intro c hc
    obtain ⟨y, hy, hGy⟩ := hG c hc
    obtain ⟨r, hr, hFr⟩ := hF y hy
    have ey : ∀ b, y b = (K / m) * ∑ a, w a * M a b * c a := by
      intro b
      have h1 := tr_sum_smul hQ y b
      rw [← hGy, map_sum, Finset.sum_mul, map_sum] at h1
      simp only [map_smul, smul_mul_assoc, smul_eq_mul, hGM] at h1
      refine mul_right_cancel₀ (mul_ne_zero hm (hw b)) (h1.symm.trans ?_)
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      field_simp
    have er : ∀ a, r a = (K / m) ^ 2 * ghjTurn w M c a := by
      intro a
      have h1 := tr_sum_smul hP r a
      rw [← hFr, map_sum, Finset.sum_mul, map_sum] at h1
      simp only [map_smul, smul_mul_assoc, smul_eq_mul, hFM, ey] at h1
      refine mul_right_cancel₀ (mul_ne_zero hm (hw a)) (h1.symm.trans ?_)
      simp only [ghjTurn, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a' _ => ?_
      field_simp
    have hrr : r = fun i => (K / m) ^ 2 * ghjTurn w M c i := funext er
    subst hrr
    exact ⟨by rw [hGy, hFr], hr⟩
  obtain ⟨h1, h1'⟩ := turn c hc
  obtain ⟨h2, -⟩ := turn _ h1'
  rw [h1, h2, tr_sum_smul hP]
  simp only [ghjTurn, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun a' _ => ?_
  ring

/-- The conjugate of two turns is two turns through the conjugate matrix, the weights being
real. -/
private theorem conj_ghjTwoTurns (M : Fin 3 → Fin 3 → ℂ) :
    conj (ghjTwoTurns ghjBranchWeight M) =
      ghjTwoTurns ghjBranchWeight fun a b => conj (M a b) := by
  have hw : ∀ i, conj (ghjBranchWeight i) = ghjBranchWeight i := fun i => by
    fin_cases i <;> exact Complex.conj_ofReal _
  have hx : ∀ i, conj ((![0, 1, -1] : Fin 3 → ℂ) i) = (![0, 1, -1] : Fin 3 → ℂ) i := fun i => by
    fin_cases i <;> simp
  simp only [ghjTwoTurns, ghjTurn, map_sum, map_mul, hw, hx]

variable {f : ghjGraded.topShape.V ≃ L.PrincipalVertex}
  {g : ghjGraded.bottomShape.V ≃ L.dual.PrincipalVertex}
  {F : RowFrame L 0 ghjGraded.topShape} {E : RowFrame L 1 ghjGraded.bottomShape}

/-- **The cells of a standard λ-lattice satisfy the equation of two turns.** -/
theorem ghjTwoTurns_corner_values (hst : L.IsStandard)
    (h : IsShapeMatching L ghjGraded.topShape ghjGraded.bottomShape ghjGraded.sideShape f g)
    (hF : ∀ a, F.proj a (ghjGraded.topShape.depth a) = (f a).2.out.1)
    (hE : ∀ c, E.proj c (ghjGraded.bottomShape.depth c) =
      (((g c).2.out.1 : L.dualCarrier) : 𝔄))
    (V : VertFrame F E ghjGraded.sideShape) :
    ghjTwoTurns ghjBranchWeight (ghjCorner (ghjGraded.values V)) = 0 := by
  have hc₁ := isChainOf_ghj h
  have hc₂ := isChainOf_ghj_dual h
  have hP := isBranchFamily_ghj h hF
  have hQ := isBranchFamily_ghj_dual h hE
  obtain ⟨K, hK⟩ := exists_tr_asc_eq_corner h hF hE V
  set P : Fin 3 → 𝔄 := fun a => F.proj (.inl (ghjBranch a)) 4 with hPdef
  set Q : Fin 3 → 𝔄 := fun b => E.proj (.inl (ghjBranch b)) 4 with hQdef
  have hd : L.modulus ≠ 0 := L.modulus_pos.ne'
  set m : ℂ := ((L.modulus : ℂ) ^ 4)⁻¹ with hm
  have hm0 : m ≠ 0 := inv_ne_zero (pow_ne_zero 4 (Complex.ofReal_ne_zero.2 hd))
  have hw0 : ∀ i, ghjBranchWeight i ≠ 0 := fun i => by
    have := four_lt_ghjD
    fin_cases i <;> simp only [ghjBranchWeight] <;>
      exact Complex.ofReal_ne_zero.2 (by linarith)
  have trP : ∀ i, L.tr (P i) = m * ghjBranchWeight i := fun i => by
    rw [hPdef, F.tr_proj _ 4 (by revert i; decide), hm]
    fin_cases i <;> simp [ghjBranchWeight, ghjBranch] <;> ring
  have trQ : ∀ i, L.tr (Q i) = m * ghjBranchWeight i := fun i => by
    rw [hQdef, E.tr_proj _ 4 (by revert i; decide), hm]
    fin_cases i <;> simp [ghjBranchWeight, ghjBranch] <;> ring
  have orthP : ∀ i j, L.tr (P i * P j) = if i = j then m * ghjBranchWeight i else 0 := fun i j => by
    split_ifs with hij
    · rw [← hij, (hP.minimal i).2.1.isIdempotentElem.eq, trP]
    · rw [hP.orth i j hij, map_zero]
  have orthQ : ∀ i j, L.tr (Q i * Q j) = if i = j then m * ghjBranchWeight i else 0 := fun i j => by
    split_ifs with hij
    · rw [← hij, (hQ.minimal i).2.1.isIdempotentElem.eq, trQ]
    · rw [hQ.orth i j hij, map_zero]
  -- the two clicks of combinations of trace zero
  have hFl : ∀ c : Fin 3 → ℂ, ∑ i, ghjBranchWeight i * c i = 0 →
      ∃ r : Fin 3 → ℂ, ∑ i, ghjBranchWeight i * r i = 0 ∧
        click L 0 4 (∑ j, c j • Q j) = ∑ i, r i • P i := by
    intro c hc
    obtain ⟨r, hr, hr'⟩ := exists_click_eq_sum hc₁ (fun i => (hP.minimal i).2.1) hP.absorb
      hP.one_sub_sum_mem (y := ∑ j, c j • Q j)
      (sum_mem fun j _ => (L.alg 1 5).smul_mem (hQ.minimal j).1 (c j))
      (fun k h2 h4 => by
        rw [Finset.mul_sum, Finset.sum_eq_zero]
        intro j _
        rw [mul_smul_comm, hQ.ideal_mul j _ (e_mem_dualIdeal h2 h4), smul_zero])
      (by
        rw [map_sum]
        simp only [map_smul, smul_eq_mul, trQ]
        calc ∑ j, c j * (m * ghjBranchWeight j) = m * ∑ j, ghjBranchWeight j * c j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
          _ = 0 := by rw [hc, mul_zero])
    refine ⟨r, mul_left_cancel₀ hm0 ?_, hr'⟩
    rw [mul_zero, Finset.mul_sum, ← hr]
    exact Finset.sum_congr rfl fun i _ => by rw [trP]; ring
  let G : 𝔄 →ₗ[ℂ] 𝔄 := (click L 1 4).comp L.shiftHom.toAlgHom.toLinearMap
  have hGl : ∀ c : Fin 3 → ℂ, ∑ i, ghjBranchWeight i * c i = 0 →
      ∃ r : Fin 3 → ℂ, ∑ i, ghjBranchWeight i * r i = 0 ∧
        G (∑ i, c i • P i) = ∑ j, r j • Q j := by
    intro c hc
    obtain ⟨r, hr, hr'⟩ := exists_click_shift_eq_sum hc₂ (fun i => (hQ.minimal i).2.1) hQ.absorb
      hQ.one_sub_sum_mem (a := ∑ i, c i • P i)
      (sum_mem fun j _ => (L.alg 0 4).smul_mem (hP.minimal j).1 (c j))
      (fun k h1 h4 => by
        rw [Finset.mul_sum, Finset.sum_eq_zero]
        intro j _
        rw [mul_smul_comm, hP.ideal_mul j _ (e_mem_basicIdeal h1 h4), smul_zero])
      (by
        rw [map_sum]
        simp only [map_smul, smul_eq_mul, trP]
        calc ∑ j, c j * (m * ghjBranchWeight j) = m * ∑ j, ghjBranchWeight j * c j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
          _ = 0 := by rw [hc, mul_zero])
    refine ⟨r, mul_left_cancel₀ hm0 ?_, hr'⟩
    rw [mul_zero, Finset.mul_sum, ← hr]
    exact Finset.sum_congr rfl fun i _ => by rw [trQ]; ring
  set S : ℂ := (L.modulus : ℂ) ^ 2 * K with hS
  set M : Fin 3 → Fin 3 → ℂ := fun a b => conj (ghjCorner (ghjGraded.values V) a b) with hM
  have hFM : ∀ a b, L.tr (click L 0 4 (Q b) * P a) =
      S * (ghjBranchWeight a * ghjBranchWeight b * M a b) := fun a b => by
    rw [tr_click_mul _ (hP.minimal a).1, hK]
    ring
  have hGM : ∀ a b, L.tr (G (P a) * Q b) =
      S * (ghjBranchWeight a * ghjBranchWeight b * M a b) := fun a b => by
    rw [show G (P a) = click L 1 4 (L.shift (P a)) from rfl,
      tr_click_shift_mul (hP.minimal a).1 (hQ.minimal b).1, hFM]
  have hx : ∑ i, ghjBranchWeight i * (![0, 1, -1] : Fin 3 → ℂ) i = 0 := by
    simp [Fin.sum_univ_three, ghjBranchWeight]
  have key := clicks_eq_turns hm0 hw0 orthP orthQ hFl hGl hFM hGM _ hx
  -- the clicks are not zero
  have hS0 : S ≠ 0 := by
    intro h0
    obtain ⟨r, -, hr⟩ := hFl ![0, 1, -1] hx
    have hz : ∀ a, r a = 0 := fun a => by
      have h1 := tr_sum_smul orthP r a
      rw [← hr, map_sum, Finset.sum_mul, map_sum] at h1
      simp only [map_smul, smul_mul_assoc, smul_eq_mul, hFM, h0, zero_mul, mul_zero,
        Finset.sum_const_zero] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_right (mul_ne_zero hm0 (hw0 a))
    have hy : ∑ j, (![0, 1, -1] : Fin 3 → ℂ) j • Q j ∈ L.alg (0 + 1) (0 + 4 + 1) :=
      sum_mem fun j _ => (L.alg 1 5).smul_mem (hQ.minimal j).1 _
    have h1 := tr_star_click_mul_click (L := L) (by omega : 1 ≤ 4) hy hy
    simp only [hr, hz, zero_smul, Finset.sum_const_zero, mul_zero, map_zero] at h1
    have h2 := L.eq_zero_of_tr_star_mul_self ((mul_eq_zero.1 h1.symm).resolve_left
      (pow_ne_zero _ L.inv_modulus_sq_ne_zero))
    have h3 := tr_sum_smul orthQ (![0, 1, -1] : Fin 3 → ℂ) 1
    rw [h2, zero_mul, map_zero] at h3
    simp [hm0, hw0] at h3
  -- four clicks are the rotation
  have hxm : ∑ i, (![0, 1, -1] : Fin 3 → ℂ) i • P i ∈ L.alg 0 4 :=
    sum_mem fun i _ => (L.alg 0 4).smul_mem (hP.minimal i).1 _
  have hrot : L.tr (rotation L 4 (∑ i, (![0, 1, -1] : Fin 3 → ℂ) i • P i) * P 0) = 0 := by
    rw [show rotation L 4 _ = rotationLinear L 4 _ from rfl, map_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, smul_mul_assoc, map_smul, smul_eq_mul]
    rcases eq_or_ne i 0 with rfl | hi
    · simp
    · refine mul_eq_zero_of_right _ (tr_rotation_mul_eq_zero hst (by decide) (hP.minimal 0)
        (hP.minimal i) (hP.absorb 0) fun he => ?_)
      rw [trP, trP] at he
      have hwi := mul_left_cancel₀ hm0 he
      fin_cases i <;> simp [ghjBranchWeight] at hi hwi
  have h4 := click_click_shift_twice hst hxm
  have hzero : L.tr (click L 0 4 (G (click L 0 4 (G
      (∑ i, (![0, 1, -1] : Fin 3 → ℂ) i • P i)))) * P 0) = 0 := by
    rw [show click L 0 4 (G (click L 0 4 (G _))) = _ from h4, smul_mul_assoc, map_smul,
      hrot, smul_zero]
  rw [key] at hzero
  have hT : ghjTwoTurns ghjBranchWeight M = 0 := by
    rcases mul_eq_zero.1 hzero with h | h
    · exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero 4 (div_ne_zero hS0 hm0))
    · exact absurd h (mul_ne_zero hm0 (hw0 0))
  rw [hM, ← conj_ghjTwoTurns] at hT
  exact (map_eq_zero conj).1 hT

/-- **Of three standard λ-lattices with the graphs `3311` two are isomorphic.** -/
theorem ghj_isomorphic_of_three {𝔅 : Fin 3 → Type*} [∀ i, Ring (𝔅 i)] [∀ i, StarRing (𝔅 i)]
    [∀ i, Algebra ℂ (𝔅 i)] [∀ i, StarModule ℂ (𝔅 i)] {M : ∀ i, LambdaLattice (𝔅 i)}
    (hst : ∀ i, (M i).IsStandard) (hd : ∀ i j, (M i).modulus = (M j).modulus)
    {p : ∀ i, ghjGraded.topShape.V ≃ (M i).PrincipalVertex}
    {q : ∀ i, ghjGraded.bottomShape.V ≃ (M i).dual.PrincipalVertex}
    (h : ∀ i, IsShapeMatching (M i) ghjGraded.topShape ghjGraded.bottomShape
      ghjGraded.sideShape (p i) (q i)) :
    ∃ i j, i ≠ j ∧ (M i).Isomorphic (M j) := by
  choose F E hF hE hV using fun i => (h i).exists_frames
  obtain ⟨V⟩ : Nonempty (∀ i, VertFrame (F i) (E i) ghjGraded.sideShape) := ⟨fun i => (hV i).some⟩
  obtain ⟨i, j, hij, σ, hσ⟩ := ghj_gaugeEq_of_three (fun i => ghjGraded.values (V i))
    (fun i => ghjGraded.isBiunitary_values (V i))
    (fun i => ghjTwoTurns_corner_values (hst i) (h i) (hF i) (hE i) (V i))
  exact ⟨i, j, hij, ghjGraded.isomorphic_of_gaugeEq (hd i j) (by decide) (V i) (V j) σ hσ⟩

end SmallIndexSubfactors

end
