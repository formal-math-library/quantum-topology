import Canon.Lemmas.SmallIndexSubfactors.Obstructions.SelfPairedSpoke.Block
import Canon.Lemmas.TopologicalTheories.Subfactor.Uniqueness.ForkPairings

/-!
# Two turns through the corner at a fork

Four clicks at depth four are the rotation. It is an involution of the minimal projections, and
three branches have no fixed-point-free involution, so for some branch the rotations of the other
two are orthogonal to it. Hence two turns of a combination of the other two through the corner of
the cells vanish at this branch.

## Main definitions

* `FarTopology.Subfactor.forkTurn`: one turn through a matrix with weights.
* `FarTopology.Subfactor.forkPair`: the combination of two branches with vanishing weighted sum.

## Main results

* `FarTopology.Subfactor.Fork.exists_turns_eq_zero`: the equation.
* `FarTopology.Subfactor.Fork.turns_corner_act`: it is invariant under gauge.
-/

open scoped ComplexConjugate

noncomputable section

namespace FarTopology.Subfactor

open LambdaLattice SmallIndexSubfactors

/-- Out to the branches of the row `1` and back through a matrix, with weights. -/
def forkTurn (w w' : Fin 3 → ℂ) (M : Fin 3 → Fin 3 → ℂ) (x : Fin 3 → ℂ) (a : Fin 3) : ℂ :=
  ∑ b, w' b * M a b * ∑ a', w a' * M a' b * x a'

/-- The combination of the branches `i` and `j` with vanishing weighted sum. -/
def forkPair (w : Fin 3 → ℂ) (i j : Fin 3) : Fin 3 → ℂ :=
  Pi.single i (w j) - Pi.single j (w i)

/-- The weighted sum of the combination vanishes. -/
theorem sum_mul_forkPair (w : Fin 3 → ℂ) (i j : Fin 3) : ∑ a, w a * forkPair w i j a = 0 := by
  simp [forkPair, Pi.single_apply, mul_sub, Finset.sum_sub_distrib, mul_comm]

/-- Two turns are of degree four in the matrix. -/
theorem forkTurn_forkTurn_smul (w w' : Fin 3 → ℂ) (M : Fin 3 → Fin 3 → ℂ) (x : Fin 3 → ℂ)
    (s : ℂ) (k : Fin 3) :
    forkTurn w w' (fun a b => s * M a b) (forkTurn w w' (fun a b => s * M a b) x) k =
      s ^ 4 * forkTurn w w' M (forkTurn w w' M x) k := by
  simp only [forkTurn, Fin.sum_univ_three]
  ring

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- A combination of orthogonal elements pairs with one of them by its coefficient. -/
private theorem tr_sum_smul {μ : Fin 3 → ℂ} {R : Fin 3 → 𝔄}
    (hR : ∀ i j, L.tr (R i * R j) = if i = j then μ i else 0) (c : Fin 3 → ℂ) (j : Fin 3) :
    L.tr ((∑ i, c i • R i) * R j) = c j * μ j := by
  simp [Finset.sum_mul, hR]

/-- Four clicks read through a matrix are two turns. -/
private theorem clicks_eq_turns {P Q : Fin 3 → 𝔄} {F G : 𝔄 →ₗ[ℂ] 𝔄} {m C : ℂ}
    {w w' : Fin 3 → ℂ} {M : Fin 3 → Fin 3 → ℂ} (hm : m ≠ 0) (hw : ∀ i, w i ≠ 0)
    (hw' : ∀ i, w' i ≠ 0)
    (hP : ∀ i j, L.tr (P i * P j) = if i = j then m * w i else 0)
    (hQ : ∀ i j, L.tr (Q i * Q j) = if i = j then m * w' i else 0)
    (hF : ∀ c : Fin 3 → ℂ, ∑ i, w' i * c i = 0 →
      ∃ r : Fin 3 → ℂ, ∑ i, w i * r i = 0 ∧ F (∑ j, c j • Q j) = ∑ i, r i • P i)
    (hG : ∀ c : Fin 3 → ℂ, ∑ i, w i * c i = 0 →
      ∃ r : Fin 3 → ℂ, ∑ i, w' i * r i = 0 ∧ G (∑ i, c i • P i) = ∑ j, r j • Q j)
    (hFM : ∀ a b, L.tr (F (Q b) * P a) = C * (w a * w' b * M a b))
    (hGM : ∀ a b, L.tr (G (P a) * Q b) = C * (w a * w' b * M a b))
    (c : Fin 3 → ℂ) (hc : ∑ i, w i * c i = 0) (k : Fin 3) :
    L.tr (F (G (F (G (∑ i, c i • P i)))) * P k) =
      (C / m) ^ 4 * forkTurn w w' M (forkTurn w w' M c) k * (m * w k) := by
  have turn : ∀ c : Fin 3 → ℂ, ∑ i, w i * c i = 0 →
      F (G (∑ i, c i • P i)) = ∑ i, ((C / m) ^ 2 * forkTurn w w' M c i) • P i ∧
        ∑ i, w i * ((C / m) ^ 2 * forkTurn w w' M c i) = 0 := by
    intro c hc
    obtain ⟨y, hy, hGy⟩ := hG c hc
    obtain ⟨r, hr, hFr⟩ := hF y hy
    have ey : ∀ b, y b = (C / m) * ∑ a, w a * M a b * c a := by
      intro b
      have h1 := tr_sum_smul hQ y b
      rw [← hGy, map_sum, Finset.sum_mul, map_sum] at h1
      simp only [map_smul, smul_mul_assoc, smul_eq_mul, hGM] at h1
      refine mul_right_cancel₀ (mul_ne_zero hm (hw' b)) (h1.symm.trans ?_)
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      field_simp
    have er : ∀ a, r a = (C / m) ^ 2 * forkTurn w w' M c a := by
      intro a
      have h1 := tr_sum_smul hP r a
      rw [← hFr, map_sum, Finset.sum_mul, map_sum] at h1
      simp only [map_smul, smul_mul_assoc, smul_eq_mul, hFM, ey] at h1
      refine mul_right_cancel₀ (mul_ne_zero hm (hw a)) (h1.symm.trans ?_)
      simp only [forkTurn, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a' _ => ?_
      field_simp
    obtain rfl : r = fun i => (C / m) ^ 2 * forkTurn w w' M c i := funext er
    exact ⟨by rw [hGy, hFr], hr⟩
  obtain ⟨h1, h1'⟩ := turn c hc
  obtain ⟨h2, -⟩ := turn _ h1'
  rw [h1, h2, tr_sum_smul hP]
  simp only [forkTurn, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun a' _ => ?_
  ring

/-- Among three absorbing minimal projections one is orthogonal to the rotations of the other
two. -/
theorem exists_rotation_apart (hst : L.IsStandard) {P : Fin 3 → 𝔄} {I : Submodule ℂ 𝔄} {n : ℕ}
    (hn : Even n) (hP : IsBranchFamily (L.alg 0 n) I P) :
    ∃ k, ∀ l, l ≠ k → L.tr (rotation L n (P l) * P k) = 0 := by
  by_contra hne
  push Not at hne
  choose φ hφ hφ' using hne
  have hinv : ∀ k, rotation L n (P (φ k)) = P k := fun k => by
    by_contra h
    have hr := (isMinimalProjection_rotation_iff hst (hP.minimal (φ k)).1).2 (hP.minimal (φ k))
    rw [Nat.even_iff.1 hn, Nat.zero_add] at hr
    exact hφ' k (by
      rw [mul_eq_zero_of_absorbing (hP.minimal k) hr (hP.absorb k) h, map_zero])
  have hback : ∀ k, φ (φ k) = k := fun k => by
    by_contra h
    have h1 := congrArg (rotation L n) (hinv (φ k))
    rw [rotation_rotation hst hn (hP.minimal _).1, hinv k] at h1
    have h2 := hP.orth _ _ h
    rw [h1, (hP.minimal k).2.1.isIdempotentElem.eq] at h2
    exact (hP.minimal k).2.2.1 h2
  exact (show ∀ φ : Fin 3 → Fin 3, (∀ k, φ k ≠ k) → ¬∀ k, φ (φ k) = k by decide) φ hφ hback

namespace Fork

variable {X Y Z U : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [DecidableEq X]
  [DecidableEq Y] [DecidableEq Z] [DecidableEq U] {S : GradedSquare X Y Z U} (K : Fork S)

/-- The weights of the branches of the row `0`. -/
def weight (a : Fin 3) : ℂ := (S.wX (K.br a) : ℝ)

/-- The weights of the branches of the row `1`. -/
def weight' (b : Fin 3) : ℂ := (S.wU (K.br' b) : ℝ)

/-- Two turns of the combination of the branches `i` and `j` through the corner, at `k`. -/
def turns (W : Cells X Y Z U) (i j k : Fin 3) : ℂ :=
  forkTurn K.weight K.weight' (K.corner W)
    (forkTurn K.weight K.weight' (K.corner W) (forkPair K.weight i j)) k

omit [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [DecidableEq X] [DecidableEq Y]
  [DecidableEq Z] [DecidableEq U] in
/-- The equation of two turns is invariant under gauge. -/
theorem turns_corner_act {W : Cells X Y Z U} {i j k : Fin 3} (h : K.turns W i j k = 0)
    (g : Edge X Y Z U → Circle) : K.turns (act g W) i j k = 0 := by
  have hc : K.corner (act g W) =
      fun a b => conj (phase g K.x₁ K.u₁ K.z₁ K.y₁ : ℂ) * K.corner W a b := by
    funext a b
    simp only [corner, act, phase, Circle.coe_mul, map_mul, ← Circle.coe_inv_eq_conj,
      Circle.coe_inv]
    field_simp
  rw [turns, hc, forkTurn_forkTurn_smul]
  exact mul_eq_zero_of_right _ h

variable {f : S.topShape.V ≃ L.PrincipalVertex} {g : S.bottomShape.V ≃ L.dual.PrincipalVertex}
  {F : RowFrame L 0 S.topShape} {E : RowFrame L 1 S.bottomShape}

/-- **The cells of a standard λ-lattice satisfy an equation of two turns at the fork.** -/
theorem exists_turns_eq_zero (hst : L.IsStandard)
    (h : IsShapeMatching L S.topShape S.bottomShape S.sideShape f g)
    (hF : ∀ a, F.proj a (S.topShape.depth a) = (f a).2.out.1)
    (hE : ∀ c, E.proj c (S.bottomShape.depth c) = (((g c).2.out.1 : L.dualCarrier) : 𝔄))
    (V : VertFrame F E S.sideShape) :
    ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ K.turns (S.values V) i j k = 0 := by
  have hc₁ := K.isChainOf h
  have hc₂ := K.isChainOf_dual h
  have hP := K.isBranchFamily h hF
  have hQ := K.isBranchFamily_dual h hE
  obtain ⟨C₀, hK⟩ := K.exists_tr_asc_eq_corner h hF hE V
  set P : Fin 3 → 𝔄 := fun a => F.proj (.inl (K.br a)) 4 with hPdef
  set Q : Fin 3 → 𝔄 := fun b => E.proj (.inl (K.br' b)) 4 with hQdef
  have hd : L.modulus ≠ 0 := L.modulus_pos.ne'
  set m : ℂ := ((L.modulus : ℂ) ^ 4)⁻¹ with hm
  have hm0 : m ≠ 0 := inv_ne_zero (pow_ne_zero 4 (Complex.ofReal_ne_zero.2 hd))
  have hw : ∀ i, K.weight i ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (S.wX_pos _).ne'
  have hw' : ∀ i, K.weight' i ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (S.wU_pos _).ne'
  have at₁ : ∀ i, S.topShape.At (.inl (K.br i)) 4 := fun i => by
    simp [GradedShape.At, (K.depth_br _).2 ⟨i, rfl⟩]
  have at₂ : ∀ i, S.bottomShape.At (.inl (K.br' i)) 4 := fun i => by
    simp [GradedShape.At, (K.depth_br' _).2 ⟨i, rfl⟩]
  have trP : ∀ i, L.tr (P i) = m * K.weight i := fun i => by
    rw [hPdef, F.tr_proj _ 4 (at₁ i), hm]
    simp [weight]
    ring
  have trQ : ∀ i, L.tr (Q i) = m * K.weight' i := fun i => by
    rw [hQdef, E.tr_proj _ 4 (at₂ i), hm]
    simp [weight']
    ring
  have orthP : ∀ i j, L.tr (P i * P j) = if i = j then m * K.weight i else 0 := fun i j => by
    rw [hP.tr_mul, trP]
  have orthQ : ∀ i j, L.tr (Q i * Q j) = if i = j then m * K.weight' i else 0 := fun i j => by
    rw [hQ.tr_mul, trQ]
  -- the two clicks of low combinations
  have low : ∀ (v : Fin 3 → ℂ) (R : Fin 3 → 𝔄), (∀ i, L.tr (R i) = m * v i) →
      ∀ c : Fin 3 → ℂ, (L.tr (∑ i, c i • R i) = 0 ↔ ∑ i, v i * c i = 0) := by
    intro v R hR c
    have e : L.tr (∑ i, c i • R i) = m * ∑ i, v i * c i := by
      simp only [map_sum, map_smul, smul_eq_mul, hR, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, mul_eq_zero, or_iff_right hm0]
  have hFl : ∀ c : Fin 3 → ℂ, ∑ i, K.weight' i * c i = 0 →
      ∃ r : Fin 3 → ℂ, ∑ i, K.weight i * r i = 0 ∧
        click L 0 4 (∑ j, c j • Q j) = ∑ i, r i • P i := by
    intro c hc
    obtain ⟨r, hr, hr'⟩ := exists_click_eq_sum hc₁ (fun i => (hP.minimal i).2.1) hP.absorb
      hP.one_sub_sum_mem (y := ∑ j, c j • Q j)
      (sum_mem fun j _ => (L.alg 1 5).smul_mem (hQ.minimal j).1 (c j))
      (fun k h2 h4 => by simp [Finset.mul_sum, hQ.ideal_mul _ _ (e_mem_dualIdeal h2 h4)])
      ((low _ _ trQ c).2 hc)
    exact ⟨r, (low _ _ trP r).1 (by simpa [map_sum] using hr), hr'⟩
  let G : 𝔄 →ₗ[ℂ] 𝔄 := (click L 1 4).comp L.shiftHom.toAlgHom.toLinearMap
  have hGl : ∀ c : Fin 3 → ℂ, ∑ i, K.weight i * c i = 0 →
      ∃ r : Fin 3 → ℂ, ∑ i, K.weight' i * r i = 0 ∧
        G (∑ i, c i • P i) = ∑ j, r j • Q j := by
    intro c hc
    obtain ⟨r, hr, hr'⟩ := exists_click_shift_eq_sum hc₂ (fun i => (hQ.minimal i).2.1) hQ.absorb
      hQ.one_sub_sum_mem (a := ∑ i, c i • P i)
      (sum_mem fun j _ => (L.alg 0 4).smul_mem (hP.minimal j).1 (c j))
      (fun k h1 h4 => by simp [Finset.mul_sum, hP.ideal_mul _ _ (e_mem_basicIdeal h1 h4)])
      ((low _ _ trP c).2 hc)
    exact ⟨r, (low _ _ trQ r).1 (by simpa [map_sum] using hr), hr'⟩
  set C : ℂ := (L.modulus : ℂ) ^ 2 * C₀ with hC
  set M : Fin 3 → Fin 3 → ℂ := fun a b => conj (K.corner (S.values V) a b) with hM
  have hFM : ∀ a b, L.tr (click L 0 4 (Q b) * P a) =
      C * (K.weight a * K.weight' b * M a b) := fun a b => by
    rw [tr_click_mul _ (hP.minimal a).1, hK, hC, hM]
    simp only [weight, weight']
    ring
  have hGM : ∀ a b, L.tr (G (P a) * Q b) = C * (K.weight a * K.weight' b * M a b) := fun a b => by
    rw [show G (P a) = click L 1 4 (L.shift (P a)) from rfl,
      tr_click_shift_mul (hP.minimal a).1 (hQ.minimal b).1, hFM]
  -- the clicks are not zero
  have hC0 : C ≠ 0 := by
    intro h0
    have hx := sum_mul_forkPair K.weight' 0 1
    obtain ⟨r, -, hr⟩ := hFl _ hx
    have hz : ∀ a, r a = 0 := fun a => by
      have h1 := tr_sum_smul orthP r a
      rw [← hr, map_sum, Finset.sum_mul, map_sum] at h1
      simp only [map_smul, smul_mul_assoc, smul_eq_mul, hFM, h0, zero_mul, mul_zero,
        Finset.sum_const_zero] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_right (mul_ne_zero hm0 (hw a))
    have hy : ∑ j, forkPair K.weight' 0 1 j • Q j ∈ L.alg (0 + 1) (0 + 4 + 1) :=
      sum_mem fun j _ => (L.alg 1 5).smul_mem (hQ.minimal j).1 _
    have h1 := tr_star_click_mul_click (L := L) (by omega : 1 ≤ 4) hy hy
    simp only [hr, hz, zero_smul, Finset.sum_const_zero, mul_zero, map_zero] at h1
    have h2 := L.eq_zero_of_tr_star_mul_self ((mul_eq_zero.1 h1.symm).resolve_left
      (pow_ne_zero _ L.inv_modulus_sq_ne_zero))
    have h3 := tr_sum_smul orthQ (forkPair K.weight' 0 1) 1
    rw [h2, zero_mul, map_zero] at h3
    simp [forkPair, hm0, hw'] at h3
  -- four clicks are the rotation
  obtain ⟨k, hk⟩ := exists_rotation_apart hst (n := 4) (by decide) hP
  obtain ⟨i, j, hij, hik, hjk⟩ : ∃ i j : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    clear * -; revert k; decide
  refine ⟨i, j, k, hij, hik, hjk, ?_⟩
  set x := forkPair K.weight i j with hxdef
  have hxm : ∑ l, x l • P l ∈ L.alg 0 4 :=
    sum_mem fun l _ => (L.alg 0 4).smul_mem (hP.minimal l).1 _
  have hrot : L.tr (rotation L 4 (∑ l, x l • P l) * P k) = 0 := by
    rw [show rotation L 4 _ = rotationLinear L 4 _ from rfl, map_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [map_smul, smul_mul_assoc, map_smul, smul_eq_mul]
    rcases eq_or_ne l k with rfl | hl
    · simp [hxdef, forkPair, hik.symm, hjk.symm]
    · exact mul_eq_zero_of_right _ (hk l hl)
  have key := clicks_eq_turns hm0 hw hw' orthP orthQ hFl hGl hFM hGM x
    (sum_mul_forkPair _ i j) k
  have hzero : L.tr (click L 0 4 (G (click L 0 4 (G (∑ l, x l • P l)))) * P k) = 0 := by
    rw [show click L 0 4 (G (click L 0 4 (G _))) = _ from click_click_shift_twice hst hxm,
      smul_mul_assoc, map_smul, hrot, smul_zero]
  rw [key] at hzero
  have hT : forkTurn K.weight K.weight' M (forkTurn K.weight K.weight' M x) k = 0 := by
    rcases mul_eq_zero.1 hzero with h | h
    · exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero 4 (div_ne_zero hC0 hm0))
    · exact absurd h (mul_ne_zero hm0 (hw k))
  refine (map_eq_zero conj).1 (Eq.trans ?_ hT)
  have hv : ∀ a, conj (K.weight a) = K.weight a := fun a => Complex.conj_ofReal _
  have hv' : ∀ a, conj (K.weight' a) = K.weight' a := fun a => Complex.conj_ofReal _
  have hx : ∀ a, conj (x a) = x a := fun a => by
    rw [hxdef, forkPair, Pi.sub_apply, map_sub, Pi.single_apply, Pi.single_apply, apply_ite conj,
      apply_ite conj, map_zero, hv, hv]
  simp only [turns, forkTurn, hM, map_sum, map_mul, hv, hv', ← hxdef, hx]

end Fork

end FarTopology.Subfactor

end
