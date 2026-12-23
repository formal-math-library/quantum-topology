/-
Determinants of bases of chains with cycles on the cusps.
-/
import Canon.Lemmas.SpineCalculus.OneLoop.ChainPairing
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Determinants with cycles

The circles at all vertices but one on each cusp, two cycles on each cusp and some further chains
have as determinant, up to a sign that does not depend on them, half the pairing of the two cycles
of each cusp times the determinant of the boundaries of the further chains with one point on each
cusp.

## Main results

* `SpineCalculus.OneLoop.exists_sign_det_chainFamily`: the determinant.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra Matrix

namespace SpineCalculus.OneLoop

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The circles at all vertices but the chosen ones, two chains on each cusp, and further
chains. -/
def chainFamily {σ : Type*} (v₀ : T.Cusp → T.CuspVertex) (c c' : T.Cusp → FaceCorner T → ℂ)
    (x : σ → FaceCorner T → ℂ) :
    (OtherVertex v₀ ⊕ (T.Cusp ⊕ T.Cusp)) ⊕ σ → FaceCorner T → ℂ :=
  Sum.elim (Sum.elim (fun v => cuspCircle T ℂ v.1) (Sum.elim c c')) x

open Classical in
/-- The boundaries of chains and one point on each cusp. -/
def boundaryFamily {σ : Type*} (p : T.Cusp → T.Tet × Fin 4) (x : σ → FaceCorner T → ℂ) :
    σ ⊕ T.Cusp → T.Tet × Fin 4 → ℂ :=
  Sum.elim (fun i => cornerBoundary T ℂ (x i)) fun k => Pi.single (p k) 1

/-- A spanning integral family, as many as the coordinates, has determinant `±1`. -/
theorem det_eq_one_or_neg_one {ι ι' κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι']
    {v : ι' → κ → ℤ} (hv : Function.Surjective (Fintype.linearCombination ℤ v))
    (f : ι ≃ ι') (e : ι ≃ κ) :
    (Matrix.of fun i j => v (f i) (e j)).det = 1 ∨
      (Matrix.of fun i j => v (f i) (e j)).det = -1 := by
  classical
  choose q hq using fun i => hv (Pi.single (e i) 1)
  have h : (Matrix.of fun i k => q i (f k)) * (Matrix.of fun i j => v (f i) (e j)) = 1 := by
    ext i j
    have := congrFun (hq i) (e j)
    rw [Fintype.linearCombination_apply, Finset.sum_apply] at this
    rw [mul_apply]
    simp only [Matrix.of_apply, one_apply]
    rw [Equiv.sum_comp f fun k => q i k * v k (e j)]
    simpa [Pi.single_apply, eq_comm] using this
  have h' := congrArg Matrix.det h
  rw [det_mul, det_one] at h'
  exact Int.eq_one_or_neg_one_of_mul_eq_one ((mul_comm _ _).trans h')

/-- The determinant of four diagonal blocks. -/
theorem det_fromBlocks_diagonal {κ : Type*} [Fintype κ] [DecidableEq κ] (a b c d : κ → ℂ) :
    (fromBlocks (diagonal a) (diagonal b) (diagonal c) (diagonal d)).det =
      ∏ k, (a k * d k - b k * c k) := by
  let e : Fin 2 × κ ≃ κ ⊕ κ :=
    { toFun := fun x => if x.1 = 0 then Sum.inl x.2 else Sum.inr x.2
      invFun := Sum.elim (fun k => (0, k)) fun k => (1, k)
      left_inv := fun ⟨i, k⟩ => by fin_cases i <;> simp
      right_inv := fun x => by rcases x with k | k <;> simp }
  rw [← det_submatrix_equiv_self e, show (fromBlocks (diagonal a) (diagonal b) (diagonal c)
      (diagonal d)).submatrix e e = blockDiagonal fun k => !![a k, b k; c k, d k] by
    ext ⟨i, k⟩ ⟨j, k'⟩
    fin_cases i <;> fin_cases j <;>
      by_cases hk : k = k' <;> simp [e, blockDiagonal_apply, hk], det_blockDiagonal]
  simp [det_fin_two_of]

open Classical in
/-- A cycle over `ℂ` pairs to zero with every circle. -/
theorem chainPairing_cuspCircle (hT : T.IsTorusCusped) {c : FaceCorner T → ℂ}
    (hc : cornerBoundary T ℂ c = 0) (v : T.CuspVertex) :
    chainPairing c (cuspCircle T ℂ v) = 0 := by
  choose p hp using fun k : T.Cusp => Quot.exists_rep k
  choose v₀ hv₀ using fun k : T.Cusp => (by
    obtain ⟨a, ha⟩ := exists_ne (p k).2
    exact ⟨T.vertexAt ⟨((p k).1, (p k).2, a), ha.symm⟩, hp k⟩ :
    ∃ v, CuspVertex.cusp T v = k)
  obtain ⟨B⟩ := nonempty_chainBases hT hv₀ hp
  obtain ⟨γ, a, b, rfl⟩ := exists_cycle_coords hT hv₀ B.card_eq B.pointBasis B.segmentBasis
    (fun k => (B.cycle_m k).1) (fun k => (B.cycle_l k).1) hc
  simp only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, chainPairing_cuspCircle_intCast hT.1 (B.cycle_m _).1,
    chainPairing_cuspCircle_intCast hT.1 (B.cycle_l _).1, mul_zero, add_zero, sum_const_zero]
  refine sum_eq_zero fun w _ => ?_
  rw [← intCast_cuspCircle w.1, chainPairing_cuspCircle_intCast hT.1
    (cornerBoundary_cuspCircle hT.1 w.1), mul_zero]

open Classical in
/-- The coordinates of a cycle along the two cycles of each cusp are read by the pairing. -/
theorem chainPairing_coords (hT : T.IsTorusCusped) {v₀ : T.Cusp → T.CuspVertex}
    {p : T.Cusp → T.Tet × Fin 4} (B : ChainBases v₀ p) {d : FaceCorner T → ℂ}
    {g : OtherVertex v₀ → ℂ} {u w : T.Cusp → ℂ}
    (hd : d = ∑ v, g v • cuspCircle T ℂ v.1 +
      ∑ k, (u k • (fun y => (B.m k y : ℂ)) + w k • fun y => (B.l k y : ℂ))) (j : T.Cusp) :
    chainPairing d (fun y => (B.l j y : ℂ)) = 2 * u j ∧
      chainPairing d (fun y => (B.m j y : ℂ)) = -(2 * w j) := by
  have hsupp : ∀ i, i ≠ j →
      chainPairing (fun y => (B.m i y : ℂ)) (fun y => (B.l j y : ℂ)) = 0 ∧
      chainPairing (fun y => (B.l i y : ℂ)) (fun y => (B.m j y : ℂ)) = 0 ∧
      chainPairing (fun y => (B.m i y : ℂ)) (fun y => (B.m j y : ℂ)) = 0 ∧
      chainPairing (fun y => (B.l i y : ℂ)) (fun y => (B.l j y : ℂ)) = 0 := fun i hi => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> refine chainPairing_eq_zero_of_cusp (k := i) (k' := j) ?_
        ?_ hi <;>
      intro y hy <;> simp [(B.cycle_m _).2 y hy, (B.cycle_l _).2 y hy]
  have hz : ∀ d' : FaceCorner T → ℤ, cornerBoundary T ℤ d' = 0 → ∀ v : T.CuspVertex,
      chainPairing (cuspCircle T ℂ v) (fun y => (d' y : ℂ)) = 0 := fun d' hd' v => by
    rw [chainPairing_swap, chainPairing_cuspCircle_intCast hT.1 hd', neg_zero]
  subst hd
  simp only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, hz _ (B.cycle_m j).1, hz _ (B.cycle_l j).1, mul_zero,
    sum_const_zero, zero_add]
  constructor <;> rw [Finset.sum_eq_single j (fun i _ hi => by simp [hsupp i hi]) (by simp)]
  · rw [chainPairing_self, B.pairing]; ring
  · rw [chainPairing_self, chainPairing_swap, B.pairing]; ring

open Classical in
/-- A family of cycles, each on its cusp, has coordinates only along the cycles of its own cusp. -/
theorem coords_eq_zero_of_ne (hT : T.IsTorusCusped) {v₀ : T.Cusp → T.CuspVertex}
    {p : T.Cusp → T.Tet × Fin 4} (B : ChainBases v₀ p) {d : T.Cusp → FaceCorner T → ℂ}
    {g : T.Cusp → OtherVertex v₀ → ℂ} {u w : T.Cusp → T.Cusp → ℂ}
    (hs : ∀ k y, cornerCusp y ≠ k → d k y = 0)
    (hd : ∀ k, d k = ∑ v, g k v • cuspCircle T ℂ v.1 +
      ∑ j, (u k j • (fun y => (B.m j y : ℂ)) + w k j • fun y => (B.l j y : ℂ)))
    (k j : T.Cusp) (hkj : k ≠ j) : u k j = 0 ∧ w k j = 0 := by
  obtain ⟨hu, hw⟩ := chainPairing_coords hT B (hd k) j
  rw [chainPairing_eq_zero_of_cusp (k' := j) (hs k)
    (fun y hy => by simp [(B.cycle_l j).2 y hy]) hkj] at hu
  rw [chainPairing_eq_zero_of_cusp (k' := j) (hs k)
    (fun y hy => by simp [(B.cycle_m j).2 y hy]) hkj] at hw
  constructor
  · simpa using hu.symm
  · simpa using hw

open Classical in
/-- **The determinant with cycles**: two cycles on each cusp count by half their pairing. -/
theorem exists_sign_det_chainFamily (hT : T.IsTorusCusped) {v₀ : T.Cusp → T.CuspVertex}
    (hv₀ : ∀ k, CuspVertex.cusp T (v₀ k) = k) {p : T.Cusp → T.Tet × Fin 4}
    (hp : ∀ k, T.cuspAt (p k).1 (p k).2 = k) {σ : Type*} [Fintype σ]
    (e₁ : (OtherVertex v₀ ⊕ (T.Cusp ⊕ T.Cusp)) ⊕ σ ≃ FaceCorner T)
    (e₀ : σ ⊕ T.Cusp ≃ T.Tet × Fin 4) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ (c c' : T.Cusp → FaceCorner T → ℂ) (x : σ → FaceCorner T → ℂ),
      (∀ k, cornerBoundary T ℂ (c k) = 0 ∧ ∀ y, cornerCusp y ≠ k → c k y = 0) →
      (∀ k, cornerBoundary T ℂ (c' k) = 0 ∧ ∀ y, cornerCusp y ≠ k → c' k y = 0) →
      (Matrix.of fun i => chainFamily v₀ c c' x (e₁.symm i)).det =
        ε * (∏ k, chainPairing (c k) (c' k) / 2) *
          (Matrix.of fun i => boundaryFamily p x (e₀.symm i)).det := by
  obtain ⟨B⟩ := nonempty_chainBases hT hv₀ hp
  have hn : B.n = Fintype.card σ := by
    have h1 := Fintype.card_congr e₀
    have h2 := B.card_eq
    simp only [Fintype.card_sum] at h1
    omega
  let eσ : σ ≃ Fin B.n := (Fintype.equivFinOfCardEq hn.symm)
  let f₁ := Equiv.sumCongr (Equiv.refl (OtherVertex v₀ ⊕ (T.Cusp ⊕ T.Cusp))) eσ
  let f₀ := Equiv.sumCongr eσ (Equiv.refl T.Cusp)
  have hd₁ := det_eq_one_or_neg_one B.segmentBasis.2 f₁ e₁
  have hd₀ := det_eq_one_or_neg_one B.pointBasis.2 f₀ e₀
  set A₁ : Matrix _ _ ℤ := Matrix.of fun i j => segmentFamily v₀ B.m B.l B.s (f₁ i) (e₁ j) with hA₁
  set A₀ : Matrix _ _ ℤ := Matrix.of fun i j => pointFamily B.s p (f₀ i) (e₀ j) with hA₀
  refine ⟨(A₁.det * A₀.det : ℤ), ?_, fun c c' x hc hc' => ?_⟩
  · rcases hd₁ with h | h <;> rcases hd₀ with h' | h' <;> rw [h, h'] <;> norm_num
  choose γ a b hab using fun k => exists_cycle_coords hT hv₀ B.card_eq B.pointBasis
    B.segmentBasis (fun k => (B.cycle_m k).1) (fun k => (B.cycle_l k).1) (hc k).1
  choose γ' a' b' hab' using fun k => exists_cycle_coords hT hv₀ B.card_eq B.pointBasis
    B.segmentBasis (fun k => (B.cycle_m k).1) (fun k => (B.cycle_l k).1) (hc' k).1
  choose q hq using fun i => (bijective_linearCombination_intCast (R := ℂ) B.segmentBasis.2
    (card_segmentFamily hT hv₀ B.card_eq)).2 (x i)
  have hcirc := fun d (hd : cornerBoundary T ℂ d = 0) => chainPairing_cuspCircle hT hd
  have ha := coords_eq_zero_of_ne hT B (fun k => (hc k).2) hab
  have ha' := coords_eq_zero_of_ne hT B (fun k => (hc' k).2) hab'
  have hpair : ∀ k, chainPairing (c k) (c' k) = 2 * (a k k * b' k k - b k k * a' k k) := by
    intro k
    conv_lhs => rw [hab' k]
    simp only [map_add, map_sum, map_smul, smul_eq_mul, hcirc _ (hc k).1, mul_zero,
      sum_const_zero, zero_add, (chainPairing_coords hT B (hab k) _).1,
      (chainPairing_coords hT B (hab k) _).2]
    rw [Finset.sum_eq_single k (fun j _ hj => by
      rw [(ha' k j hj.symm).1, (ha' k j hj.symm).2]; ring) (by simp)]
    ring
  -- the coordinates of the whole family
  let C₂ := fromBlocks (diagonal fun k => a k k) (diagonal fun k => b k k)
    (diagonal fun k => a' k k) (diagonal fun k => b' k k)
  let Cc := fromBlocks (1 : Matrix (OtherVertex v₀) (OtherVertex v₀) ℂ) 0
    (Matrix.of (Sum.elim γ γ')) C₂
  let Cx : Matrix σ (OtherVertex v₀ ⊕ (T.Cusp ⊕ T.Cusp)) ℂ :=
    Matrix.of fun i j => q i (Sum.inl j)
  let Q : Matrix σ σ ℂ := Matrix.of fun i j => q i (Sum.inr (eσ j))
  have hrow : ∀ (d : T.Cusp → FaceCorner T → ℂ) (g : T.Cusp → OtherVertex v₀ → ℂ)
      (u w : T.Cusp → T.Cusp → ℂ), (∀ k j, k ≠ j → u k j = 0 ∧ w k j = 0) →
      (∀ k, d k = ∑ v, g k v • cuspCircle T ℂ v.1 +
        ∑ j, (u k j • (fun y => (B.m j y : ℂ)) + w k j • fun y => (B.l j y : ℂ))) →
      ∀ k y, d k y = (∑ v, g k v * cuspCircle T ℂ v.1 y) +
        ((∑ j, diagonal (fun k => u k k) k j * (B.m j y : ℂ)) +
          ∑ j, diagonal (fun k => w k k) k j * (B.l j y : ℂ)) := by
    intro d g u w hz hd k y
    have e := congrFun (hd k) y
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e
    rw [e, sum_add_distrib]
    congr 2 <;> refine sum_congr rfl fun j _ => ?_
    all_goals
      rcases eq_or_ne k j with rfl | h
      · rw [diagonal_apply_eq]
      · simp [diagonal_apply_ne _ h, hz k j h]
  have h₁ : (Matrix.of fun i j => chainFamily v₀ c c' x i (e₁ j)) =
      fromBlocks Cc 0 Cx Q * A₁.map (fun z : ℤ => (z : ℂ)) := by
    ext i j
    have hcirc : ∀ v : OtherVertex v₀, ((cuspCircle T ℤ v.1 (e₁ j) : ℤ) : ℂ) =
        cuspCircle T ℂ v.1 (e₁ j) := fun v => congrFun (intCast_cuspCircle v.1) _
    rw [mul_apply]
    rcases i with (v | k | k) | i
    · simp [Fintype.sum_sum_type, hA₁, f₁, chainFamily, segmentFamily, Cc, C₂, hcirc, one_apply]
    · simp [Fintype.sum_sum_type, hA₁, f₁, chainFamily, segmentFamily, Cc, C₂, hcirc,
        hrow c γ a b ha hab k]
    · simp [Fintype.sum_sum_type, hA₁, f₁, chainFamily, segmentFamily, Cc, C₂, hcirc,
        hrow c' γ' a' b' ha' hab' k]
    · have e := (congrFun (hq i) (e₁ j)).symm
      simp only [Fintype.linearCombination_apply, Fintype.sum_sum_type, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul] at e
      rw [← Equiv.sum_comp eσ] at e
      simp [Fintype.sum_sum_type, hA₁, f₁, chainFamily, Cx, Q, e]
  have h₀ : (Matrix.of fun i j => boundaryFamily p x i (e₀ j)) =
      fromBlocks Q 0 0 1 * A₀.map (fun z : ℤ => (z : ℂ)) := by
    ext i j
    rw [mul_apply]
    rcases i with i | k
    · have e := (congrFun (congrArg (cornerBoundary T ℂ) (hq i)) (e₀ j)).symm
      have hm0 : ∀ z : FaceCorner T → ℤ, cornerBoundary T ℤ z = 0 →
          cornerBoundary T ℂ (fun y => (z y : ℂ)) (e₀ j) = 0 := fun z hz => by
        simp [intCast_cornerBoundary, hz]
      simp only [Fintype.linearCombination_apply, Fintype.sum_sum_type, map_add, map_sum, map_smul,
        segmentFamily, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, hm0 _ (B.cycle_m _).1, hm0 _ (B.cycle_l _).1,
        hm0 _ (cornerBoundary_cuspCircle hT.1 _), mul_zero, sum_const_zero, zero_add] at e
      rw [← Equiv.sum_comp eσ] at e
      simp [Fintype.sum_sum_type, hA₀, f₀, boundaryFamily, pointFamily, Q, e,
        intCast_cornerBoundary]
    · simp [Fintype.sum_sum_type, hA₀, f₀, boundaryFamily, pointFamily, one_apply,
        Pi.single_apply]
      exact (Eq.trans (Finset.sum_eq_single k (fun x _ hx => by simp [Ne.symm hx]) (by simp))
        (by simp)).symm
  have hdet : C₂.det = ∏ k, chainPairing (c k) (c' k) / 2 := by
    rw [det_fromBlocks_diagonal]
    exact prod_congr rfl fun k _ => by rw [hpair k]; ring
  have g₁ : (Matrix.of fun i => chainFamily v₀ c c' x (e₁.symm i)).det =
      C₂.det * Q.det * (A₁.det : ℂ) := by
    rw [show (Matrix.of fun i => chainFamily v₀ c c' x (e₁.symm i)) =
        (Matrix.of fun i j => chainFamily v₀ c c' x i (e₁ j)).submatrix e₁.symm e₁.symm by
      ext i j; simp, det_submatrix_equiv_self, h₁, det_mul, det_fromBlocks_zero₁₂,
      det_fromBlocks_zero₁₂, det_one, one_mul, Int.cast_det]
  have g₀ : (Matrix.of fun i => boundaryFamily p x (e₀.symm i)).det = Q.det * (A₀.det : ℂ) := by
    rw [show (Matrix.of fun i => boundaryFamily p x (e₀.symm i)) =
        (Matrix.of fun i j => boundaryFamily p x i (e₀ j)).submatrix e₀.symm e₀.symm by
      ext i j; simp, det_submatrix_equiv_self, h₀, det_mul, det_fromBlocks_zero₁₂, det_one,
      mul_one, Int.cast_det]
  have hsq : (A₀.det : ℂ) * A₀.det = 1 := by rcases hd₀ with h | h <;> rw [h] <;> norm_num
  rw [g₁, g₀, hdet, Int.cast_mul]
  linear_combination (-((∏ k, chainPairing (c k) (c' k) / 2) * Q.det * (A₁.det : ℂ))) * hsq

end SpineCalculus.OneLoop

end
