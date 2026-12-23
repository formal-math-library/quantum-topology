import Canon.Other.Proofs.Lemmas.Algebra.Lie.Serre.Roots
import Mathlib.Algebra.Lie.Killing
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Trace

/-!
# Invariant forms on Serre's Lie algebra in finite type

An invariant symmetric form that is non-zero on every pair `(e i, f i)` is non-degenerate. The
Killing form is one, so the Lie algebra has non-degenerate Killing form, and for prescribed values
on these pairs with the symmetry of the Cartan matrix an invariant form exists.
-/

noncomputable section

namespace Canon.SerreAlgebra

open Finsupp LinearMap

variable {I : Type*} [DecidableEq I] {D : CartanDatum I} {k : Type*} [Field k] [CharZero k]

omit [DecidableEq I] in
/-- The Cartan matrix of finite type is invertible over `k`. -/
theorem eq_zero_of_cartan_mulVec [Fintype I] (hD : D.IsFiniteType) {c : I → k}
    (h : ∀ i, ∑ j, (D.a i j : k) * c j = 0) : c = 0 := by
  classical
  have hdet : (Matrix.of D.a).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    refine hv ?_
    have := eq_of_coroot_eq hD (γ := equivFunOnFinite.symm v) (δ := 0) fun i => by
      have e := congrFun hv0 i
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at e
      rw [map_zero, ← e]
      simp [CartanDatum.rootLattice, linearCombination_apply, sum_fintype, mul_comm]
    exact funext fun i => by simpa using DFunLike.congr_fun this i
  by_contra hc
  have hdetk : ((Matrix.of D.a).map (Int.castRingHom k)).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.1 ⟨c, hc, funext fun i => by
      simpa [Matrix.mulVec, dotProduct] using h i⟩
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at hdetk
  exact hdet (Int.cast_eq_zero.1 hdetk)

/-- The `h i` are linearly independent. -/
theorem linearIndependent_genH (hD : D.IsFiniteType) :
    LinearIndependent k (genH k (Matrix.of D.a)) := by
  have := hD.1
  cases nonempty_fintype I
  refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
  refine congrFun (eq_zero_of_cartan_mulVec hD (c := fun i => (D.d i : k)⁻¹ * c i) fun j => ?_) i
    |> fun h => by
      have hd : (D.d i : k) ≠ 0 := Nat.cast_ne_zero.2 (D.d_pos i).ne'
      simpa [hd] using h
  have h1 := congrArg (fun x => ⁅x, genE k (Matrix.of D.a) j⁆) hc
  simp only [sum_lie, smul_lie, zero_lie,
    (isSerreFamily_gen (k := k) (A := Matrix.of D.a)).lie_H_E, Matrix.of_apply,
    ← Int.cast_smul_eq_zsmul k, smul_smul, ← Finset.sum_smul, smul_eq_zero, genE_ne_zero D k j,
    or_false] at h1
  have hdj : (D.d j : k) ≠ 0 := Nat.cast_ne_zero.2 (D.d_pos j).ne'
  refine (mul_eq_zero.1 (?_ : (D.d j : k) * ∑ l, (D.a j l : k) * ((D.d l : k)⁻¹ * c l) = 0))
    |>.resolve_left hdj
  rw [← h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hs : (D.d j : k) * (D.a j l : k) = (D.d l : k) * (D.a l j : k) := by
    exact_mod_cast congrArg (Int.cast : ℤ → k) (D.symmetrizable j l)
  have hdl : (D.d l : k) ≠ 0 := Nat.cast_ne_zero.2 (D.d_pos l).ne'
  rw [← mul_assoc, hs]
  field_simp

variable {B : D.lieAlgebra k →ₗ[k] D.lieAlgebra k →ₗ[k] k}

omit [CharZero k] in
/-- The values of an invariant form on the `h`. -/
theorem form_genH (hinv : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆) (i j : I) :
    B (genH k (Matrix.of D.a) i) (genH k (Matrix.of D.a) j) =
      (D.a j i : k) * B (genE k (Matrix.of D.a) i) (genF k (Matrix.of D.a) i) := by
  have hs := isSerreFamily_gen (k := k) (A := Matrix.of D.a)
  conv_lhs => arg 1; arg 2; rw [← hs.lie_E_F_self i]
  rw [hinv, ← lie_skew, hs.lie_H_F, neg_neg, ← Int.cast_smul_eq_zsmul k, map_smul,
    Matrix.of_apply, smul_eq_mul]

/-- An invariant symmetric form pairs a degree only with its negative. -/
theorem form_eq_zero_of_add_ne_zero (hD : D.IsFiniteType)
    (hinv : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆) {γ δ : I →₀ ℤ} {x y : D.lieAlgebra k}
    (hx : x ∈ piece D k γ) (hy : y ∈ piece D k δ) (h : γ + δ ≠ 0) : B x y = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, D.rootLattice.coroot i (γ + δ) ≠ 0 := by
    by_contra hc
    exact h (eq_of_coroot_eq hD fun i => by simpa using not_not.1 fun e => hc ⟨i, e⟩)
  have e : B ⁅genH k (Matrix.of D.a) i, x⁆ y = -B x ⁅genH k (Matrix.of D.a) i, y⁆ := by
    rw [← lie_skew, map_neg, LinearMap.neg_apply, hinv]
  rw [lie_genH_of_mem hx, lie_genH_of_mem hy, ← Int.cast_smul_eq_zsmul k,
    ← Int.cast_smul_eq_zsmul k, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul,
    smul_eq_mul, eq_neg_iff_add_eq_zero, ← add_mul, ← Int.cast_add, ← map_add] at e
  exact (mul_eq_zero.1 e).resolve_left (by exact_mod_cast hi)

/-- In a non-negative degree only zero is orthogonal to the opposite degree. -/
theorem eq_zero_of_orth_nonneg (hD : D.IsFiniteType)
    (hinv : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆)
    (hb : ∀ i, B (genE k (Matrix.of D.a) i) (genF k (Matrix.of D.a) i) ≠ 0) {γ : I →₀ ℤ}
    (hγ : 0 ≤ γ) {x : D.lieAlgebra k} (hx : x ∈ piece D k γ)
    (horth : ∀ y ∈ piece D k (-γ), B x y = 0) : x = 0 := by
  classical
  suffices h : ∀ (N : ℕ) (γ : I →₀ ℤ), (γ.sum fun _ n => n) ≤ N → 0 ≤ γ → ∀ x ∈ piece D k γ,
      (∀ y ∈ piece D k (-γ), B x y = 0) → x = 0 from
    h _ γ (Int.self_le_toNat _) hγ x hx horth
  intro N
  induction N with
  | zero =>
    intro γ hN hpos x hx horth
    have hγ0 : γ = 0 := by
      by_contra h0
      obtain ⟨i, hi, -⟩ := exists_coroot_pos hD hpos h0
      have : γ i ≤ γ.sum fun _ n => n :=
        Finset.single_le_sum (fun j _ => hpos j) (Finsupp.mem_support_iff.2 hi.ne')
      omega
    subst hγ0
    have := hD.1
    cases nonempty_fintype I
    obtain ⟨c, rfl⟩ := Submodule.mem_span_range_iff_exists_fun k |>.1 (piece_zero_le hx)
    have hc : c = 0 := by
      refine funext fun l => ?_
      have hz : (fun i => c i * B (genE k (Matrix.of D.a) i) (genF k (Matrix.of D.a) i)) = 0 :=
        eq_zero_of_cartan_mulVec hD fun j => by
          have e := horth (genH k (Matrix.of D.a) j) (by rw [neg_zero]; exact genH_mem j)
          simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, form_genH hinv,
            smul_eq_mul] at e
          rw [← e]
          exact Finset.sum_congr rfl fun i _ => by ring
      exact (mul_eq_zero.1 (congrFun hz l)).resolve_right (hb l)
    simp [hc]
  | succ N ih =>
    intro γ hN hpos x hx horth
    by_cases h0 : γ = 0
    · refine ih γ ?_ hpos x hx horth
      simp [h0]
    obtain ⟨i, hi, hn⟩ := exists_coroot_pos hD hpos h0
    by_cases hmult : γ = single i (γ i)
    · obtain ⟨h1, h2⟩ := piece_single_le (D := D) (k := k) i hi
      by_contra hx0
      have hm : γ i = 1 := h2 (hmult ▸ (Submodule.ne_bot_iff _).2 ⟨x, hx, hx0⟩)
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (h1 (hmult ▸ hx))
      have e := horth (genF k (Matrix.of D.a) i) (by
        rw [hmult, hm]
        exact genF_mem i)
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at e
      rw [(mul_eq_zero.1 e).resolve_right (hb i), zero_smul] at hx0
      exact hx0 rfl
    have hz : ⁅genF k (Matrix.of D.a) i, x⁆ = 0 := by
      refine ih (γ - single i 1) ?_ (fun j => ?_) _ (lie_genF_mem hx i) fun y hy => ?_
      · rw [sub_eq_add_neg, ← single_neg, sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          sum_single_index rfl]
        omega
      · simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_sub, Pi.sub_apply]
        rcases eq_or_ne j i with rfl | hji
        · rw [single_eq_same]; omega
        · rw [single_eq_of_ne hji, sub_zero]; exact hpos j
      · rw [← lie_skew, map_neg, LinearMap.neg_apply, hinv, neg_eq_zero]
        refine horth _ ?_
        convert lie_genF_mem hy i using 2
        abel
    obtain ⟨n, hn'⟩ : ∃ n : ℕ, D.rootLattice.coroot i γ = (n + 1 : ℕ) :=
      ⟨(D.rootLattice.coroot i γ).toNat - 1, by omega⟩
    exact eq_zero_of_ad_genF_pow_eq_zero i hn' hx
      (by rw [pow_succ, Module.End.mul_apply, LieAlgebra.ad_apply, hz, map_zero])

/-- An invariant symmetric form that is non-zero on every pair `(e i, f i)` is non-degenerate. -/
theorem eq_zero_of_form (hD : D.IsFiniteType) (hsymm : ∀ x y, B x y = B y x)
    (hinv : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆)
    (hb : ∀ i, B (genE k (Matrix.of D.a) i) (genF k (Matrix.of D.a) i) ≠ 0) {x : D.lieAlgebra k}
    (hx : ∀ y, B x y = 0) : x = 0 := by
  classical
  have hhom : ∀ γ, ∀ z ∈ piece D k γ, (∀ y ∈ piece D k (-γ), B z y = 0) → z = 0 := by
    intro γ z hz horth
    by_cases hz0 : z = 0
    · exact hz0
    rcases nonneg_or_nonpos_of_piece_ne_bot ((Submodule.ne_bot_iff _).2 ⟨z, hz, hz0⟩) with h | h
    · exact eq_zero_of_orth_nonneg hD hinv hb h hz horth
    · let τ := (chevalley D k).toLinearMap
      have h1 : chevalley D k z = 0 := by
        refine eq_zero_of_orth_nonneg (B := B.compl₁₂ τ τ) hD
          (fun a b c => ?_) (fun i => ?_) (neg_nonneg.2 h) (chevalley_mem hz) fun y hy => ?_
        · change B (chevalley D k ⁅a, b⁆) (chevalley D k c) =
            B (chevalley D k a) (chevalley D k ⁅b, c⁆)
          rw [LieHom.map_lie, LieHom.map_lie, hinv]
        · change B (chevalley D k _) (chevalley D k _) ≠ 0
          rw [(chevalley_gen i).2.1, (chevalley_gen i).2.2, map_neg, map_neg, LinearMap.neg_apply,
            neg_neg, hsymm]
          exact hb i
        · change B (chevalley D k (chevalley D k z)) (chevalley D k y) = 0
          rw [chevalley_chevalley]
          exact horth _ (by simpa using chevalley_mem hy)
      simpa [h1] using (chevalley_chevalley z).symm
  have hx' : x ∈ ⨆ γ, piece D k γ := (iSup_piece (D := D) (k := k)).symm ▸ Submodule.mem_top
  obtain ⟨c, hc, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ x).1 hx'
  refine Finset.sum_eq_zero fun γ hγ => hhom γ _ (hc γ) fun y hy => ?_
  have e := hx y
  rw [Finsupp.sum, map_sum, LinearMap.sum_apply, Finset.sum_eq_single γ ?_ fun h => absurd hγ h]
    at e
  · exact e
  · intro δ _ hδ
    exact form_eq_zero_of_add_ne_zero hD hinv (hc δ) hy (sub_ne_zero.2 hδ |> fun h => by
      rwa [← sub_eq_add_neg])

/-- The Killing form is non-zero on every pair `(e i, f i)`. -/
theorem killingForm_genE_genF_ne_zero (hD : D.IsFiniteType) (i : I) :
    killingForm k (D.lieAlgebra k) (genE k (Matrix.of D.a) i) (genF k (Matrix.of D.a) i) ≠ 0 := by
  classical
  have := finiteDimensional (k := k) hD
  have hs := isSerreFamily_gen (k := k) (A := Matrix.of D.a)
  intro h0
  have hK : killingForm k (D.lieAlgebra k) (genH k (Matrix.of D.a) i) (genH k (Matrix.of D.a) i) =
      0 := by
    rw [form_genH (B := killingForm k (D.lieAlgebra k))
      (fun x y z => LieModule.traceForm_apply_lie_apply k _ _ x y z), h0, mul_zero]
  set S : Set (D.lieAlgebra k) := {x | ∃ γ, x ∈ piece D k γ} with hS
  have hspan : Submodule.span k S = ⊤ := eq_top_iff.2 (iSup_piece (D := D) (k := k) ▸
    iSup_le fun γ x hx => Submodule.subset_span ⟨γ, hx⟩)
  obtain ⟨b, hbS, hbspan, hbli⟩ := exists_linearIndependent k S
  let bb := Module.Basis.mk hbli
    (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hbspan, hspan])
  choose deg hdeg using fun x : b => hbS x.2
  set c : b → ℤ := fun x => D.rootLattice.coroot i (deg x) with hcdef
  have hdiag : ∀ x : b, ⁅genH k (Matrix.of D.a) i, bb x⁆ = (c x : k) • bb x := fun x => by
    rw [Module.Basis.mk_apply, lie_genH_of_mem (hdeg x), Int.cast_smul_eq_zsmul]
  have := Module.Finite.finite_basis bb
  have := Fintype.ofFinite b
  rw [LieModule.traceForm_apply_apply, LinearMap.trace_eq_matrix_trace k bb, Matrix.trace] at hK
  have hsum : ((∑ x, c x ^ 2 : ℤ) : k) = 0 := by
    rw [← hK, Int.cast_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [LinearMap.toMatrix_apply, hdiag, pow_two, smul_smul]
  rw [Int.cast_eq_zero, Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg _] at hsum
  have had : LieAlgebra.ad k (D.lieAlgebra k) (genH k (Matrix.of D.a) i) = 0 :=
    bb.ext fun x => by simp [hdiag, pow_eq_zero_iff two_ne_zero |>.1 (hsum x (Finset.mem_univ x))]
  have e := LinearMap.congr_fun had (genE k (Matrix.of D.a) i)
  rw [LieAlgebra.ad_apply, hs.lie_H_E, Matrix.of_apply, D.a_self, LinearMap.zero_apply,
    ← Int.cast_smul_eq_zsmul k, smul_eq_zero] at e
  exact e.elim (by norm_num) (genE_ne_zero D k i)

/-- Serre's Lie algebra of a datum of finite type has non-degenerate Killing form. -/
theorem isKilling (hD : D.IsFiniteType) : LieAlgebra.IsKilling k (D.lieAlgebra k) := by
  refine ⟨eq_bot_iff.2 fun x hx => ?_⟩
  rw [LieSubmodule.mem_bot]
  refine eq_zero_of_form (B := killingForm k (D.lieAlgebra k)) hD
    (fun a b => LieModule.traceForm_comm k _ _ a b)
    (fun a b c => LieModule.traceForm_apply_lie_apply k _ _ a b c)
    (killingForm_genE_genF_ne_zero hD) fun y => ?_
  rw [LieModule.traceForm_comm]
  exact (LieIdeal.mem_killingCompl k _ _).1 hx y (LieSubmodule.mem_top y)

open Classical in
/-- The projection on the ideal of the generators whose index satisfies `p`, for `p` constant on
connected components. -/
def projection (p : I → Prop) (hp : ∀ i j, D.a i j ≠ 0 → (p i ↔ p j)) :
    D.lieAlgebra k →ₗ⁅k⁆ D.lieAlgebra k :=
  lift (A := Matrix.of D.a)
    (H := fun i => if p i then genH k (Matrix.of D.a) i else 0)
    (E := fun i => if p i then genE k (Matrix.of D.a) i else 0)
    (F := fun i => if p i then genF k (Matrix.of D.a) i else 0) <| by
    have hs := isSerreFamily_gen (k := k) (A := Matrix.of D.a)
    have hzero : ∀ {i j}, D.a i j = 0 ∨ (p i ↔ p j) := fun {i j} => by
      by_cases h : D.a i j = 0
      · exact Or.inl h
      · exact Or.inr (hp i j h)
    refine ⟨fun i j => ?_, fun i => ?_, fun i j h => ?_, fun i j => ?_, fun i j => ?_,
      fun i j => ?_, fun i j => ?_⟩
    · split_ifs <;> simp [hs.lie_H_H]
    · split_ifs <;> simp [hs.lie_E_F_self]
    · split_ifs <;> simp [hs.lie_E_F_ne i j h]
    · split_ifs with hi hj
      · exact hs.lie_H_E i j
      · simp
      · have h0 : D.a i j = 0 := hzero.resolve_right fun e => hi (e.2 ‹p j›)
        simp [h0]
      · simp
    · split_ifs with hi hj
      · exact hs.lie_H_F i j
      · simp
      · have h0 : D.a i j = 0 := hzero.resolve_right fun e => hi (e.2 ‹p j›)
        simp [h0]
      · simp
    · split_ifs <;> first
      | exact hs.serre_E i j
      | (simp only [lie_zero, zero_lie, Matrix.of_apply]; exact Function.iterate_fixed (by simp) _)
    · split_ifs <;> first
      | exact hs.serre_F i j
      | (simp only [lie_zero, zero_lie, Matrix.of_apply]; exact Function.iterate_fixed (by simp) _)

/-- For values `w` on the pairs `(e i, f i)` with the symmetry of the Cartan matrix there is an
invariant symmetric form. -/
theorem exists_invariantForm (hD : D.IsFiniteType) (w : I → k)
    (hw : ∀ i j, (D.a j i : k) * w i = (D.a i j : k) * w j) :
    ∃ B : D.lieAlgebra k →ₗ[k] D.lieAlgebra k →ₗ[k] k, (∀ x y, B x y = B y x) ∧
      (∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆) ∧
        ∀ i, B (genE k (Matrix.of D.a) i) (genF k (Matrix.of D.a) i) = w i := by
  classical
  have := finiteDimensional (k := k) hD
  have := hD.1
  cases nonempty_fintype I
  set K := killingForm k (D.lieAlgebra k) with hKdef
  have hKs : ∀ x y, K x y = K y x := fun x y => LieModule.traceForm_comm k _ _ x y
  have hKi : ∀ x y z, K ⁅x, y⁆ z = K x ⁅y, z⁆ := fun x y z =>
    LieModule.traceForm_apply_lie_apply k _ _ x y z
  set b := fun i => K (genE k (Matrix.of D.a) i) (genF k (Matrix.of D.a) i) with hbdef
  have hb : ∀ i, b i ≠ 0 := killingForm_genE_genF_ne_zero hD
  set r := fun i => w i / b i with hrdef
  have hcomp : ∀ i j, D.a i j ≠ 0 → r i = r j := fun i j hij => by
    have h1 := form_genH (B := K) hKi i j
    rw [hKs, form_genH (B := K) hKi j i] at h1
    have hji : (D.a j i : k) ≠ 0 := by exact_mod_cast fun e => hij (D.a_eq_zero_symm e)
    simp only [hrdef]
    rw [div_eq_div_iff (hb i) (hb j)]
    refine mul_left_cancel₀ hji ?_
    linear_combination (b j) * (hw i j) + (w j) * h1
  let p : k → D.lieAlgebra k →ₗ⁅k⁆ D.lieAlgebra k := fun c =>
    projection (fun i => r i = c) fun i j h => by rw [hcomp i j h]
  let T := Finset.univ.image r
  refine ⟨∑ c ∈ T, c • K.compl₁₂ (p c).toLinearMap (p c).toLinearMap, fun x y => ?_,
    fun x y z => ?_, fun i => ?_⟩
  · simp [LinearMap.sum_apply, hKs]
  · simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.compl₁₂_apply,
      LieHom.coe_toLinearMap, LieHom.map_lie, hKi]
  · simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.compl₁₂_apply,
      LieHom.coe_toLinearMap, p, projection, (lift_gen _ i).2.1, (lift_gen _ i).2.2]
    rw [Finset.sum_eq_single (r i)]
    · simp only [if_true, smul_eq_mul]
      exact div_mul_cancel₀ _ (hb i)
    · intro c _ hc
      simp [Ne.symm hc]
    · exact fun h => absurd (Finset.mem_image_of_mem r (Finset.mem_univ i)) h

end Canon.SerreAlgebra
