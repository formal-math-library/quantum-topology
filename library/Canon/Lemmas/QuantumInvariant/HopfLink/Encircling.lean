/-
A strand that encircles another, for the modules of a quantum group.
-/
import Canon.Lemmas.QuantumInvariant.BlockRep
import Canon.Lemmas.QuantumInvariant.HopfLink.LowestWeight
import Canon.Lemmas.QuantumInvariant.LowestWeight

/-!
# Encircling a strand

In a sum of highest weight modules, the partial trace over the block of colour `y` of the square of
the braiding is a scalar on the block of colour `x`.  It is read off at the lowest weight `w₀ x`.

## Main definitions

* `QuantumGroup.blockProj col x`: the projection onto the block of colour `x`.

## Main results

* `QuantumGroup.exists_lowest_of_block`: a lowest weight vector of a block.
* `QuantumGroup.twistedTrace_braiding_sq_mulVec`: the scalar.
-/

open scoped Kronecker

namespace QuantumGroup

open QuantumInvariant

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {K : Type*} [Field K]
  {s : Kˣ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K}

/-- Below the lowest weight of an irreducible highest weight module there are no weights. -/
theorem weightVectors_weightWord_sub_simpleRoot (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    {wt : I → ℤ} (hρ : IsLinkValue.IsHighestWeightSum C s ρ fun _ => wt) {w₀ : List I}
    (hw₀ : C.IsLongestWord w₀) (i : I) :
    weightVectors C s ρ (C.weightWord w₀ wt - C.simpleRoot i) = ⊥ := by
  have hC := hw₀.isFiniteType
  by_contra hbot
  have h1 := weightVectors_weightWord_ne_bot hq (hρ.iSup_weightVectors_eq_top hq) w₀.reverse hbot
  obtain ⟨β, hβ, hβeq⟩ := exists_toWeight_of_weightVectors_ne_bot hq hρ h1
  obtain ⟨γ, hγ, hγeq⟩ := CartanDatum.IsLongestWord.exists_weightWord_toWeight C hw₀ hβ
  have h2 := congrArg (C.weightWord w₀) hβeq
  rw [CartanDatum.weightWord_weightWord_reverse, CartanDatum.weightWord_sub, hγeq,
    sub_right_inj, ← CartanDatum.toWeight_single] at h2
  have h7 := hγ i
  rw [← hC.toWeight_injective h2] at h7
  simp at h7

variable {col : ι → I → ℤ}

/-- The projection onto the basis vectors of one colour. -/
def blockProj (col : ι → I → ℤ) (x : I → ℤ) : Matrix ι ι K :=
  Matrix.diagonal fun a => if col a = x then 1 else 0

/-- The projection onto the basis vectors of one colour commutes with the module. -/
theorem map_mul_blockProj (hρ : IsLinkValue.IsHighestWeightSum C s ρ col) (x : I → ℤ)
    (u : Uq K (s ^ C.index) (RootDatum.rootLattice C)) :
    ρ u * blockProj col x = blockProj col x * ρ u :=
  mul_diagonal_comp_of_mem_blockSubring (fun a b hab => hρ.1 u a b hab)
    fun y => if y = x then (1 : K) else 0

omit [DecidableEq I] in
/-- The projection onto the basis vectors of one colour on a vector. -/
theorem blockProj_mulVec (x : I → ℤ) (v : ι → K) (a : ι) :
    (blockProj col x : Matrix ι ι K).mulVec v a = if col a = x then v a else 0 := by
  rw [blockProj, Matrix.mulVec_diagonal, ite_mul, one_mul, zero_mul]

/-- The projection onto the basis vectors of one colour commutes with the weight projections. -/
theorem weightProj_mul_blockProj (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hρ : IsLinkValue.IsHighestWeightSum C s ρ col) (x ν : I → ℤ) :
    weightProj C s ρ ν * blockProj col x = blockProj col x * weightProj C s ρ ν :=
  mul_diagonal_comp_of_mem_blockSubring (weightProj_mem_blockSubring C s ρ hq
    (hρ.iSup_weightVectors_eq_top hq) (fun u a b hab => hρ.1 u a b hab) ν)
    fun y => if y = x then (1 : K) else 0

/-- **A lowest weight vector of a block.**  The block of colour `x` of a sum of highest weight
modules has a vector, not zero, of the weight `w₀ x` that every `F_i` kills, and no vector of the
weights `w₀ x - α_i`. -/
theorem exists_lowest_of_block (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hρ : IsLinkValue.IsHighestWeightSum C s ρ col) {w₀ : List I} (hw₀ : C.IsLongestWord w₀)
    {x : I → ℤ} (hx : ∃ a, col a = x) :
    (∃ z : ι → K, z ≠ 0 ∧ (∀ b, col b ≠ x → z b = 0) ∧
      IsWeightVector C s ρ (C.weightWord w₀ x) z ∧
      ∀ i, (ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)).mulVec z = 0) ∧
    ∀ i, weightProj C s ρ (C.weightWord w₀ x - C.simpleRoot i) * blockProj col x = 0 := by
  have hW := hρ.iSup_weightVectors_eq_top hq
  have hblock : ∀ u, ρ u ∈ blockSubring col := fun u a b hab => hρ.1 u a b hab
  obtain ⟨ρ', hρρ', hρ', -⟩ := exists_blockRep C s ρ hq col hρ x
  have he : Function.Injective (Subtype.val : {a : ι // col a = x} → ι) := Subtype.val_injective
  have hrange : ∀ a, a ∈ Set.range (Subtype.val : {a : ι // col a = x} → ι) ↔ col a = x :=
    fun a => ⟨fun ⟨b, hb⟩ => hb ▸ b.2, fun h => ⟨⟨a, h⟩, rfl⟩⟩
  have hsub : ∀ u, ρ' u = (ρ u).submatrix Subtype.val Subtype.val := fun u =>
    Matrix.ext fun a b => hρρ' u a b
  have hzero : ∀ (ν : I → ℤ) (v : ι → K), weightVectors C s ρ' ν = ⊥ →
      IsWeightVector C s ρ ν v → (∀ b, col b ≠ x → v b = 0) → v = 0 := by
    intro ν v hν hv hv0
    have hve : v = Function.extend Subtype.val (fun b : {a : ι // col a = x} => v b) 0 := by
      funext a
      by_cases ha : col a = x
      · exact (he.extend_apply (fun b : {a : ι // col a = x} => v b) 0 ⟨a, ha⟩).symm
      · rw [hv0 a ha, Function.extend_apply' _ _ _ fun h => ha ((hrange a).1 h), Pi.zero_apply]
    rw [hve, isWeightVector_extend_iff C s ρ ρ' he hrange hblock hsub] at hv
    have h1 : (fun b : {a : ι // col a = x} => v b) ∈ weightVectors C s ρ' ν := hv
    rw [hν, Submodule.mem_bot] at h1
    rw [hve, h1, extend_zero_zero]
  have hbelow := weightVectors_weightWord_sub_simpleRoot hq hρ' hw₀
  refine ⟨?_, fun i => ?_⟩
  · obtain ⟨a, ha⟩ := hx
    obtain ⟨⟨z₀, hz₀, -, hz₀wt, -⟩, -⟩ := hρ'.2 ⟨a, ha⟩
    have hwt : weightVectors C s ρ' x ≠ ⊥ := fun h => hz₀ (by
      have h1 : z₀ ∈ weightVectors C s ρ' x := hz₀wt
      rwa [h, Submodule.mem_bot] at h1)
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (weightVectors_weightWord_ne_bot hq (hρ'.iSup_weightVectors_eq_top hq) w₀ hwt)
    refine ⟨Function.extend Subtype.val z 0, fun h0 => hz0 (extend_zero_injective he
      (h0.trans (extend_zero_zero _).symm)), fun b hb => Function.extend_apply' _ _ _ fun h =>
        hb ((hrange b).1 h), (isWeightVector_extend_iff C s ρ ρ' he hrange hblock hsub _ z).2 hz,
      fun i => ?_⟩
    rw [mulVec_extend he hrange (hblock _), ← hsub]
    have h1 := F_mulVec_mem_weightVectors hz i
    rw [hbelow i, Submodule.mem_bot] at h1
    rw [h1, extend_zero_zero]
  · refine matrix_ext_of_mulVec fun v => ?_
    rw [Matrix.zero_mulVec]
    refine hzero _ _ (hbelow i) ?_ fun b hb => ?_
    · rw [← Matrix.mulVec_mulVec]
      exact weightProj_mulVec_mem _ _
    · rw [weightProj_mul_blockProj hq hρ, ← Matrix.mulVec_mulVec, blockProj_mulVec, if_neg hb]

/-- The braiding exchanges the diagonal matrices that are constant on the colours. -/
theorem diagonal_kronecker_mul_braiding (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hρ : IsLinkValue.IsHighestWeightSum C s ρ col) {w₀ : List I} (hw₀ : C.IsLongestWord w₀)
    (φ ψ : (I → ℤ) → K) :
    (Matrix.diagonal (φ ∘ col) ⊗ₖ Matrix.diagonal (ψ ∘ col)) * braiding C s ρ ρ w₀ =
      braiding C s ρ ρ w₀ * (Matrix.diagonal (ψ ∘ col) ⊗ₖ Matrix.diagonal (φ ∘ col)) := by
  obtain ⟨hex, -⟩ := braiding_exchange_and_isUnit C s ρ hq hρ w₀ hw₀
  ext p q
  rw [Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_kronecker_diagonal,
    Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : braiding C s ρ ρ w₀ p q = 0
  · rw [h, mul_zero, zero_mul]
  · obtain ⟨h1, h2⟩ := hex p q h
    simp only [Function.comp_apply, h1, h2]
    ring

/-- **Encircling a strand.**  On the block of colour `x` the partial trace over the block of
colour `y` of the square of the braiding, twisted by `K_{-2ρ}`, is the scalar
`∑ ν, dim V_y(ν) v ^ (2 (w₀ x, ν) - (2ρ, ν))`, written as a trace. -/
theorem twistedTrace_braiding_sq_mulVec (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hρ : IsLinkValue.IsHighestWeightSum C s ρ col) {w₀ : List I} (hw₀ : C.IsLongestWord w₀)
    {x : I → ℤ} (hx : ∃ a, col a = x) (y : I → ℤ) {v : ι → K} (hv : ∀ b, col b ≠ x → v b = 0) :
    (twistedTrace (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) *
        blockProj col y) (braiding C s ρ ρ w₀ * braiding C s ρ ρ w₀)).mulVec v =
      (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) * blockProj col y *
        weightScalar C s ρ fun ν =>
          ((s ^ (2 * C.scaledWeightForm (C.weightWord w₀ x) ν) : Kˣ) : K)).trace • v := by
  have hW := hρ.iSup_weightVectors_eq_top hq
  have hC := hw₀.isFiniteType
  have hbr := isBraiding_braiding C s hq ρ col hρ w₀ hw₀
  obtain ⟨⟨z, hz0, hzx, hz, hzF⟩, hlow⟩ := exists_lowest_of_block hq hρ hw₀ hx
  set κ := C.weightWord w₀ x
  set c := braiding C s ρ ρ w₀ with hc
  set G := ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) with hG
  set T := twistedTrace (G * blockProj col y) (c * c) with hT
  have hcomm := map_mul_blockProj (K := K) hρ
  -- the partial trace commutes with the quantum group
  have hTρ : ∀ u, T * ρ u = ρ u * T := by
    have h1 : T = twistedTrace G ((1 : Matrix ι ι K) ⊗ₖ blockProj col y * (c * c)) :=
      (twistedTrace_one_kronecker_mul _ _ _).symm
    have h2 : ∀ A : Matrix (ι × ι) (ι × ι) K, c * A = A * c →
        (1 : Matrix ι ι K) ⊗ₖ blockProj col y * A = A * (1 : Matrix ι ι K) ⊗ₖ blockProj col y →
        (1 : Matrix ι ι K) ⊗ₖ blockProj col y * (c * c) * A =
          A * ((1 : Matrix ι ι K) ⊗ₖ blockProj col y * (c * c)) := fun A hA hA' => by
      rw [mul_assoc, mul_assoc, hA, ← mul_assoc c, hA, mul_assoc A, ← mul_assoc, hA', mul_assoc]
    rw [h1]
    refine twistedTrace_mul_map hC (fun i => h2 _ (hbr.1 i) ?_) (fun i => h2 _ (hbr.2.1 i) ?_)
      fun γ => h2 _ (hbr.2.2.1 γ) ?_
    · rw [tensorE, mul_add, add_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hcomm]
      simp only [one_mul, mul_one]
    · rw [tensorF, mul_add, add_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hcomm, hcomm]
      simp only [one_mul, mul_one]
    · rw [tensorK, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hcomm]
      simp only [one_mul, mul_one]
  -- and with the projection onto the colour
  have hTx : blockProj col x * T = T * blockProj col x := by
    have h1 := diagonal_kronecker_mul_braiding hq hρ hw₀ (fun y => if y = x then (1 : K) else 0)
      fun _ => 1
    have h2 := diagonal_kronecker_mul_braiding hq hρ hw₀ (fun _ => 1) fun y =>
      if y = x then (1 : K) else 0
    have e : (Matrix.diagonal ((fun _ => (1 : K)) ∘ col) : Matrix ι ι K) = 1 :=
      Matrix.diagonal_one
    rw [e] at h1 h2
    rw [hT, ← twistedTrace_kronecker_one_mul, ← twistedTrace_mul_kronecker_one]
    congr 1
    rw [← mul_assoc]
    refine (congrArg (· * c) h1).trans ?_
    rw [mul_assoc, mul_assoc]
    exact congrArg (c * ·) h2
  set P := weightProj C s ρ κ * blockProj col x with hP
  have hzz : (blockProj col x : Matrix ι ι K).mulVec z = z := funext fun b => by
    rw [blockProj_mulVec]
    split_ifs with hb
    · rfl
    · exact (hzx b hb).symm
  have hPz : P.mulVec z = z := by
    rw [hP, ← Matrix.mulVec_mulVec, hzz]
    exact weightProj_mulVec_of_mem hq hW hz
  have hTz : IsWeightVector C s ρ κ (T.mulVec z) := fun i => by
    rw [Matrix.mulVec_mulVec, ← hTρ, ← Matrix.mulVec_mulVec, hz i, Matrix.mulVec_smul]
  have hPT : P.mulVec (T.mulVec z) = T.mulVec z := by
    rw [hP, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec z, hTx, ← Matrix.mulVec_mulVec, hzz]
    exact weightProj_mulVec_of_mem hq hW hTz
  have key := mul_twistedTrace_braiding_sq_mulVec hq hW hw₀ (P := P) (fun ν => ?_) (fun i => ?_)
    hz0 hz hzF hPz (G * blockProj col y)
  · rw [← hc, ← hT, ← Matrix.mulVec_mulVec, hPT] at key
    obtain ⟨b, hb⟩ : ∃ b, z b ≠ 0 := by
      by_contra h
      push Not at h
      exact hz0 (funext h)
    have hbx : col b = x := by
      by_contra h
      exact hb (hzx b h)
    obtain ⟨u, rfl⟩ := (hρ.2 b).2 z hz0 (fun a ha => hzx a (hbx ▸ ha)) v fun a ha =>
      hv a (hbx ▸ ha)
    rw [Matrix.mulVec_mulVec, hTρ, ← Matrix.mulVec_mulVec, key, Matrix.mulVec_smul]
  · rw [hP, mul_assoc, ← weightProj_mul_blockProj hq hρ, ← mul_assoc, weightProj_mul hq hW]
    by_cases h : ν = κ
    · rw [if_pos h.symm, if_pos h, h]
    · rw [if_neg (Ne.symm h), if_neg h, zero_mul]
  · have h := E_mul_weightProj (ρ := ρ) hq hW i (κ - C.simpleRoot i)
    rw [sub_add_cancel] at h
    rw [hP, mul_assoc, ← hcomm, ← mul_assoc, ← h, mul_assoc, hlow i, mul_zero]

end QuantumGroup
