import Canon.Lemmas.Subfactor.Haagerup.FusionData
import Canon.Lemmas.Subfactor.Haagerup.FusionAbstract
import Canon.Lemmas.Subfactor.Haagerup.Index
import Canon.Lemmas.Subfactor.Haagerup.Outer
import Canon.Lemmas.Subfactor.HaagerupKeyLemma
import Canon.Lemmas.Subfactor.TwistedCube
import Canon.Lemmas.VonNeumann.TracialAF.Density

/-!
# The fusion rules of the model of the Haagerup subfactor

For an Izumi system `S` and a tracial datum `D` representing its twisted core by `π`, with
`D.tr ∘ π = S.Tr` and `π` onto, the model is the pair `N₀ = D.subAlg (S.algN π) ≤
M₀ = D.subAlg (S.algM π)` of von Neumann algebras. This file proves the hypotheses of the key
lemma `Subfactor.isPrincipalGraph_haagerup_of_fusion` for the model
(`Haagerup.IzumiSystem.exists_fusion`): with `S_θ` the bimodule of the automorphism `θ` of `N₀`
that extends `α₁`, and `Y` the kernel of the trace-preserving expectation,
`M₀ ≅ N₀ ⊕ Y`, `S_θ ⊗ S_θ ⊗ S_θ ≅ N₀`, `S_θ ⊗ Y ≅ Y ⊗ S_θ ⊗ S_θ`,
`Y ⊗ Y ≅ N₀ ⊕ Y ⊕ S_θ ⊗ Y ⊕ S_θ ⊗ S_θ ⊗ Y` and `S_θ ≇ N₀`.

The algebraic identities behind these isomorphisms are those of
`Haagerup.IzumiSystem.exists_fusion_families`, between 2×2 matrices over the algebra of the
system; here they are carried to the operators, and the two that quantify over all of `M₀` or
`N₀` are extended from the dense subalgebras by continuity for the norm at the cyclic vector.
-/

open Cuntz CategoryTheory MonoidalCategory Limits
open scoped InnerProductSpace ComplexConjugate ComplexOrder

namespace Subfactor

universe u

variable {M : Type u} [Ring M] [Algebra ℂ M]

/-- **The hypotheses of the key lemma from a twist, a finite basis and outerness.** In the
situation of `Subfactor.exists_fusion_of_twist`, if moreover no non-zero `r` of `N` satisfies
`a * r = r * θ a` for all `a` of `N`, then the bimodule `S` of `θ` and the kernel `Y` of `E`
satisfy `M ≅ N ⊕ Y`, `S ⊗ S ⊗ S ≅ N`, `S ⊗ Y ≅ Y ⊗ S ⊗ S`,
`Y ⊗ Y ≅ N ⊕ Y ⊕ S ⊗ Y ⊕ S ⊗ S ⊗ Y` and `S ≇ N`. -/
theorem exists_fusion_of_twist_of_outer (N : Subalgebra ℂ M) [Nontrivial ↥N] (E : M →ₗ[ℂ] M)
    (hEN : ∀ x, E x ∈ N) (hE1 : ∀ a ∈ N, E a = a) (hEl : ∀ a ∈ N, ∀ x, E (a * x) = a * E x)
    (hEr : ∀ a ∈ N, ∀ x, E (x * a) = E x * a)
    (θ : ↥N ≃ₐ[ℂ] ↥N) (hθ : ∀ n, θ (θ (θ n)) = n)
    (hout : ¬ ∃ r : ↥N, r ≠ 0 ∧ ∀ a : ↥N, a * r = r * θ a)
    {ι : Type} [Fintype ι] (u v t a : ι → M) (b : Fin 3 → ι → ι → M)
    (hv : ∀ i, E (v i) = 0) (ht : ∀ i, E (t i) = 0) (ha : ∀ i, E (a i) = 0)
    (hb : ∀ g l i, E (b g l i) = 0)
    (hbasis : ∀ y, E y = 0 → ∑ i, E (y * u i) * v i = y)
    (hT2 : ∀ k, ∀ n : ↥N, fusionTwist N E hEN θ u t (v k * n) = t k * (θ.symm n : ↥N))
    (hT3 : ∀ k, fusionTwist N E hEN θ u t (fusionTwist N E hEN θ u t (t k)) = v k)
    (ha1 : ∑ i, a i * v i = 1)
    (ha2 : ∀ g : Fin 3, g ≠ 0 → ∑ i, fusionPairing N E hEN θ u t g (a i) (v i) = 0)
    (hb1 : ∀ g l, ∑ i, b g l i * v i = if g = 0 then v l else 0)
    (hb2 : ∀ g l, ∀ g' : Fin 3, g' ≠ 0 →
      ∑ i, fusionPairing N E hEN θ u t g' (b g l i) (v i) = if g = g' then v l else 0)
    (hinv : ∀ k j i, E (v k * v j) * a i +
        ∑ g : Fin 3, ∑ l, E ((if g = 0 then v k * v j - E (v k * v j)
          else fusionPairing N E hEN θ u t g (v k) (v j)) * u l) * b g l i =
      v k * E (v j * u i)) :
    ∃ Sθ Y : BimodCatB ℂ ↥N,
      Nonempty (inclusionBimodule N ≅ 𝟙_ (BimodCatB ℂ ↥N) ⊞ Y) ∧
      Nonempty (Sθ ⊗ (Sθ ⊗ Sθ) ≅ 𝟙_ (BimodCatB ℂ ↥N)) ∧
      Nonempty (Sθ ⊗ Y ≅ Y ⊗ (Sθ ⊗ Sθ)) ∧
      Nonempty (Y ⊗ Y ≅ (𝟙_ (BimodCatB ℂ ↥N) ⊞ Y) ⊞ ((Sθ ⊗ Y) ⊞ ((Sθ ⊗ Sθ) ⊗ Y))) ∧
      IsEmpty (Sθ ≅ 𝟙_ (BimodCatB ℂ ↥N)) := by
  obtain ⟨Y, h1, h3, h4⟩ := exists_fusion_of_twist N E hEN hE1 hEl hEr θ hθ u v t a b hv ht ha hb
    hbasis hT2 hT3 ha1 ha2 hb1 hb2 hinv
    (algBimod (AlgHom.id ℂ ↥N) (θ : ↥N →ₐ[ℂ] ↥N)) rfl
  exact ⟨_, Y, h1, nonempty_twisted_cube_iso_unit (θ : ↥N →ₐ[ℂ] ↥N) hθ _ rfl, h3, h4,
    isEmpty_twisted_iso_unit θ hout _ rfl⟩

end Subfactor

namespace Haagerup

namespace IzumiSystem

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] (S : IzumiSystem A)

/-! ### The algebraic operations keep the big algebra -/

/-- The algebraic expectation of a matrix of the twisted core lies in the small algebra. -/
theorem expect_mem_smallAlg {T : Matrix (Fin 2) (Fin 2) A} (hT : T ∈ S.twistedCore) :
    S.expect T ∈ S.smallAlg :=
  S.Γ_zero_mem_smallAlg (S.mem_twistedCore_iff.mp hT).1

/-- The twist of the algebraic expectation of a matrix of the twisted core lies in the small
algebra. -/
theorem rowTwist_expect_mem_smallAlg (g : ZMod 3) {T : Matrix (Fin 2) (Fin 2) A}
    (hT : T ∈ S.twistedCore) : S.rowTwist g (S.expect T) ∈ S.smallAlg := by
  rw [expect, rowTwist_Γ_zero]
  exact S.Γ_zero_mem_smallAlg (S.α_mem_graded g 0 _ (S.mem_twistedCore_iff.mp hT).1)

variable {ι : Type} [Fintype ι] {u t : ι → Matrix (Fin 2) (Fin 2) A}

/-- The algebraic twist keeps the big algebra. -/
theorem twistAlg_mem_bigAlg (hu : ∀ l, u l ∈ S.bigAlg) (ht : ∀ l, t l ∈ S.bigAlg)
    {y : Matrix (Fin 2) (Fin 2) A} (hy : y ∈ S.bigAlg) : S.twistAlg u t y ∈ S.bigAlg :=
  sum_mem fun l _ => mul_mem (S.smallAlg_le_bigAlg (S.rowTwist_expect_mem_smallAlg 1
    (S.bigAlg_le_twistedCore (mul_mem hy (hu l))))) (ht l)

/-- The algebraic pairings keep the big algebra. -/
theorem pairAlg_mem_bigAlg (hu : ∀ l, u l ∈ S.bigAlg) (ht : ∀ l, t l ∈ S.bigAlg) (g : Fin 3)
    {y y' : Matrix (Fin 2) (Fin 2) A} (hy : y ∈ S.bigAlg) (hy' : y' ∈ S.bigAlg) :
    S.pairAlg u t g y y' ∈ S.bigAlg := by
  have hT : ∀ {z : Matrix (Fin 2) (Fin 2) A}, z ∈ S.bigAlg → S.twistAlg u t z ∈ S.bigAlg :=
    fun hz => S.twistAlg_mem_bigAlg hu ht hz
  have hE : ∀ {z : Matrix (Fin 2) (Fin 2) A}, z ∈ S.bigAlg → S.expect z ∈ S.bigAlg :=
    fun hz => S.smallAlg_le_bigAlg (S.expect_mem_smallAlg (S.bigAlg_le_twistedCore hz))
  fin_cases g
  · exact mul_mem hy hy'
  · exact hT (hT (sub_mem (mul_mem (hT hy) (hT (hT hy'))) (hE (mul_mem (hT hy) (hT (hT hy'))))))
  · exact hT (sub_mem (mul_mem (hT (hT hy)) (hT hy')) (hE (mul_mem (hT (hT hy)) (hT hy'))))

/-! ### Two estimates for the norm at the cyclic vector -/

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {D : TracialData K} (π : S.twistedCore →⋆ₐ[ℂ] D.alg)

/-- For operators `w`, `p`, `q` of the von Neumann algebra of a tracial datum and the
trace-preserving conditional expectation `E` onto the von Neumann algebra of `B`,
`‖E (w p) q Ω‖ ≤ ‖q‖ ‖p‖ ‖w Ω‖`. -/
theorem _root_.TracialData.norm_traceExpectation_mul_mul_apply_Ω_le (B : StarSubalgebra ℂ D.alg)
    {w p q : D.Space →L[ℂ] D.Space} (hw : w ∈ D.vnAlg) (hp : p ∈ D.vnAlg) (hq : q ∈ D.vnAlg) :
    ‖(VonNeumannAlgebra.traceExpectation (D.subAlg B) (fun x => ⟪D.Ω, x D.Ω⟫_ℂ) (w * p) * q)
      D.Ω‖ ≤ ‖q‖ * (‖p‖ * ‖w D.Ω‖) := by
  have hE : VonNeumannAlgebra.traceExpectation (D.subAlg B) (fun x => ⟪D.Ω, x D.Ω⟫_ℂ) (w * p) ∈
      D.vnAlg := TracialData.subAlg_le_vnAlg B
    (D.isTrace_vnAlg.traceExpectation_mem (TracialData.subAlg_le_vnAlg B) (mul_mem hw hp))
  calc ‖(VonNeumannAlgebra.traceExpectation (D.subAlg B) (fun x => ⟪D.Ω, x D.Ω⟫_ℂ) (w * p) * q)
        D.Ω‖
      ≤ ‖q‖ * ‖VonNeumannAlgebra.traceExpectation (D.subAlg B) (fun x => ⟪D.Ω, x D.Ω⟫_ℂ)
          (w * p) D.Ω‖ := D.norm_mul_apply_Ω_le hE hq
    _ ≤ ‖q‖ * ‖(w * p) D.Ω‖ := mul_le_mul_of_nonneg_left
        (TracialData.norm_traceExpectation_apply_Ω_le B (mul_mem hw hp)) (norm_nonneg _)
    _ ≤ ‖q‖ * (‖p‖ * ‖w D.Ω‖) := mul_le_mul_of_nonneg_left (D.norm_mul_apply_Ω_le hw hp)
        (norm_nonneg _)

/-- An operator of the von Neumann algebra of a tracial datum minus its trace-preserving
expectation onto the von Neumann algebra of `B` has norm at `Ω` at most twice that of the
operator. -/
theorem _root_.TracialData.norm_sub_traceExpectation_apply_Ω_le (B : StarSubalgebra ℂ D.alg)
    {w : D.Space →L[ℂ] D.Space} (hw : w ∈ D.vnAlg) :
    ‖(w - VonNeumannAlgebra.traceExpectation (D.subAlg B) (fun x => ⟪D.Ω, x D.Ω⟫_ℂ) w) D.Ω‖ ≤
      2 * ‖w D.Ω‖ := by
  rw [sub_apply, two_mul]
  exact (norm_sub_le _ _).trans
    (add_le_add le_rfl (TracialData.norm_traceExpectation_apply_Ω_le B hw))

/-! ### The operators of the big algebra -/

/-- An operator of the image of the big algebra is the operator of a matrix of the big
algebra. -/
theorem exists_mem_bigAlg_rep_eq_op {b : D.alg} (hb : b ∈ S.algM π) :
    ∃ T ∈ S.bigAlg, D.rep b = S.op π T := by
  obtain ⟨x, hx, rfl⟩ := StarSubalgebra.mem_map.mp hb
  exact ⟨x, (StarSubalgebra.mem_comap _ _ _).mp hx, (S.op_of_mem π x.2).symm⟩

/-- The expectation of the operator of a matrix of the big algebra is the operator of its
algebraic expectation. -/
theorem traceExpectation_op_eq_op_expect (hπ : ∀ T, D.tr (π T) = S.Tr T)
    {T : Matrix (Fin 2) (Fin 2) A} (hT : T ∈ S.bigAlg) :
    VonNeumannAlgebra.traceExpectation (D.subAlg (S.algN π)) (fun x => ⟪D.Ω, x D.Ω⟫_ℂ)
      (S.op π T) = S.op π (S.expect T) :=
  S.traceExpectation_op_of_mem_bigAlg π hπ hT

/-- The algebraic expectation of a matrix of the big algebra lies in the big algebra. -/
theorem expect_mem_bigAlg {T : Matrix (Fin 2) (Fin 2) A} (hT : T ∈ S.bigAlg) :
    S.expect T ∈ S.bigAlg :=
  S.smallAlg_le_bigAlg (S.expect_mem_smallAlg (S.bigAlg_le_twistedCore hT))

/-- The algebraic expectation vanishes on a matrix minus its algebraic expectation. -/
theorem expect_sub_expect (T : Matrix (Fin 2) (Fin 2) A) : S.expect (T - S.expect T) = 0 := by
  have h : (T - S.expect T) 0 0 = 0 := by
    rw [Matrix.sub_apply, expect, Γ_zero_apply_zero_zero, sub_self]
  rw [expect, h]
  simpa using S.Γ_zero_smul 0 0

/-- The operator of a difference of matrices of the twisted core. -/
theorem op_sub {T T' : Matrix (Fin 2) (Fin 2) A} (hT : T ∈ S.twistedCore)
    (hT' : T' ∈ S.twistedCore) : S.op π (T - T') = S.op π T - S.op π T' := by
  have h := S.op_add π hT (S.twistedCore.smul_mem hT' (-1 : ℂ))
  rw [S.op_smul π (-1) hT'] at h
  simpa [sub_eq_add_neg] using h

/-! ### The two identities on the closures -/

/-- **The left basis of the kernel of the expectation, on the closure.** If the matrices `U i`,
`V i` of the big algebra expand the matrices `X` of the big algebra with vanishing algebraic
expectation as `X = ∑ i, expect (X * U i) * V i`, then their operators expand every operator `y`
of the big von Neumann algebra whose expectation vanishes: `y = ∑ i, E (y u_i) v_i`. -/
theorem sum_traceExpectation_mul_op_mul_op (hπ : ∀ T, D.tr (π T) = S.Tr T)
    {U V : ι → Matrix (Fin 2) (Fin 2) A} (hU : ∀ i, U i ∈ S.bigAlg) (hV : ∀ i, V i ∈ S.bigAlg)
    (h : ∀ X ∈ S.bigAlg, S.expect X = 0 → ∑ i, S.expect (X * U i) * V i = X)
    {y : D.Space →L[ℂ] D.Space} (hy : y ∈ D.subAlg (S.algM π))
    (hy0 : VonNeumannAlgebra.traceExpectation (D.subAlg (S.algN π)) (fun x => ⟪D.Ω, x D.Ω⟫_ℂ)
      y = 0) :
    ∑ i, VonNeumannAlgebra.traceExpectation (D.subAlg (S.algN π)) (fun x => ⟪D.Ω, x D.Ω⟫_ℂ)
      (y * S.op π (U i)) * S.op π (V i) = y := by
  set E := VonNeumannAlgebra.traceExpectation (D.subAlg (S.algN π)) (fun x => ⟪D.Ω, x D.Ω⟫_ℂ)
    with hEdef
  have hMV : D.subAlg (S.algM π) ≤ D.vnAlg := TracialData.subAlg_le_vnAlg _
  have hNV : D.subAlg (S.algN π) ≤ D.vnAlg := TracialData.subAlg_le_vnAlg _
  have hE : Subfactor.IsExpectation (D.subAlg (S.algN π)) D.vnAlg E :=
    D.isTrace_vnAlg.isExpectation_traceExpectation hNV
  have hUV : ∀ i, S.op π (U i) ∈ D.vnAlg := fun i => hMV (S.op_mem_subAlg_algM π (hU i))
  have hVV : ∀ i, S.op π (V i) ∈ D.vnAlg := fun i => hMV (S.op_mem_subAlg_algM π (hV i))
  have hUc : ∀ i, U i ∈ S.twistedCore := fun i => S.bigAlg_le_twistedCore (hU i)
  have hVc : ∀ i, V i ∈ S.twistedCore := fun i => S.bigAlg_le_twistedCore (hV i)
  have hEop : ∀ {T : Matrix (Fin 2) (Fin 2) A}, T ∈ S.bigAlg →
      E (S.op π T) = S.op π (S.expect T) :=
    fun hT => S.traceExpectation_op_eq_op_expect π hπ hT
  -- the expansion map minus the identity, at `Ω`
  let G : (D.Space →L[ℂ] D.Space) → D.Space :=
    fun z => (∑ i, E (z * S.op π (U i)) * S.op π (V i) - z) D.Ω
  have hGsub : ∀ z ∈ D.vnAlg, ∀ z' ∈ D.vnAlg, G (z - z') = G z - G z' := by
    intro z hz z' hz'
    have h1 : ∀ i, E ((z - z') * S.op π (U i)) * S.op π (V i) =
        E (z * S.op π (U i)) * S.op π (V i) - E (z' * S.op π (U i)) * S.op π (V i) := fun i => by
      rw [sub_mul, hE.map_sub (mul_mem hz (hUV i)) (mul_mem hz' (hUV i)), sub_mul]
    show (∑ i, E ((z - z') * S.op π (U i)) * S.op π (V i) - (z - z')) D.Ω =
      (∑ i, E (z * S.op π (U i)) * S.op π (V i) - z) D.Ω -
        (∑ i, E (z' * S.op π (U i)) * S.op π (V i) - z') D.Ω
    rw [← sub_apply, Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib]
    congr 1
    abel
  set C : ℝ := ∑ i, ‖S.op π (V i)‖ * ‖S.op π (U i)‖ + 1 with hC
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have hGbd : ∀ z ∈ D.vnAlg, ‖G z‖ ≤ C * ‖z D.Ω‖ := by
    intro z hz
    show ‖(∑ i, E (z * S.op π (U i)) * S.op π (V i) - z) D.Ω‖ ≤ C * ‖z D.Ω‖
    rw [sub_apply, sum_apply, hC, add_mul, one_mul, Finset.sum_mul]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i _ => ?_)) le_rfl)
    rw [mul_assoc]
    exact TracialData.norm_traceExpectation_mul_mul_apply_Ω_le (S.algN π) hz (hUV i) (hVV i)
  -- the map vanishes on the operators of the big algebra minus their expectations
  have hzero : ∀ x ∈ D.subAlg (S.algM π), G (x - E x) = 0 := by
    intro x hx
    refine TracialData.eq_of_forall_rep_eq (B := S.algM π) (fun x => G (x - E x))
      (fun _ => (0 : D.Space)) (2 * C) ?_ ?_ ?_ hx
    · intro x hx x' hx'
      have hxV := hMV hx
      have hx'V := hMV hx'
      have hEx := hNV (hE.map_mem hxV)
      have hEx' := hNV (hE.map_mem hx'V)
      have e : (x - E x) - (x' - E x') = (x - x') - E (x - x') := by
        rw [hE.map_sub hxV hx'V]
        abel
      show ‖G (x - E x) - G (x' - E x')‖ ≤ 2 * C * ‖(x - x') D.Ω‖
      rw [← hGsub _ (sub_mem hxV hEx) _ (sub_mem hx'V hEx'), e]
      refine (hGbd _ (sub_mem (sub_mem hxV hx'V)
        (hNV (hE.map_mem (sub_mem hxV hx'V))))).trans ?_
      rw [mul_comm 2 C, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (TracialData.norm_sub_traceExpectation_apply_Ω_le _ (sub_mem hxV hx'V)) hC0
    · intro x _ x' _
      rw [sub_self, norm_zero]
      positivity
    · intro b hb
      obtain ⟨X, hX, hbX⟩ := S.exists_mem_bigAlg_rep_eq_op π hb
      have hX' : X - S.expect X ∈ S.bigAlg := sub_mem hX (S.expect_mem_bigAlg hX)
      have hX'c := S.bigAlg_le_twistedCore hX'
      have h2 : D.rep b - E (D.rep b) = S.op π (X - S.expect X) := by
        rw [hbX, hEop hX, S.op_sub π (S.bigAlg_le_twistedCore hX)
            (S.bigAlg_le_twistedCore (S.expect_mem_bigAlg hX))]
      have h3 : ∀ i, E (S.op π (X - S.expect X) * S.op π (U i)) * S.op π (V i) =
          S.op π (S.expect ((X - S.expect X) * U i) * V i) := fun i => by
        rw [← S.op_mul π hX'c (hUc i), hEop (mul_mem hX' (hU i)),
          ← S.op_mul π (S.bigAlg_le_twistedCore
            (S.expect_mem_bigAlg (mul_mem hX' (hU i)))) (hVc i)]
      show (∑ i, E ((D.rep b - E (D.rep b)) * S.op π (U i)) * S.op π (V i) -
        (D.rep b - E (D.rep b))) D.Ω = 0
      rw [h2, Finset.sum_congr rfl fun i _ => h3 i, ← S.op_sum π Finset.univ fun i _ =>
        S.twistedCore.mul_mem (S.bigAlg_le_twistedCore (S.expect_mem_bigAlg
          (mul_mem hX' (hU i)))) (hVc i), h _ hX' (S.expect_sub_expect X), sub_self,
        zero_apply]
  have h4 := hzero y hy
  rw [hy0, sub_zero] at h4
  have hmem : ∑ i, E (y * S.op π (U i)) * S.op π (V i) ∈ D.vnAlg :=
    sum_mem fun i _ => mul_mem (hNV (hE.map_mem (mul_mem (hMV hy) (hUV i)))) (hVV i)
  exact sub_eq_zero.mp (D.eq_zero_of_apply_Ω_eq_zero (sub_mem hmem (hMV hy)) h4)

/-- The automorphism of `g` sends the operator of the algebraic expectation of a matrix of the
twisted core to the operator of its twist. -/
theorem coreAut_op_expect (hπ : ∀ T, D.tr (π T) = S.Tr T) (hsurj : Function.Surjective π)
    (g : ZMod 3) {X : Matrix (Fin 2) (Fin 2) A} (hX : X ∈ S.twistedCore) :
    S.coreAut π g (S.op π (S.expect X)) = S.op π (S.rowTwist g (S.expect X)) := by
  rw [expect, S.coreAut_op_Γ_zero π hπ hsurj g (S.mem_twistedCore_iff.mp hX).1, rowTwist_Γ_zero]

/-- **The twist on the operators of the big algebra.** The operator twist
`y ↦ ∑ l, θ (E (y u_l)) t_l`, with `θ` the automorphism of `1`, sends the operator of a matrix of
the big algebra to the operator of its algebraic twist. -/
theorem sum_coreAut_traceExpectation_op_mul (hπ : ∀ T, D.tr (π T) = S.Tr T)
    (hsurj : Function.Surjective π) {U T : ι → Matrix (Fin 2) (Fin 2) A}
    (hU : ∀ i, U i ∈ S.bigAlg) (hT : ∀ i, T i ∈ S.bigAlg) {X : Matrix (Fin 2) (Fin 2) A}
    (hX : X ∈ S.bigAlg) :
    ∑ l, S.coreAut π 1 (VonNeumannAlgebra.traceExpectation (D.subAlg (S.algN π))
      (fun x => ⟪D.Ω, x D.Ω⟫_ℂ) (S.op π X * S.op π (U l))) * S.op π (T l) =
      S.op π (S.twistAlg U T X) := by
  have hc : ∀ l, S.rowTwist 1 (S.expect (X * U l)) ∈ S.twistedCore := fun l =>
    S.bigAlg_le_twistedCore (S.smallAlg_le_bigAlg (S.rowTwist_expect_mem_smallAlg 1
      (S.bigAlg_le_twistedCore (mul_mem hX (hU l)))))
  rw [twistAlg, S.op_sum π Finset.univ fun l _ =>
    S.twistedCore.mul_mem (hc l) (S.bigAlg_le_twistedCore (hT l))]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← S.op_mul π (S.bigAlg_le_twistedCore hX) (S.bigAlg_le_twistedCore (hU l)),
    S.traceExpectation_op_eq_op_expect π hπ (mul_mem hX (hU l)),
    S.coreAut_op_expect π hπ hsurj 1 (S.bigAlg_le_twistedCore (mul_mem hX (hU l))),
    S.op_mul π (hc l) (S.bigAlg_le_twistedCore (hT l))]

/-- **The twist of a product with the small von Neumann algebra, on the closure.** If the
algebraic twist sends `P * Γ(a, 0)` to `Q * Γ(α₋₁ a, 0)` for all `a` of degree `0`, then the
operator twist sends `p n` to `q θ⁻¹(n)` for every operator `n` of the small von Neumann
algebra, where `p`, `q` are the operators of `P`, `Q`. -/
theorem sum_coreAut_traceExpectation_op_mul_mul (hπ : ∀ T, D.tr (π T) = S.Tr T)
    (hsurj : Function.Surjective π) {U T : ι → Matrix (Fin 2) (Fin 2) A}
    (hU : ∀ i, U i ∈ S.bigAlg) (hT : ∀ i, T i ∈ S.bigAlg) {P Q : Matrix (Fin 2) (Fin 2) A}
    (hP : P ∈ S.bigAlg) (hQ : Q ∈ S.bigAlg)
    (h : ∀ a ∈ S.gr 0, S.twistAlg U T (P * S.Γ a 0) = Q * S.Γ (S.α (-1) a) 0)
    {n : D.Space →L[ℂ] D.Space} (hn : n ∈ D.subAlg (S.algN π)) :
    ∑ l, S.coreAut π 1 (VonNeumannAlgebra.traceExpectation (D.subAlg (S.algN π))
      (fun x => ⟪D.Ω, x D.Ω⟫_ℂ) (S.op π P * n * S.op π (U l))) * S.op π (T l) =
      S.op π Q * S.coreAut π (-1) n := by
  set E := VonNeumannAlgebra.traceExpectation (D.subAlg (S.algN π)) (fun x => ⟪D.Ω, x D.Ω⟫_ℂ)
    with hEdef
  have hMV : D.subAlg (S.algM π) ≤ D.vnAlg := TracialData.subAlg_le_vnAlg _
  have hNV : D.subAlg (S.algN π) ≤ D.vnAlg := TracialData.subAlg_le_vnAlg _
  have hE : Subfactor.IsExpectation (D.subAlg (S.algN π)) D.vnAlg E :=
    D.isTrace_vnAlg.isExpectation_traceExpectation hNV
  have hUV : ∀ i, S.op π (U i) ∈ D.vnAlg := fun i => hMV (S.op_mem_subAlg_algM π (hU i))
  have hTV : ∀ i, S.op π (T i) ∈ D.vnAlg := fun i => hMV (S.op_mem_subAlg_algM π (hT i))
  have hPV : S.op π P ∈ D.vnAlg := hMV (S.op_mem_subAlg_algM π hP)
  have hQV : S.op π Q ∈ D.vnAlg := hMV (S.op_mem_subAlg_algM π hQ)
  have hw : ∀ {z : D.Space →L[ℂ] D.Space}, z ∈ D.vnAlg → ∀ l,
      S.op π P * z * S.op π (U l) ∈ D.vnAlg := fun hz l => mul_mem (mul_mem hPV hz) (hUV l)
  have hθV : ∀ (g : ZMod 3) {z : D.Space →L[ℂ] D.Space}, z ∈ D.subAlg (S.algN π) →
      S.coreAut π g z ∈ D.vnAlg := fun g _ hz => hNV (S.coreAut_mem_subAlg_algN π hπ hsurj g hz)
  -- the difference of the two sides, at `Ω`
  let G : (D.Space →L[ℂ] D.Space) → D.Space := fun z =>
    (∑ l, S.coreAut π 1 (E (S.op π P * z * S.op π (U l))) * S.op π (T l) -
      S.op π Q * S.coreAut π (-1) z) D.Ω
  have hGsub : ∀ z ∈ D.vnAlg, ∀ z' ∈ D.vnAlg, G (z - z') = G z - G z' := by
    intro z hz z' hz'
    have h1 : ∀ l, S.coreAut π 1 (E (S.op π P * (z - z') * S.op π (U l))) * S.op π (T l) =
        S.coreAut π 1 (E (S.op π P * z * S.op π (U l))) * S.op π (T l) -
          S.coreAut π 1 (E (S.op π P * z' * S.op π (U l))) * S.op π (T l) := fun l => by
      rw [mul_sub, sub_mul, hE.map_sub (hw hz l) (hw hz' l), S.coreAut_sub π, sub_mul]
    show (∑ l, S.coreAut π 1 (E (S.op π P * (z - z') * S.op π (U l))) * S.op π (T l) -
        S.op π Q * S.coreAut π (-1) (z - z')) D.Ω =
      (∑ l, S.coreAut π 1 (E (S.op π P * z * S.op π (U l))) * S.op π (T l) -
        S.op π Q * S.coreAut π (-1) z) D.Ω -
      (∑ l, S.coreAut π 1 (E (S.op π P * z' * S.op π (U l))) * S.op π (T l) -
        S.op π Q * S.coreAut π (-1) z') D.Ω
    rw [← sub_apply, Finset.sum_congr rfl fun l _ => h1 l, Finset.sum_sub_distrib,
      S.coreAut_sub π, mul_sub]
    congr 1
    abel
  set C : ℝ := ∑ l, ‖S.op π (T l)‖ * (‖S.op π (U l)‖ * ‖S.op π P‖) + ‖S.op π Q‖ with hC
  have hGbd : ∀ z ∈ D.subAlg (S.algN π), ‖G z‖ ≤ C * ‖z D.Ω‖ := by
    intro z hz
    have hzV := hNV hz
    show ‖(∑ l, S.coreAut π 1 (E (S.op π P * z * S.op π (U l))) * S.op π (T l) -
      S.op π Q * S.coreAut π (-1) z) D.Ω‖ ≤ C * ‖z D.Ω‖
    rw [sub_apply, sum_apply, hC, add_mul, Finset.sum_mul]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun l _ => ?_)) ?_)
    · have hEN : E (S.op π P * z * S.op π (U l)) ∈ D.subAlg (S.algN π) :=
        hE.map_mem (hw hzV l)
      calc ‖(S.coreAut π 1 (E (S.op π P * z * S.op π (U l))) * S.op π (T l)) D.Ω‖
          ≤ ‖S.op π (T l)‖ * ‖S.coreAut π 1 (E (S.op π P * z * S.op π (U l))) D.Ω‖ :=
            D.norm_mul_apply_Ω_le (hθV 1 hEN) (hTV l)
        _ = ‖S.op π (T l)‖ * ‖E (S.op π P * z * S.op π (U l)) D.Ω‖ := by
            rw [S.norm_coreAut_apply_Ω π hπ hsurj]
        _ ≤ ‖S.op π (T l)‖ * ‖(S.op π P * z * S.op π (U l)) D.Ω‖ :=
            mul_le_mul_of_nonneg_left
              (TracialData.norm_traceExpectation_apply_Ω_le _ (hw hzV l)) (norm_nonneg _)
        _ ≤ ‖S.op π (T l)‖ * (‖S.op π (U l)‖ * ‖(S.op π P * z) D.Ω‖) :=
            mul_le_mul_of_nonneg_left (D.norm_mul_apply_Ω_le (mul_mem hPV hzV) (hUV l))
              (norm_nonneg _)
        _ ≤ ‖S.op π (T l)‖ * (‖S.op π (U l)‖ * (‖S.op π P‖ * ‖z D.Ω‖)) := by
            rw [mul_apply_eq_comp]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              ((S.op π P).le_opNorm _) (norm_nonneg _)) (norm_nonneg _)
        _ = ‖S.op π (T l)‖ * (‖S.op π (U l)‖ * ‖S.op π P‖) * ‖z D.Ω‖ := by ring
    · rw [mul_apply_eq_comp, ← S.norm_coreAut_apply_Ω π hπ hsurj (-1) z]
      exact (S.op π Q).le_opNorm _
  -- the difference vanishes on the operators of the small algebra
  have hzero : G n = 0 := by
    refine TracialData.eq_of_forall_rep_eq (B := S.algN π) G (fun _ => (0 : D.Space)) C
      ?_ ?_ ?_ hn
    · intro x hx x' hx'
      rw [← hGsub x (hNV hx) x' (hNV hx')]
      exact hGbd _ (sub_mem hx hx')
    · intro x _ x' _
      rw [sub_self, norm_zero]
      have : 0 ≤ C := by rw [hC]; positivity
      positivity
    · intro b hb
      obtain ⟨a, rfl⟩ := S.exists_eq_π_coreΓ_of_mem_algN π hb
      have ha' : S.α (-1) (a : A) ∈ S.gr 0 := S.α_mem_graded (-1) 0 _ a.2
      have hΓ : S.Γ (a : A) 0 ∈ S.bigAlg := S.smallAlg_le_bigAlg (S.Γ_zero_mem_smallAlg a.2)
      have hΓ' : S.Γ (S.α (-1) (a : A)) 0 ∈ S.bigAlg :=
        S.smallAlg_le_bigAlg (S.Γ_zero_mem_smallAlg ha')
      have h2 : D.rep (π (S.coreΓ a)) = S.op π (S.Γ (a : A) 0) :=
        (S.op_Γ_zero_eq_rep π a.2).symm
      show (∑ l, S.coreAut π 1 (E (S.op π P * D.rep (π (S.coreΓ a)) * S.op π (U l))) *
        S.op π (T l) - S.op π Q * S.coreAut π (-1) (D.rep (π (S.coreΓ a)))) D.Ω = 0
      rw [h2, ← S.op_mul π (S.bigAlg_le_twistedCore hP) (S.bigAlg_le_twistedCore hΓ),
        S.sum_coreAut_traceExpectation_op_mul π hπ hsurj hU hT (mul_mem hP hΓ), h _ a.2,
        S.coreAut_op_Γ_zero π hπ hsurj (-1) a.2,
        S.op_mul π (S.bigAlg_le_twistedCore hQ) (S.bigAlg_le_twistedCore hΓ'), sub_self,
        zero_apply]
  have hmem : ∑ l, S.coreAut π 1 (E (S.op π P * n * S.op π (U l))) * S.op π (T l) ∈ D.vnAlg :=
    sum_mem fun l _ => mul_mem (hθV 1 (hE.map_mem (hw (hNV hn) l))) (hTV l)
  exact sub_eq_zero.mp (D.eq_zero_of_apply_Ω_eq_zero
    (sub_mem hmem (mul_mem hQV (hθV (-1) hn))) hzero)

/-! ### The algebra of the big von Neumann algebra -/

/-- The trace-preserving expectation onto the small von Neumann algebra of the model, as a linear
map of the algebra of the big one. -/
noncomputable def expM :
    ↥(D.subAlg (S.algM π)).toSubalgebra →ₗ[ℂ] ↥(D.subAlg (S.algM π)).toSubalgebra where
  toFun x := ⟨VonNeumannAlgebra.traceExpectation (D.subAlg (S.algN π))
      (fun x => ⟪D.Ω, x D.Ω⟫_ℂ) x,
    ((D.isTrace_subAlg (S.algM π)).isExpectation_traceExpectation (S.subAlg_algN_le π)).map_mem'
      x.2⟩
  map_add' x y := Subtype.ext
    (((D.isTrace_subAlg (S.algM π)).isExpectation_traceExpectation
      (S.subAlg_algN_le π)).map_add x.2 y.2)
  map_smul' c x := Subtype.ext
    (((D.isTrace_subAlg (S.algM π)).isExpectation_traceExpectation
      (S.subAlg_algN_le π)).map_smul c x.2)

/-- The operator of the expectation of an element. -/
theorem coe_expM (x : ↥(D.subAlg (S.algM π)).toSubalgebra) :
    ((S.expM π x : ↥(D.subAlg (S.algM π)).toSubalgebra) : D.Space →L[ℂ] D.Space) =
      VonNeumannAlgebra.traceExpectation (D.subAlg (S.algN π)) (fun x => ⟪D.Ω, x D.Ω⟫_ℂ) x :=
  rfl

/-- The expectation takes its values in the small von Neumann algebra. -/
theorem expM_mem (x : ↥(D.subAlg (S.algM π)).toSubalgebra) :
    S.expM π x ∈ Subalgebra.comap (D.subAlg (S.algM π)).toSubalgebra.val
      (D.subAlg (S.algN π)).toSubalgebra :=
  ((D.isTrace_subAlg (S.algM π)).isExpectation_traceExpectation (S.subAlg_algN_le π)).map_mem x.2

/-- The expectation fixes the small von Neumann algebra. -/
theorem expM_of_mem {a : ↥(D.subAlg (S.algM π)).toSubalgebra}
    (ha : a ∈ Subalgebra.comap (D.subAlg (S.algM π)).toSubalgebra.val
      (D.subAlg (S.algN π)).toSubalgebra) : S.expM π a = a :=
  Subtype.ext (((D.isTrace_subAlg (S.algM π)).isExpectation_traceExpectation
    (S.subAlg_algN_le π)).map_of_mem ha)

/-- The expectation is left linear over the small von Neumann algebra. -/
theorem expM_mul_left {a : ↥(D.subAlg (S.algM π)).toSubalgebra}
    (ha : a ∈ Subalgebra.comap (D.subAlg (S.algM π)).toSubalgebra.val
      (D.subAlg (S.algN π)).toSubalgebra) (x : ↥(D.subAlg (S.algM π)).toSubalgebra) :
    S.expM π (a * x) = a * S.expM π x :=
  Subtype.ext (((D.isTrace_subAlg (S.algM π)).isExpectation_traceExpectation
    (S.subAlg_algN_le π)).map_mul_left ha x.2)

/-- The expectation is right linear over the small von Neumann algebra. -/
theorem expM_mul_right {a : ↥(D.subAlg (S.algM π)).toSubalgebra}
    (ha : a ∈ Subalgebra.comap (D.subAlg (S.algM π)).toSubalgebra.val
      (D.subAlg (S.algN π)).toSubalgebra) (x : ↥(D.subAlg (S.algM π)).toSubalgebra) :
    S.expM π (x * a) = S.expM π x * a :=
  Subtype.ext (((D.isTrace_subAlg (S.algM π)).isExpectation_traceExpectation
    (S.subAlg_algN_le π)).map_mul_right x.2 ha)

open Classical in
/-- The element of the algebra of the big von Neumann algebra given by a matrix of the big
algebra; it is zero for a matrix outside the big algebra. -/
noncomputable def opM (X : Matrix (Fin 2) (Fin 2) A) : ↥(D.subAlg (S.algM π)).toSubalgebra :=
  if h : X ∈ S.bigAlg then ⟨S.op π X, S.op_mem_subAlg_algM π h⟩ else 0

/-- The operator of the element given by a matrix of the big algebra. -/
theorem coe_opM {X : Matrix (Fin 2) (Fin 2) A} (hX : X ∈ S.bigAlg) :
    ((S.opM π X : ↥(D.subAlg (S.algM π)).toSubalgebra) : D.Space →L[ℂ] D.Space) = S.op π X := by
  rw [opM, dif_pos hX]

/-- The element given by a product of matrices of the big algebra. -/
theorem opM_mul {X Y : Matrix (Fin 2) (Fin 2) A} (hX : X ∈ S.bigAlg) (hY : Y ∈ S.bigAlg) :
    S.opM π (X * Y) = S.opM π X * S.opM π Y :=
  Subtype.ext (by
    rw [S.coe_opM π (mul_mem hX hY), Subalgebra.coe_mul, S.coe_opM π hX, S.coe_opM π hY,
      S.op_mul π (S.bigAlg_le_twistedCore hX) (S.bigAlg_le_twistedCore hY)])

/-- The element given by a sum of two matrices of the big algebra. -/
theorem opM_add {X Y : Matrix (Fin 2) (Fin 2) A} (hX : X ∈ S.bigAlg) (hY : Y ∈ S.bigAlg) :
    S.opM π (X + Y) = S.opM π X + S.opM π Y :=
  Subtype.ext (by
    rw [S.coe_opM π (add_mem hX hY), Subalgebra.coe_add, S.coe_opM π hX, S.coe_opM π hY,
      S.op_add π (S.bigAlg_le_twistedCore hX) (S.bigAlg_le_twistedCore hY)])

/-- The element given by a difference of matrices of the big algebra. -/
theorem opM_sub {X Y : Matrix (Fin 2) (Fin 2) A} (hX : X ∈ S.bigAlg) (hY : Y ∈ S.bigAlg) :
    S.opM π (X - Y) = S.opM π X - S.opM π Y :=
  Subtype.ext (by
    rw [S.coe_opM π (sub_mem hX hY), Subalgebra.coe_sub, S.coe_opM π hX, S.coe_opM π hY,
      S.op_sub π (S.bigAlg_le_twistedCore hX) (S.bigAlg_le_twistedCore hY)])

/-- The element given by a finite sum of matrices of the big algebra. -/
theorem opM_sum {κ : Type*} (s : Finset κ) {X : κ → Matrix (Fin 2) (Fin 2) A}
    (hX : ∀ i ∈ s, X i ∈ S.bigAlg) : S.opM π (∑ i ∈ s, X i) = ∑ i ∈ s, S.opM π (X i) :=
  Subtype.ext (by
    rw [S.coe_opM π (sum_mem hX), AddSubmonoidClass.coe_finsetSum,
      S.op_sum π s fun i hi => S.bigAlg_le_twistedCore (hX i hi)]
    exact Finset.sum_congr rfl fun i hi => (S.coe_opM π (hX i hi)).symm)

/-- The element given by the unit matrix is the unit. -/
theorem opM_one : S.opM π 1 = 1 :=
  Subtype.ext (by rw [S.coe_opM π (one_mem _), S.op_one π]; rfl)

/-- The element given by the zero matrix is zero. -/
theorem opM_zero : S.opM π 0 = 0 :=
  Subtype.ext (by
    have h := S.op_smul π 0 (zero_mem S.twistedCore)
    rw [zero_smul, zero_smul] at h
    rw [S.coe_opM π (zero_mem _), h]
    rfl)

/-- The elements given by the small algebra lie in the small von Neumann algebra. -/
theorem opM_mem {X : Matrix (Fin 2) (Fin 2) A} (hX : X ∈ S.smallAlg) :
    S.opM π X ∈ Subalgebra.comap (D.subAlg (S.algM π)).toSubalgebra.val
      (D.subAlg (S.algN π)).toSubalgebra := by
  show ((S.opM π X : ↥(D.subAlg (S.algM π)).toSubalgebra) : D.Space →L[ℂ] D.Space) ∈
    D.subAlg (S.algN π)
  rw [S.coe_opM π (S.smallAlg_le_bigAlg hX)]
  exact S.op_mem_subAlg_algN π hX

/-- The expectation of the element of a matrix of the big algebra is the element of its
algebraic expectation. -/
theorem expM_opM (hπ : ∀ T, D.tr (π T) = S.Tr T) {X : Matrix (Fin 2) (Fin 2) A}
    (hX : X ∈ S.bigAlg) : S.expM π (S.opM π X) = S.opM π (S.expect X) :=
  Subtype.ext (by
    rw [coe_expM, S.coe_opM π hX, S.coe_opM π (S.expect_mem_bigAlg hX),
      S.traceExpectation_op_eq_op_expect π hπ hX])

/-! ### The twist and the pairings of the fusion lemma on the big algebra -/

/-- The twist of the fusion lemma, for the expectation and the automorphism of the model, sends
the element of a matrix of the big algebra to the element of its algebraic twist. -/
theorem fusionTwist_opM (hπ : ∀ T, D.tr (π T) = S.Tr T) (hsurj : Function.Surjective π)
    {U T : ι → Matrix (Fin 2) (Fin 2) A} (hU : ∀ i, U i ∈ S.bigAlg) (hT : ∀ i, T i ∈ S.bigAlg)
    {X : Matrix (Fin 2) (Fin 2) A} (hX : X ∈ S.bigAlg) :
    Subfactor.fusionTwist (Subalgebra.comap (D.subAlg (S.algM π)).toSubalgebra.val
        (D.subAlg (S.algN π)).toSubalgebra) (S.expM π) (S.expM_mem π)
        (S.coreAlgEquiv π hπ hsurj 1) (fun l => S.opM π (U l)) (fun l => S.opM π (T l))
        (S.opM π X) = S.opM π (S.twistAlg U T X) := by
  apply Subtype.ext
  rw [S.coe_opM π (S.twistAlg_mem_bigAlg hU hT hX),
    ← S.sum_coreAut_traceExpectation_op_mul π hπ hsurj hU hT hX, Subfactor.fusionTwist,
    AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Subalgebra.coe_mul, S.coe_opM π (hT l), S.coe_coreAlgEquiv π hπ hsurj, coe_expM,
    Subalgebra.coe_mul, S.coe_opM π hX, S.coe_opM π (hU l)]

/-- The pairings of the fusion lemma, for the expectation and the automorphism of the model,
send the elements of two matrices of the big algebra to the element of their algebraic
pairing. -/
theorem fusionPairing_opM (hπ : ∀ T, D.tr (π T) = S.Tr T) (hsurj : Function.Surjective π)
    {U T : ι → Matrix (Fin 2) (Fin 2) A} (hU : ∀ i, U i ∈ S.bigAlg) (hT : ∀ i, T i ∈ S.bigAlg)
    (g : Fin 3) {X Y : Matrix (Fin 2) (Fin 2) A} (hX : X ∈ S.bigAlg) (hY : Y ∈ S.bigAlg) :
    Subfactor.fusionPairing (Subalgebra.comap (D.subAlg (S.algM π)).toSubalgebra.val
        (D.subAlg (S.algN π)).toSubalgebra) (S.expM π) (S.expM_mem π)
        (S.coreAlgEquiv π hπ hsurj 1) (fun l => S.opM π (U l)) (fun l => S.opM π (T l)) g
        (S.opM π X) (S.opM π Y) = S.opM π (S.pairAlg U T g X Y) := by
  have hm : ∀ {Z : Matrix (Fin 2) (Fin 2) A}, Z ∈ S.bigAlg → S.twistAlg U T Z ∈ S.bigAlg :=
    fun hZ => S.twistAlg_mem_bigAlg hU hT hZ
  have key : ∀ {Z : Matrix (Fin 2) (Fin 2) A}, Z ∈ S.bigAlg →
      Subfactor.fusionTwist (Subalgebra.comap (D.subAlg (S.algM π)).toSubalgebra.val
        (D.subAlg (S.algN π)).toSubalgebra) (S.expM π) (S.expM_mem π)
        (S.coreAlgEquiv π hπ hsurj 1) (fun l => S.opM π (U l)) (fun l => S.opM π (T l))
        (S.opM π Z) = S.opM π (S.twistAlg U T Z) :=
    fun hZ => S.fusionTwist_opM π hπ hsurj hU hT hZ
  match g with
  | 0 => exact (S.opM_mul π hX hY).symm
  | 1 =>
    have h1 := mul_mem (hm hX) (hm (hm hY))
    rw [pairAlg_one]
    simp only [Subfactor.fusionPairing, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [key hX, key hY, key (hm hY), ← S.opM_mul π (hm hX) (hm (hm hY)), S.expM_opM π hπ h1,
      ← S.opM_sub π h1 (S.expect_mem_bigAlg h1), key (sub_mem h1 (S.expect_mem_bigAlg h1)),
      key (hm (sub_mem h1 (S.expect_mem_bigAlg h1)))]
  | 2 =>
    have h1 := mul_mem (hm (hm hX)) (hm hY)
    rw [pairAlg_two]
    simp only [Subfactor.fusionPairing, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    rw [key hX, key (hm hX), key hY, ← S.opM_mul π (hm (hm hX)) (hm hY), S.expM_opM π hπ h1,
      ← S.opM_sub π h1 (S.expect_mem_bigAlg h1), key (sub_mem h1 (S.expect_mem_bigAlg h1))]

/-! ### The hypotheses of the fusion lemma for the model -/

/-- The algebra of the small von Neumann algebra of the model is not the zero ring. -/
theorem nontrivial_comap_subAlg : Nontrivial ↥(Subalgebra.comap
    (D.subAlg (S.algM π)).toSubalgebra.val (D.subAlg (S.algN π)).toSubalgebra) := by
  refine ⟨⟨0, 1, fun h => ?_⟩⟩
  have h1 : (0 : D.Space →L[ℂ] D.Space) = 1 :=
    congrArg (fun z : ↥(Subalgebra.comap (D.subAlg (S.algM π)).toSubalgebra.val
      (D.subAlg (S.algN π)).toSubalgebra) =>
        ((z : ↥(D.subAlg (S.algM π)).toSubalgebra) : D.Space →L[ℂ] D.Space)) h
  have h2 : D.Ω = 0 := by
    rw [← one_apply_eq_self (F := D.Space →L[ℂ] D.Space) D.Ω, ← h1, zero_apply]
  have h3 := D.norm_Ω
  rw [h2, norm_zero] at h3
  exact zero_ne_one h3

/-- **The automorphism of the model is outer**: no non-zero element `r` of the small von Neumann
algebra satisfies `a r = r θ(a)` for all `a`. -/
theorem not_exists_forall_mul_eq_mul_coreAlgEquiv (hπ : ∀ T, D.tr (π T) = S.Tr T)
    (hsurj : Function.Surjective π) :
    ¬ ∃ r : ↥(Subalgebra.comap (D.subAlg (S.algM π)).toSubalgebra.val
        (D.subAlg (S.algN π)).toSubalgebra),
      r ≠ 0 ∧ ∀ a, a * r = r * S.coreAlgEquiv π hπ hsurj 1 a := by
  rintro ⟨r, hr0, hr⟩
  refine hr0 (Subtype.ext (Subtype.ext ?_))
  refine S.eq_zero_of_forall_op_mul_eq π hπ (g := 1) (by decide) r.2 fun a ha => ?_
  have hΓ : S.Γ a 0 ∈ S.smallAlg := S.Γ_zero_mem_smallAlg ha
  have h := congrArg (fun z : ↥(Subalgebra.comap (D.subAlg (S.algM π)).toSubalgebra.val
      (D.subAlg (S.algN π)).toSubalgebra) =>
        ((z : ↥(D.subAlg (S.algM π)).toSubalgebra) : D.Space →L[ℂ] D.Space))
    (hr ⟨S.opM π (S.Γ a 0), S.opM_mem π hΓ⟩)
  simp only [Subalgebra.coe_mul] at h
  rw [S.coe_coreAlgEquiv π hπ hsurj, S.coe_opM π (S.smallAlg_le_bigAlg hΓ),
    S.coreAut_op_Γ_zero π hπ hsurj 1 ha] at h
  exact h

/-- The left basis of the kernel of the expectation, in the algebra of the big von Neumann
algebra. -/
theorem sum_expM_mul_opM_mul_opM (hπ : ∀ T, D.tr (π T) = S.Tr T)
    {U V : ι → Matrix (Fin 2) (Fin 2) A} (hU : ∀ i, U i ∈ S.bigAlg) (hV : ∀ i, V i ∈ S.bigAlg)
    (h : ∀ X ∈ S.bigAlg, S.expect X = 0 → ∑ i, S.expect (X * U i) * V i = X)
    (y : ↥(D.subAlg (S.algM π)).toSubalgebra) (hy : S.expM π y = 0) :
    ∑ i, S.expM π (y * S.opM π (U i)) * S.opM π (V i) = y := by
  apply Subtype.ext
  have h' := S.sum_traceExpectation_mul_op_mul_op π hπ hU hV h y.2 (congrArg Subtype.val hy)
  rw [AddSubmonoidClass.coe_finsetSum]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h'
  rw [Subalgebra.coe_mul, coe_expM, Subalgebra.coe_mul, S.coe_opM π (hU i), S.coe_opM π (hV i)]

/-- The twist of the fusion lemma on a product with the small von Neumann algebra, in the
algebra of the big one. -/
theorem fusionTwist_opM_mul (hπ : ∀ T, D.tr (π T) = S.Tr T) (hsurj : Function.Surjective π)
    {U T : ι → Matrix (Fin 2) (Fin 2) A} (hU : ∀ i, U i ∈ S.bigAlg) (hT : ∀ i, T i ∈ S.bigAlg)
    {P Q : Matrix (Fin 2) (Fin 2) A} (hP : P ∈ S.bigAlg) (hQ : Q ∈ S.bigAlg)
    (h : ∀ a ∈ S.gr 0, S.twistAlg U T (P * S.Γ a 0) = Q * S.Γ (S.α (-1) a) 0)
    (n : ↥(Subalgebra.comap (D.subAlg (S.algM π)).toSubalgebra.val
      (D.subAlg (S.algN π)).toSubalgebra)) :
    Subfactor.fusionTwist (Subalgebra.comap (D.subAlg (S.algM π)).toSubalgebra.val
        (D.subAlg (S.algN π)).toSubalgebra) (S.expM π) (S.expM_mem π)
        (S.coreAlgEquiv π hπ hsurj 1) (fun l => S.opM π (U l)) (fun l => S.opM π (T l))
        (S.opM π P * n) =
      S.opM π Q * ((S.coreAlgEquiv π hπ hsurj 1).symm n :
        ↥(Subalgebra.comap (D.subAlg (S.algM π)).toSubalgebra.val
          (D.subAlg (S.algN π)).toSubalgebra)) := by
  apply Subtype.ext
  have hn : ((n : ↥(D.subAlg (S.algM π)).toSubalgebra) : D.Space →L[ℂ] D.Space) ∈
      D.subAlg (S.algN π) := n.2
  have h' := S.sum_coreAut_traceExpectation_op_mul_mul π hπ hsurj hU hT hP hQ h hn
  rw [Subfactor.fusionTwist, AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul,
    S.coe_opM π hQ, S.coe_coreAlgEquiv_symm π hπ hsurj]
  refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) h'
  rw [Subalgebra.coe_mul, S.coe_opM π (hT l), S.coe_coreAlgEquiv π hπ hsurj, coe_expM,
    Subalgebra.coe_mul, Subalgebra.coe_mul, S.coe_opM π hP, S.coe_opM π (hU l)]

/-- The identity of the fusion lemma that inverts the pairings, carried from the matrices to the
algebra of the big von Neumann algebra. -/
theorem expM_mul_add_sum_expM_mul (hπ : ∀ T, D.tr (π T) = S.Tr T)
    (hsurj : Function.Surjective π) {U T V Aa : ι → Matrix (Fin 2) (Fin 2) A}
    {B : Fin 3 → ι → ι → Matrix (Fin 2) (Fin 2) A} (hU : ∀ i, U i ∈ S.bigAlg)
    (hT : ∀ i, T i ∈ S.bigAlg) (hV : ∀ i, V i ∈ S.bigAlg) (hA : ∀ i, Aa i ∈ S.bigAlg)
    (hB : ∀ g l i, B g l i ∈ S.bigAlg) (k j i : ι)
    (h : S.expect (V k * V j) * Aa i +
        ∑ g : Fin 3, ∑ l, S.expect ((if g = 0 then V k * V j - S.expect (V k * V j)
          else S.pairAlg U T g (V k) (V j)) * U l) * B g l i =
      V k * S.expect (V j * U i)) :
    S.expM π (S.opM π (V k) * S.opM π (V j)) * S.opM π (Aa i) +
        ∑ g : Fin 3, ∑ l, S.expM π ((if g = 0 then
            S.opM π (V k) * S.opM π (V j) - S.expM π (S.opM π (V k) * S.opM π (V j))
          else Subfactor.fusionPairing (Subalgebra.comap (D.subAlg (S.algM π)).toSubalgebra.val
            (D.subAlg (S.algN π)).toSubalgebra) (S.expM π) (S.expM_mem π)
            (S.coreAlgEquiv π hπ hsurj 1) (fun l => S.opM π (U l)) (fun l => S.opM π (T l)) g
            (S.opM π (V k)) (S.opM π (V j))) * S.opM π (U l)) * S.opM π (B g l i) =
      S.opM π (V k) * S.expM π (S.opM π (V j) * S.opM π (U i)) := by
  have hkj := mul_mem (hV k) (hV j)
  have hW : ∀ g : Fin 3, (if g = 0 then V k * V j - S.expect (V k * V j)
      else S.pairAlg U T g (V k) (V j)) ∈ S.bigAlg := fun g => by
    split_ifs
    · exact sub_mem hkj (S.expect_mem_bigAlg hkj)
    · exact S.pairAlg_mem_bigAlg hU hT g (hV k) (hV j)
  have e1 : ∀ g : Fin 3, (if g = 0 then
        S.opM π (V k) * S.opM π (V j) - S.expM π (S.opM π (V k) * S.opM π (V j))
      else Subfactor.fusionPairing (Subalgebra.comap (D.subAlg (S.algM π)).toSubalgebra.val
        (D.subAlg (S.algN π)).toSubalgebra) (S.expM π) (S.expM_mem π)
        (S.coreAlgEquiv π hπ hsurj 1) (fun l => S.opM π (U l)) (fun l => S.opM π (T l)) g
        (S.opM π (V k)) (S.opM π (V j))) =
      S.opM π (if g = 0 then V k * V j - S.expect (V k * V j)
        else S.pairAlg U T g (V k) (V j)) := fun g => by
    split_ifs
    · rw [← S.opM_mul π (hV k) (hV j), S.expM_opM π hπ hkj,
        ← S.opM_sub π hkj (S.expect_mem_bigAlg hkj)]
    · exact S.fusionPairing_opM π hπ hsurj hU hT g (hV k) (hV j)
  have hterm : ∀ (g : Fin 3) (l : ι), S.expect ((if g = 0 then V k * V j - S.expect (V k * V j)
      else S.pairAlg U T g (V k) (V j)) * U l) * B g l i ∈ S.bigAlg := fun g l =>
    mul_mem (S.expect_mem_bigAlg (mul_mem (hW g) (hU l))) (hB g l i)
  have e2 : ∀ (g : Fin 3) (l : ι), S.expM π ((if g = 0 then
        S.opM π (V k) * S.opM π (V j) - S.expM π (S.opM π (V k) * S.opM π (V j))
      else Subfactor.fusionPairing (Subalgebra.comap (D.subAlg (S.algM π)).toSubalgebra.val
        (D.subAlg (S.algN π)).toSubalgebra) (S.expM π) (S.expM_mem π)
        (S.coreAlgEquiv π hπ hsurj 1) (fun l => S.opM π (U l)) (fun l => S.opM π (T l)) g
        (S.opM π (V k)) (S.opM π (V j))) * S.opM π (U l)) * S.opM π (B g l i) =
      S.opM π (S.expect ((if g = 0 then V k * V j - S.expect (V k * V j)
        else S.pairAlg U T g (V k) (V j)) * U l) * B g l i) := fun g l => by
    rw [e1 g, ← S.opM_mul π (hW g) (hU l), S.expM_opM π hπ (mul_mem (hW g) (hU l)),
      ← S.opM_mul π (S.expect_mem_bigAlg (mul_mem (hW g) (hU l))) (hB g l i)]
  have e3 : ∑ g : Fin 3, ∑ l, S.opM π (S.expect ((if g = 0 then V k * V j - S.expect (V k * V j)
        else S.pairAlg U T g (V k) (V j)) * U l) * B g l i) =
      S.opM π (∑ g : Fin 3, ∑ l, S.expect ((if g = 0 then V k * V j - S.expect (V k * V j)
        else S.pairAlg U T g (V k) (V j)) * U l) * B g l i) := by
    rw [S.opM_sum π Finset.univ fun g _ => sum_mem fun l _ => hterm g l]
    exact Finset.sum_congr rfl fun g _ => (S.opM_sum π Finset.univ fun l _ => hterm g l).symm
  rw [Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun l _ => e2 g l, e3,
    ← S.opM_mul π (hV k) (hV j), S.expM_opM π hπ hkj,
    ← S.opM_mul π (S.expect_mem_bigAlg hkj) (hA i),
    ← S.opM_add π (mul_mem (S.expect_mem_bigAlg hkj) (hA i))
      (sum_mem fun g _ => sum_mem fun l _ => hterm g l), h,
    ← S.opM_mul π (hV j) (hU i), S.expM_opM π hπ (mul_mem (hV j) (hU i)),
    ← S.opM_mul π (hV k) (S.expect_mem_bigAlg (mul_mem (hV j) (hU i)))]

/-! ### The fusion rules -/

/-- **The fusion rules of the model of the Haagerup subfactor.** Let `N₀ ≤ M₀` be the von
Neumann algebras of the small and the big algebra of an Izumi system in a tracial datum that
represents its twisted core. There are bimodules `S_θ` and `Y` over `N₀` with `M₀ ≅ N₀ ⊕ Y`,
`S_θ ⊗ S_θ ⊗ S_θ ≅ N₀`, `S_θ ⊗ Y ≅ Y ⊗ S_θ ⊗ S_θ`,
`Y ⊗ Y ≅ N₀ ⊕ Y ⊕ S_θ ⊗ Y ⊕ S_θ ⊗ S_θ ⊗ Y` and `S_θ ≇ N₀`: the hypotheses of
`Subfactor.isPrincipalGraph_haagerup_of_fusion`. -/
theorem exists_fusion (hπ : ∀ T, D.tr (π T) = S.Tr T) (hsurj : Function.Surjective π) :
    ∃ Sθ Y : Subfactor.BimodCatB ℂ ↥(Subalgebra.comap (D.subAlg (S.algM π)).toSubalgebra.val
        (D.subAlg (S.algN π)).toSubalgebra),
      Nonempty (Subfactor.inclusionBimodule (Subalgebra.comap
        (D.subAlg (S.algM π)).toSubalgebra.val (D.subAlg (S.algN π)).toSubalgebra) ≅ 𝟙_ _ ⊞ Y) ∧
      Nonempty (Sθ ⊗ (Sθ ⊗ Sθ) ≅ 𝟙_ _) ∧
      Nonempty (Sθ ⊗ Y ≅ Y ⊗ (Sθ ⊗ Sθ)) ∧
      Nonempty (Y ⊗ Y ≅ (𝟙_ _ ⊞ Y) ⊞ ((Sθ ⊗ Y) ⊞ ((Sθ ⊗ Sθ) ⊗ Y))) ∧
      IsEmpty (Sθ ≅ 𝟙_ _) := by
  have hfam := S.exists_fusion_families
  obtain ⟨U, V, T, Aa, B, hmem, hB, hexp, hBexp, hbasis, -, hT2, hT3, ha1, ha2, hb1, hb2, hinv⟩ :=
    hfam
  have hU : ∀ i, U i ∈ S.bigAlg := fun i => (hmem i).1
  have hV : ∀ i, V i ∈ S.bigAlg := fun i => (hmem i).2.1
  have hT : ∀ i, T i ∈ S.bigAlg := fun i => (hmem i).2.2.1
  have hA : ∀ i, Aa i ∈ S.bigAlg := fun i => (hmem i).2.2.2
  have hm : ∀ {Z : Matrix (Fin 2) (Fin 2) A}, Z ∈ S.bigAlg → S.twistAlg U T Z ∈ S.bigAlg :=
    fun hZ => S.twistAlg_mem_bigAlg hU hT hZ
  have hp : ∀ (g : Fin 3) {Z Z' : Matrix (Fin 2) (Fin 2) A}, Z ∈ S.bigAlg → Z' ∈ S.bigAlg →
      S.pairAlg U T g Z Z' ∈ S.bigAlg := fun g _ _ hZ hZ' => S.pairAlg_mem_bigAlg hU hT g hZ hZ'
  have hE0 : ∀ {X : Matrix (Fin 2) (Fin 2) A}, X ∈ S.bigAlg → S.expect X = 0 →
      S.expM π (S.opM π X) = 0 := fun hX h0 => by
    rw [S.expM_opM π hπ hX, h0, S.opM_zero]
  have hnt := S.nontrivial_comap_subAlg π
  refine Subfactor.exists_fusion_of_twist_of_outer
    (Subalgebra.comap (D.subAlg (S.algM π)).toSubalgebra.val (D.subAlg (S.algN π)).toSubalgebra)
    (S.expM π) (S.expM_mem π) (fun a ha => S.expM_of_mem π ha)
    (fun a ha x => S.expM_mul_left π ha x) (fun a ha x => S.expM_mul_right π ha x)
    (S.coreAlgEquiv π hπ hsurj 1) (S.coreAlgEquiv_coreAlgEquiv_coreAlgEquiv π hπ hsurj 1)
    (S.not_exists_forall_mul_eq_mul_coreAlgEquiv π hπ hsurj)
    (fun i => S.opM π (U i)) (fun i => S.opM π (V i)) (fun i => S.opM π (T i))
    (fun i => S.opM π (Aa i)) (fun g l i => S.opM π (B g l i))
    (fun i => hE0 (hV i) (hexp i).1) (fun i => hE0 (hT i) (hexp i).2.1)
    (fun i => hE0 (hA i) (hexp i).2.2) (fun g l i => hE0 (hB g l i) (hBexp g l i))
    (S.sum_expM_mul_opM_mul_opM π hπ hU hV hbasis)
    (fun k n => S.fusionTwist_opM_mul π hπ hsurj hU hT (hV k) (hT k) (hT2 k) n)
    ?_ ?_ ?_ ?_ ?_ ?_
  · -- the twist has order three
    intro k
    rw [S.fusionTwist_opM π hπ hsurj hU hT (hT k),
      S.fusionTwist_opM π hπ hsurj hU hT (hm (hT k)), hT3 k]
  · rw [← S.opM_one π, ← ha1, S.opM_sum π _ fun i _ => mul_mem (hA i) (hV i)]
    exact Finset.sum_congr rfl fun i _ => (S.opM_mul π (hA i) (hV i)).symm
  · intro g hg
    rw [Finset.sum_congr rfl fun i _ => S.fusionPairing_opM π hπ hsurj hU hT g (hA i) (hV i),
      ← S.opM_sum π _ fun i _ => hp g (hA i) (hV i), ha2 g hg, S.opM_zero]
  · intro g l
    rw [Finset.sum_congr rfl fun i _ => (S.opM_mul π (hB g l i) (hV i)).symm,
      ← S.opM_sum π _ fun i _ => mul_mem (hB g l i) (hV i), hb1 g l]
    split_ifs
    · rfl
    · exact S.opM_zero π
  · intro g l g' hg'
    rw [Finset.sum_congr rfl fun i _ =>
        S.fusionPairing_opM π hπ hsurj hU hT g' (hB g l i) (hV i),
      ← S.opM_sum π _ fun i _ => hp g' (hB g l i) (hV i), hb2 g l g' hg']
    split_ifs
    · rfl
    · exact S.opM_zero π
  · exact fun k j i => S.expM_mul_add_sum_expM_mul π hπ hsurj hU hT hV hA hB k j i (hinv k j i)

end IzumiSystem

end Haagerup
