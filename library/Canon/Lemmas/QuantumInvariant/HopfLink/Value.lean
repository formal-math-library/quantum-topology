/-
The quantum invariant of the Hopf link.
-/
import Canon.Lemmas.Braid.ClosedBraid.HopfClosure
import Canon.Lemmas.QuantumInvariant.HighestWeightSumExists
import Canon.Lemmas.QuantumInvariant.HopfLink.Encircling
import Canon.Lemmas.QuantumInvariant.HopfValue
import Canon.Lemmas.QuantumInvariant.TorusKnot.TypeAValues
import Canon.Lemmas.RootSystem.WeylCharacterValue

/-!
# The quantum invariant of the Hopf link

With framing zero and the colours `x` and `y`, the invariant of the positive Hopf link is the
quantum dimension of `V_x` times the value of the character of `V_y` at `e^ν ↦ v ^ (2 (x + ρ, ν))`.

## Main results

* `QuantumGroup.braidValue_sq`: the state sum of the word `σ₀ σ₀`.
* `QuantumGroup.isLinkValue_complexHopf`: the invariant of the Hopf link.
-/

open scoped Kronecker Manifold

namespace QuantumGroup

open QuantumInvariant

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {K : Type*} [Field K]
  {s : Kˣ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K} {col : ι → I → ℤ}

/-- The trace of a matrix that acts on the vectors of weight `ν` of an irreducible highest weight
module by the scalar `s ^ φ ν` is the value of the Weyl character. -/
theorem trace_eq_expEval_weylCharacter (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) [Nonempty ι] {wt : I → ℤ}
    (hwt : C.IsDominant wt) (hρ : IsLinkValue.IsHighestWeightSum C s ρ fun _ => wt)
    (φ : (I → ℤ) →+ ℤ) {A : Matrix ι ι K}
    (hA : ∀ μ, ∀ x ∈ weightVectors C s ρ μ, A.mulVec x = ((s ^ φ μ : Kˣ) : K) • x) :
    A.trace = expEval s φ (C.weylCharacter wt) := by
  classical
  have hint : DirectSum.IsInternal (weightVectors C s ρ) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_weightVectors hq)
      (hρ.iSup_weightVectors_eq_top hq)
  have hfin := finite_setOf_weightVectors_ne_bot (C := C) (s := s) (ρ := ρ) hq
  have hmaps : ∀ μ, Set.MapsTo (Matrix.toLin' A) (weightVectors C s ρ μ)
      (weightVectors C s ρ μ) := fun μ x hx => by
    rw [SetLike.mem_coe] at hx ⊢
    rw [Matrix.toLin'_apply, hA μ x hx]
    exact Submodule.smul_mem _ _ hx
  rw [← Matrix.trace_toLin'_eq, LinearMap.trace_eq_sum_trace_restrict' hint hfin hmaps,
    expEval_apply]
  have hsub : (Function.support fun μ : I → ℤ =>
      ((C.weylCharacter wt).coeff μ : K) * ((s ^ φ μ : Kˣ) : K)) ⊆ ↑hfin.toFinset := by
    intro μ hμ
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    intro hb
    apply hμ
    show ((C.weylCharacter wt).coeff μ : K) * _ = 0
    rw [← finrank_weightVectors_eq_coeff_weylCharacter hC hq hwt hρ μ, hb, finrank_bot,
      Nat.cast_zero, Int.cast_zero, zero_mul]
  rw [finsum_eq_sum_of_support_subset _ hsub]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hres : (Matrix.toLin' A).restrict (hmaps μ) = ((s ^ φ μ : Kˣ) : K) • LinearMap.id :=
    LinearMap.ext fun x => Subtype.ext (hA μ x x.2)
  rw [hres, map_smul, LinearMap.trace_id, smul_eq_mul, mul_comm,
    ← finrank_weightVectors_eq_coeff_weylCharacter hC hq hwt hρ μ, Int.cast_natCast]

/-- The same for the block of one colour of a sum of highest weight modules. -/
theorem trace_mul_blockProj_eq_expEval_weylCharacter (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hρ : IsLinkValue.IsHighestWeightSum C s ρ col) {y : I → ℤ} (hy : C.IsDominant y)
    (hy' : ∃ a, col a = y) (φ : (I → ℤ) →+ ℤ) {A : Matrix ι ι K}
    (hA : ∀ μ, ∀ x ∈ weightVectors C s ρ μ, A.mulVec x = ((s ^ φ μ : Kˣ) : K) • x) :
    (A * blockProj col y).trace = expEval s φ (C.weylCharacter y) := by
  have hblock : ∀ u, ρ u ∈ blockSubring col := fun u a b hab => hρ.1 u a b hab
  obtain ⟨ρ', hρρ', hρ', -⟩ := exists_blockRep C s ρ hq col hρ y
  have he : Function.Injective (Subtype.val : {a : ι // col a = y} → ι) := Subtype.val_injective
  have hrange : ∀ a, a ∈ Set.range (Subtype.val : {a : ι // col a = y} → ι) ↔ col a = y :=
    fun a => ⟨fun ⟨b, hb⟩ => hb ▸ b.2, fun h => ⟨⟨a, h⟩, rfl⟩⟩
  have hsub : ∀ u, ρ' u = (ρ u).submatrix Subtype.val Subtype.val := fun u =>
    Matrix.ext fun a b => hρρ' u a b
  have : Nonempty {a : ι // col a = y} := let ⟨a, ha⟩ := hy'; ⟨⟨a, ha⟩⟩
  rw [← trace_eq_expEval_weylCharacter hC hq hy hρ' φ
    (A := A.submatrix Subtype.val Subtype.val) fun μ x hx => ?_]
  · have h1 : (A * blockProj col y).trace =
        ∑ a ∈ Finset.univ.filter fun a => col a = y, A a a := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.diag_apply, blockProj, Matrix.mul_diagonal, mul_ite, mul_one, mul_zero]
    rw [h1, Finset.sum_subtype (p := fun a => col a = y) _ fun a => by simp]
    rfl
  · funext b
    rw [← mulVec_extend_apply he, hA μ _
      ((isWeightVector_extend_iff C s ρ ρ' he hrange hblock hsub μ x).2 hx), Pi.smul_apply,
      he.extend_apply, Pi.smul_apply]

namespace CartanDatum

/-- The additive form `μ ↦ D (x, μ)` on the weight lattice, for a weight `x`. -/
def scaledWeightHom (C : CartanDatum I) (x : I → ℤ) : (I → ℤ) →+ ℤ :=
  AddMonoidHom.mk' (C.scaledWeightForm x) (C.scaledWeightForm_add_right x)

/-- The value of the form. -/
theorem scaledWeightHom_apply (C : CartanDatum I) (x μ : I → ℤ) :
    C.scaledWeightHom x μ = C.scaledWeightForm x μ :=
  rfl

end CartanDatum

omit [Fintype I] [DecidableEq I] in
/-- The value of a character is invariant under the action of a word on the exponent. -/
theorem expEval_weylCharacter_of_weightWord {φ ψ : (I → ℤ) →+ ℤ} {w : List I} (y : I → ℤ)
    (h : ∀ ν, φ (C.weightWord w ν) = ψ ν) :
    expEval s φ (C.weylCharacter y) = (expEval s ψ (C.weylCharacter y) : K) := by
  rw [expEval_apply, expEval_apply]
  have e : Function.Bijective (C.weightWord w) :=
    ⟨Function.LeftInverse.injective (CartanDatum.weightWord_reverse_weightWord C w),
      Function.RightInverse.surjective (CartanDatum.weightWord_weightWord_reverse C w)⟩
  refine (finsum_comp_equiv (Equiv.ofBijective _ e)).symm.trans (finsum_congr fun ν => ?_)
  rw [Equiv.ofBijective_apply, C.coeff_weylCharacter_weightWord, h]

/-- The trace over the block of colour `y` of `K_{-2ρ}` times the scalars `v ^ (2 (w₀ x, ν))` is
the value of the Weyl character of `y` at `e^ν ↦ v ^ (2 (x + ρ, ν))`. -/
theorem trace_K_mul_weightScalar (hs : ¬ IsOfFinOrder s)
    (hρ : IsLinkValue.IsHighestWeightSum C s ρ col) {w₀ : List I} (hw₀ : C.IsLongestWord w₀)
    (x : I → ℤ) {y : I → ℤ} (hy : ∃ a, col a = y) :
    (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) * blockProj col y *
        weightScalar C s ρ fun ν =>
          ((s ^ (2 * C.scaledWeightForm (C.weightWord w₀ x) ν) : Kˣ) : K)).trace =
      expEval s (C.scaledWeightHom (2 • (x + C.rho))) (C.weylCharacter y) := by
  have hC := hw₀.isFiniteType
  have hq := QuantumInvariant.pow_index_pow_ne_one C s hC hs
  have hW := hρ.iSup_weightVectors_eq_top hq
  have hydom : C.IsDominant y := by
    obtain ⟨a, rfl⟩ := hy
    exact hρ.nonneg hq a
  set S := weightScalar C s ρ fun ν =>
    ((s ^ (2 * C.scaledWeightForm (C.weightWord w₀ x) ν) : Kˣ) : K)
  set G := ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))
  have h1 : (G * blockProj col y * S).trace = (S * G * blockProj col y).trace := by
    rw [Matrix.trace_mul_comm, mul_assoc]
  have h2 (u ν : I → ℤ) : C.scaledWeightForm (2 • u) ν = 2 * C.scaledWeightForm u ν := by
    rw [two_nsmul, C.scaledWeightForm_add_left, two_mul]
  have h3 (u u' ν : I → ℤ) : C.scaledWeightForm (u - u') ν =
      C.scaledWeightForm u ν - C.scaledWeightForm u' ν := by
    rw [sub_eq_add_neg, C.scaledWeightForm_add_left, C.scaledWeightForm_neg_left, sub_eq_add_neg]
  rw [h1, trace_mul_blockProj_eq_expEval_weylCharacter hC hq hρ hydom hy
    (C.scaledWeightHom (2 • C.weightWord w₀ x - 2 • C.rho)) fun ν v hv => ?_]
  · refine expEval_weylCharacter_of_weightWord (w := w₀) y fun ν => ?_
    rw [C.scaledWeightHom_apply, C.scaledWeightHom_apply, h3, h2,
      C.scaledWeightForm_weightWord, hw₀.scaledWeightForm_rho_weightWord, h2, h2,
      C.scaledWeightForm_add_left]
    ring
  · have h4 : (C.index : ℤ) * ∑ i, (-C.twoRho : I →₀ ℤ) i * ((C.d i : ℤ) * ν i) =
        -C.scaledWeightForm (2 • C.rho) ν := by
      rw [← hC.toWeight_twoRho, C.scaledWeightForm_toWeight_left, CartanDatum.form, ← mul_neg,
        ← Finset.sum_neg_distrib]
      simp only [Finsupp.neg_apply, neg_mul]
    rw [← Matrix.mulVec_mulVec, K_mulVec_of_mem_weightVectors hv, Matrix.mulVec_smul,
      weightScalar_mulVec hq hW _ hv, smul_smul, ← Units.val_mul, ← zpow_mul, ← zpow_add, h4,
      C.scaledWeightHom_apply, h3, h2, h2]
    congr 3
    ring

open IsLinkValue in
/-- **The state sum of the double crossing.**  With the colours `x` and `y` on the two components
of the closure of `σ₀ σ₀` it is the quantum dimension of `x` times the value of the Weyl character
of `y` at `e^ν ↦ v ^ (2 (x + ρ, ν))`. -/
theorem braidValue_sq (hs : ¬ IsOfFinOrder s) (hρ : IsHighestWeightSum C s ρ col) {w₀ : List I}
    (hw₀ : C.IsLongestWord w₀) {x y : I → ℤ} (hx : ∃ a, col a = x) (hy : ∃ a, col a = y)
    {ω : ReshetikhinTuraev.Component ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) →
      (I → ℤ) → K}
    (hω₀ : ∀ μ, ω (ReshetikhinTuraev.Component.mk _ 0) μ = if μ = x then 1 else 0)
    (hω₁ : ∀ μ, ω (ReshetikhinTuraev.Component.mk _ 1) μ = if μ = y then 1 else 0) :
    braidValue C s ρ col (braiding C s ρ ρ w₀)
        ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) ω =
      weylQuantumDim C s x *
        expEval s (C.scaledWeightHom (2 • (x + C.rho))) (C.weylCharacter y) := by
  have hC := hw₀.isFiniteType
  have hq := QuantumInvariant.pow_index_pow_ne_one C s hC hs
  have hW := hρ.iSup_weightVectors_eq_top hq
  have hxdom : C.IsDominant x := by
    obtain ⟨a, rfl⟩ := hx
    exact hρ.nonneg hq a
  set c := braiding C s ρ ρ w₀ with hc
  set G := ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) with hG
  set T := twistedTrace (G * blockProj col y) (c * c) with hT
  set t := expEval s (C.scaledWeightHom (2 • (x + C.rho))) (C.weylCharacter y) with ht
  have hTx : T * blockProj col x = t • blockProj col x := by
    refine matrix_ext_of_mulVec fun v => ?_
    rw [← Matrix.mulVec_mulVec, hT, hc,
      twistedTrace_braiding_sq_mulVec hq hρ hw₀ hx y fun b hb => by
        rw [blockProj_mulVec, if_neg hb],
      trace_K_mul_weightScalar hs hρ hw₀ x hy, Matrix.smul_mulVec]
  have h1 : (G * blockProj col x).trace = weylQuantumDim C s x := by
    rw [weylQuantumDim_eq_expEval_weylCharacter hC hs,
      trace_mul_blockProj_eq_expEval_weylCharacter hC hq hρ hxdom hx _ fun ν v hv => ?_]
    rw [K_mulVec_of_mem_weightVectors hv, ← zpow_mul]
    rfl
  have h2 : braidValue C s ρ col c ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) ω =
      (G * T * blockProj col x).trace := by
    have hT' : T = twistedTrace (blockProj col y * G) (c * c) := by
      rw [hT, map_mul_blockProj hρ]
    have hc2 : twoStrandOp c ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) = c * c := by
      simp only [twoStrandOp, if_true, Matrix.one_mul]
    rw [braidValue_two_strands_of_mk_ne _ _ _ _ _ _ Braid.component_mk_sq_ne, hc2, Matrix.trace]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.diag_apply, blockProj, Matrix.mul_diagonal, Matrix.mul_apply, mul_comm,
      Finset.mul_sum]
    simp only [hω₀, hω₁, hT', twistedTrace_apply, blockProj, Matrix.diagonal_mul,
      Finset.mul_sum, ← hG]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [h2, mul_assoc, hTx, Matrix.mul_smul, Matrix.trace_smul, h1, smul_eq_mul, mul_comm]

open Braid in
/-- **The quantum invariant of the Hopf link.**  With framing zero and colours `x` and `y` it is the
quantum dimension of `x` times the value of the Weyl character of `y` at
`e^ν ↦ v ^ (2 (x + ρ, ν))`. -/
theorem isLinkValue_complexHopf (hC : C.IsFiniteType) (hs : ¬ IsOfFinOrder s) {x y : I → ℤ}
    (hx : C.IsDominant x) (hy : C.IsDominant y)
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (hL : L.IsotopicB Kirby.complexHopf) :
    IsLinkValue C s ⟨L, fun _ => 0⟩ ![x, y]
      (weylQuantumDim C s x *
        expEval s (C.scaledWeightHom (2 • (x + C.rho))) (C.weylCharacter y)) := by
  obtain ⟨N, ρ, col, hρ, hcol⟩ := exists_isHighestWeightSum_of_isDominant C s hC
    (pow_index_pow_ne_one C s hC hs) ![x, y] (Fin.forall_fin_two.2 ⟨hx, hy⟩)
  obtain ⟨w₀, hw₀⟩ := CartanDatum.IsFiniteType.exists_isLongestWord C hC
  refine ⟨hs, 2, [(0, true), (0, true)], fun c => ReshetikhinTuraev.Component.mk _ c, ?_, N, ρ, col,
    hρ, hcol, w₀, hw₀, (braidValue_sq hs hρ hw₀ (hcol 0) (hcol 1) (fun μ => ?_) fun μ => ?_).symm⟩
  · obtain ⟨f, L₀, h1, h2, h3, h4⟩ := isFramedClosure_sq existsUnique_sameCycle_sq
    exact ⟨f, L₀, h1, hL.trans (FurtherProofs.Orbifold.isotopicB_hopfClosure.symm.trans h2),
      h3, h4⟩
  · refine if_congr ⟨?_, fun h => ⟨0, rfl, h.symm⟩⟩ rfl rfl
    rintro ⟨c, hc, rfl⟩
    fin_cases c
    · rfl
    · exact absurd hc component_mk_sq_ne
  · refine if_congr ⟨?_, fun h => ⟨1, rfl, h.symm⟩⟩ rfl rfl
    rintro ⟨c, hc, rfl⟩
    fin_cases c
    · exact absurd hc.symm component_mk_sq_ne
    · rfl

end QuantumGroup
