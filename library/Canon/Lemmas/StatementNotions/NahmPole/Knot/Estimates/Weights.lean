/-
The weight vectors of the torus of a principal triple at a label.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Model.Exists

/-!
# Weight vectors

The complex span of the Lie algebra has an orthonormal basis of joint eigenvectors of the torus.
For a principal triple their degrees at `t₀` are integers, as the kernel of `t₀ + i t₁` is as
small as the centraliser of `t₂`, and their weights at a label are integers with the sign of the
degree: lowering a vector of degree `k > 1` by the roots gives one of degree `k - 1`.

## Main definitions

* `KapustinWitten.KnotEstimate.WeightBasis G t H`: the basis with the degrees and weights.

## Main results

* `KapustinWitten.KnotEstimate.exists_weightBasis`: there is one.
-/

open Matrix Module
open scoped Matrix.Norms.Frobenius

universe u

noncomputable section

namespace KapustinWitten.KnotEstimate

variable {n : Type u} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {t : Fin 3 → Matrix n n ℂ} {H : Matrix n n ℂ}

/-- An orthonormal basis of the complex span of the Lie algebra by joint eigenvectors of the
torus, with the degrees and the weights at the label. -/
structure WeightBasis (G : Submonoid (Matrix n n ℂ)) (t : Fin 3 → Matrix n n ℂ)
    (H : Matrix n n ℂ) where
  /-- The number of vectors. -/
  card : ℕ
  /-- The vectors. -/
  vec : Fin card → Matrix n n ℂ
  /-- Their eigenvalues. -/
  eval : Fin card → Matrix n n ℂ →ₗ[ℝ] ℝ
  /-- The degrees. -/
  deg : Fin card → ℤ
  /-- The weights at the label. -/
  charge : Fin card → ℤ
  /-- The vectors lie in the complex span. -/
  mem : ∀ i, vec i ∈ Submodule.span ℂ (Gauge.lieAlgebra G)
  /-- They are joint eigenvectors. -/
  eigen : ∀ i, ∀ X ∈ knotTorus G t, X * vec i - vec i * X = ((eval i X : ℂ) * Complex.I) • vec i
  /-- They are orthonormal. -/
  orth : ∀ i j, ((vec i)ᴴ * vec j).trace = if i = j then 1 else 0
  /-- They span. -/
  complete : ∀ Y ∈ Submodule.span ℂ (Gauge.lieAlgebra G),
    ∑ i, ((vec i)ᴴ * Y).trace • vec i = Y
  /-- The eigenvalues at `t₀`. -/
  eval_deg : ∀ i, eval i (t 0) = deg i
  /-- The eigenvalues at the label. -/
  eval_charge : ∀ i, eval i H = charge i
  /-- The weight has the sign of the degree. -/
  sign : ∀ i, (deg i = 0 → charge i = 0) ∧ (0 < deg i → 0 ≤ charge i) ∧
    (deg i < 0 → charge i ≤ 0)

/-- The square of the Frobenius norm as a trace. -/
theorem trace_conjTranspose_mul_self_eq (Y : Matrix n n ℂ) :
    (Yᴴ * Y).trace = ((‖Y‖ ^ 2 : ℝ) : ℂ) := by
  rw [UnitaryApprox.frobenius_norm_sq, ← UnitaryApprox.coe_sum_normSq_eq_trace]

/-- The commutator with a skew element is skew for the trace pairing. -/
theorem trace_commutator {X : Matrix n n ℂ} (hX : Xᴴ = -X) (P Y : Matrix n n ℂ) :
    (Pᴴ * (X * Y - Y * X)).trace = -((X * P - P * X)ᴴ * Y).trace := by
  have h : (Pᴴ * (Y * X)).trace = (X * (Pᴴ * Y)).trace := by rw [← mul_assoc, trace_mul_comm]
  simp [conjTranspose_mul, hX, mul_sub, add_mul, h, mul_assoc]
  ring

/-- The commutator with a skew element multiplies the pairing with an eigenvector by the
eigenvalue. -/
theorem trace_commutator_eigen {X P : Matrix n n ℂ} (hX : Xᴴ = -X) {c : ℝ}
    (hP : X * P - P * X = ((c : ℂ) * Complex.I) • P) (Y : Matrix n n ℂ) :
    (Pᴴ * (X * Y - Y * X)).trace = ((c : ℂ) * Complex.I) * (Pᴴ * Y).trace := by
  rw [trace_commutator hX, hP, conjTranspose_smul, smul_mul_assoc, trace_smul]
  simp

/-- An element of the span of the Lie algebra is skew. -/
theorem conjTranspose_eq_neg_of_mem_span (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    {X : Matrix n n ℂ} (hX : X ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) : Xᴴ = -X :=
  Gauge.conjTranspose_eq_neg_of_mem_lieAlgebra hG.mem_unitaryGroup
    ((Gauge.mem_span_lieAlgebra_iff hG.isClosed).1 hX)

/-- An element of the complex span is `p + i q` with `p`, `q` in the Lie algebra. -/
theorem exists_eq_add_I_smul (hG : Gauge.IsCompactSimpleUnitaryGroup G) {X : Matrix n n ℂ}
    (hX : X ∈ Submodule.span ℂ (Gauge.lieAlgebra G)) :
    ∃ p q : Submodule.span ℝ (Gauge.lieAlgebra G),
      (p : Matrix n n ℂ) + Complex.I • (q : Matrix n n ℂ) = X := by
  obtain ⟨h1, h2⟩ := parts_mem hG hX
  exact ⟨⟨_, h1⟩, -⟨_, h2⟩, by
    conv_rhs => rw [← skewPart_sub_crossPart X]
    simp [sub_eq_add_neg]⟩

/-- The complex span is stable under the conjugate transpose. -/
theorem conjTranspose_mem_complexSpan (hG : Gauge.IsCompactSimpleUnitaryGroup G) {X : Matrix n n ℂ}
    (hX : X ∈ Submodule.span ℂ (Gauge.lieAlgebra G)) :
    Xᴴ ∈ Submodule.span ℂ (Gauge.lieAlgebra G) := by
  obtain ⟨p, q, rfl⟩ := exists_eq_add_I_smul hG hX
  simp only [conjTranspose_add, conjTranspose_smul, conjTranspose_eq_neg_of_mem_span hG p.2,
    conjTranspose_eq_neg_of_mem_span hG q.2]
  exact add_mem (neg_mem (Submodule.span_le_restrictScalars ℝ ℂ _ p.2))
    (Submodule.smul_mem _ _ (neg_mem (Submodule.span_le_restrictScalars ℝ ℂ _ q.2)))

/-- A commutator in the complex span lies there. -/
theorem commutator_mem_complexSpan' (hG : Gauge.IsCompactSimpleUnitaryGroup G) {X Y : Matrix n n ℂ}
    (hX : X ∈ Submodule.span ℂ (Gauge.lieAlgebra G))
    (hY : Y ∈ Submodule.span ℂ (Gauge.lieAlgebra G)) :
    X * Y - Y * X ∈ Submodule.span ℂ (Gauge.lieAlgebra G) := by
  obtain ⟨p, q, rfl⟩ := exists_eq_add_I_smul hG hX
  convert add_mem (commutator_mem_complexSpan hG p.2 hY)
    (Submodule.smul_mem _ Complex.I (commutator_mem_complexSpan hG q.2 hY)) using 1
  simp [add_mul, mul_add, smul_sub]
  abel

/-- **An orthonormal basis of joint eigenvectors.** -/
theorem exists_eigenBasis (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) :
    ∃ (N : ℕ) (e : Fin N → Matrix n n ℂ),
      (∀ i, e i ∈ Submodule.span ℂ (Gauge.lieAlgebra G)) ∧
      (∀ i, ∀ X ∈ knotTorus G t, ∃ c : ℝ, X * e i - e i * X = ((c : ℂ) * Complex.I) • e i) ∧
      (∀ i j, ((e i)ᴴ * e j).trace = if i = j then 1 else 0) ∧
      ∀ Y ∈ Submodule.span ℂ (Gauge.lieAlgebra G), ∑ i, ((e i)ᴴ * Y).trace • e i = Y := by
  classical
  let P : ℕ → Prop := fun N => ∃ e : Fin N → Matrix n n ℂ,
    (∀ i, e i ∈ Submodule.span ℂ (Gauge.lieAlgebra G)) ∧
    (∀ i, ∀ X ∈ knotTorus G t, ∃ c : ℝ, X * e i - e i * X = ((c : ℂ) * Complex.I) • e i) ∧
    ∀ i j, ((e i)ᴴ * e j).trace = if i = j then 1 else 0
  have hle : ∀ N, P N → N ≤ finrank ℂ (Matrix n n ℂ) := by
    rintro N ⟨e, -, -, he⟩
    have hli : LinearIndependent ℂ e := Fintype.linearIndependent_iff.2 fun g hg j => by
      simpa [Finset.mul_sum, trace_sum, he] using congrArg (fun M => ((e j)ᴴ * M).trace) hg
    simpa using hli.fintype_card_le_finrank
  set N := Nat.findGreatest P (finrank ℂ (Matrix n n ℂ))
  obtain ⟨e, hm, heig, horth⟩ : P N := Nat.findGreatest_spec (Nat.zero_le _)
    ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  refine ⟨N, e, hm, heig, horth, fun Y hY => ?_⟩
  set r := Y - ∑ i, ((e i)ᴴ * Y).trace • e i with hr
  have hr0 : ∀ j, ((e j)ᴴ * r).trace = 0 := fun j => by
    simp [hr, mul_sub, Finset.mul_sum, trace_sum, horth]
  let T : Type u := {X : Matrix n n ℂ // X ∈ knotTorus G t}
  obtain ⟨s, f, hf, hfo, hsum⟩ := exists_eigenSum hG (fun X : T => X.1)
    (fun X => (mem_knotTorus.1 X.2).1) (fun X X' => commute_of_commute_first hG ht
      (mem_knotTorus.1 X.2).1 (mem_knotTorus.1 X'.2).1 (mem_knotTorus.1 X.2).2
      (mem_knotTorus.1 X'.2).2)
    (sub_mem hY (sum_mem fun i _ => Submodule.smul_mem _ _ (hm i)) :
      r ∈ Submodule.span ℂ (Gauge.lieAlgebra G))
  suffices s = ∅ by
    rw [this, Finset.sum_empty] at hsum
    exact (sub_eq_zero.1 (hr ▸ hsum.symm)).symm
  refine Finset.eq_empty_of_forall_notMem fun χ hχ => ?_
  have hdiff : ∀ χ' ∈ s, ∀ (i : Fin N) (X : T) (c : ℝ),
      X.1 * e i - e i * X.1 = ((c : ℂ) * Complex.I) • e i → c ≠ χ' X →
        ((e i)ᴴ * f χ').trace = 0 := fun χ' hχ' i X c hc hne => by
    have h := trace_commutator_eigen
      (conjTranspose_eq_neg_of_mem_span hG (mem_knotTorus.1 X.2).1) hc (f χ')
    rw [(hf χ' hχ').2.2 X, mul_smul_comm, trace_smul, smul_eq_mul, ← sub_eq_zero, ← sub_mul,
      ← sub_mul, ← Complex.ofReal_sub] at h
    simpa [Complex.I_ne_zero, sub_eq_zero, Ne.symm hne] using h
  have horthχ : ∀ i, ((e i)ᴴ * f χ).trace = 0 := fun i => by
    by_contra hne
    have hsame : ∀ (X : T) (c : ℝ), X.1 * e i - e i * X.1 = ((c : ℂ) * Complex.I) • e i →
        c = χ X := fun X c hc => by_contra fun h => hne (hdiff χ hχ i X c hc h)
    refine hne ?_
    refine Eq.trans ?_ (hr0 i)
    rw [← hsum.trans hr.symm, Finset.mul_sum, trace_sum]
    refine Eq.symm (Finset.sum_eq_single_of_mem (f := fun χ' => ((e i)ᴴ * f χ').trace) χ hχ
      fun χ' hχ' h => ?_)
    obtain ⟨X, hX⟩ := Function.ne_iff.1 h
    obtain ⟨c, hc⟩ := heig i X.1 X.2
    exact hdiff χ' hχ' i X c hc (hsame X c hc ▸ hX.symm)
  have hn : (‖f χ‖ : ℂ) ≠ 0 := by simpa using (hf χ hχ).2.1
  have hnew : P (N + 1) := by
    refine ⟨Fin.snoc e ((‖f χ‖ : ℂ)⁻¹ • f χ), fun i => ?_, fun i => ?_, fun i j => ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using Submodule.smul_mem _ _ (hf χ hχ).1
      · simpa using hm i
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · intro X hX
        refine ⟨χ ⟨X, hX⟩, ?_⟩
        simp only [Fin.snoc_last, mul_smul_comm, smul_mul_assoc, ← smul_sub]
        rw [(hf χ hχ).2.2 ⟨X, hX⟩, smul_comm]
      · simpa using heig i
    · refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
      · simp [conjTranspose_smul, trace_smul, trace_conjTranspose_mul_self_eq]
        field_simp
      · have h : ((f χ)ᴴ * e j).trace = 0 := by
          rw [← conjTranspose_conjTranspose (e j), ← conjTranspose_mul, trace_conjTranspose,
            horthχ j, star_zero]
        simp [conjTranspose_smul, trace_smul, h, (Fin.castSucc_lt_last j).ne']
      · simp [trace_smul, horthχ i, (Fin.castSucc_lt_last i).ne]
      · simpa using horth i j
  exact absurd (Nat.le_findGreatest (hle _ hnew) hnew) (by omega)

/-- **The degrees are integers.** -/
theorem exists_int_of_degree (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) {X : Matrix n n ℂ}
    (hX : X ∈ Submodule.span ℂ (Gauge.lieAlgebra G)) (hX0 : X ≠ 0) {k : ℝ}
    (hk : t 0 * X - X * t 0 = ((k : ℂ) * Complex.I) • X) : ∃ j : ℤ, k = j := by
  let _ := Gauge.frobeniusInner n
  set S := Submodule.span ℝ (Gauge.lieAlgebra G)
  let c : Fin 3 → S →ₗ[ℝ] S := fun a =>
    Gauge.lieAd hG.isClosed ⟨t a, Submodule.subset_span (ht.1 a)⟩
  have hb : NahmPole.IsTriple c := Gauge.isTriple_lieAd hG.isClosed ht.1 ht.2.1
  have hcoe : ∀ a (z : S), (c a z : Matrix n n ℂ) = t a * z - z * t a := fun _ _ => rfl
  obtain ⟨e, he⟩ := Gauge.exists_pairEquiv S fun Z hZ => conjTranspose_eq_neg_of_mem_span hG hZ
  have hspan : Submodule.span ℂ (S : Set (Matrix n n ℂ)) =
      Submodule.span ℂ (Gauge.lieAlgebra G) :=
    congrArg (Submodule.span ℂ) (Set.ext fun Z => Gauge.mem_span_lieAlgebra_iff hG.isClosed)
  set R := NahmPole.raisePair c
  have hR : ∀ z, (e (R z) : Matrix n n ℂ) =
      (t 0 + Complex.I • t 1) * e z - e z * (t 0 + Complex.I • t 1) := fun z => by
    simp [he, R, NahmPole.raisePair, hcoe, mul_add, add_mul, smul_sub, smul_smul]
    module
  have h1 : finrank ℝ (LinearMap.ker R) ≤
      2 * finrank ℂ (Gauge.complexCentralizer G (t 0 + Complex.I • t 1)) := by
    rw [← finrank_real_of_complex]
    refine LinearMap.finrank_le_finrank_of_injective
      (f := ({ toFun := fun z => ⟨e z.1, hspan ▸ (e z.1).2, by
                show (LinearMap.mulLeft ℂ (t 0 + Complex.I • t 1) -
                  LinearMap.mulRight ℂ (t 0 + Complex.I • t 1)) (e z.1 : Matrix n n ℂ) = 0
                simp [← hR, LinearMap.mem_ker.1 z.2]⟩
               map_add' := fun z w => Subtype.ext <| by simp
               map_smul' := fun r z => Subtype.ext <| by simp } :
        LinearMap.ker R →ₗ[ℝ]
          (Gauge.complexCentralizer G (t 0 + Complex.I • t 1)).restrictScalars ℝ)) ?_
    exact fun z w h => Subtype.ext (e.injective (Subtype.ext (congrArg Subtype.val h :)))
  have hskew : ∀ Z : S, (Z : Matrix n n ℂ)ᴴ = -Z := fun Z =>
    conjTranspose_eq_neg_of_mem_span hG Z.2
  have h2 : 2 * finrank ℂ (Gauge.complexCentralizer G (t 2)) ≤
      2 * finrank ℝ (LinearMap.ker (c 2)) := by
    have hfree : Module.Free ℝ (LinearMap.ker (c 2)) :=
      Module.Free.of_divisionRing (K := ℝ) (V := LinearMap.ker (c 2))
    rw [← finrank_real_of_complex, two_mul, ← Module.finrank_prod]
    have hmem : ∀ Z : Gauge.complexCentralizer G (t 2),
        ∃ p q : LinearMap.ker (c 2),
          ((p.1 : Matrix n n ℂ) + Complex.I • (q.1 : Matrix n n ℂ)) = Z := by
      rintro ⟨Z, hZ, hZ'⟩
      obtain ⟨p, q, rfl⟩ := exists_eq_add_I_smul hG hZ
      have h : (e (c 2 p, c 2 q) : Matrix n n ℂ) = 0 := by
        rw [he]
        simp [hcoe, mul_add, add_mul, smul_sub] at hZ' ⊢
        linear_combination (norm := module) hZ'
      have h0 : (c 2 p, c 2 q) = 0 := e.injective (Subtype.ext (by rw [h, map_zero]; rfl))
      obtain ⟨hp, hq⟩ := Prod.ext_iff.1 h0
      exact ⟨⟨p, hp⟩, ⟨q, hq⟩, rfl⟩
    let g : LinearMap.ker (c 2) × LinearMap.ker (c 2) →ₗ[ℝ]
        (Gauge.complexCentralizer G (t 2)).restrictScalars ℝ :=
      { toFun := fun z => ⟨(z.1.1 : Matrix n n ℂ) + Complex.I • (z.2.1 : Matrix n n ℂ), by
          refine ⟨add_mem (Submodule.span_le_restrictScalars ℝ ℂ _ z.1.1.2)
            (Submodule.smul_mem _ _ (Submodule.span_le_restrictScalars ℝ ℂ _ z.2.1.2)), ?_⟩
          have e1 := (hcoe 2 z.1.1).symm.trans
            (congrArg Subtype.val (LinearMap.mem_ker.1 z.1.2))
          have e2 := (hcoe 2 z.2.1).symm.trans
            (congrArg Subtype.val (LinearMap.mem_ker.1 z.2.2))
          simp only [Submodule.coe_zero] at e1 e2
          simp [mul_add, add_mul]
          linear_combination (norm := module) e1 + Complex.I • e2⟩
        map_add' := fun z w => Subtype.ext <| by simp [smul_add]; abel
        map_smul' := fun r z => Subtype.ext <| by simp [smul_comm Complex.I r, smul_add] }
    refine LinearMap.finrank_le_finrank_of_surjective (f := g) fun Z => ?_
    obtain ⟨p, q, h⟩ := hmem ⟨Z.1, Z.2⟩
    exact ⟨(p, q), Subtype.ext h⟩
  have h3 := ht.2.2 (t 2) (Submodule.subset_span (ht.1 2))
  -- carry `t₂` to `t₀`
  obtain ⟨q2, -, -⟩ := exp_quarter_conj ht.2.1.1 ht.2.1.2.1
  set g := NormedSpace.exp ((Real.pi / 2) • t 1) with hg
  set g' := NormedSpace.exp (-((Real.pi / 2) • t 1)) with hg'
  have hgg : g' * g = 1 ∧ g * g' = 1 := by
    constructor
    · rw [hg, hg', ← Matrix.exp_add_of_commute _ _ (Commute.refl ((Real.pi / 2) • t 1)).neg_left,
        neg_add_cancel, NormedSpace.exp_zero]
    · rw [hg, hg', ← Matrix.exp_add_of_commute _ _ (Commute.refl ((Real.pi / 2) • t 1)).neg_right,
        add_neg_cancel, NormedSpace.exp_zero]
  have hA : -((Real.pi / 2) • t 1) ∈ Gauge.lieAlgebra G :=
    (Gauge.mem_span_lieAlgebra_iff hG.isClosed).1
      (S.neg_mem (S.smul_mem _ (Submodule.subset_span (ht.1 1))))
  have hY : g' * X * g ∈ Submodule.span ℂ (Gauge.lieAlgebra G) := by
    rw [show g = NormedSpace.exp (-(-((Real.pi / 2) • t 1))) by rw [neg_neg]]
    clear hX0 hk
    induction hX using Submodule.span_induction with
    | mem Z hZ => exact Submodule.subset_span (exp_conj_mem_lieAlgebra hA hZ)
    | zero => simp
    | add Z W _ _ hZ hW => rw [mul_add, add_mul]; exact add_mem hZ hW
    | smul r Z _ hZ => rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ _ hZ
  obtain ⟨p, q, hpq⟩ := exists_eq_add_I_smul hG hY
  have hYk : t 2 * (g' * X * g) - g' * X * g * t 2 =
      ((k : ℂ) * Complex.I) • (g' * X * g) := by
    have e1 : g' * t 0 = t 2 * g' := by
      rw [← q2, ← mul_assoc, ← mul_assoc, hgg.1, one_mul]
    have e2 : t 0 * g = g * t 2 := by rw [← q2, mul_assoc, hgg.1, mul_one]
    rw [← smul_mul_assoc, ← mul_smul_comm, ← hk, mul_sub, sub_mul]
    simp only [← mul_assoc, e1]
    simp only [mul_assoc, e2]
  have hW : NahmPole.IsWeightPair c (-k) p q := by
    have h : (e (c 2 p + k • q, c 2 q - k • p) : Matrix n n ℂ) = 0 := by
      rw [he]
      rw [← hpq] at hYk
      simp [hcoe, mul_add, add_mul, smul_add, smul_sub, smul_smul, ← Complex.coe_smul,
        mul_comm (k : ℂ)] at hYk ⊢
      linear_combination (norm := module) hYk +
        (k : ℂ) • (Complex.I_mul_I • (q : Matrix n n ℂ))
    obtain ⟨hp, hq⟩ := Prod.ext_iff.1 (e.injective (Subtype.ext (by rw [h, map_zero]; rfl)) :
      ((c 2 p + k • q, c 2 q - k • p) : S × S) = 0)
    simp only [Prod.fst_zero, Prod.snd_zero] at hp hq
    exact ⟨by linear_combination (norm := module) hp, by linear_combination (norm := module) hq⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · exact ⟨0, by simp⟩
  have hp0 : p ≠ 0 := fun h => by
    have hq0 : q = 0 := by
      have := hW.1
      rw [h, map_zero, eq_comm, smul_eq_zero] at this
      exact this.resolve_left (neg_ne_zero.2 hk0)
    rw [h, hq0] at hpq
    simp at hpq
    refine hX0 ?_
    calc X = g * (g' * X * g) * g' := by
          simp only [← mul_assoc, hgg.2, one_mul]; rw [mul_assoc, hgg.2, mul_one]
      _ = 0 := by rw [← hpq]; simp
  obtain ⟨j, hj⟩ := NahmPole.exists_int_speed hb
    (h1.trans ((Nat.mul_le_mul_left 2 h3).trans h2)) hp0 hW
  exact ⟨-j, by push_cast; linarith⟩

/-- An eigenvalue at a label of the action by commutators is an integer. -/
theorem exists_int_of_charge (hH : IsKnotLabel G t H) {X : Matrix n n ℂ} (hX0 : X ≠ 0) {c : ℝ}
    (hc : H * X - X * H = ((c : ℂ) * Complex.I) • X) : ∃ j : ℤ, c = j := by
  have hcZ : NormedSpace.exp ((2 * Real.pi) • H) * X =
      X * NormedSpace.exp ((2 * Real.pi) • H) := by rw [hH.2.2.1, one_mul, mul_one]
  have h := exp_mul_mul_exp_neg (A := (2 * Real.pi) • H) (e := X)
    (c := ((2 * Real.pi * c : ℝ) : ℂ) * Complex.I) (by
      rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, hc, ← Complex.coe_smul, smul_smul]
      push_cast; ring_nf)
  rw [hcZ, mul_assoc, ← Matrix.exp_add_of_commute _ _ (Commute.refl ((2 * Real.pi) • H)).neg_right,
    add_neg_cancel, NormedSpace.exp_zero, mul_one] at h
  have h1 : Complex.exp (((2 * Real.pi * c : ℝ) : ℂ) * Complex.I) = 1 :=
    (smul_left_injective ℂ hX0 (show (1 : ℂ) • X = _ from (one_smul ℂ X).trans h)).symm
  obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.1 h1
  have hj' := congrArg Complex.im hj
  simp at hj'
  exact ⟨j, by nlinarith [Real.pi_pos]⟩

/-- Lowering does not kill a vector of positive degree. -/
theorem lower_ne_zero (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) {X : Matrix n n ℂ} (hX0 : X ≠ 0) {k : ℝ} (hk0 : 0 < k)
    (hk : t 0 * X - X * t 0 = ((k : ℂ) * Complex.I) • X) :
    (t 1 - Complex.I • t 2)ᴴ * X - X * (t 1 - Complex.I • t 2)ᴴ ≠ 0 := by
  have hskew : ∀ b, (t b)ᴴ = -t b := fun b =>
    Gauge.conjTranspose_eq_neg_of_mem_lieAlgebra hG.mem_unitaryGroup (ht.1 b)
  set E := t 1 - Complex.I • t 2
  intro h
  have hEH : E * Eᴴ - Eᴴ * E = (-(2 * Complex.I)) • t 0 := by
    rw [← ht.2.1.2.1]
    simp only [E, conjTranspose_sub, conjTranspose_smul, hskew, Complex.star_def, Complex.conj_I]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_neg, neg_mul, smul_neg,
      neg_smul, smul_smul, Complex.I_mul_I, smul_sub, neg_neg]
    module
  have hjac : (E * Eᴴ - Eᴴ * E) * X - X * (E * Eᴴ - Eᴴ * E) =
      (E * (Eᴴ * X - X * Eᴴ) - (Eᴴ * X - X * Eᴴ) * E) -
        (Eᴴ * (E * X - X * E) - (E * X - X * E) * Eᴴ) := by noncomm_ring
  rw [h, hEH, smul_mul_assoc, mul_smul_comm, ← smul_sub, hk, smul_smul,
    show -(2 * Complex.I) * ((k : ℂ) * Complex.I) = ((2 * k : ℝ) : ℂ) by
      push_cast; linear_combination (-2 * (k : ℂ)) * Complex.I_mul_I] at hjac
  have hp := congrArg (fun M => (Xᴴ * M).trace) hjac
  have hadj : (Xᴴ * (Eᴴ * (E * X - X * E) - (E * X - X * E) * Eᴴ)).trace =
      ((E * X - X * E)ᴴ * (E * X - X * E)).trace := by
    have h1 : (Xᴴ * ((E * X - X * E) * Eᴴ)).trace = (Eᴴ * Xᴴ * (E * X - X * E)).trace := by
      rw [← mul_assoc, trace_mul_comm, ← mul_assoc]
    rw [mul_sub, trace_sub, h1, ← mul_assoc, ← trace_sub, ← sub_mul]
    congr 2
    simp [conjTranspose_sub, conjTranspose_mul]
  simp only [mul_smul_comm, trace_smul, trace_conjTranspose_mul_self_eq, zero_mul, mul_zero,
    sub_zero, zero_sub, mul_neg, trace_neg, hadj, smul_eq_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_neg, Complex.ofReal_inj] at hp
  have : 0 < ‖X‖ ^ 2 := by positivity
  nlinarith [sq_nonneg ‖E * X - X * E‖]

omit [DecidableEq n] in
/-- Transposing reverses the eigenvalues at skew elements. -/
theorem commutator_conjTranspose {T X : Matrix n n ℂ} (hT : Tᴴ = -T) {c : ℝ}
    (hX : T * X - X * T = ((c : ℂ) * Complex.I) • X) :
    T * Xᴴ - Xᴴ * T = (((-c : ℝ) : ℂ) * Complex.I) • Xᴴ := by
  have := congrArg conjTranspose hX
  simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_smul, hT, mul_neg, neg_mul,
    sub_neg_eq_add, neg_add_eq_sub, star_mul', Complex.star_def, Complex.conj_ofReal,
    Complex.conj_I] at this
  rw [this]
  push_cast
  congr 1
  ring

/-- **The weight at a label of a vector of positive degree is not negative.** -/
theorem charge_nonneg (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) (hH : IsKnotLabel G t H) (j : ℕ) :
    ∀ X ∈ Submodule.span ℂ (Gauge.lieAlgebra G), X ≠ 0 →
      t 0 * X - X * t 0 = ((((j : ℝ) + 1 : ℝ) : ℂ) * Complex.I) • X →
      ∀ c : ℝ, H * X - X * H = ((c : ℂ) * Complex.I) • X → 0 ≤ c := by
  induction j with
  | zero =>
    intro X hX hX0 hk c hc
    exact hH.2.2.2 X hX hX0 (by simpa using hk) c hc
  | succ j ih =>
    intro X hX hX0 hk c hc
    obtain ⟨ι, _, e, Λ, m, h, D⟩ := exists_rootData hG ht hH
    have hsk : ∀ T ∈ Submodule.span ℝ (Gauge.lieAlgebra G), Tᴴ = -T := fun T hT =>
      conjTranspose_eq_neg_of_mem_span hG hT
    have ht0 : t 0 ∈ Submodule.span ℝ (Gauge.lieAlgebra G) := Submodule.subset_span (ht.1 0)
    obtain ⟨a, ha⟩ : ∃ a, (e a)ᴴ * X - X * (e a)ᴴ ≠ 0 := by
      by_contra! h0
      refine lower_ne_zero hG ht hX0 (show (0 : ℝ) < ((j + 1 : ℕ) : ℝ) + 1 by positivity)
        (by simpa [smul_smul] using hk) ?_
      simp [← D.sum, conjTranspose_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
        h0]
    have hrule : ∀ (T : Matrix n n ℂ) (r s : ℂ), T * (e a)ᴴ - (e a)ᴴ * T = r • (e a)ᴴ →
        T * X - X * T = s • X →
        T * ((e a)ᴴ * X - X * (e a)ᴴ) - ((e a)ᴴ * X - X * (e a)ᴴ) * T =
          (r + s) • ((e a)ᴴ * X - X * (e a)ᴴ) := fun T r s h1 h2 => by
      have : T * ((e a)ᴴ * X - X * (e a)ᴴ) - ((e a)ᴴ * X - X * (e a)ᴴ) * T =
          ((T * (e a)ᴴ - (e a)ᴴ * T) * X - X * (T * (e a)ᴴ - (e a)ᴴ * T)) +
            ((e a)ᴴ * (T * X - X * T) - (T * X - X * T) * (e a)ᴴ) := by noncomm_ring
      rw [this, h1, h2]
      simp only [smul_mul_assoc, mul_smul_comm, ← smul_sub, add_smul]
    have h0 := commutator_conjTranspose (hsk _ ht0) (D.eigen a _ ht0 rfl)
    have h1 := commutator_conjTranspose (hsk _ hH.1) (D.eigen a _ hH.1 hH.2.1)
    have hnext := ih _ (commutator_mem_complexSpan' hG (conjTranspose_mem_complexSpan hG (D.mem a))
      hX) ha (by
        rw [hrule _ _ _ h0 hk, D.degree]
        push_cast
        congr 1
        ring) (c - m a) (by
        rw [hrule _ _ _ h1 hc, D.weight]
        push_cast
        congr 1
        ring)
    linarith [(m a).cast_nonneg (α := ℝ)]

/-- **There is a weight basis.** -/
theorem exists_weightBasis (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) (hH : IsKnotLabel G t H) :
    Nonempty (WeightBasis G t H) := by
  obtain ⟨N, e, hm, heig, horth, hcomp⟩ := exists_eigenBasis hG ht
  have ht0 : t 0 ∈ knotTorus G t := mem_knotTorus.2 ⟨Submodule.subset_span (ht.1 0), rfl⟩
  have hH0 : H ∈ knotTorus G t := mem_knotTorus.2 ⟨hH.1, hH.2.1⟩
  have hsk : ∀ T ∈ knotTorus G t, Tᴴ = -T := fun T hT =>
    conjTranspose_eq_neg_of_mem_span hG (mem_knotTorus.1 hT).1
  let lam : Fin N → Matrix n n ℂ →ₗ[ℝ] ℝ := fun i =>
    Complex.imLm.comp ((Matrix.traceLinearMap n ℝ ℂ).comp ((LinearMap.mulLeft ℝ (e i)ᴴ).comp
      (LinearMap.mulRight ℝ (e i) - LinearMap.mulLeft ℝ (e i))))
  have hlam : ∀ i, ∀ X ∈ knotTorus G t, X * e i - e i * X = ((lam i X : ℂ) * Complex.I) • e i :=
    fun i X hX => by
      obtain ⟨c, hc⟩ := heig i X hX
      suffices lam i X = c by rw [this]; exact hc
      simp [lam, hc, horth]
  have hne : ∀ i, e i ≠ 0 := fun i h => by simpa [h] using horth i i
  choose k hk using fun i => exists_int_of_degree hG ht (hm i) (hne i) (hlam i _ ht0)
  choose m hm' using fun i => exists_int_of_charge hH (hne i) (hlam i _ hH0)
  have hpos : ∀ X ∈ Submodule.span ℂ (Gauge.lieAlgebra G), X ≠ 0 → ∀ (a : ℤ) (c : ℝ), 0 < a →
      t 0 * X - X * t 0 = (((a : ℝ) : ℂ) * Complex.I) • X →
      H * X - X * H = ((c : ℂ) * Complex.I) • X → 0 ≤ c := fun X hX hX0 a c ha h1 h2 => by
    refine charge_nonneg hG ht hH (a - 1).toNat X hX hX0 ?_ c h2
    rw [h1]
    have : ((a - 1).toNat : ℝ) + 1 = a := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]; push_cast; ring
    rw [this]
  refine ⟨⟨N, e, lam, k, m, hm, hlam, horth, hcomp, hk, hm', fun i => ⟨fun h0 => ?_,
    fun h0 => ?_, fun h0 => ?_⟩⟩⟩
  · obtain ⟨p, q, hpq⟩ := exists_eq_add_I_smul hG (hm i)
    have hcomm : t 0 * e i - e i * t 0 = 0 := by
      rw [hlam i _ ht0, hk, h0]; simp
    have hpp : skewPart n (e i) * t 0 = t 0 * skewPart n (e i) ∧
        crossPart n (e i) * t 0 = t 0 * crossPart n (e i) := by
      obtain ⟨h1, h2⟩ := parts_commutator (hsk _ ht0) (e i)
      rw [hcomm, map_zero] at h1 h2
      exact ⟨(sub_eq_zero.1 h1.symm).symm, (sub_eq_zero.1 h2.symm).symm⟩
    obtain ⟨hs, hc⟩ := parts_mem hG (hm i)
    have e1 := commute_of_commute_first hG ht hH.1 hs hH.2.1 hpp.1
    have e2 := commute_of_commute_first hG ht hH.1 hc hH.2.1 hpp.2
    have : ((lam i H : ℂ) * Complex.I) • e i = 0 := by
      rw [← hlam i _ hH0, ← skewPart_sub_crossPart (e i)]
      simp [mul_sub, sub_mul, e1, e2]
    simpa [smul_eq_zero, hne i, hm'] using this
  · have := hpos _ (hm i) (hne i) (k i) (m i) h0 (by rw [← hk]; exact hlam i _ ht0)
      (by rw [← hm']; exact hlam i _ hH0)
    exact_mod_cast this
  · have := hpos _ (conjTranspose_mem_complexSpan hG (hm i)) (by simpa using hne i) (-k i)
      (-(m i : ℝ)) (by omega) (by
        rw [commutator_conjTranspose (hsk _ ht0) (hlam i _ ht0), hk]; push_cast; rfl) (by
        rw [commutator_conjTranspose (hsk _ hH0) (hlam i _ hH0), hm'])
    exact_mod_cast (neg_nonneg.1 this)

end KapustinWitten.KnotEstimate

end
