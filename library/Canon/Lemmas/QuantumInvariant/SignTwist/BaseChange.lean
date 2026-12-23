/-
The quantum invariant of a coloured framed link over a larger field.
-/
import Canon.Lemmas.QuantumInvariant.LinkValueUnique
import Canon.Lemmas.QuantumInvariant.SignTwist.Generated

/-!
# The quantum invariant over a larger field

Along a homomorphism `φ` of fields, a sum of highest weight modules in matrix form at the parameter
`s` gives one at the parameter `φ s`, with the entries of the matrices of the generators carried
along `φ`; the braiding is carried along as well.  So a value of the quantum invariant of a coloured
framed link at `s` is carried to a value at `φ s`.

## Main results

* `QuantumInvariant.IsLinkValue.IsHighestWeightSum.map`: sums of highest weight modules.
* `QuantumGroup.IsBraiding.map`: the characterisation of the braiding.
* `QuantumInvariant.IsLinkValue.map`: values of the quantum invariant.
-/

open scoped Manifold Kronecker

namespace QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {K L : Type*} [Field K]
  [Field L] (φ : K →+* L) {s : Kˣ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K}
  {ρ' : Uq L ((Units.map φ.toMonoidHom s) ^ C.index) (RootDatum.rootLattice C) →ₐ[L]
    Matrix ι ι L}

/-- The matrices of a module over a field are matrices of the module over a larger field. -/
theorem exists_map_eq_map
    (hE : ∀ i, ρ' (Uq.E L _ (RootDatum.rootLattice C) i) =
      (ρ (Uq.E K _ (RootDatum.rootLattice C) i)).map φ)
    (hF : ∀ i, ρ' (Uq.F L _ (RootDatum.rootLattice C) i) =
      (ρ (Uq.F K _ (RootDatum.rootLattice C) i)).map φ)
    (hK : ∀ γ, ρ' (Uq.K L _ (RootDatum.rootLattice C) γ) =
      (ρ (Uq.K K _ (RootDatum.rootLattice C) γ)).map φ)
    (u : Uq K (s ^ C.index) (RootDatum.rootLattice C)) : ∃ u', ρ' u' = (ρ u).map φ := by
  induction u using Uq.induction_on with
  | algebraMap r =>
    refine ⟨algebraMap L _ (φ r), ?_⟩
    rw [AlgHom.commutes, AlgHom.commutes, Matrix.algebraMap_eq_diagonal,
      Matrix.algebraMap_eq_diagonal, Matrix.diagonal_map φ.map_zero]
    rfl
  | E i => exact ⟨_, hE i⟩
  | F i => exact ⟨_, hF i⟩
  | K γ => exact ⟨_, hK γ⟩
  | add a b ha hb =>
    obtain ⟨a', ha'⟩ := ha
    obtain ⟨b', hb'⟩ := hb
    exact ⟨a' + b', by rw [map_add, map_add, ha', hb']; exact (map_add φ.mapMatrix _ _).symm⟩
  | mul a b ha hb =>
    obtain ⟨a', ha'⟩ := ha
    obtain ⟨b', hb'⟩ := hb
    exact ⟨a' * b', by rw [map_mul, map_mul, ha', hb']; exact (map_mul φ.mapMatrix _ _).symm⟩

/-- A parameter that is not a root of unity is carried to one that is not. -/
theorem map_index_pow_ne_one (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (n : ℕ) (hn : n ≠ 0) :
    ((Units.map φ.toMonoidHom s) ^ C.index) ^ n ≠ 1 := fun h =>
  hq n hn (Units.map_injective (f := φ.toMonoidHom) φ.injective (by
    rw [map_pow, map_zpow, map_one]
    exact h))

/-- A sum of highest weight modules over a field gives one over a larger field, with the same
colours. -/
theorem _root_.QuantumInvariant.IsLinkValue.IsHighestWeightSum.map (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) {col : ι → I → ℤ}
    (hρ : QuantumInvariant.IsLinkValue.IsHighestWeightSum C s ρ col)
    (hE : ∀ i, ρ' (Uq.E L _ (RootDatum.rootLattice C) i) =
      (ρ (Uq.E K _ (RootDatum.rootLattice C) i)).map φ)
    (hF : ∀ i, ρ' (Uq.F L _ (RootDatum.rootLattice C) i) =
      (ρ (Uq.F K _ (RootDatum.rootLattice C) i)).map φ)
    (hK : ∀ γ, ρ' (Uq.K L _ (RootDatum.rootLattice C) γ) =
      (ρ (Uq.K K _ (RootDatum.rootLattice C) γ)).map φ) :
    QuantumInvariant.IsLinkValue.IsHighestWeightSum C (Units.map φ.toMonoidHom s) ρ' col := by
  classical
  have hgen : ∀ a v, ρ' v = (ρ a).map φ → ρ' v ∈ QuantumInvariant.blockSubring (K := L) col :=
    fun a v hav p q hpq => by rw [hav, Matrix.map_apply, hρ.1 a p q hpq, map_zero]
  have hblock : ∀ u, ρ' u ∈ QuantumInvariant.blockSubring (K := L) col := fun u => by
    induction u using Uq.induction_on with
    | algebraMap r =>
      intro p q hpq
      rw [AlgHom.commutes, Matrix.algebraMap_matrix_apply, if_neg fun h : p = q => hpq (h ▸ rfl)]
    | E i => exact hgen _ _ (hE i)
    | F i => exact hgen _ _ (hF i)
    | K γ => exact hgen _ _ (hK γ)
    | add a b ha hb => rw [map_add]; exact Subring.add_mem _ ha hb
    | mul a b ha hb => rw [map_mul]; exact Subring.mul_mem _ ha hb
  refine QuantumInvariant.isHighestWeightSum_of_generated hC (map_index_pow_ne_one φ hq)
    (iSup_weightVectors_map φ hK (hρ.iSup_weightVectors_eq_top hq)) hblock fun a => ?_
  obtain ⟨⟨z, hz, hzb, hzw, hzs⟩, hirr⟩ := hρ.2 a
  refine ⟨φ ∘ z, fun h => hz (funext fun b => φ.injective ?_), fun b hb => ?_,
    isWeightVector_map φ hK hzw, fun i => ?_, fun t ht => ?_⟩
  · rw [Pi.zero_apply, map_zero]
    exact congrFun h b
  · rw [Function.comp_apply, hzb b hb, map_zero]
  · funext b
    rw [hE, ← RingHom.map_mulVec, hzs i, Pi.zero_apply, Pi.zero_apply, map_zero]
  · have hb : ∀ b, ∃ u', (ρ' u').mulVec (φ ∘ z) = t b • Pi.single b (1 : L) := fun b => by
      by_cases hab : col b = col a
      · obtain ⟨u, hu⟩ := hirr z hz hzb (Pi.single b 1) fun c hc =>
          Pi.single_eq_of_ne (fun h : c = b => hc (h ▸ hab)) _
        obtain ⟨u', hu'⟩ := exists_map_eq_map φ hE hF hK u
        refine ⟨t b • u', ?_⟩
        rw [map_smul, Matrix.smul_mulVec, hu']
        congr 1
        funext c
        rw [← RingHom.map_mulVec, hu, Pi.single_apply, Pi.single_apply, apply_ite φ, map_one,
          map_zero]
      · exact ⟨0, by rw [map_zero, Matrix.zero_mulVec, ht b hab, zero_smul]⟩
    choose u' hu' using hb
    refine ⟨∑ b, u' b, ?_⟩
    rw [map_sum, Matrix.sum_mulVec, Finset.sum_congr rfl fun b _ => hu' b]
    funext c
    simp [Finset.sum_apply, Pi.single_apply]

omit [DecidableEq ι] in
/-- A bilinear identity for two spanning families holds for all vectors of their spans. -/
theorem mulVec_mul_eq_of_span {c : Matrix (ι × ι) (ι × ι) L} {a : L} {S T : Set (ι → L)}
    (h : ∀ z ∈ S, ∀ y ∈ T, c.mulVec (fun p => z p.1 * y p.2) = a • fun p : ι × ι => y p.1 * z p.2)
    {z y : ι → L} (hz : z ∈ Submodule.span L S) (hy : y ∈ Submodule.span L T) :
    c.mulVec (fun p => z p.1 * y p.2) = a • fun p : ι × ι => y p.1 * z p.2 := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    induction hy using Submodule.span_induction with
    | mem y hy => exact h z hz y hy
    | zero =>
      simp only [Pi.zero_apply, mul_zero, zero_mul]
      exact (Matrix.mulVec_zero c).trans (smul_zero a).symm
    | add y y' _ _ hy hy' =>
      have e₁ : (fun p : ι × ι => z p.1 * (y + y') p.2) =
          (fun p => z p.1 * y p.2) + fun p => z p.1 * y' p.2 := by
        funext p; simp [mul_add]
      have e₂ : (fun p : ι × ι => (y + y') p.1 * z p.2) =
          (fun p => y p.1 * z p.2) + fun p => y' p.1 * z p.2 := by
        funext p; simp [add_mul]
      rw [e₁, e₂, Matrix.mulVec_add, hy, hy', smul_add]
    | smul b y _ hy =>
      have e₁ : (fun p : ι × ι => z p.1 * (b • y) p.2) = b • fun p => z p.1 * y p.2 := by
        funext p; simp [mul_left_comm]
      have e₂ : (fun p : ι × ι => (b • y) p.1 * z p.2) = b • fun p => y p.1 * z p.2 := by
        funext p; simp [mul_assoc]
      rw [e₁, e₂, Matrix.mulVec_smul, hy, smul_comm]
  | zero =>
    simp only [Pi.zero_apply, mul_zero, zero_mul]
    exact (Matrix.mulVec_zero c).trans (smul_zero a).symm
  | add z z' _ _ hz hz' =>
    have e₁ : (fun p : ι × ι => (z + z') p.1 * y p.2) =
        (fun p => z p.1 * y p.2) + fun p => z' p.1 * y p.2 := by
      funext p; simp [add_mul]
    have e₂ : (fun p : ι × ι => y p.1 * (z + z') p.2) =
        (fun p => y p.1 * z p.2) + fun p => y p.1 * z' p.2 := by
      funext p; simp [mul_add]
    rw [e₁, e₂, Matrix.mulVec_add, hz, hz', smul_add]
  | smul b z _ hz =>
    have e₁ : (fun p : ι × ι => (b • z) p.1 * y p.2) = b • fun p => z p.1 * y p.2 := by
      funext p; simp [mul_assoc]
    have e₂ : (fun p : ι × ι => y p.1 * (b • z) p.2) = b • fun p => y p.1 * z p.2 := by
      funext p; simp [mul_left_comm]
    rw [e₁, e₂, Matrix.mulVec_smul, hz, smul_comm]

/-- A weight vector over the larger field is a combination of images of weight vectors. -/
theorem mem_span_map_of_isWeightVector
    (hK : ∀ γ, ρ' (Uq.K L _ (RootDatum.rootLattice C) γ) =
      (ρ (Uq.K K _ (RootDatum.rootLattice C) γ)).map φ)
    {ν : I → ℤ} {x : ι → L} (hx : IsWeightVector C (Units.map φ.toMonoidHom s) ρ' ν x) :
    x ∈ Submodule.span L {y : ι → L | ∃ z, IsWeightVector C s ρ ν z ∧ y = φ ∘ z} := by
  refine Submodule.span_mono ?_ (mem_span_of_forall_map_mulVec_eq_zero φ (fun i =>
    ρ (Uq.K K _ (RootDatum.rootLattice C) (Finsupp.single i 1)) -
      (((s ^ C.index) ^ ((C.d i : ℤ) * ν i) : Kˣ) : K) • 1) fun i => ?_)
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨z, fun i => ?_, rfl⟩
    have h1 := hz i
    rwa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at h1
  · have h1 : (ρ (Uq.K K _ (RootDatum.rootLattice C) (Finsupp.single i 1)) -
        (((s ^ C.index) ^ ((C.d i : ℤ) * ν i) : Kˣ) : K) • (1 : Matrix ι ι K)).map φ =
        (ρ (Uq.K K _ (RootDatum.rootLattice C) (Finsupp.single i 1))).map φ -
          φ (((s ^ C.index) ^ ((C.d i : ℤ) * ν i) : Kˣ) : K) • 1 := by
      change φ.mapMatrix (_ - _) = _
      rw [map_sub]
      congr 1
      exact (Matrix.map_smul' _ _ _ (map_mul φ)).trans
        (by rw [Matrix.map_one _ φ.map_zero φ.map_one])
    rw [h1, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← hK, hx i, sub_eq_zero]
    congr 1
    rw [← map_zpow, ← map_zpow]
    rfl

/-- The two properties of the braiding are carried along a homomorphism of fields. -/
theorem IsBraiding.map
    (hE : ∀ i, ρ' (Uq.E L _ (RootDatum.rootLattice C) i) =
      (ρ (Uq.E K _ (RootDatum.rootLattice C) i)).map φ)
    (hF : ∀ i, ρ' (Uq.F L _ (RootDatum.rootLattice C) i) =
      (ρ (Uq.F K _ (RootDatum.rootLattice C) i)).map φ)
    (hK : ∀ γ, ρ' (Uq.K L _ (RootDatum.rootLattice C) γ) =
      (ρ (Uq.K K _ (RootDatum.rootLattice C) γ)).map φ)
    {c : Matrix (ι × ι) (ι × ι) K} (hc : IsBraiding C s ρ c) :
    IsBraiding C (Units.map φ.toMonoidHom s) ρ' (c.map φ) := by
  have hkr : ∀ A B : Matrix ι ι K, A.map φ ⊗ₖ B.map φ = (A ⊗ₖ B).map φ := fun A B => by
    ext p q
    simp [Matrix.kroneckerMap_apply]
  have hone : (1 : Matrix ι ι L) = (1 : Matrix ι ι K).map φ :=
    (Matrix.map_one _ φ.map_zero φ.map_one).symm
  have hcomm : ∀ T : Matrix (ι × ι) (ι × ι) K, c * T = T * c →
      c.map φ * T.map φ = T.map φ * c.map φ := fun T hT => by
    rw [← Matrix.map_mul, hT, Matrix.map_mul]
  have hadd : ∀ A B : Matrix (ι × ι) (ι × ι) K, A.map φ + B.map φ = (A + B).map φ :=
    fun A B => (map_add φ.mapMatrix A B).symm
  refine ⟨fun i => ?_, fun i => ?_, fun γ => ?_, fun κ ν z y hz hy hys => ?_⟩
  · rw [tensorE, hE, hK, hone, hkr, hkr, hadd]
    exact hcomm _ (hc.1 i)
  · rw [tensorF, hF, hK, hone, hkr, hkr, hadd]
    exact hcomm _ (hc.2.1 i)
  · rw [tensorK, hK, hkr]
    exact hcomm _ (hc.2.2.1 γ)
  · refine mulVec_mul_eq_of_span ?_ (mem_span_map_of_isWeightVector φ hK hz)
      (mem_span_map_of_isSingular φ hE hK hy hys)
    rintro _ ⟨z, hz, rfl⟩ _ ⟨y, ⟨hy, hys⟩, rfl⟩
    have h1 := hc.2.2.2 κ ν z y hz hy hys
    funext p
    have h2 := RingHom.map_mulVec φ c (fun q : ι × ι => z q.1 * y q.2) p
    rw [h1] at h2
    have h3 : (φ ∘ fun q : ι × ι => z q.1 * y q.2) = fun q => (φ ∘ z) q.1 * (φ ∘ y) q.2 :=
      funext fun q => map_mul φ _ _
    rw [h3] at h2
    rw [← h2, ← map_zpow, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, map_mul]
    rfl

end QuantumGroup

namespace QuantumInvariant

open QuantumGroup IsLinkValue

variable {K L : Type*} [Field K] [Field L] (φ : K →+* L) {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The operator of a braid word is carried along a homomorphism of fields. -/
theorem map_wordOp {n : ℕ} (c : Matrix (ι × ι) (ι × ι) K) (w : List (Fin (n - 1) × Bool)) :
    (wordOp c w : Matrix (Fin n → ι) (Fin n → ι) K).map φ = wordOp (c.map φ) w := by
  have hsite : ∀ (i : Fin (n - 1)) (X : Matrix (ι × ι) (ι × ι) K),
      (siteOp i X : Matrix (Fin n → ι) (Fin n → ι) K).map φ = siteOp i (X.map φ) := fun i X => by
    ext f g
    simp only [siteOp, Matrix.map_apply, Matrix.of_apply, apply_ite φ, map_zero]
  have hinv : c⁻¹.map φ = (c.map φ)⁻¹ := by
    have hdet : (c.map φ).det = φ c.det := (φ.map_det c).symm
    have hadj : (c.map φ).adjugate = c.adjugate.map φ := (φ.map_adjugate c).symm
    rw [Matrix.inv_def, Matrix.inv_def, hdet, hadj, Ring.inverse_eq_inv', Ring.inverse_eq_inv']
    ext p q
    simp
  induction w with
  | nil => exact Matrix.map_one _ φ.map_zero φ.map_one
  | cons l w ih =>
    rw [wordOp, wordOp, Matrix.map_mul, ih, hsite, apply_ite (Matrix.map · φ), hinv]

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {s : Kˣ}

/-- **The quantum invariant over a larger field.**  A value of the quantum invariant of a coloured
framed link at the parameter `s` is carried by a homomorphism `φ` of fields to a value at `φ s`. -/
theorem IsLinkValue.map {m : ℕ}
    {L₀ : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {wt : Fin m → I → ℤ} {x : K} (hx : IsLinkValue C s L₀ wt x) :
    IsLinkValue C (Units.map φ.toMonoidHom s) L₀ wt (φ x) := by
  classical
  obtain ⟨hs, n, w, e, hfc, N, ρ, col, hρ, hcol, w₀, hw₀, rfl⟩ := hx
  have hC := CartanDatum.IsLongestWord.isFiniteType C hw₀
  have hq := pow_index_pow_ne_one C s hC hs
  obtain ⟨ρ', hE, hF, hK⟩ := exists_map_rep φ ρ
  have hρ' := hρ.map φ hC hq hE hF hK
  have hc : braiding C (Units.map φ.toMonoidHom s) ρ' ρ' w₀ = (braiding C s ρ ρ w₀).map φ :=
    IsBraiding.unique C _ ρ' (map_index_pow_ne_one φ hq) col hρ'
      (isBraiding_braiding C _ (map_index_pow_ne_one φ hq) ρ' col hρ' w₀ hw₀)
      ((isBraiding_braiding C s hq ρ col hρ w₀ hw₀).map φ hE hF hK)
  refine ⟨fun h => hs ?_, n, w, e, hfc, N, ρ', col, hρ', hcol, w₀, hw₀, ?_⟩
  · exact (Units.map_injective (f := φ.toMonoidHom) φ.injective).isOfFinOrder_iff.1 h
  · have hpow : powOp (ρ' (Uq.K L _ (RootDatum.rootLattice C) (-C.twoRho))) =
        (powOp (ρ (Uq.K K _ (RootDatum.rootLattice C) (-C.twoRho))) :
          Matrix (Fin n → Fin N) (Fin n → Fin N) K).map φ := by
      rw [hK]
      ext f g
      simp only [powOp, Matrix.map_apply, Matrix.of_apply, map_prod]
    rw [braidValue, braidValue, map_sum, hc, hpow, ← map_wordOp, ← Matrix.map_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [map_mul, map_prod, Matrix.map_apply]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [apply_ite φ, map_one, map_zero]

end QuantumInvariant
