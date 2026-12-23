/-
The pairs with a level flag, as a family of cones over the flags.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.AffineSystem
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Weighted
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Endpoint.PairCoord
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Sweep.LevelFlags
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Pairs with a level flag

The pairs for which a flag is a level flag of a diagram form a cone without its vertex over the
flag, stable under the pairs which preserve the flag and whose covector kills the level `0`.  A
vector orthogonal to those translations has a nilpotent matrix.

## Main definitions

* `SkeinStructure.PlaneCurve.levelPairs`: the pairs with a level flag, in vectors.
* `SkeinStructure.PlaneCurve.translationMatrix`: the equations of the translations.

## Main results

* `SkeinStructure.PlaneCurve.isConstructible_levelPairs`.
* `SkeinStructure.PlaneCurve.chi_levelPairs_fibre`.
* `SkeinStructure.PlaneCurve.isNilpotent_of_orthogonal`.
-/

open Set Module Matrix
open SkeinStructure.Constructible

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {μ : YoungDiagram} {ι : Type} [Fintype ι] [DecidableEq ι]

variable (μ ι) in
/-- The flags with the pairs for which they are level flags, in vectors. -/
def levelPairs : Set ((μ.cells × ι × ι) ⊕ ((ι × ι) ⊕ ι) → ℂ) :=
  {z | ∃ F : μ.cells → Submodule ℂ (ι → ℂ), z ∘ Sum.inl = flagVec F ∧
    ∃ (a : End ℂ (ι → ℂ)) (η : Dual ℂ (ι → ℂ)), z ∘ Sum.inr = pairVec a η ∧
      tupleSubspace F ∈ levelFlags μ 1 (fun _ => ⊤) a η}

/-- The linear conditions on a pair to preserve the flag `p` and to kill its level `0`. -/
def translationMap (p : μ.cells × ι × ι → ℂ) :
    ((ι × ι) ⊕ ι → ℂ) →ₗ[ℂ] ((μ.cells × ι × ι) ⊕ (μ.cells × ι) → ℂ) where
  toFun l := Sum.elim
    (fun t => ((1 - memberMatrix p t.1) * vecMatrix l * memberMatrix p t.1) t.2.1 t.2.2)
    fun t => if 0 ≤ content t.1.1 then ((l ∘ Sum.inr) ᵥ* memberMatrix p t.1) t.2 else 0
  map_add' l l' := by
    have h : vecMatrix (l + l') = vecMatrix l + vecMatrix l' := rfl
    funext t
    rcases t with t | t
    · simp [h, Matrix.mul_add, Matrix.add_mul]
    · have h' : (l + l') ∘ Sum.inr = l ∘ Sum.inr + l' ∘ Sum.inr := rfl
      simp only [Sum.elim_inr, Pi.add_apply, h', Matrix.add_vecMul]
      split_ifs <;> simp
  map_smul' c l := by
    have h : vecMatrix (c • l) = c • vecMatrix l := rfl
    funext t
    rcases t with t | t
    · simp [h]
    · have h' : (c • l) ∘ Sum.inr = c • (l ∘ Sum.inr) := rfl
      simp only [Sum.elim_inr, Pi.smul_apply, h', Matrix.smul_vecMul, RingHom.id_apply]
      split_ifs <;> simp

/-- The equations of the translations over a flag. -/
def translationMatrix (p : μ.cells × ι × ι → ℂ) :
    Matrix ((μ.cells × ι × ι) ⊕ (μ.cells × ι)) ((ι × ι) ⊕ ι) ℂ :=
  LinearMap.toMatrix' (translationMap p)

/-- The equations have coefficients rational in the flag. -/
theorem isRationalOn_translationMatrix (i : (μ.cells × ι × ι) ⊕ (μ.cells × ι)) (k : (ι × ι) ⊕ ι) :
    IsRationalOn (fun z => translationMatrix (μ := μ) (complexCoord z) i k) univ := by
  have hp : ∀ q i j, IsRationalOn (fun z : (μ.cells × ι × ι) × Bool → ℝ =>
      memberMatrix (complexCoord z) q i j) univ := fun q i j =>
    isRationalOn_complexCoord _ (q, i, j)
  set l : (ι × ι) ⊕ ι → ℂ := Pi.single k 1
  simp only [translationMatrix, LinearMap.toMatrix'_apply]
  rcases i with t | t
  · exact IsRationalOn.matrix_mul (IsRationalOn.matrix_mul
      (fun i j => (IsRationalOn.const _ _).sub (hp t.1 i j))
      (B := fun _ => vecMatrix l) fun i j => IsRationalOn.const _ _) (hp t.1) t.2.1 t.2.2
  · show IsRationalOn (fun z : (μ.cells × ι × ι) × Bool → ℝ => if 0 ≤ content t.1.1 then
      ∑ i, l (Sum.inr i) * memberMatrix (complexCoord z) t.1 i t.2 else 0) univ
    split_ifs
    · exact IsRationalOn.sum _ fun i _ => (IsRationalOn.const _ _).mul (hp t.1 i t.2)
    · exact IsRationalOn.const _ _

/-- A translation preserves the flag, and its covector kills the level `0`. -/
theorem translationMatrix_mulVec_eq_zero_iff (F : μ.cells → Submodule ℂ (ι → ℂ))
    (l : (ι × ι) ⊕ ι → ℂ) :
    translationMatrix (flagVec F) *ᵥ l = 0 ↔
      (∀ q, ∀ v ∈ F q, vecMatrix l *ᵥ v ∈ F q) ∧
        ∀ q : μ.cells, 0 ≤ content q.1 → ∀ v ∈ F q, (l ∘ Sum.inr) ⬝ᵥ v = 0 := by
  rw [translationMatrix, LinearMap.toMatrix'_mulVec, funext_iff, Sum.forall]
  refine and_congr ⟨fun h q v hv => ?_, fun h t => ?_⟩ ⟨fun h q hq v hv => ?_, fun h t => ?_⟩
  · have h0 : (1 - memberMatrix (flagVec F) q) * vecMatrix l * memberMatrix (flagVec F) q = 0 :=
      Matrix.ext fun i j => h (q, i, j)
    have hv' := congrArg (· *ᵥ v) h0
    simp only [zero_mulVec, ← mulVec_mulVec, memberMatrix_flagVec, sub_mulVec, one_mulVec,
      (toMatrix_subspaceCoord_mulVec_eq_self_iff (F q) v).2 hv, sub_eq_zero] at hv'
    exact (toMatrix_subspaceCoord_mulVec_eq_self_iff (F q) _).1 hv'.symm
  · suffices h0 : (1 - memberMatrix (flagVec F) t.1) * vecMatrix l * memberMatrix (flagVec F) t.1 =
        0 by exact congrFun (congrFun h0 t.2.1) t.2.2
    refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
    simp only [Matrix.toLin'_apply, map_zero, LinearMap.zero_apply, ← mulVec_mulVec,
      memberMatrix_flagVec, sub_mulVec, one_mulVec]
    rw [(toMatrix_subspaceCoord_mulVec_eq_self_iff _ _).2
      (h t.1 _ (toMatrix_subspaceCoord_mulVec_mem _ v)), sub_self]
  · have h0 : (l ∘ Sum.inr) ᵥ* memberMatrix (flagVec F) q = 0 := funext fun j =>
      (if_pos hq).symm.trans (h (q, j))
    rw [← (toMatrix_subspaceCoord_mulVec_eq_self_iff (F q) v).2 hv, dotProduct_mulVec,
      ← memberMatrix_flagVec, h0, zero_dotProduct]
  · show (if 0 ≤ content t.1.1 then _ else _) = (0 : ℂ)
    split_ifs with hq
    · have := h t.1 hq _ (toMatrix_subspaceCoord_mulVec_mem _ (Pi.single t.2 1))
      rwa [dotProduct_mulVec, dotProduct_single_one, ← memberMatrix_flagVec] at this
    · rfl

/-- **Level flags as bases.**  A vector is in the family exactly when its flag has the dimensions
of the levels and a basis adapted to it follows the pattern of the diagram. -/
theorem mem_levelPairs_iff (hμ : μ.cells.card = Fintype.card ι)
    (z : (μ.cells × ι × ι) ⊕ ((ι × ι) ⊕ ι) → ℂ) :
    z ∈ levelPairs μ ι ↔ ∃ F : μ.cells → Submodule ℂ (ι → ℂ), z ∘ Sum.inl = flagVec F ∧
      (∀ q : μ.cells, finrank ℂ (F q) =
        ((Finset.univ : Finset μ.cells).filter fun p => content q.1 ≤ content p.1).card) ∧
      ∃ b : μ.cells → ι → ℂ, LinearIndependent ℂ b ∧
        (∀ p q : μ.cells, content q.1 ≤ content p.1 → b p ∈ F q) ∧
        (∀ p : μ.cells, vecMatrix (z ∘ Sum.inr) *ᵥ b p - goodNext μ b p ∈ F p) ∧
        ∀ p : μ.cells, 0 ≤ content p.1 →
          ((z ∘ Sum.inr) ∘ Sum.inr) ⬝ᵥ b p = diagValue p.1 := by
  constructor
  · rintro ⟨F, hF, a, η, hw, b, -, hrel, hη, hP⟩
    obtain rfl := tupleSubspace_injective hP
    refine ⟨_, hF, fun q => ?_, b, b.linearIndependent, fun p q h => ?_, fun p => ?_,
      fun p hp => ?_⟩
    · rw [finrank_levelSpan]
      simp
    · exact mem_levelSpan_self b (by simpa using h)
    · rw [hw, vecMatrix_pairVec, LinearMap.toMatrix'_mulVec]
      simpa using hrel p
    · rw [hw, pairVec_inr_dotProduct]
      exact hη p (by simpa using hp)
  · rintro ⟨F, hF, hdim, b, hli, hb, hrel, hη⟩
    let B : Basis μ.cells ℂ (ι → ℂ) := basisOfLinearIndependentOfCardEqFinrank' b hli
      (by rw [Fintype.card_coe, hμ, finrank_fintype_fun_eq_card])
    have hB : ⇑B = b := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
    have heq : F = fun q : μ.cells => levelSpan μ 1 B (1 * content q.1) := by
      funext q
      refine (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_).symm
      · rintro _ ⟨p, hp, rfl⟩
        rw [hB]
        exact hb p q (by simpa using hp)
      · refine (finrank_levelSpan (σ := 1) B (1 * content q.1)).trans ?_
        simp [hdim]
    refine ⟨F, hF, (vecMatrix (z ∘ Sum.inr)).toLin', dotProductEquiv ℂ ι ((z ∘ Sum.inr) ∘ Sum.inr),
      (pairVec_vecMatrix _).symm, B, fun p => Submodule.mem_top, fun p => ?_, fun p hp => ?_,
      congrArg tupleSubspace heq⟩
    · rw [show (1 : ℤ) * (content p.1 - 1) + 1 = 1 * content p.1 by ring, Matrix.toLin'_apply, hB]
      have := hrel p
      rw [heq] at this
      simpa [hB] using this
    · rw [dotProductEquiv_apply_apply, hB]
      exact hη p (by simpa using hp)

/-- The family is a family of cones. -/
theorem smul_mem_levelPairs (hμ : μ.cells.card = Fintype.card ι)
    {z : (μ.cells × ι × ι) ⊕ ((ι × ι) ⊕ ι) → ℂ} (hz : z ∈ levelPairs μ ι) {t : ℂ} (ht : t ≠ 0) :
    Sum.elim (z ∘ Sum.inl) (t • (z ∘ Sum.inr)) ∈ levelPairs μ ι := by
  obtain ⟨F, hF, hdim, b, hli, hb, hrel, hη⟩ := (mem_levelPairs_iff hμ z).1 hz
  let c : μ.cells → ℂ := fun p => t ^ (-1 - content p.1)
  have hc : ∀ p, c p ≠ 0 := fun p => zpow_ne_zero _ ht
  refine (mem_levelPairs_iff hμ _).2 ⟨F, hF, hdim, fun p => c p • b p,
    hli.units_smul fun p => Units.mk0 (c p) (hc p),
    fun p q h => (F q).smul_mem _ (hb p q h), fun p => ?_, fun p hp => ?_⟩
  · have hn : goodNext μ (fun q => c q • b q) p = (t * c p) • goodNext μ b p := by
      unfold goodNext
      split
      · rename_i hn
        show c ⟨_, hn⟩ • b _ = _
        rw [show c ⟨_, hn⟩ = t * c p by
          simp only [c, content_nextCell]
          rw [show (-1 - (content p.1 - 1) : ℤ) = (-1 - content p.1) + 1 by ring, zpow_add_one₀ ht,
            mul_comm]]
      · rw [smul_zero]
    rw [Sum.elim_comp_inr, hn, show vecMatrix (t • (z ∘ Sum.inr)) = t • vecMatrix (z ∘ Sum.inr) from
      rfl, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, ← smul_sub]
    exact (F p).smul_mem _ (hrel p)
  · rw [Sum.elim_comp_inr, show (t • (z ∘ Sum.inr)) ∘ Sum.inr = t • ((z ∘ Sum.inr) ∘ Sum.inr) from
      rfl, smul_dotProduct, dotProduct_smul, hη p hp]
    unfold diagValue
    split_ifs with hd
    · simp only [c, content, hd, sub_self, sub_zero, _root_.zpow_neg_one, smul_eq_mul, mul_one]
      exact mul_inv_cancel₀ ht
    · simp

/-- The translations keep the family. -/
theorem add_mem_levelPairs (hμ : μ.cells.card = Fintype.card ι)
    {z : (μ.cells × ι × ι) ⊕ ((ι × ι) ⊕ ι) → ℂ} (hz : z ∈ levelPairs μ ι) {l : (ι × ι) ⊕ ι → ℂ}
    (hl : translationMatrix (z ∘ Sum.inl) *ᵥ l = 0) :
    Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr + l) ∈ levelPairs μ ι := by
  obtain ⟨F, hF, hdim, b, hli, hb, hrel, hη⟩ := (mem_levelPairs_iff hμ z).1 hz
  rw [hF, translationMatrix_mulVec_eq_zero_iff] at hl
  refine (mem_levelPairs_iff hμ _).2 ⟨F, hF, hdim, b, hli, hb, fun p => ?_, fun p hp => ?_⟩
  · rw [Sum.elim_comp_inr, show vecMatrix (z ∘ Sum.inr + l) =
      vecMatrix (z ∘ Sum.inr) + vecMatrix l from rfl, add_mulVec, add_sub_right_comm]
    exact (F p).add_mem (hrel p) (hl.1 p _ (hb p p le_rfl))
  · rw [Sum.elim_comp_inr, show (z ∘ Sum.inr + l) ∘ Sum.inr =
      (z ∘ Sum.inr) ∘ Sum.inr + l ∘ Sum.inr from rfl, add_dotProduct,
      hl.2 p hp _ (hb p p le_rfl), add_zero, hη p hp]

/-- The vertices of the cones are not in the family. -/
theorem inr_ne_zero_of_mem_levelPairs (hμ : μ.cells.card = Fintype.card ι) [Nonempty ι]
    {z : (μ.cells × ι × ι) ⊕ ((ι × ι) ⊕ ι) → ℂ} (hz : z ∈ levelPairs μ ι) : z ∘ Sum.inr ≠ 0 := by
  obtain ⟨F, -, -, b, -, -, -, hη⟩ := (mem_levelPairs_iff hμ z).1 hz
  obtain ⟨⟨i, j⟩, hp⟩ : μ.cells.Nonempty := Finset.card_pos.1 (hμ ▸ Fintype.card_pos)
  have h0 := hη ⟨(0, 0), (μ.mem_cells _).2
    (μ.up_left_mem (Nat.zero_le i) (Nat.zero_le j) ((μ.mem_cells _).1 hp))⟩ (by simp [content])
  intro h
  rw [h] at h0
  simp [diagValue] at h0

/-- A vector orthogonal to the translations has a nilpotent matrix. -/
theorem isNilpotent_of_orthogonal
    {z : (μ.cells × ι × ι) ⊕ ((ι × ι) ⊕ ι) → ℂ} (hz : z ∈ levelPairs μ ι)
    {ξ : (ι × ι) ⊕ ι → ℂ}
    (hξ : ∀ l, translationMatrix (z ∘ Sum.inl) *ᵥ l = 0 → ξ ⬝ᵥ l = 0) :
    IsNilpotent (vecMatrix ξ) := by
  classical
  obtain ⟨F, hF, a, η, -, B, -, -, -, hP⟩ := hz
  obtain rfl := tupleSubspace_injective hP
  rw [hF] at hξ
  set T := (vecMatrix ξ)ᵀ
  -- the transpose climbs one level
  have hclimb : ∀ p : μ.cells, T *ᵥ B p ∈ levelSpan μ 1 B (content p.1 + 1) := by
    intro p
    rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
    intro φ hφ
    set y : ι → ℂ := (dotProductEquiv ℂ ι).symm φ
    have hy : ∀ v, φ v = y ⬝ᵥ v := fun v =>
      (LinearMap.congr_fun ((dotProductEquiv ℂ ι).apply_symm_apply φ) v).symm
    let l : (ι × ι) ⊕ ι → ℂ := Sum.elim (fun t => B p t.1 * y t.2) 0
    have hl : ∀ v, vecMatrix l *ᵥ v = φ v • B p := fun v => funext fun i => by
      simp only [Matrix.mulVec, dotProduct, vecMatrix, of_apply, l, Sum.elim_inl, Pi.smul_apply,
        smul_eq_mul, hy, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h0 := hξ l ((translationMatrix_mulVec_eq_zero_iff _ l).2
      ⟨fun q v hv => ?_, fun q _ v _ => by simp [l]⟩)
    · rw [hy]
      rw [← h0]
      simp only [T, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, l, Sum.elim_inl,
        Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, Matrix.mulVec,
        transpose_apply, vecMatrix, of_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · rw [hl]
      by_cases hqp : content q.1 ≤ content p.1
      · exact Submodule.smul_mem _ _ (mem_levelSpan_self B (by simpa using hqp))
      · have hv' : v ∈ levelSpan μ 1 B (content p.1 + 1) :=
          levelSpan_anti B (by rw [one_mul]; lia) hv
        rw [(Submodule.mem_dualAnnihilator φ).1 hφ v hv', zero_smul]
        exact zero_mem _
  have hstep : ∀ (k : ℕ) c, ∀ v ∈ levelSpan μ 1 B c,
      (T ^ k) *ᵥ v ∈ levelSpan μ 1 B (c + k) := by
    intro k
    induction k with
    | zero => intro c v hv; simpa using hv
    | succ k ih =>
      intro c v hv
      rw [pow_succ, ← mulVec_mulVec]
      have hTv : T *ᵥ v ∈ levelSpan μ 1 B (c + 1) := by
        suffices hle : levelSpan μ 1 B c ≤ (levelSpan μ 1 B (c + 1)).comap T.toLin' from hle hv
        refine Submodule.span_le.2 ?_
        rintro _ ⟨p, hp, rfl⟩
        have hp' : c ≤ 1 * content p.1 := hp
        exact levelSpan_anti B (by lia) (hclimb p)
      convert ih (c + 1) _ hTv using 2
      push_cast
      ring
  set N := Finset.univ.sup fun p : μ.cells => (content p.1).natAbs
  have hN : ∀ p : μ.cells, (content p.1).natAbs ≤ N := fun p =>
    Finset.le_sup (f := fun p : μ.cells => (content p.1).natAbs) (Finset.mem_univ p)
  have htop : levelSpan μ 1 B (-(N : ℤ)) = ⊤ := by
    rw [levelSpan, show {p : μ.cells | -(N : ℤ) ≤ 1 * content p.1} = univ from
      eq_univ_of_forall fun p => by have := hN p; simp only [mem_ofPred_eq]; lia, image_univ]
    exact B.span_eq
  have hbot : levelSpan μ 1 B (-(N : ℤ) + (2 * N + 1 : ℕ)) = ⊥ := by
    rw [levelSpan, show {p : μ.cells | -(N : ℤ) + (2 * N + 1 : ℕ) ≤ 1 * content p.1} = ∅ from
      eq_empty_of_forall_notMem fun p hp => by
        have := hN p
        simp only [mem_ofPred_eq] at hp
        lia, image_empty, Submodule.span_empty]
  refine ⟨2 * N + 1, Matrix.transpose_injective ?_⟩
  rw [transpose_pow, transpose_zero]
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  rw [Matrix.toLin'_apply, map_zero, LinearMap.zero_apply]
  have h := hstep (2 * N + 1) (-(N : ℤ)) v (htop ▸ Submodule.mem_top)
  rw [hbot] at h
  exact (Submodule.mem_bot ℂ).1 h

/-- The family is constructible. -/
theorem isConstructible_levelPairs (hμ : μ.cells.card = Fintype.card ι) :
    IsConstructible (complexCoord ⁻¹' levelPairs μ ι) := by
  classical
  let e : μ.cells ≃ ι := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hμ])
  let V := ((μ.cells × ι × ι) ⊕ ((ι × ι) ⊕ ι)) × Bool → ℝ
  let p : V → μ.cells × ι × ι → ℂ := fun z => complexCoord z ∘ Sum.inl
  let w : V → (ι × ι) ⊕ ι → ℂ := fun z => complexCoord z ∘ Sum.inr
  have hp : ∀ q i j, IsRationalOn (fun z => memberMatrix (p z) q i j) (univ : Set V) :=
    fun q i j => isRationalOn_complexCoord _ (Sum.inl (q, i, j))
  have hA : ∀ i j, IsRationalOn (fun z => vecMatrix (w z) i j) (univ : Set V) := fun i j =>
    isRationalOn_complexCoord _ (Sum.inr (Sum.inl (i, j)))
  have hv : ∀ j, IsRationalOn (fun z => w z (Sum.inr j)) (univ : Set V) := fun j =>
    isRationalOn_complexCoord _ (Sum.inr (Sum.inr j))
  let N : μ.cells → ℕ := fun q =>
    ((Finset.univ : Finset μ.cells).filter fun r => content q.1 ≤ content r.1).card
  let P : MvPolynomial (μ.cells × ι) ℂ :=
    (Matrix.of fun i k : ι => MvPolynomial.X (e.symm k, i)).det
  have hP : ∀ g : μ.cells × ι → ℂ,
      MvPolynomial.eval g P ≠ 0 ↔ LinearIndependent ℂ fun q i => g (q, i) := fun g => by
    have hdet : MvPolynomial.eval g P = (Matrix.of fun i k : ι => g (e.symm k, i)).det := by
      rw [RingHom.map_det]
      congr 1
      ext i k
      simp
    rw [hdet, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
      ← Matrix.linearIndependent_cols_iff_isUnit, ← linearIndependent_equiv e.symm]
    rfl
  let next : μ.cells → (μ.cells × ι → ℂ) → ι → ℂ := fun r g =>
    goodNext μ (fun q i => g (q, i)) r
  let φ : ((μ.cells × ι × ι) ⊕ (μ.cells × ι × ι) ⊕ μ.cells) ⊕
      ((μ.cells × μ.cells) × ι ⊕ μ.cells × ι ⊕ μ.cells) → V → (μ.cells × ι → ℂ) → ℂ :=
    Sum.elim
      (Sum.elim
        (fun t z _ => (memberMatrix (p z) t.1 * memberMatrix (p z) t.1) t.2.1 t.2.2 -
          memberMatrix (p z) t.1 t.2.1 t.2.2)
        (Sum.elim
          (fun t z _ => (memberMatrix (p z) t.1)ᴴ t.2.1 t.2.2 - memberMatrix (p z) t.1 t.2.1 t.2.2)
          fun q z _ => (memberMatrix (p z) q).trace - (N q : ℂ)))
      (Sum.elim
        (fun t z g => if content t.1.1.1 ≤ content t.1.2.1 then
          g (t.1.2, t.2) - ∑ j, memberMatrix (p z) t.1.1 t.2 j * g (t.1.2, j) else 0)
        (Sum.elim
          (fun t z g => ((∑ l, vecMatrix (w z) t.2 l * g (t.1, l)) - next t.1 g t.2) -
            ∑ k, memberMatrix (p z) t.1 t.2 k *
              ((∑ l, vecMatrix (w z) k l * g (t.1, l)) - next t.1 g k))
          fun q z g => if 0 ≤ content q.1 then
            (∑ j, w z (Sum.inr j) * g (q, j)) - diagValue q.1 else 0))
  have hnext : ∀ r i, IsAffineOn (fun _ g => next r g i) (univ : Set V) := fun r i => by
    unfold next goodNext
    split
    · exact isAffineOn_unknown _ _
    · simpa using (IsRationalOn.const 0 (univ : Set V)).isAffineOn (ι := μ.cells × ι)
  have hrel : ∀ r i, IsAffineOn
      (fun z g => (∑ l, vecMatrix (w z) i l * g (r, l)) - next r g i) (univ : Set V) := fun r i =>
    (IsAffineOn.sum _ fun l _ => (isAffineOn_unknown _ _).rational_mul (hA i l)).sub (hnext r i)
  have hφ : ∀ t, IsAffineOn (φ t) (univ : Set V) := by
    rintro ((t | t | q) | t | t | q) <;> simp only [φ, Sum.elim_inl, Sum.elim_inr]
    · exact ((IsRationalOn.matrix_mul (hp _) (hp _) _ _).sub (hp _ _ _)).isAffineOn
    · exact (((hp _ t.2.2 t.2.1).conj).sub (hp _ _ _)).isAffineOn
    · exact ((IsRationalOn.sum _ fun i _ => hp q i i).sub (IsRationalOn.const _ _)).isAffineOn
    · split_ifs
      · exact (isAffineOn_unknown _ _).sub (IsAffineOn.sum _ fun j _ =>
          (isAffineOn_unknown _ _).rational_mul (hp _ _ _))
      · exact (IsRationalOn.const 0 _).isAffineOn
    · exact (hrel _ _).sub (IsAffineOn.sum _ fun k _ => (hrel _ _).rational_mul (hp _ _ _))
    · split_ifs
      · exact (IsAffineOn.sum _ fun j _ => (isAffineOn_unknown _ _).rational_mul (hv j)).sub
          (IsRationalOn.const _ _).isAffineOn
      · exact (IsRationalOn.const 0 _).isAffineOn
  convert isConstructible_setOf_exists_affine isConstructible_univ hφ P using 1
  ext z
  simp only [mem_preimage, mem_ofPred_eq, mem_univ, true_and]
  rw [mem_levelPairs_iff hμ]
  constructor
  · rintro ⟨F, hF, hdim, b, hli, hb, hr, hη⟩
    refine ⟨fun t => b t.1 t.2, ?_, (hP _).2 hli⟩
    have hpF : ∀ q, memberMatrix (p z) q = toMatrix (subspaceCoord (F q)) := fun q => by
      show memberMatrix (complexCoord z ∘ Sum.inl) q = _
      rw [hF, memberMatrix_flagVec]
    have hfix : ∀ q v, v ∈ F q → ∀ i, v i - ∑ j, memberMatrix (p z) q i j * v j = 0 :=
      fun q v hv i => by
        have := congrFun ((toMatrix_subspaceCoord_mulVec_eq_self_iff (F q) v).2 hv) i
        rw [hpF, sub_eq_zero]
        exact this.symm
    rintro ((t | t | q) | t | t | q) <;> simp only [φ, Sum.elim_inl, Sum.elim_inr]
    · rw [hpF, toMatrix_subspaceCoord_mul_self, sub_self]
    · rw [hpF, conjTranspose_toMatrix_subspaceCoord, sub_self]
    · rw [hpF, trace_toMatrix_subspaceCoord, hdim, sub_self]
    · split_ifs with h
      · exact hfix _ _ (hb _ _ h) t.2
      · rfl
    · exact hfix _ _ (hr t.1) t.2
    · split_ifs with h
      · exact sub_eq_zero.2 (hη q h)
      · rfl
  · rintro ⟨g, hg, hdet⟩
    have hsq : ∀ q, memberMatrix (p z) q * memberMatrix (p z) q = memberMatrix (p z) q ∧
        (memberMatrix (p z) q)ᴴ = memberMatrix (p z) q := fun q =>
      ⟨Matrix.ext fun i j => sub_eq_zero.1 (hg (.inl (.inl (q, i, j)))),
        Matrix.ext fun i j => sub_eq_zero.1 (hg (.inl (.inr (.inl (q, i, j)))))⟩
    choose F hFq using fun q => (range_subspaceCoord (ι := ι)).ge
      (show matrixCoord (memberMatrix (p z) q) ∈ _ from hsq q)
    have hpF : ∀ q, memberMatrix (p z) q = toMatrix (subspaceCoord (F q)) := fun q => by
      rw [hFq, toMatrix_matrixCoord]
    have hmem : ∀ q (v : ι → ℂ), (∀ i, v i - ∑ j, memberMatrix (p z) q i j * v j = 0) →
        v ∈ F q := fun q v h => (toMatrix_subspaceCoord_mulVec_eq_self_iff (F q) v).1 <|
      funext fun i => by rw [← hpF]; exact (sub_eq_zero.1 (h i)).symm
    refine ⟨F, funext fun ⟨q, i, j⟩ => congrFun (congrFun (hpF q) i) j, fun q => ?_,
      fun q i => g (q, i), (hP g).1 hdet, fun r q hrq => hmem q _ fun i => ?_,
      fun r => hmem r _ fun i => hg (.inr (.inr (.inl (r, i)))), fun r hr => ?_⟩
    · have := sub_eq_zero.1 (hg (.inl (.inr (.inr q))))
      rw [hpF, trace_toMatrix_subspaceCoord] at this
      exact_mod_cast this
    · have := hg (.inr (.inl ((q, r), i)))
      simpa only [φ, Sum.elim_inl, Sum.elim_inr, if_pos hrq] using this
    · have := hg (.inr (.inr (.inr r)))
      simp only [φ, Sum.elim_inr, if_pos hr] at this
      exact sub_eq_zero.1 this

/-- The part of the family at one pair counts its level flags. -/
theorem chi_levelPairs_fibre (hμ : μ.cells.card = Fintype.card ι) (a : End ℂ (ι → ℂ))
    (η : Dual ℂ (ι → ℂ)) :
    chi (complexCoord ⁻¹' {z ∈ levelPairs μ ι | z ∘ Sum.inr = pairVec a η}) =
      subspaceChi (levelFlags μ 1 (fun _ => ⊤) a η) := by
  classical
  have hGtop : (fun _ => ⊤ : ℤ → Submodule ℂ (ι → ℂ)) =
      fun _ => gradePiece (fun _ : ι => (0 : ZMod 1)) 0 := funext fun _ => by simp [gradePiece]
  obtain ⟨hYc, hY⟩ := subspaceChi_eq_chi_flagVec
    (hGtop ▸ isConstructible_levelFlags (μ := μ) (σ := 1) (fun _ : ι => (0 : ZMod 1))
      (fun _ => 0) a η) (S := levelFlags μ 1 (fun _ => ⊤) a η) fun P hP => ⟨_, hP.choose_spec.2.2.2⟩
  set w₀ := pairVec a η
  rw [← hY]
  have hZ : IsConstructible (complexCoord ⁻¹' {z ∈ levelPairs μ ι | z ∘ Sum.inr = w₀}) := by
    convert (isConstructible_levelPairs hμ).inter
      ((isAlgebraic_singleton (realCoord w₀)).isConstructible.preimage_coordMap
        fun q : ((ι × ι) ⊕ ι) × Bool =>
          ((Sum.inr q.1 : (μ.cells × ι × ι) ⊕ ((ι × ι) ⊕ ι)), q.2)) using 1
    ext z
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
    · show (fun q : ((ι × ι) ⊕ ι) × Bool => z (Sum.inr q.1, q.2)) = realCoord w₀
      rw [← (h : complexCoord z ∘ Sum.inr = w₀)]
      funext ⟨k, s⟩
      cases s <;> rfl
    · show complexCoord z ∘ Sum.inr = w₀
      rw [← complexCoord_realCoord w₀,
        ← (h : (fun q : ((ι × ι) ⊕ ι) × Bool => z (Sum.inr q.1, q.2)) = realCoord w₀)]
      rfl
  refine chi_eq_of_rational_bijOn hZ hYc (f := fun z => z ∘ Sum.inl)
    (g := fun p => Sum.elim p w₀) (fun k => isRationalOn_complexCoord _ _)
    (fun k => by
      rcases k with k | k
      · exact isRationalOn_complexCoord _ k
      · exact IsRationalOn.const _ _) (fun x hx => ?_) (fun y hy => ?_) (fun x hx => ?_)
    fun y _ => rfl
  · obtain ⟨⟨F, hF, a', η', hw, hP⟩, hx0⟩ := hx
    obtain ⟨rfl, rfl⟩ := pairVec_injective (hw.symm.trans hx0)
    exact ⟨F, hP, by rw [complexCoord_realCoord]; exact hF.symm⟩
  · obtain ⟨F, hP, hy⟩ := hy
    rw [mem_preimage, complexCoord_realCoord]
    exact ⟨⟨F, by rw [Sum.elim_comp_inl, hy], a, η, Sum.elim_comp_inr _ _, hP⟩,
      Sum.elim_comp_inr _ _⟩
  · show Sum.elim (complexCoord x ∘ Sum.inl) w₀ = _
    rw [← (hx.2 : complexCoord x ∘ Sum.inr = w₀), Sum.elim_comp_inl_inr]

end SkeinStructure.PlaneCurve

end
