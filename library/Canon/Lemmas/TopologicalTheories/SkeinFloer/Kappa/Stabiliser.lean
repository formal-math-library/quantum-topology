/-
Frames of the tangent spaces of orbits that are compatible with the stabiliser.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Orbit.IrreducibleOrbit
import Canon.Lemmas.TopologicalTheories.SkeinFloer.SemisimpleRigidity
import Canon.Lemmas.TopologicalTheories.SkeinFloer.SL2Cohomology

/-!
# Orbit frames

When the reducible representations of a group are diagonalisable every orbit contains a
representation `σ` with a frame of its commutators that the stabiliser changes by determinants
one, the stabiliser being connected (all of `SL₂(ℂ)`, or the diagonal torus) or finite
(`{±1}`).  Transported by conjugation this frames the orbit, as the square root along an orbit
needs.

## Main results

* `FarTopology.SkeinFloer.finrank_range_commutatorMap_conjRep`: the rank along an orbit.
* `FarTopology.SkeinFloer.exists_orbit_frame`: the frame.
-/

open Matrix CharacterVariety
open scoped MatrixGroups

namespace FarTopology.SkeinFloer

variable {G : Type*} [Group G]

/-- The commutators at a conjugate representation. -/
theorem commutatorMap_conjRep (A : SL(2, ℂ)) (ρ : G →* SL(2, ℂ)) (X : Matrix (Fin 2) (Fin 2) ℂ)
    (g : G) : commutatorMap (conjRep A ρ) (A.1 * X * (A⁻¹).1) g =
      A.1 * commutatorMap ρ X g * (A⁻¹).1 := by
  have h : (A⁻¹).1 * A.1 = 1 := by
    rw [← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one]
  simp only [commutatorMap_apply, conjRep_apply_eq, SpecialLinearGroup.coe_mul, Matrix.mul_assoc,
    Matrix.sub_mul, Matrix.mul_sub]
  rw [← Matrix.mul_assoc (A⁻¹).1 A.1, h, Matrix.one_mul, ← Matrix.mul_assoc (A⁻¹).1 A.1, h,
    Matrix.one_mul]

/-- The rank of the commutator map is constant along an orbit. -/
theorem finrank_range_commutatorMap_conjRep (A : SL(2, ℂ)) (ρ : G →* SL(2, ℂ)) :
    Module.finrank ℂ (LinearMap.range (commutatorMap (conjRep A ρ))) =
      Module.finrank ℂ (LinearMap.range (commutatorMap ρ)) := by
  have key : ∀ (B : SL(2, ℂ)) (σ : G →* SL(2, ℂ)),
      Module.finrank ℂ (LinearMap.ker (commutatorMap σ)) ≤
        Module.finrank ℂ (LinearMap.ker (commutatorMap (conjRep B σ))) := by
    intro B σ
    let c : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
      LinearMap.mulRight ℂ (B⁻¹).1 ∘ₗ LinearMap.mulLeft ℂ B.1
    have hc : ∀ X, X ∈ LinearMap.ker (commutatorMap σ) →
        c X ∈ LinearMap.ker (commutatorMap (conjRep B σ)) := fun X hX =>
      LinearMap.mem_ker.2 <| funext fun g => by
        change commutatorMap (conjRep B σ) (B.1 * X * (B⁻¹).1) g = 0
        rw [commutatorMap_conjRep, LinearMap.mem_ker.1 hX, Pi.zero_apply, Matrix.mul_zero,
          Matrix.zero_mul]
    refine LinearMap.finrank_le_finrank_of_injective (f := c.restrict hc) fun X Y hXY => ?_
    have h : B.1 * X.1 * (B⁻¹).1 = B.1 * Y.1 * (B⁻¹).1 := congrArg Subtype.val hXY
    have h' := congrArg (fun Z => (B⁻¹).1 * Z * B.1) h
    simp only [← Matrix.mul_assoc, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
      SpecialLinearGroup.coe_one, Matrix.one_mul] at h'
    simp only [Matrix.mul_assoc, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
      SpecialLinearGroup.coe_one, Matrix.mul_one] at h'
    exact Subtype.ext h'
  have h1 := key A ρ
  have h2 := key A⁻¹ (conjRep A ρ)
  rw [conjRep_conjRep_inv] at h2
  have e1 := LinearMap.finrank_range_add_finrank_ker (commutatorMap ρ)
  have e2 := LinearMap.finrank_range_add_finrank_ker (commutatorMap (conjRep A ρ))
  omega

/-- The diagonal torus is connected. -/
theorem isPreconnected_diagonal :
    IsPreconnected {h : SL(2, ℂ) | h.1 0 1 = 0 ∧ h.1 1 0 = 0} := by
  let f : ({0}ᶜ : Set ℂ) → SL(2, ℂ) := fun t =>
    ⟨!![t.1, 0; 0, t.1⁻¹], by rw [det_fin_two_of, mul_inv_cancel₀ t.2, mul_zero, sub_zero]⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
    fin_cases i <;> fin_cases j
    · exact continuous_subtype_val
    · exact continuous_const
    · exact continuous_const
    · exact continuous_subtype_val.inv₀ fun t => t.2
  have : PreconnectedSpace ({0}ᶜ : Set ℂ) :=
    isPreconnected_iff_preconnectedSpace.1
      (isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex]) 0).2
  have hrange : {h : SL(2, ℂ) | h.1 0 1 = 0 ∧ h.1 1 0 = 0} = Set.range f := by
    ext h
    constructor
    · rintro ⟨h01, h10⟩
      have hdet := h.det_coe
      rw [det_fin_two, h01, zero_mul, sub_zero] at hdet
      refine ⟨⟨h.1 0 0, left_ne_zero_of_mul_eq_one hdet⟩, Subtype.ext ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [f, h01, h10, eq_inv_of_mul_eq_one_right hdet]
    · rintro ⟨t, rfl⟩
      exact ⟨rfl, rfl⟩
  exact hrange ▸ isPreconnected_range hf

/-- The stabiliser of a diagonal representation that is not central is the diagonal torus. -/
theorem setOf_conjRep_eq_diagonal {σ : G →* SL(2, ℂ)}
    (hdiag : ∀ g, (σ g).1 0 1 = 0 ∧ (σ g).1 1 0 = 0) {g₀ : G}
    (hg₀ : (σ g₀).1 0 0 ≠ (σ g₀).1 1 1) :
    {h | conjRep h σ = σ} = {h : SL(2, ℂ) | h.1 0 1 = 0 ∧ h.1 1 0 = 0} := by
  ext h
  constructor
  · intro hh
    have e0 := DFunLike.congr_fun hh g₀
    rw [conjRep_apply_eq, mul_inv_eq_iff_eq_mul] at e0
    have e := congrArg Subtype.val e0
    have e01 := congrFun (congrFun e 0) 1
    have e10 := congrFun (congrFun e 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, (hdiag g₀).1, (hdiag g₀).2] at e01 e10
    have hne := sub_ne_zero.2 hg₀
    constructor
    · exact (mul_eq_zero.1 (show ((σ g₀).1 0 0 - (σ g₀).1 1 1) * h.1 0 1 = 0 by
        linear_combination -e01)).resolve_left hne
    · exact (mul_eq_zero.1 (show ((σ g₀).1 0 0 - (σ g₀).1 1 1) * h.1 1 0 = 0 by
        linear_combination e10)).resolve_left hne
  · rintro ⟨h01, h10⟩
    refine MonoidHom.ext fun g => ?_
    have hc : h * σ g = σ g * h := Subtype.ext <| by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10, (hdiag g).1, (hdiag g).2, mul_comm]
    rw [conjRep_apply_eq, hc, mul_inv_cancel_right]

/-- The frame at a diagonal representation that is not central, and the torus acting on it. -/
theorem orbit_frame_diagonal {σ : G →* SL(2, ℂ)}
    (hdiag : ∀ g, (σ g).1 0 1 = 0 ∧ (σ g).1 1 0 = 0) {g₀ : G}
    (hg₀ : (σ g₀).1 0 0 ≠ (σ g₀).1 1 1) :
    LinearIndependent ℂ ![commutatorMap σ (Matrix.single 0 1 1),
        commutatorMap σ (Matrix.single 1 0 1)] ∧
      ∀ h : SL(2, ℂ), h.1 0 1 = 0 → h.1 1 0 = 0 →
        h.1 * Matrix.single 0 1 1 * (h⁻¹).1 = h.1 0 0 ^ 2 • Matrix.single 0 1 1 ∧
        h.1 * Matrix.single 1 0 1 * (h⁻¹).1 = h.1 1 1 ^ 2 • Matrix.single 1 0 1 := by
  refine ⟨LinearIndependent.pair_iff.2 fun s t hst => ?_, fun h h01 h10 => ?_⟩
  · have e := congrFun hst g₀
    have hne := sub_ne_zero.2 hg₀
    have e01 := congrFun (congrFun e 0) 1
    have e10 := congrFun (congrFun e 1) 0
    simp [commutatorMap_apply, Matrix.mul_apply, Fin.sum_univ_two, (hdiag g₀).1,
      (hdiag g₀).2] at e01 e10
    exact ⟨e01.resolve_right (sub_ne_zero.2 (Ne.symm hg₀)), e10.resolve_right hne⟩
  · have hinv : (h⁻¹).1 = !![h.1 1 1, 0; 0, h.1 0 0] := by
      rw [SpecialLinearGroup.coe_inv, adjugate_fin_two, h01, h10, neg_zero]
    constructor <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [hinv, Matrix.mul_apply, Fin.sum_univ_two, h01, h10, sq]

/-- The frame at a representation without common eigenvector. -/
theorem orbit_frame_irreducible {σ : G →* SL(2, ℂ)}
    (hσ : ¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ g, ∃ k : ℂ, (σ g).1 *ᵥ v = k • v) :
    LinearIndependent ℂ ![commutatorMap σ (Matrix.single 0 1 1),
      commutatorMap σ (Matrix.single 1 0 1), commutatorMap σ !![1, 0; 0, -1]] := by
  refine Fintype.linearIndependent_iff.2 fun c hc => ?_
  rw [Fin.sum_univ_three] at hc
  simp only [cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons] at hc
  rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add] at hc
  have h0 := eq_of_forall_commutator_eq hσ
    (A := c 0 • Matrix.single 0 1 1 + c 1 • Matrix.single 1 0 1 + c 2 • !![1, 0; 0, -1])
    (by simp [trace_fin_two]) (Matrix.trace_zero _ _) fun g => by
      have := congrFun hc g
      rw [commutatorMap_apply, Pi.zero_apply] at this
      simpa using this
  have e := fun a b => congrFun (congrFun h0 a) b
  intro i
  fin_cases i
  · simpa using e 0 1
  · simpa using e 1 0
  · simpa using e 0 0

variable (hd : ∀ τ : G →* SL(2, ℂ), (∃ v : Fin 2 → ℂ, v ≠ 0 ∧
    ∀ g, ∃ k : ℂ, (τ g).1 *ᵥ v = k • v) →
    ∃ P : SL(2, ℂ), ∀ g, (P * τ g * P⁻¹).1 0 1 = 0 ∧ (P * τ g * P⁻¹).1 1 0 = 0)

include hd in
/-- **Orbit frames.** -/
theorem exists_orbit_frame (ρ : G →* SL(2, ℂ)) :
    ∃ A : SL(2, ℂ),
      ∃ ξ : Fin (Module.finrank ℂ (LinearMap.range (commutatorMap ρ))) →
        Matrix (Fin 2) (Fin 2) ℂ,
      ∃ R : SL(2, ℂ) →
        Matrix (Fin (Module.finrank ℂ (LinearMap.range (commutatorMap ρ))))
          (Fin (Module.finrank ℂ (LinearMap.range (commutatorMap ρ)))) ℂ,
      (IsPreconnected {h | conjRep h (conjRep A ρ) = conjRep A ρ} ∨
        ∀ h, conjRep h (conjRep A ρ) = conjRep A ρ → IsOfFinOrder h) ∧
      (∀ h, conjRep h (conjRep A ρ) = conjRep A ρ → (R h).det = 1) ∧
      (∀ j, (ξ j).trace = 0) ∧
      LinearIndependent ℂ (fun j => commutatorMap (conjRep A ρ) (ξ j)) ∧
      ∀ h, conjRep h (conjRep A ρ) = conjRep A ρ → ∀ j,
        commutatorMap (conjRep A ρ) (h.1 * ξ j * (h⁻¹).1) =
          ∑ i, R h i j • commutatorMap (conjRep A ρ) (ξ i) := by
  by_cases hρ : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ g, ∃ k : ℂ, (ρ g).1 *ᵥ v = k • v
  · obtain ⟨P, hP⟩ := hd ρ hρ
    have hdiag : ∀ g, (conjRep P ρ g).1 0 1 = 0 ∧ (conjRep P ρ g).1 1 0 = 0 := fun g => by
      rw [conjRep_apply_eq]; exact hP g
    have hk := finrank_range_commutatorMap_conjRep P ρ
    refine ⟨P, ?_⟩
    rw [← hk]
    generalize conjRep P ρ = σ at hdiag
    by_cases h0 : ∃ g₀, (σ g₀).1 0 0 ≠ (σ g₀).1 1 1
    · obtain ⟨g₀, hg₀⟩ := h0
      rw [finrank_range_commutator_diagonal hdiag hg₀]
      have hH := setOf_conjRep_eq_diagonal hdiag hg₀
      obtain ⟨hli, hact⟩ := orbit_frame_diagonal hdiag hg₀
      refine ⟨![Matrix.single 0 1 1, Matrix.single 1 0 1],
        fun h => Matrix.diagonal ![h.1 0 0 ^ 2, h.1 1 1 ^ 2],
        Or.inl (hH ▸ isPreconnected_diagonal), fun h hh => ?_,
        Fin.forall_fin_two.2 ⟨by simp, by simp⟩, ?_, fun h hh => ?_⟩
      · obtain ⟨h01, -⟩ : h.1 0 1 = 0 ∧ h.1 1 0 = 0 := (Set.ext_iff.1 hH h).1 hh
        have hdet := h.det_coe
        rw [det_fin_two, h01, zero_mul, sub_zero] at hdet
        rw [det_diagonal, Fin.prod_univ_two]
        simp only [cons_val_zero, cons_val_one, cons_val_fin_one]
        rw [← mul_pow, hdet, one_pow]
      · exact (linearIndependent_equiv (Equiv.refl _)).1 <| by
          convert hli using 1
          ext j
          fin_cases j <;> rfl
      · obtain ⟨h01, h10⟩ : h.1 0 1 = 0 ∧ h.1 1 0 = 0 := (Set.ext_iff.1 hH h).1 hh
        refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
        · rw [Fin.sum_univ_two]
          simp only [cons_val_zero, cons_val_one, cons_val_fin_one]
          rw [(hact h h01 h10).1, map_smul]
          simp
        · rw [Fin.sum_univ_two]
          simp only [cons_val_zero, cons_val_one, cons_val_fin_one]
          rw [(hact h h01 h10).2, map_smul]
          simp
    · push Not at h0
      rw [finrank_range_commutator_central fun g => ⟨(hdiag g).1, (hdiag g).2, h0 g⟩]
      refine ⟨Fin.elim0, fun _ => 1, Or.inl ?_, fun h _ => by simp, fun j => j.elim0,
        linearIndependent_empty_type, fun h _ j => j.elim0⟩
      have hall : {h | conjRep h σ = σ} = Set.univ := Set.eq_univ_of_forall fun h =>
        MonoidHom.ext fun g => by
          have hc : h * σ g = σ g * h := Subtype.ext <| by
            ext i j
            fin_cases i <;> fin_cases j <;>
              simp [Matrix.mul_apply, Fin.sum_univ_two, (hdiag g).1, (hdiag g).2, h0 g, mul_comm]
          rw [conjRep_apply_eq, hc, mul_inv_cancel_right]
      have := pathConnectedSpace_sl
      exact hall ▸ isPreconnected_univ
  · refine ⟨1, ?_⟩
    rw [conjRep_one_eq, finrank_range_commutator_irreducible hρ]
    refine ⟨![Matrix.single 0 1 1, Matrix.single 1 0 1, !![1, 0; 0, -1]], fun _ => 1,
      Or.inr fun h hh => ?_, fun h _ => by simp,
      fun j => by fin_cases j <;> simp [trace_fin_two], ?_, fun h hh j => ?_⟩
    · rcases eq_one_or_eq_neg_one_of_conjRep_eq hρ hh with rfl | rfl
      · exact IsOfFinOrder.one
      · exact isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, Subtype.ext (by simp [pow_two])⟩
    · convert orbit_frame_irreducible hρ using 1
      ext j
      fin_cases j <;> rfl
    · have e : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, h.1 * X * (h⁻¹).1 = X := fun X => by
        rcases eq_one_or_eq_neg_one_of_conjRep_eq hρ hh with rfl | rfl <;>
          ext a b <;> fin_cases a <;> fin_cases b <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [e]
      simp [Matrix.one_apply]

end FarTopology.SkeinFloer
