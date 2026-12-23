import Canon.Analysis.CStarAlgebra.MinTensorMap
import Canon.Lemmas.StandardForms.CompactQuantumGroup.Tensor.PairRepresentation
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric

/-!
# The bound on the re-bracketing of minimal tensor products

The map `(a ⊗ b) ⊗ c ↦ a ⊗ (b ⊗ c)` does not increase the spatial norm: an element of
`A ⊗ (B ⊗ C)` has the norm that the representations coming from triples of representations give
it, as these separate points.

## Main results

* `StandardForms.CompactQuantumGroup.norm_algAssoc_le`: the bound.
-/

noncomputable section

open scoped TensorProduct InnerProductSpace
open CStarAlgebra CStarMinTensor UniformSpace

universe u v

namespace StandardForms.CompactQuantumGroup

/-- A separating family of representations computes the norm. -/
theorem norm_le_of_separating {D : Type u} [CStarAlgebra D] {ι : Type v} {E : ι → Type u}
    [∀ i, CStarAlgebra (E i)] (φ : ∀ i, D →⋆ₐ[ℂ] E i)
    (hinj : ∀ z, (∀ i, φ i z = 0) → z = 0) (z : D) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i, ‖φ i z‖ ≤ M) : ‖z‖ ≤ M := by
  set s : D := star z * z with hs
  have hsa : IsSelfAdjoint s := IsSelfAdjoint.star_mul_self z
  set f : ℝ → ℝ := fun t => max (t - M ^ 2) 0 with hf
  have hzero : cfc f s = 0 := hinj _ fun i => by
    have hsa' : IsSelfAdjoint (φ i s) := hsa.map (φ i)
    rw [StarAlgHomClass.map_cfc (S := ℂ) (φ i) f s (by fun_prop) (map_continuous _) hsa hsa']
    refine (cfc_congr fun t ht => ?_).trans (cfc_const_zero (R := ℝ) _)
    refine max_eq_right (sub_nonpos.2 ((le_abs_self t).trans ?_))
    have hn : ‖φ i s‖ ≤ M ^ 2 := by
      rw [hs, map_mul, StarHomClass.map_star, CStarRing.norm_star_mul_self, ← sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (h i) 2
    rcases subsingleton_or_nontrivial (E i) with he | he
    · exact absurd ht (by simp [spectrum.of_subsingleton])
    · exact (spectrum.norm_le_norm_of_mem ht).trans hn
  have hspec : ∀ t ∈ spectrum ℝ s, f t = 0 := fun t ht =>
    (eqOn_of_cfc_eq_cfc (R := ℝ) (f := f) (g := fun _ => 0)
      (hzero.trans (cfc_const_zero (R := ℝ) s).symm) (by fun_prop) (by fun_prop) hsa) ht
  have hb : ‖s‖ ≤ M ^ 2 := by
    rw [← cfc_id' ℝ s hsa]
    refine norm_cfc_le (by positivity) fun t ht => ?_
    have h0 := hspec t ht
    have hnn : 0 ≤ t := spectrum_star_mul_self_nonneg t ht
    rw [Real.norm_of_nonneg hnn]
    linarith [max_eq_right_iff.1 h0]
  rw [hs, CStarRing.norm_star_mul_self, ← sq] at hb
  exact le_of_pow_le_pow_left₀ two_ne_zero hM hb

variable {A B C : Type u} [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra C]

/-- The two factors of the re-bracketed product commute. -/
theorem commute_assocFactors (d : CStarMinTensor A B) (c : C) :
    Commute (mapRight A (inl B C) d) (inr A (CStarMinTensor B C) (inr B C c)) := by
  refine denseRange_ofAlgTensor.induction_on d (isClosed_eq
    ((continuous_mapRight A _).mul continuous_const)
    (continuous_const.mul (continuous_mapRight A _))) fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    change mapRight A (inl B C) (tmul a b) * _ = _ * mapRight A (inl B C) (tmul a b)
    rw [mapRight_tmul, inr_apply, inr_apply, inl_apply, tmul_mul_tmul, tmul_mul_tmul,
      tmul_mul_tmul, tmul_mul_tmul]
    simp
  | add y z hy hz =>
    simp only [map_add]
    exact hy.add_left hz

variable (A B C) in
/-- The re-bracketing on `(A ⊗ B) ⊙ C`. -/
def algAssoc : CStarMinTensor A B ⊗[ℂ] C →⋆ₐ[ℂ] CStarMinTensor A (CStarMinTensor B C) where
  __ := Algebra.TensorProduct.lift (mapRight A (inl B C)).toAlgHom
    ((inr A (CStarMinTensor B C)).comp (inr B C)).toAlgHom commute_assocFactors
  map_star' x := by
    simp only [AlgHom.toFun_eq_coe]
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul d c =>
      change mapRight A (inl B C) (star d) * inr A (CStarMinTensor B C) (inr B C (star c)) =
        star (mapRight A (inl B C) d * inr A (CStarMinTensor B C) (inr B C c))
      rw [star_mul, ← StarHomClass.map_star, ← StarHomClass.map_star, ← StarHomClass.map_star]
      exact (commute_assocFactors (star d) (star c)).eq
    | add y z hy hz => rw [star_add, map_add, map_add, star_add, hy, hz]

/-- The re-bracketing of an elementary tensor. -/
theorem algAssoc_tmul (a : A) (b : B) (c : C) :
    algAssoc A B C (tmul a b ⊗ₜ c) = tmul a (tmul b c) := by
  change mapRight A (inl B C) (tmul a b) * inr A (CStarMinTensor B C) (inr B C c) = _
  rw [mapRight_tmul, inr_apply, inr_apply, inl_apply, tmul_mul_tmul, tmul_mul_tmul]
  simp

/-- The re-bracketing of `d ⊗ c` is continuous in `d`. -/
theorem continuous_algAssoc_tmul (c : C) :
    Continuous fun d : CStarMinTensor A B => algAssoc A B C (d ⊗ₜ c) :=
  (continuous_mapRight A (inl B C)).mul
    (continuous_const (y := inr A (CStarMinTensor B C) (inr B C c)))

variable {L : Type u} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  (P : CStarRepPair A B) (σ : C →⋆ₐ[ℂ] (L →L[ℂ] L))

/-- The pair of `A` and `B ⊗ C` given by three representations. -/
abbrev rightPair : CStarRepPair A (CStarMinTensor B C) where
  H := P.H
  K := pairSpace ({ H := P.K, K := L, left := P.right, right := σ } : CStarRepPair B C)
  left := P.left
  right := pairRep { H := P.K, K := L, left := P.right, right := σ }

/-- The pair of `A ⊗ B` and `C` given by three representations. -/
def leftPair : CStarRepPair (CStarMinTensor A B) C where
  H := pairSpace P
  K := L
  left := pairRep P
  right := σ

/-- The common dense subspace, seen in the spaces of the left pair. -/
def leftEmbed : (P.H ⊗[ℂ] P.K) ⊗[ℂ] L →ₗᵢ[ℂ] (leftPair P σ).H ⊗[ℂ] (leftPair P σ).K :=
  (Completion.toComplₗᵢ (𝕜 := ℂ) (E := P.H ⊗[ℂ] P.K)).rTensor L

/-- The common dense subspace, seen in the completed space of the right pair. -/
def rightEmbed : (P.H ⊗[ℂ] P.K) ⊗[ℂ] L →ₗᵢ[ℂ] pairSpace (rightPair P σ) :=
  Completion.toComplₗᵢ.comp (((Completion.toComplₗᵢ (𝕜 := ℂ) (E := P.K ⊗[ℂ] L)).lTensor P.H).comp
    (TensorProduct.assocIsometry ℂ P.H P.K L).toLinearIsometry)

/-- The coefficient of the left action at elementary vectors. -/
theorem inner_leftEmbed_tensorHom (d : CStarMinTensor A B) (c : C) (h h' : P.H) (k k' : P.K)
    (l l' : L) :
    ⟪leftEmbed P σ ((h ⊗ₜ k) ⊗ₜ l),
        (leftPair P σ).tensorHom (d ⊗ₜ c) (leftEmbed P σ ((h' ⊗ₜ k') ⊗ₜ l'))⟫_ℂ =
      ⟪((h ⊗ₜ k : P.H ⊗[ℂ] P.K) : pairSpace P),
          pairRep P d ((h' ⊗ₜ k' : P.H ⊗[ℂ] P.K) : pairSpace P)⟫_ℂ * ⟪l, σ c l'⟫_ℂ := by
  refine (congrArg (inner ℂ (leftEmbed P σ ((h ⊗ₜ k) ⊗ₜ l)))
    ((leftPair P σ).tensorHom_tmul_apply d c ((h' ⊗ₜ k' : P.H ⊗[ℂ] P.K) : pairSpace P) l')).trans ?_
  exact TensorProduct.inner_tmul (𝕜 := ℂ) (E := (leftPair P σ).H) (F := (leftPair P σ).K) _ _ _ _

/-- The right embedding of an elementary vector. -/
theorem rightEmbed_tmul (h : P.H) (k : P.K) (l : L) :
    rightEmbed P σ ((h ⊗ₜ k) ⊗ₜ l) =
      ((h ⊗ₜ ((k ⊗ₜ l : P.K ⊗[ℂ] L) :
        pairSpace ({ H := P.K, K := L, left := P.right, right := σ } : CStarRepPair B C)) :
          (rightPair P σ).H ⊗[ℂ] (rightPair P σ).K) : pairSpace (rightPair P σ)) := rfl

/-- The right embedding has dense range. -/
theorem denseRange_rightEmbed : DenseRange (rightEmbed P σ) := by
  set Q : CStarRepPair B C := { H := P.K, K := L, left := P.right, right := σ }
  set R := rightPair P σ
  set S : Submodule ℂ (pairSpace R) :=
    (LinearMap.range (rightEmbed P σ).toLinearMap).topologicalClosure
  have h1 : ∀ (h : P.H) (e : pairSpace Q),
      ((h ⊗ₜ e : R.H ⊗[ℂ] R.K) : pairSpace R) ∈ S := by
    intro h
    have hc : Continuous fun e : pairSpace Q => ((h ⊗ₜ e : R.H ⊗[ℂ] R.K) : pairSpace R) :=
      (Completion.continuous_coe _).comp
        (TensorProduct.continuous_tmul.comp (continuous_const.prodMk continuous_id))
    intro e
    refine Completion.induction_on e ((Submodule.isClosed_topologicalClosure _).preimage hc)
      fun w => ?_
    induction w using TensorProduct.induction_on with
    | zero => simp [Completion.coe_zero]
    | tmul k l => exact Submodule.le_topologicalClosure _ ⟨(h ⊗ₜ k) ⊗ₜ l, rfl⟩
    | add y z hy hz =>
      rw [Completion.coe_add, TensorProduct.tmul_add, Completion.coe_add]
      exact add_mem hy hz
  intro x
  refine Completion.induction_on x isClosed_closure fun w => ?_
  have h2 : ((w : R.H ⊗[ℂ] R.K) : pairSpace R) ∈ S := by
    induction w using TensorProduct.induction_on with
    | zero => simp [Completion.coe_zero]
    | tmul h e => exact h1 h e
    | add y z hy hz =>
      rw [Completion.coe_add]
      exact add_mem hy hz
  exact h2

/-- The re-bracketed element has the coefficients of the original one on the common subspace. -/
theorem inner_rightEmbed_algAssoc (y : CStarMinTensor A B ⊗[ℂ] C)
    (v w : (P.H ⊗[ℂ] P.K) ⊗[ℂ] L) :
    ⟪rightEmbed P σ v, pairRep (rightPair P σ) (algAssoc A B C y) (rightEmbed P σ w)⟫_ℂ =
      ⟪leftEmbed P σ v, (leftPair P σ).tensorHom y (leftEmbed P σ w)⟫_ℂ := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add y z hy hz => simp only [map_add, add_apply, inner_add_right, hy, hz]
  | tmul d c =>
    induction v using TensorProduct.induction_on with
    | zero =>
      exact (congrArg (fun e => inner ℂ e _) (rightEmbed P σ).map_zero).trans
        ((inner_zero_left _).trans ((congrArg (fun e => inner ℂ e _) (leftEmbed P σ).map_zero).trans
          (inner_zero_left _)).symm)
    | add y z hy hz => simp only [map_add, inner_add_left, hy, hz]
    | tmul p l =>
      induction p using TensorProduct.induction_on with
      | zero =>
        rw [TensorProduct.zero_tmul]
        exact (congrArg (fun e => inner ℂ e _) (rightEmbed P σ).map_zero).trans
          ((inner_zero_left _).trans
            ((congrArg (fun e => inner ℂ e _) (leftEmbed P σ).map_zero).trans
              (inner_zero_left _)).symm)
      | add y z hy hz => simp only [TensorProduct.add_tmul, map_add, inner_add_left, hy, hz]
      | tmul h k =>
        induction w using TensorProduct.induction_on with
        | zero =>
          exact (congrArg (fun e => inner ℂ _ (pairRep (rightPair P σ) _ e))
            (rightEmbed P σ).map_zero).trans ((by simp : _ = (0 : ℂ)).trans
              ((congrArg (fun e => inner ℂ _ ((leftPair P σ).tensorHom _ e))
                (leftEmbed P σ).map_zero).trans (by simp)).symm)
        | add y z hy hz => simp only [map_add, inner_add_right, hy, hz]
        | tmul q l' =>
          induction q using TensorProduct.induction_on with
          | zero =>
            rw [TensorProduct.zero_tmul]
            exact (congrArg (fun e => inner ℂ _ (pairRep (rightPair P σ) _ e))
              (rightEmbed P σ).map_zero).trans ((by simp : _ = (0 : ℂ)).trans
                ((congrArg (fun e => inner ℂ _ ((leftPair P σ).tensorHom _ e))
                  (leftEmbed P σ).map_zero).trans (by simp)).symm)
          | add y z hy hz => simp only [TensorProduct.add_tmul, map_add, inner_add_right, hy, hz]
          | tmul h' k' =>
            rw [inner_leftEmbed_tensorHom, rightEmbed_tmul, rightEmbed_tmul]
            refine denseRange_ofAlgTensor.induction_on d (isClosed_eq ?_ ?_) fun x => ?_
            · exact Continuous.inner continuous_const (((map_continuous
                (pairRep (rightPair P σ))).comp (continuous_algAssoc_tmul c)).clm_apply
                  continuous_const)
            · exact (Continuous.inner continuous_const
                ((map_continuous (pairRep P)).clm_apply continuous_const)).mul continuous_const
            induction x using TensorProduct.induction_on with
            | zero => simp
            | add y z hy hz =>
              simp only [map_add, TensorProduct.add_tmul, add_apply, inner_add_right, add_mul,
                hy, hz]
            | tmul a b =>
              change ⟪_, pairRep (rightPair P σ) (algAssoc A B C (tmul a b ⊗ₜ c)) _⟫_ℂ =
                ⟪_, pairRep P (tmul a b) _⟫_ℂ * _
              rw [algAssoc_tmul, inner_pairRep_tmul P]
              refine (inner_pairRep_tmul (rightPair P σ) a (tmul b c) _ _ _ _).trans ?_
              rw [mul_assoc]
              exact congrArg _ (inner_pairRep_tmul
                ({ H := P.K, K := L, left := P.right, right := σ } : CStarRepPair B C) b c k k' l l')

/-- A triple of representations does not see more than the norm of `(A ⊗ B) ⊗ C`. -/
theorem norm_pairRep_algAssoc_le (y : CStarMinTensor A B ⊗[ℂ] C) :
    ‖pairRep (rightPair P σ) (algAssoc A B C y)‖ ≤
      CStarSeminorm.spatial (CStarMinTensor A B) C y := by
  set M := CStarSeminorm.spatial (CStarMinTensor A B) C y
  have hM : 0 ≤ M := CStarRepPair.iSup_norm_tensorHom_nonneg y
  have hd := denseRange_rightEmbed P σ
  set T := pairRep (rightPair P σ) (algAssoc A B C y)
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun x => ?_
  refine hd.induction_on x
    (isClosed_le T.continuous.norm (continuous_const.mul continuous_norm)) fun w => ?_
  set X := T (rightEmbed P σ w)
  have hkey : ∀ x', ‖⟪x', X⟫_ℂ‖ ≤ M * ‖rightEmbed P σ w‖ * ‖x'‖ := by
    intro x'
    refine hd.induction_on x' (isClosed_le
      (Continuous.inner continuous_id (continuous_const (y := X))).norm
      (continuous_const.mul continuous_norm)) fun v => ?_
    rw [inner_rightEmbed_algAssoc]
    refine le_trans (norm_inner_le_norm (𝕜 := ℂ)
      (E := (leftPair P σ).H ⊗[ℂ] (leftPair P σ).K) _ _) ?_
    rw [(leftEmbed P σ).norm_map, (rightEmbed P σ).norm_map, (rightEmbed P σ).norm_map,
      mul_comm (M * ‖w‖)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (((leftPair P σ).tensorHom y).le_opNorm _).trans ?_
    rw [(leftEmbed P σ).norm_map]
    exact mul_le_mul_of_nonneg_right ((leftPair P σ).norm_le_iSup y) (norm_nonneg w)
  have h := hkey X
  rw [← inner_self_re_eq_norm (𝕜 := ℂ), inner_self_eq_norm_mul_norm] at h
  rcases (norm_nonneg X).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · exact le_of_mul_le_mul_right h h0

/-- The triples of representations separate the points of `A ⊗ (B ⊗ C)`. -/
theorem eq_zero_of_forall_rightPair {z : CStarMinTensor A (CStarMinTensor B C)}
    (hz : ∀ (P : CStarRepPair A B) (Q : CStarRepPair C C),
      pairRep (rightPair P Q.left) z = 0) : z = 0 := by
  refine eq_zero_of_forall_prodState fun φ χ hφ hχ => ?_
  have hS : leftSlice φ z = 0 := by
    refine eq_zero_of_forall_prodState fun f g hf hg => ?_
    obtain ⟨H, _, _, _, π, Ω, hΩ, hπ⟩ := hφ.exists_gns
    obtain ⟨K, _, _, _, ρ, ξ, hξ, hρ⟩ := hf.exists_gns
    obtain ⟨L, _, _, _, σ, η, hη, hσ⟩ := hg.exists_gns
    simp only [ContinuousLinearMap.coe_coe] at hπ hρ hσ
    let P : CStarRepPair A B := { H := H, K := K, left := π, right := ρ }
    let Q : CStarRepPair B C := { H := K, K := L, left := ρ, right := σ }
    let R := rightPair P σ
    let e : pairSpace R :=
      ((Ω ⊗ₜ ((ξ ⊗ₜ η : Q.H ⊗[ℂ] Q.K) : pairSpace Q) : R.H ⊗[ℂ] R.K) : pairSpace R)
    have hev : ((innerSL ℂ e).comp ((ContinuousLinearMap.apply ℂ (pairSpace R) e).comp
        (pairRepCLM R))) = (prodState f g).comp (leftSlice φ) := by
      refine clm_ext fun a d => ?_
      change ⟪e, pairRep R (tmul a d) e⟫_ℂ = prodState f g (leftSlice φ (tmul a d))
      refine (inner_pairRep_tmul R a d _ _ _ _).trans ?_
      rw [leftSlice_tmul hφ, map_smul, smul_eq_mul, hπ]
      refine congrArg _ ?_
      refine DFunLike.congr_fun (clm_ext (S := (innerSL ℂ ((ξ ⊗ₜ η : Q.H ⊗[ℂ] Q.K) :
          pairSpace Q)).comp ((ContinuousLinearMap.apply ℂ (pairSpace Q)
            ((ξ ⊗ₜ η : Q.H ⊗[ℂ] Q.K) : pairSpace Q)).comp (pairRepCLM Q)))
          (T := prodState f g) fun b c => ?_) d
      change ⟪_, pairRep Q (tmul b c) _⟫_ℂ = _
      refine (inner_pairRep_tmul Q b c _ _ _ _).trans ?_
      rw [prodState_tmul hf, hρ, hσ]
    have h0 := DFunLike.congr_fun hev z
    change ⟪e, pairRep R z e⟫_ℂ = prodState f g (leftSlice φ z) at h0
    rw [show pairRep R z = 0 from hz P { H := L, K := L, left := σ, right := σ }] at h0
    simpa using h0.symm
  rw [prodState_apply, hS, map_zero]

/-- The re-bracketing does not increase the spatial norm. -/
theorem norm_algAssoc_le (y : CStarMinTensor A B ⊗[ℂ] C) :
    ‖algAssoc A B C y‖ ≤ CStarSeminorm.spatial (CStarMinTensor A B) C y := by
  let _ : ∀ i : CStarRepPair A B × CStarRepPair C C, CStarAlgebra
      (pairSpace (rightPair i.1 i.2.left) →L[ℂ] pairSpace (rightPair i.1 i.2.left)) :=
    fun i => inferInstance
  exact norm_le_of_separating
    (E := fun i : CStarRepPair A B × CStarRepPair C C =>
      pairSpace (rightPair i.1 i.2.left) →L[ℂ] pairSpace (rightPair i.1 i.2.left))
    (fun i : CStarRepPair A B × CStarRepPair C C => pairRep (rightPair i.1 i.2.left))
    (fun _ hz => eq_zero_of_forall_rightPair fun P Q => hz (P, Q)) _
    (CStarRepPair.iSup_norm_tensorHom_nonneg y) fun i => norm_pairRep_algAssoc_le i.1 i.2.left y

end StandardForms.CompactQuantumGroup

end
