import Canon.Other.Proofs.Lemmas.Analysis.EquivariantZeroCount.Frame
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Independent.Sign
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Independent.System

/-!
# The differential of the equation at a meeting

At the zero given by a meeting `f u = h v` the differential of the equation, completed by the
tangents of the orbit, is `Canon.CassonHeegaard.systemJacobian` of the differentials of the two maps
once the quaternions are read in their own frames; these changes of coordinates keep the sign.

## Main definitions

* `Canon.CassonHeegaard.meetingVector`

## Main results

* `Canon.CassonHeegaard.sign_det_completed_meetingEquation`
-/

noncomputable section

open Matrix Set Quaternion Function Filter Topology
open scoped ContDiff Quaternion

namespace Canon.CassonHeegaard

variable {g : ℕ}

/-- The vector of unknowns of a pair of tuples: their quaternions, scalars one, multiplier zero. -/
def meetingVector (u v : SUTwoTuple (Fin g)) : Unknown g → ℝ :=
  Sum.elim (fun p => quatCoords (toQuaternion (Sum.elim u v p.1)) p.2) (Sum.elim 1 0)

@[simp]
theorem member_meetingVector (u v : SUTwoTuple (Fin g)) (i : Fin g ⊕ Fin g) :
    member i (meetingVector u v) = toQuaternion (Sum.elim u v i) :=
  quatCoords.symm_apply_apply _

@[simp]
theorem scale_meetingVector (u v : SUTwoTuple (Fin g)) (j : Fin g × Fin 2) :
    scale (meetingVector u v) j = 1 := rfl

@[simp]
theorem multiplier_meetingVector (u v : SUTwoTuple (Fin g)) :
    multiplier (meetingVector u v) = 0 := rfl

@[simp]
theorem directions_meetingVector (u v : SUTwoTuple (Fin g)) :
    directions (meetingVector u v) = (u, v) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    simp [directions, ofQuaternion_toQuaternion]

theorem meetingVector_mem {u v : SUTwoTuple (Fin g)} (hu : IsIrreducibleTuple u)
    (hv : IsIrreducibleTuple v) : meetingVector u v ∈ systemDomain g := by
  obtain ⟨i, j, hij⟩ := (isIrreducibleTuple_iff u).1 hu
  obtain ⟨k, l, hkl⟩ := (isIrreducibleTuple_iff v).1 hv
  refine ⟨fun i => ?_, ⟨i, j, ?_⟩, ⟨k, l, ?_⟩⟩
  · rw [member_meetingVector]
    exact toQuaternion_ne_zero _
  · simpa [← map_mul, toQuaternion_injective.eq_iff, commute_iff_eq] using hij
  · simpa [← map_mul, toQuaternion_injective.eq_iff, commute_iff_eq] using hkl

/-- Left multiplication by an element of `SU(2)` in the four coordinates. -/
def leftMatrix (A : SUTwoGroup) : Matrix (Fin 4) (Fin 4) ℝ :=
  LinearMap.toMatrix'
    (quatCoords.toLinearMap ∘ₗ LinearMap.mulLeft ℝ (toQuaternion A) ∘ₗ quatCoords.symm.toLinearMap)

theorem leftMatrix_mulVec (A : SUTwoGroup) (q : ℍ[ℝ]) :
    leftMatrix A *ᵥ quatCoords q = quatCoords (toQuaternion A * q) := by
  simp [leftMatrix, LinearMap.toMatrix'_mulVec]

theorem quatCoords_mul (p q : ℍ[ℝ]) : quatCoords (p * q) =
    ![p.re * q.re - p.imI * q.imI - p.imJ * q.imJ - p.imK * q.imK,
      p.re * q.imI + p.imI * q.re + p.imJ * q.imK - p.imK * q.imJ,
      p.re * q.imJ - p.imI * q.imK + p.imJ * q.re + p.imK * q.imI,
      p.re * q.imK + p.imI * q.imJ - p.imJ * q.imI + p.imK * q.re] := by
  ext i; fin_cases i <;> simp [quatCoords_apply]

theorem leftMatrix_transpose (A : SUTwoGroup) : (leftMatrix A)ᵀ = leftMatrix A⁻¹ := by
  ext r c
  simp only [transpose_apply, leftMatrix, LinearMap.toMatrix'_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe]
  rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, quatCoords_mul, quatCoords_mul,
    toQuaternion_inv]
  fin_cases r <;> fin_cases c <;> simp [quatCoords_symm_apply]

theorem det_leftMatrix_pos (A : SUTwoGroup) : 0 < (leftMatrix A).det := by
  rw [leftMatrix, LinearMap.det_toMatrix',
    show quatCoords.toLinearMap ∘ₗ LinearMap.mulLeft ℝ (toQuaternion A) ∘ₗ
        quatCoords.symm.toLinearMap =
      quatCoords.toLinearMap ∘ₗ (LinearMap.mulLeft ℝ (toQuaternion A) ∘ₗ
        quatCoords.symm.toLinearMap) from rfl, LinearMap.det_conj]
  exact det_mulLeft_pos (norm_toQuaternion A)

/-- Left multiplication by a tuple, one block for each member. -/
def leftBlocks {ι : Type*} [DecidableEq ι] (q : ι → SUTwoGroup) :
    Matrix (ι × Fin 4) (ι × Fin 4) ℝ :=
  (blockDiagonal fun i => leftMatrix (q i)).submatrix Prod.swap Prod.swap

theorem leftBlocks_apply {ι : Type*} [DecidableEq ι] (q : ι → SUTwoGroup) (p c : ι × Fin 4) :
    leftBlocks q p c = if p.1 = c.1 then leftMatrix (q p.1) p.2 c.2 else 0 := by
  simp [leftBlocks, blockDiagonal_apply]

theorem leftBlocks_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → SUTwoGroup)
    (E : ι → ℍ[ℝ]) (p : ι × Fin 4) :
    (leftBlocks q *ᵥ fun c => quatCoords (E c.1) c.2) p =
      quatCoords (toQuaternion (q p.1) * E p.1) p.2 := by
  rw [← leftMatrix_mulVec]
  simp only [mulVec, dotProduct, leftBlocks_apply, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single p.1 (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  simp

theorem leftBlocks_transpose {ι : Type*} [DecidableEq ι] (q : ι → SUTwoGroup) :
    (leftBlocks q)ᵀ = leftBlocks fun i => (q i)⁻¹ := by
  rw [leftBlocks, leftBlocks, transpose_submatrix, blockDiagonal_transpose]
  simp only [leftMatrix_transpose]

theorem det_leftBlocks_pos {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → SUTwoGroup) :
    0 < (leftBlocks q).det := by
  rw [leftBlocks, show (Prod.swap : ι × Fin 4 → Fin 4 × ι) = Equiv.prodComm ι (Fin 4) from rfl,
    det_submatrix_equiv_self, det_blockDiagonal]
  exact Finset.prod_pos fun i _ => det_leftMatrix_pos _

/-- The frames of the quaternions on the unknowns. -/
def unknownFrames (q : Fin g ⊕ Fin g → SUTwoGroup) : Matrix (Unknown g) (Unknown g) ℝ :=
  fromBlocks (leftBlocks q) 0 0 1

/-- The frames of the quaternions on the equations. -/
def equationFrames (q : Fin g × Fin 2 → SUTwoGroup) : Matrix (Equation g) (Equation g) ℝ :=
  fromBlocks (leftBlocks q) 0 0 1

/-- A smooth family moves a differentiable curve of irreducible tuples to such a curve. -/
theorem IsEquivariantFamily.hasTangents
    {f : ℝ → SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2)} (hf : IsEquivariantFamily f) (t : ℝ)
    {c : ℝ → SUTwoTuple (Fin g)} (hc : HasTangents c) (h0 : IsIrreducibleTuple (c 0)) :
    HasTangents fun s => f t (c s) := by
  obtain ⟨F, hF, hFf⟩ := hf.smooth
  choose D hD using hc
  have hc' : HasDerivAt (fun s => entries (c s)) (fun j r s => D j r s) 0 :=
    hasDerivAt_pi.2 fun j => hasDerivAt_pi.2 fun r => hasDerivAt_pi.2 fun s => hD j r s
  have hFt : ContDiff ℝ ∞ (F t) := hF.comp (contDiff_const.prodMk contDiff_id)
  have hd :=
    ((hFt.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hc').congr_of_eventuallyEq
    (f₁ := fun s => entries (f t (c s)))
    ((HasTangents.eventually_isIrreducible (fun j => ⟨_, hD j⟩) h0).mono fun s hs =>
      (hFf t _ hs).symm)
  exact fun j => ⟨Matrix.of (fderiv ℝ (F t) (entries (c 0)) (fun j r s => D j r s) j), fun r s =>
    hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_pi.1 hd j) r) s⟩

/-- The derivative of the quaternions of a differentiable curve of tuples. -/
theorem HasTangents.hasDerivAt_toQuaternion {ι : Type*} {c : ℝ → SUTwoTuple ι}
    (hc : HasTangents c) (i : ι) :
    HasDerivAt (fun t => toQuaternion (c t i))
      (toQuaternion (c 0 i) * imQuaternion fun m => velocity c (i, m)) 0 := by
  choose D hD using hc
  simpa [velocity_eq hD] using (hD i).hasDerivAt_toQuaternion

theorem quatCoords_succ (v : Fin 3 → ℝ) (r : Fin 3) :
    quatCoords (imQuaternion v) r.succ = v r := by
  fin_cases r <;> rfl

theorem quatCoords_zero (v : Fin 3 → ℝ) : quatCoords (imQuaternion v) 0 = 0 := rfl

variable {f h : ℝ → SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2)}
  (hf : IsEquivariantFamily f) (hh : IsEquivariantFamily h) (t : ℝ) {u v : SUTwoTuple (Fin g)}
  (hu : IsIrreducibleTuple u) (hv : IsIrreducibleTuple v)

/-- The unknowns moved along a unit of the frame of one quaternion. -/
def movedVector (u v : SUTwoTuple (Fin g)) (i : Fin g ⊕ Fin g) (l : Fin 3) (s : ℝ) :
    Unknown g → ℝ :=
  Sum.elim (fun p => quatCoords (toQuaternion
      (update (Sum.elim u v) i (Sum.elim u v i * oneParameter l s) p.1)) p.2)
    (Sum.elim 1 0)

theorem movedVector_inl (u v : SUTwoTuple (Fin g)) (k : Fin g) (l : Fin 3) (s : ℝ) :
    movedVector u v (Sum.inl k) l s =
      meetingVector (update u k (u k * oneParameter l s)) v := by
  funext p
  rcases p with ⟨j | j, r⟩ | p <;> simp [movedVector, meetingVector, update_apply]

theorem movedVector_inr (u v : SUTwoTuple (Fin g)) (k : Fin g) (l : Fin 3) (s : ℝ) :
    movedVector u v (Sum.inr k) l s =
      meetingVector u (update v k (v k * oneParameter l s)) := by
  funext p
  rcases p with ⟨j | j, r⟩ | p <;> simp [movedVector, meetingVector, update_apply]

/-- The equation on the vector of a pair is the difference of the values. -/
theorem meetingEquation_meetingVector (f h : SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2))
    (u v : SUTwoTuple (Fin g)) : meetingEquation f h (meetingVector u v) =
      Sum.elim (fun p => quatCoords (toQuaternion (f u p.1) - toQuaternion (h v p.1)) p.2) 0 := by
  simp only [meetingEquation, directions_meetingVector, scale_meetingVector, one_smul,
    multiplier_meetingVector, normalQuaternion, mulVec_zero, member_meetingVector,
    normSq_eq_norm_mul_self, norm_toQuaternion, mul_one, sub_self, Pi.zero_apply]
  simp only [← Pi.zero_def, map_zero, mul_zero, add_zero]

/-- A vector supported on the scalars and the multiplier has no quaternions. -/
theorem member_single_inr (i : Fin g ⊕ Fin g) (p : (Fin g × Fin 2) ⊕ Fin 3) :
    member i (Pi.single (Sum.inr p) (1 : ℝ)) = 0 := by
  change quatCoords.symm _ = 0
  rw [← map_zero quatCoords.symm]
  exact congrArg quatCoords.symm (funext fun r => Pi.single_eq_of_ne Sum.inl_ne_inr _)

include hf hh hu hv in
/-- The differential of the equation at a meeting in the frames of the quaternions. -/
theorem jacobianMatrix_mul_frames (hm : f t u = h t v) :
    jacobianMatrix (meetingEquation (f t) (h t)) (meetingVector u v) *
        unknownFrames (Sum.elim u v) =
      equationFrames (h t v) *
        (systemJacobian (differentialMatrix (f t) u) (differentialMatrix (h t) v)
          (relatorDifferential (h t v))ᵀ (orbitMatrix u) (orbitMatrix v)).submatrix Sum.inl id := by
  set z₀ := meetingVector u v with hz₀
  set Φ := meetingEquation (f t) (h t)
  have hz₀D : z₀ ∈ systemDomain g := meetingVector_mem hu hv
  have hΦ : ContDiffOn ℝ ∞ Φ (systemDomain g) :=
    (hf.contDiffOn_meetingEquation hh).comp (f := fun z => (t, z))
      (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz => ⟨trivial, hz⟩
  have hd : DifferentiableAt ℝ Φ z₀ :=
    (hΦ.differentiableOn (by simp)).differentiableAt (isOpen_systemDomain.mem_nhds hz₀D)
  -- a derivative along a curve gives a column
  have hcurve : ∀ {c : ℝ → Unknown g → ℝ} {w : Unknown g → ℝ} {b : Equation g → ℝ}, c 0 = z₀ →
      HasDerivAt c w 0 → HasDerivAt (fun s => Φ (c s)) b 0 →
      jacobianMatrix Φ z₀ *ᵥ w = b := fun {c w b} h0 hc hb => by
    rw [jacobianMatrix_mulVec]
    exact (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc h0.symm).unique hb
  refine ext_of_mulVec_single fun col => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_single_one, mulVec_single_one]
  set b : Equation g → ℝ :=
    ((systemJacobian (differentialMatrix (f t) u) (differentialMatrix (h t) v)
      (relatorDifferential (h t v))ᵀ (orbitMatrix u) (orbitMatrix v)).submatrix Sum.inl id).col col
  have hS : ∀ (E : Fin g × Fin 2 → ℍ[ℝ]) (a : Fin g ⊕ Fin g → ℝ),
      b = Sum.elim (fun p => quatCoords (E p.1) p.2) a →
      equationFrames (h t v) *ᵥ b =
        Sum.elim (fun p => quatCoords (toQuaternion (h t v p.1) * E p.1) p.2) a := fun E a e => by
    rw [e, equationFrames, fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add, one_mulVec]
    exact congrArg₂ Sum.elim (funext fun p => leftBlocks_mulVec _ E p) rfl
  rcases col with ⟨i, c⟩ | j | l
  · have hw : (unknownFrames (Sum.elim u v)).col (Sum.inl (i, c)) =
        Sum.elim (fun p => quatCoords (Pi.single (M := fun _ => ℍ[ℝ]) i
          (toQuaternion (Sum.elim u v i) * quatCoords.symm (Pi.single c 1)) p.1) p.2) 0 := by
      funext p
      rcases p with ⟨i', r⟩ | p
      · rcases eq_or_ne i' i with rfl | hne
        · simp [unknownFrames, col_apply, leftBlocks_apply, leftMatrix, LinearMap.toMatrix'_apply]
        · simp [unknownFrames, col_apply, leftBlocks_apply, hne]
      · simp [unknownFrames, col_apply]
    rw [hw]
    induction c using Fin.cases with
    | zero =>
      have hone : quatCoords.symm (Pi.single (0 : Fin 4) (1 : ℝ)) = 1 := by
        ext <;> simp [quatCoords_symm_apply]
      rw [hone, mul_one]
      set w : Unknown g → ℝ := Sum.elim
        (fun p => quatCoords (Pi.single (M := fun _ => ℍ[ℝ]) i (toQuaternion (Sum.elim u v i)) p.1)
          p.2) 0
      have hmem : ∀ (s : ℝ) (i' : Fin g ⊕ Fin g), member i' (z₀ + s • w) =
          (if i' = i then 1 + s else 1 : ℝ) • toQuaternion (Sum.elim u v i') := fun s i' => by
        have hw' : member i' w =
            Pi.single (M := fun _ => ℍ[ℝ]) i (toQuaternion (Sum.elim u v i)) i' :=
          quatCoords.symm_apply_apply _
        rw [map_add, map_smul, hw', hz₀, member_meetingVector]
        rcases eq_or_ne i' i with rfl | hne
        · simp [add_smul]
        · simp [hne]
      have hb : b = Sum.elim (fun p : (Fin g × Fin 2) × Fin 4 => quatCoords (0 : ℍ[ℝ]) p.2)
          fun i' => if i' = i then 2 else 0 := by
        funext p
        rcases p with ⟨j, r⟩ | i'
        · rcases i with k | k <;> induction r using Fin.cases <;>
            simp [b, col_apply, systemJacobian]
        · rcases i with k | k <;> simp [b, col_apply, systemJacobian, and_comm]
      rw [hS (fun _ => 0) _ hb]
      refine hcurve (c := fun s => z₀ + s • w) (by simp) ?_ ?_
      · simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z₀
      · have hpos : ∀ᶠ s : ℝ in 𝓝 0, ∀ i', (0 : ℝ) < if i' = i then 1 + s else 1 :=
          (lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)).mono fun s hs i' => by
            split_ifs <;> linarith
        have hdir : ∀ᶠ s : ℝ in 𝓝 0, Φ (z₀ + s • w) =
            Sum.elim (fun p => quatCoords (toQuaternion (f t u p.1) - toQuaternion (h t v p.1)) p.2)
              fun i' => (if i' = i then 1 + s else 1 : ℝ) ^ 2 - 1 := by
          filter_upwards [hpos] with s hs
          have hdirs : directions (z₀ + s • w) = (u, v) := by
            refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;>
            · refine toQuaternion_injective ?_
              simp only [directions, hmem]
              rw [toQuaternion_ofQuaternion (smul_ne_zero (hs _).ne' (toQuaternion_ne_zero _)),
                unitize_smul (hs _), unitize_of_norm_eq_one (norm_toQuaternion _)]
              simp
          have hscale : ∀ j, scale (z₀ + s • w) j = 1 := fun j => by
            simp [scale, w, z₀, meetingVector]
          have hmu : multiplier (z₀ + s • w) = 0 := by
            funext m; simp [multiplier, w, z₀, meetingVector]
          simp only [Φ, meetingEquation, hdirs, hscale, hmu, hmem, normalQuaternion]
          refine congrArg₂ Sum.elim (funext fun p => ?_) (funext fun i' => ?_)
          · simp [show (fun _ : Fin 3 => (0 : ℝ)) = 0 from rfl]
          · split_ifs <;>
              simp [normSq_eq_norm_mul_self, norm_toQuaternion, sq, norm_smul, abs_mul_abs_self]
        refine HasDerivAt.congr_of_eventuallyEq ?_ hdir
        refine hasDerivAt_pi.2 fun p => ?_
        rcases p with ⟨j, r⟩ | i'
        · simpa using hasDerivAt_const (0 : ℝ) _
        · rcases eq_or_ne i' i with rfl | hne
          · simpa using ((((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).sub_const 1)
          · simpa [hne] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    | succ c =>
      have him : quatCoords.symm (Pi.single c.succ (1 : ℝ)) = imQuaternion (Pi.single c 1) := by
        ext <;> fin_cases c <;> simp [quatCoords_symm_apply]
      rw [him]
      have hb : b = Sum.elim (fun p : (Fin g × Fin 2) × Fin 4 => quatCoords (imQuaternion fun m =>
          i.elim (fun k => differentialMatrix (f t) u (p.1, m) (k, c))
            fun k => -differentialMatrix (h t) v (p.1, m) (k, c)) p.2) 0 := by
        funext p
        rcases p with ⟨j, r⟩ | i'
        · rcases i with k | k <;> induction r using Fin.cases <;>
            simp [b, col_apply, systemJacobian, quatCoords_succ, quatCoords_zero]
        · rcases i with k | k <;> simp [b, col_apply, systemJacobian, Fin.succ_ne_zero]
      rw [hS (fun j => imQuaternion fun m =>
          i.elim (fun k => differentialMatrix (f t) u (j, m) (k, c))
            fun k => -differentialMatrix (h t) v (j, m) (k, c)) _ hb]
      refine hcurve (c := movedVector u v i c) ?_ ?_ ?_
      · rcases i with k | k <;> simp [movedVector_inl, movedVector_inr, oneParameter_zero, hz₀]
      · refine hasDerivAt_pi.2 fun p => ?_
        rcases p with ⟨i', r⟩ | p
        · have h1 := (hasTangents_update (Sum.elim u v) i c).hasDerivAt_toQuaternion i'
          rw [velocity_update] at h1
          have h2 := hasDerivAt_pi.1
            (quatCoords.toLinearMap.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h1) r
          refine h2.congr_deriv ?_
          rcases eq_or_ne i' i with rfl | hne
          · simp [oneParameter_zero, Pi.single_apply, Prod.ext_iff]
            rw [show (fun m => if m = c then (1 : ℝ) else 0) = Pi.single c 1 from
              funext fun m => (Pi.single_apply c 1 m).symm]
          · simp [hne, Pi.single_apply, Prod.ext_iff]
            exact congrFun (congrArg quatCoords (by
              rw [show (fun _ : Fin 3 => (0 : ℝ)) = 0 from rfl, map_zero, mul_zero])) r |>.trans
                (by simp)
        · simpa [movedVector] using hasDerivAt_const (0 : ℝ) _
      · have hside : ∀ (φ : ℝ → SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2))
            (_ : IsEquivariantFamily φ) (x : SUTwoTuple (Fin g)) (_ : IsIrreducibleTuple x)
            (k : Fin g) (j : Fin g × Fin 2),
            HasDerivAt (fun s => toQuaternion (φ t (update x k (x k * oneParameter c s)) j))
              (toQuaternion (φ t x j) * imQuaternion fun m =>
                differentialMatrix (φ t) x (j, m) (k, c))
              0 := fun φ hφ x hx k j => by
          have := (hφ.hasTangents t (hasTangents_update x k c)
            (by simpa [oneParameter_zero] using hx))
            |>.hasDerivAt_toQuaternion j
          simpa [oneParameter_zero, differentialMatrix] using this
        refine hasDerivAt_pi.2 fun p => ?_
        rcases p with ⟨j, r⟩ | i'
        · rcases i with k | k
          · refine (hasDerivAt_pi.1 (quatCoords.toLinearMap.toContinuousLinearMap.hasFDerivAt
              |>.comp_hasDerivAt 0 (((hside f hf u hu k j).sub_const
                (toQuaternion (h t v j))))) r).congr_deriv (by rw [← hm]; rfl)
              |>.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
            simp [Φ, movedVector_inl, meetingEquation_meetingVector]
          · refine (hasDerivAt_pi.1 (quatCoords.toLinearMap.toContinuousLinearMap.hasFDerivAt
              |>.comp_hasDerivAt 0 (((hside h hh v hv k j).const_sub
                (toQuaternion (f t u j))))) r).congr_deriv ?_
              |>.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
            · simp [← mul_neg, ← map_neg]
              rfl
            · simp [Φ, movedVector_inr, meetingEquation_meetingVector]
        · refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
            (Eventually.of_forall fun s => ?_)
          rcases i with k | k <;>
            simp [Φ, movedVector_inl, movedVector_inr, meetingEquation_meetingVector]
  · have hw : (unknownFrames (Sum.elim u v)).col (Sum.inr (Sum.inl j)) =
        Pi.single (M := fun _ : Unknown g => ℝ) (Sum.inr (Sum.inl j)) 1 := by
      funext p; rcases p with p | p <;>
        simp [unknownFrames, col_apply, Matrix.one_apply, Pi.single_apply]
    rw [hw]
    set w : Unknown g → ℝ := Pi.single (Sum.inr (Sum.inl j)) 1
    have hb : b = Sum.elim (fun p : (Fin g × Fin 2) × Fin 4 =>
        quatCoords (if p.1 = j then -1 else 0 : ℍ[ℝ]) p.2) 0 := by
      funext p
      rcases p with ⟨j', r⟩ | i'
      · by_cases hj : j' = j <;> fin_cases r <;>
          simp [b, col_apply, systemJacobian, hj, Ne.symm, quatCoords_apply]
      · simp [b, col_apply, systemJacobian]
    rw [hS (fun j' => if j' = j then -1 else 0) _ hb]
    refine hcurve (c := fun s => z₀ + s • w) (by simp) ?_ ?_
    · simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z₀
    · have hmem : ∀ (s : ℝ) i', member i' (z₀ + s • w) = toQuaternion (Sum.elim u v i') :=
        fun s i' => by
          rw [map_add, map_smul, hz₀, member_meetingVector,
            member_single_inr, smul_zero, add_zero]
      have hdirs : ∀ s : ℝ, directions (z₀ + s • w) = (u, v) := fun s => by
        refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;>
          simp only [directions, hmem, Sum.elim_inl, Sum.elim_inr, ofQuaternion_toQuaternion]
      refine hasDerivAt_pi.2 fun p => ?_
      rcases p with ⟨j', r⟩ | i'
      · refine (hasDerivAt_pi.1 (quatCoords.toLinearMap.toContinuousLinearMap.hasFDerivAt
          |>.comp_hasDerivAt 0 (((hasDerivAt_id (0 : ℝ)).mul_const
            (if j' = j then (1 : ℝ) else 0)).smul_const (-toQuaternion (h t v j')))) r)
            |>.congr_deriv ?_
          |>.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
        · by_cases hj : j' = j <;> simp [hj]
        · have hmu : multiplier (z₀ + s • w) = 0 := by
            funext m; simp [multiplier, w, z₀, meetingVector]
          by_cases hj : j' = j <;>
            simp only [Φ, meetingEquation, hdirs, hmu] <;>
            simp [normalQuaternion,
              scale, w, z₀, meetingVector, hm, hj, Pi.single_apply, add_smul,
              show (fun _ : Fin 3 => (0 : ℝ)) = 0 from rfl]
      · refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun s => ?_)
        simp [Φ, meetingEquation, hmem, normSq_eq_norm_mul_self, norm_toQuaternion]
  · have hw : (unknownFrames (Sum.elim u v)).col (Sum.inr (Sum.inr l)) =
        Pi.single (M := fun _ : Unknown g => ℝ) (Sum.inr (Sum.inr l)) 1 := by
      funext p; rcases p with p | p <;>
        simp [unknownFrames, col_apply, Matrix.one_apply, Pi.single_apply]
    rw [hw]
    set w : Unknown g → ℝ := Pi.single (Sum.inr (Sum.inr l)) 1
    have hb : b = Sum.elim (fun p : (Fin g × Fin 2) × Fin 4 =>
        quatCoords (normalQuaternion (h t v) (Pi.single l 1) p.1) p.2) 0 := by
      funext p
      rcases p with ⟨j', r⟩ | i'
      · induction r using Fin.cases <;>
          simp [b, col_apply, systemJacobian, normalQuaternion, quatCoords_succ, quatCoords_zero]
      · simp [b, col_apply, systemJacobian]
    rw [hS _ _ hb]
    refine hcurve (c := fun s => z₀ + s • w) (by simp) ?_ ?_
    · simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z₀
    · have hmem : ∀ (s : ℝ) i', member i' (z₀ + s • w) = toQuaternion (Sum.elim u v i') :=
        fun s i' => by
          rw [map_add, map_smul, hz₀, member_meetingVector,
            member_single_inr, smul_zero, add_zero]
      have hmu : ∀ s : ℝ, multiplier (z₀ + s • w) = s • Pi.single l 1 := fun s => by
        funext m; simp [multiplier, w, z₀, meetingVector, Pi.single_apply]
      have hdirs : ∀ s : ℝ, directions (z₀ + s • w) = (u, v) := fun s => by
        refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;>
          simp only [directions, hmem, Sum.elim_inl, Sum.elim_inr, ofQuaternion_toQuaternion]
      refine hasDerivAt_pi.2 fun p => ?_
      rcases p with ⟨j', r⟩ | i'
      · refine (hasDerivAt_pi.1 (quatCoords.toLinearMap.toContinuousLinearMap.hasFDerivAt
          |>.comp_hasDerivAt 0 ((hasDerivAt_id (0 : ℝ)).smul_const
            (toQuaternion (h t v j') * normalQuaternion (h t v) (Pi.single l 1) j'))) r)
            |>.congr_deriv ?_
          |>.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
        · simp
        · have e : normalQuaternion (h t v) (s • Pi.single l 1) j' =
              s • normalQuaternion (h t v) (Pi.single l 1) j' := by
            simp only [normalQuaternion, mulVec_smul, ← map_smul]; rfl
          simp only [Φ, meetingEquation, hdirs, hmu]
          simp [e, scale, w,
            z₀, meetingVector, hm]
      · refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun s => ?_)
        simp [Φ, meetingEquation, hmem, normSq_eq_norm_mul_self, norm_toQuaternion]

/-- The tangents of the orbit at a meeting in the frames of the quaternions. -/
theorem orbit_transpose_mul_frames (D E : Matrix ((Fin g × Fin 2) × Fin 3) (Fin g × Fin 3) ℝ)
    (N : Matrix ((Fin g × Fin 2) × Fin 3) (Fin 3) ℝ) :
    (systemOrbit (meetingVector u v))ᵀ * unknownFrames (Sum.elim u v) =
      (systemJacobian D E N (orbitMatrix u) (orbitMatrix v)).submatrix Sum.inr id := by
  have key : (unknownFrames (Sum.elim u v))ᵀ * systemOrbit (meetingVector u v) =
      ((systemJacobian D E N (orbitMatrix u) (orbitMatrix v)).submatrix Sum.inr id)ᵀ := by
    refine Matrix.ext fun row l => ?_
    rw [unknownFrames, fromBlocks_transpose, transpose_zero, transpose_zero, transpose_one,
      leftBlocks_transpose]
    rcases row with ⟨i, c⟩ | p
    · set e : ℍ[ℝ] := imQuaternion (Pi.single l 1)
      set A := Sum.elim u v i
      have h1 : (fromBlocks (leftBlocks fun i => (Sum.elim u v i)⁻¹) 0 0 (1 : Matrix
          ((Fin g × Fin 2) ⊕ Fin 3) ((Fin g × Fin 2) ⊕ Fin 3) ℝ) *
            systemOrbit (meetingVector u v)) (Sum.inl (i, c)) l =
          quatCoords (imQuaternion (fun m => (adMatrix A⁻¹ - 1) m l)) c := by
        have h2 := leftBlocks_mulVec (fun i => (Sum.elim u v i)⁻¹)
          (fun i => e * toQuaternion (Sum.elim u v i) - toQuaternion (Sum.elim u v i) * e) (i, c)
        have h3 : toQuaternion A⁻¹ * (e * toQuaternion A - toQuaternion A * e) =
            imQuaternion (fun m => (adMatrix A⁻¹ - 1) m l) := by
          have h4 : (fun m => (adMatrix A⁻¹ - 1) m l) =
              adMatrix A⁻¹ *ᵥ Pi.single l 1 - Pi.single l 1 := by
            funext m; simp [Matrix.one_apply, Pi.single_apply]
          rw [h4, map_sub, imQuaternion_adMatrix, toQuaternion_inv A, star_star, mul_sub,
            ← mul_assoc, ← mul_assoc, ← toQuaternion_inv, ← map_mul, inv_mul_cancel, map_one,
            one_mul]
        rw [← h3, ← h2]
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
          Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, mulVec, dotProduct]
        refine Finset.sum_congr rfl fun q _ => congrArg (_ * ·) ?_
        simp [systemOrbit, e]
      rw [h1]
      rcases i with k | k <;> induction c using Fin.cases <;>
        simp [systemJacobian, quatCoords_zero, quatCoords_succ, orbitMatrix_eq, A]
    · have h0 : ∀ m, systemOrbit (meetingVector u v) (Sum.inr p) m = 0 := fun m => by
        rcases p with p | p <;> simp [systemOrbit]
      rcases p with p | p <;>
        simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, systemJacobian, h0]
  rw [← transpose_transpose (unknownFrames (Sum.elim u v)), ← transpose_mul, key,
    transpose_transpose]

include hf hh hu hv in
/-- The sign of the completed differential at a meeting. -/
theorem sign_det_completed_meetingEquation (hm : f t u = h t v) :
    SignType.sign ((fromRows (jacobianMatrix (meetingEquation (f t) (h t)) (meetingVector u v))
        (systemOrbit (meetingVector u v))ᵀ).submatrix (systemFrame g).symm id).det =
      SignType.sign ((systemJacobian (differentialMatrix (f t) u) (differentialMatrix (h t) v)
        (relatorDifferential (h t v))ᵀ (orbitMatrix u) (orbitMatrix v)).submatrix
          (systemFrame g).symm id).det := by
  set T : Matrix (Unknown g) (Unknown g) ℝ := unknownFrames (Sum.elim u v)
  set S : Matrix (Equation g) (Equation g) ℝ := equationFrames (h t v)
  set K := systemJacobian (differentialMatrix (f t) u) (differentialMatrix (h t) v)
    (relatorDifferential (h t v))ᵀ (orbitMatrix u) (orbitMatrix v)
  have e : fromRows (jacobianMatrix (meetingEquation (f t) (h t)) (meetingVector u v))
      (systemOrbit (meetingVector u v))ᵀ * T = fromBlocks S 0 0 1 * K := by
    rw [fromRows_mul, jacobianMatrix_mul_frames hf hh t hu hv hm,
      orbit_transpose_mul_frames (differentialMatrix (f t) u) (differentialMatrix (h t) v)
        (relatorDifferential (h t v))ᵀ]
    conv_rhs => rw [← fromRows_toRows K, fromBlocks_mul_fromRows]
    simp [S, K, toRows₁, toRows₂]
    rfl
  have hT : 0 < T.det := by simp [T, unknownFrames, det_leftBlocks_pos]
  have hS : 0 < (fromBlocks S 0 0 (1 : Matrix (Fin 3) (Fin 3) ℝ)).det := by
    simp [S, equationFrames, det_leftBlocks_pos]
  have h2 := congrArg (fun M => (M.submatrix (systemFrame g).symm id).det) e
  rw [submatrix_mul _ _ _ id _ Function.bijective_id,
    submatrix_mul _ _ _ _ _ (systemFrame g).symm.bijective, det_mul, det_mul, submatrix_id_id,
    det_submatrix_equiv_self] at h2
  have h3 := congrArg SignType.sign h2
  rwa [sign_mul, sign_mul, sign_pos hT, sign_pos hS, one_mul, mul_one] at h3

end Canon.CassonHeegaard

end
