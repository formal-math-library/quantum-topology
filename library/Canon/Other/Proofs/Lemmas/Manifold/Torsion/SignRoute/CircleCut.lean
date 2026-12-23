import Canon.Other.Proofs.Lemmas.Manifold.Torsion.LinkingCut

/-!
# The real complex cut along one circle

A real complex of length three has a subcomplex with the homology of a circle, and the quotient
has arcs, surfaces and one cycle of top degree: the last arc lifts to a chain that begins on the
circle, the last surface to one bounded by the core, and the others to cycles. The sign-refined
torsions of the two parts multiply to that of the complex with the sign of the extension and no
further sign.

## Main results

* `Canon.BasedChainComplex.signRefinedTorsion_pos_of_circleCut`
-/

noncomputable section

open Module Matrix Finset

namespace Canon.BasedChainComplex

/-- The component in the quotient of a chain of the complex. -/
def quotChain {R : Type*} [CommRing R] {C A B : BasedChainComplex R}
    (π : ∀ i, Fin (C.rank i) ≃ Fin (A.rank i) ⊕ Fin (B.rank i)) (i : ℕ) :
    C.Chains i →ₗ[R] B.Chains i where
  toFun v k := v ((π i).symm (Sum.inr k))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The determinants of the degrees combined to a square. -/
private theorem pos_of_parity (s₀ s₁ s₂ s₃ a₀ a₁ q₀ q₁ q₂ q₃ : ℝ) (E N N' N'' k₀ k₁ : ℕ)
    (h₀ : s₀ * s₀ = 1) (h₁ : s₁ * s₁ = 1) (h₂ : s₂ * s₂ = 1) (h₃ : s₃ * s₃ = 1)
    (na₀ : a₀ ≠ 0) (na₁ : a₁ ≠ 0) (nq₀ : q₀ ≠ 0) (nq₁ : q₁ ≠ 0) (nq₂ : q₂ ≠ 0) (nq₃ : q₃ ≠ 0)
    (hE : ((E + N + N' + N'' + k₀ + k₁ : ℕ) : ZMod 2) = 0) :
    0 < s₀ * s₁ * s₂ * s₃ * (-1) ^ E * ((-1) ^ N * (((-1) ^ k₀ * s₀ * (a₀ * q₀))⁻¹ *
      ((-1) ^ k₁ * s₁ * (a₁ * q₁)) * (s₂ * q₂)⁻¹ * (s₃ * q₃))) *
        ((-1) ^ N' * (a₀⁻¹ * a₁) * ((-1) ^ N'' * (q₀⁻¹ * q₁ * q₂⁻¹ * q₃))) := by
  have hsign : ((-1 : ℝ) ^ E * (-1) ^ N * (-1) ^ N' * (-1) ^ N'' * (-1) ^ k₀ * (-1) ^ k₁) = 1 := by
    simp only [← pow_add]
    exact (ZMod.natCast_eq_zero_iff_even.1 hE).neg_one_pow
  have ik : ((-1 : ℝ) ^ k₀)⁻¹ = (-1) ^ k₀ := by rw [← inv_pow, inv_neg_one]
  have hsq : 0 < (a₀⁻¹ * a₁ * (q₀⁻¹ * q₁ * q₂⁻¹ * q₃)) ^ 2 := by
    have : a₀⁻¹ * a₁ * (q₀⁻¹ * q₁ * q₂⁻¹ * q₃) ≠ 0 := by simp [*]
    positivity
  refine lt_of_lt_of_eq (mul_pos (one_pos.trans_eq hsign.symm) hsq) ?_
  simp only [mul_inv, inv_eq_of_mul_eq_one_right h₀, inv_eq_of_mul_eq_one_right h₂, ik]
  linear_combination (-((-1 : ℝ) ^ E * (-1) ^ N * (-1) ^ N' * (-1) ^ N'' * (-1) ^ k₀ * (-1) ^ k₁) *
    a₀⁻¹ ^ 2 * q₀⁻¹ ^ 2 * q₂⁻¹ ^ 2 * a₁ ^ 2 * q₁ ^ 2 * q₃ ^ 2) *
      ((s₁ * s₁) * (s₂ * s₂) * (s₃ * s₃) * h₀ + (s₂ * s₂) * (s₃ * s₃) * h₁ + (s₃ * s₃) * h₂ + h₃)

/-- The complex `C` cut along one circle: the sign-refined real torsions multiply with no sign
other than that of the extension. -/
theorem signRefinedTorsion_pos_of_circleCut {C A Q : BasedChainComplex ℝ}
    (π : ∀ i, Fin (C.rank i) ≃ Fin (A.rank i) ⊕ Fin (Q.rank i))
    {X : ∀ i, Matrix (Fin (A.rank i)) (Fin (Q.rank (i + 1))) ℝ}
    (hπ : ∀ i, (C.differential i).submatrix (π i).symm (π (i + 1)).symm =
      fromBlocks (A.differential i) (X i) 0 (Q.differential i))
    (hCL : C.length ≤ 3) (hAL : A.length ≤ 3) (hQL : Q.length ≤ 3) (hA₂ : A.rank 2 = 0)
    (hA₃ : A.rank 3 = 0) {n : ℕ} (hbA : A.HomologyBasis) (hbQ : Q.HomologyBasis)
    (hbC : C.HomologyBasis) (p : A.Chains 0) (core : A.cycles 1)
    (arc : Fin (n + 1) → Q.cycles 1) (surface : Fin (n + 2) → Q.cycles 2) (μ : Q.cycles 3)
    (bA₀ : A.betti 0 = 1) (bA₁ : A.betti 1 = 1) (bQ₀ : Q.betti 0 = 0)
    (bQ₁ : Q.betti 1 = n + 1) (bQ₂ : Q.betti 2 = n + 2) (bQ₃ : Q.betti 3 = 1)
    (bC₀ : C.betti 0 = 0) (bC₁ : C.betti 1 = n) (bC₂ : C.betti 2 = n + 1) (bC₃ : C.betti 3 = 1)
    (hp : ∀ j, A.homologyMk 0 ⟨p, trivial⟩ = hbA 0 j)
    (hcore : ∀ j, A.homologyMk 1 core = hbA 1 j)
    (harc : ∀ j, Q.homologyMk 1 (arc (j.cast bQ₁)) = hbQ 1 j)
    (hsurface : ∀ j, Q.homologyMk 2 (surface (j.cast bQ₂)) = hbQ 2 j)
    (hμ : ∀ j, Q.homologyMk 3 μ = hbQ 3 j)
    (lastArc : C.Chains 1) (lastSurface : C.Chains 2)
    (darc : C.d 0 lastArc = subIncl π 0 (-p))
    (dsurface : C.d 1 lastSurface = subIncl π 1 (core : A.Chains 1))
    (hlastArc : quotChain π 1 lastArc = (arc (Fin.last n) : Q.Chains 1))
    (hlastSurface : quotChain π 2 lastSurface = (surface (Fin.last (n + 1)) : Q.Chains 2))
    (z : ∀ i, Fin (C.betti i) → C.cycles i) (hz : ∀ i j, C.homologyMk i (z i j) = hbC i j)
    (z₁ : ∀ j, quotChain π 1 (z 1 j) =
      (arc (j.cast bC₁).castSucc : Q.Chains 1) - (arc (Fin.last n) : Q.Chains 1))
    (z₂ : ∀ j, quotChain π 2 (z 2 j) = (surface (j.cast bC₂).castSucc : Q.Chains 2))
    (z₃ : ∀ j, quotChain π 3 (z 3 j) = (μ : Q.Chains 3)) :
    0 < ((extensionSign π 3 : ℤ) : ℝ) * C.signRefinedTorsion hbC *
      (A.signRefinedTorsion hbA * Q.signRefinedTorsion hbQ) := by
  classical
  have hAhigh : ∀ i, A.betti (i + 2) = 0 := fun i => by
    refine (eq_of_rank_eq_zero ?_).2.1
    rcases i with _ | _ | i
    exacts [hA₂, hA₃, A.rank_eq_zero _ (by omega)]
  let zA : ∀ i, Fin (A.betti i) → A.cycles i
    | 0 => fun _ => ⟨p, trivial⟩
    | 1 => fun _ => core
    | i + 2 => fun j => (j.cast (hAhigh i)).elim0
  have hzA : ∀ i j, A.homologyMk i (zA i j) = hbA i j
    | 0, j => hp j
    | 1, j => hcore j
    | i + 2, j => (j.cast (hAhigh i)).elim0
  have hQhigh : ∀ i, Q.betti (i + 4) = 0 := fun i =>
    (eq_of_rank_eq_zero (Q.rank_eq_zero _ (by omega))).2.1
  let zQ : ∀ i, Fin (Q.betti i) → Q.cycles i
    | 0 => fun j => (j.cast bQ₀).elim0
    | 1 => fun j => arc (j.cast bQ₁)
    | 2 => fun j => surface (j.cast bQ₂)
    | 3 => fun _ => μ
    | i + 4 => fun j => (j.cast (hQhigh i)).elim0
  have hzQ : ∀ i j, Q.homologyMk i (zQ i j) = hbQ i j
    | 0, j => (j.cast bQ₀).elim0
    | 1, j => harc j
    | 2, j => hsurface j
    | 3, j => hμ j
    | i + 4, j => (j.cast (hQhigh i)).elim0
  obtain ⟨A'⟩ := A.nonempty_adaptedLifts hbA
  let AA : A.AdaptedLifts hbA := { A' with cycle := zA, homologyMk_cycle := hzA }
  obtain ⟨Q'⟩ := Q.nonempty_adaptedLifts hbQ
  let AQ : Q.AdaptedLifts hbQ := { Q' with cycle := zQ, homologyMk_cycle := hzQ }
  set uA := List.ofFn (AA.lift 0) with huA
  set v₀ := List.ofFn (AQ.lift 0) with hv₀
  set v₁ := List.ofFn (AQ.lift 1) with hv₁
  set v₂ := List.ofFn (AQ.lift 2) with hv₂
  have hrA : A.boundaryRank 1 = 0 := (eq_of_rank_eq_zero hA₂).2.2
  have hrQ : Q.boundaryRank 3 = 0 := by
    have := Q.rank_eq 4
    rw [Q.rank_eq_zero 4 (by omega)] at this
    simp only [prevRank] at this
    omega
  -- The rows of the two parts.
  have nil : ∀ {α : Type} {k : ℕ} (f : Fin k → α), k = 0 → List.ofFn f = [] :=
    fun f hk => List.length_eq_zero_iff.1 (by simp [hk])
  have eA₀ : (AA.matrix 0).det = rowDet (uA.map (A.d 0) ++ [p]) := by
    rw [AA.det_matrix_eq_rowDet, nil (AA.prevLift 0) rfl, List.append_nil, huA, List.map_ofFn,
      List.ofFn_congr bA₀, List.ofFn_succ, List.ofFn_zero]
    rfl
  have eA₁ : (AA.matrix 1).det = rowDet ([(core : A.Chains 1)] ++ uA) := by
    rw [AA.det_matrix_eq_rowDet, nil (fun j => A.d 1 (AA.lift 1 j)) hrA, List.nil_append,
      List.ofFn_congr bA₁, List.ofFn_succ, List.ofFn_zero]
    rfl
  have eQ₀ : (AQ.matrix 0).det = rowDet (v₀.map (Q.d 0)) := by
    rw [AQ.det_matrix_eq_rowDet, nil (AQ.prevLift 0) rfl, List.append_nil,
      nil (fun j => (AQ.cycle 0 j : Q.Chains 0)) bQ₀, List.append_nil, hv₀, List.map_ofFn]
    rfl
  have eQ₁ : (AQ.matrix 1).det =
      rowDet (v₁.map (Q.d 1) ++ List.ofFn (fun a => (arc a : Q.Chains 1)) ++ v₀) := by
    rw [AQ.det_matrix_eq_rowDet, hv₁, List.map_ofFn, List.ofFn_congr bQ₁]
    rfl
  have eQ₂ : (AQ.matrix 2).det =
      rowDet (v₂.map (Q.d 2) ++ List.ofFn (fun a => (surface a : Q.Chains 2)) ++ v₁) := by
    rw [AQ.det_matrix_eq_rowDet, hv₂, List.map_ofFn, List.ofFn_congr bQ₂]
    rfl
  have eQ₃ : (AQ.matrix 3).det = rowDet ([(μ : Q.Chains 3)] ++ v₂) := by
    rw [AQ.det_matrix_eq_rowDet, nil (fun j => Q.d 3 (AQ.lift 3 j)) hrQ, List.nil_append,
      List.ofFn_congr bQ₃, List.ofFn_succ, List.ofFn_zero]
    rfl
  -- Maps between the parts and the complex.
  let iQ i : Q.Chains i →ₗ[ℝ] C.Chains i := joinChain π i ∘ₗ LinearMap.inr ℝ _ _
  let pQ i : C.Chains i → Q.Chains i := fun v => quotChain π i v
  have pQ_iQ : ∀ i v, pQ i (iQ i v) = v := fun i v => funext fun k => by
    simp [pQ, quotChain, iQ, joinChain_apply]
  have pQ_d : ∀ i v, pQ i (C.d i (iQ (i + 1) v)) = Q.d i v := fun i v => funext fun k => by
    simp only [pQ, quotChain, LinearMap.coe_mk, AddHom.coe_mk, iQ, LinearMap.comp_apply,
        LinearMap.inr_apply, d_joinChain π hπ,
      joinChain_apply, Equiv.apply_symm_apply, Sum.elim_inr]
  have blocks : ∀ i (u : List (A.Chains i)) (v : List (C.Chains i)), u.length = A.rank i →
      v.length = Q.rank i → rowDet (u.map (subIncl π i) ++ v) =
        ((Equiv.Perm.sign (splitPerm (π i)) : ℤ) : ℝ) * rowDet u * rowDet (v.map (pQ i)) :=
    fun i u v hu hv => by
      rw [show (subIncl π i : A.Chains i → C.Chains i) =
          fun v l => Sum.elim v (0 : Fin (Q.rank i) → ℝ) (π i l) from
        funext fun v => funext fun l => by simp [subIncl, joinChain_apply]]
      exact rowDet_blocks (π i) u v hu hv
  have rA₀ := A.rank_eq 0
  have rA₁ := A.rank_eq 1
  have rQ₀ := Q.rank_eq 0
  have rQ₁ := Q.rank_eq 1
  have rQ₂ := Q.rank_eq 2
  have rQ₃ := Q.rank_eq 3
  simp only [prevRank, bA₀, bA₁, bQ₀, bQ₁, bQ₂, bQ₃, hrA, hrQ] at rA₀ rA₁ rQ₀ rQ₁ rQ₂ rQ₃
  set u₀ := uA.map (subIncl π 1) ++ [lastArc] ++ v₀.map (iQ 1) with hu₀
  set u₁ := [lastSurface] ++ v₁.map (iQ 2) with hu₁
  have hempty : ∀ i, A.rank i = 0 → rowDet ([] : List (A.Chains i)) = 1 := fun i h => by
    have : IsEmpty (Fin (A.rank i)) := by rw [h]; infer_instance
    rw [rowDet, dif_pos (by simp [h]), Matrix.det_isEmpty]
  have hzero : List.ofFn (fun j => (z 0 j : C.Chains 0)) = [] := nil _ bC₀
  -- Degree zero.
  have e₀ : rowDet (u₀.map (C.d 0) ++ List.ofFn (fun j => (z 0 j : C.Chains 0))) =
      (-1) ^ 1 * ((Equiv.Perm.sign (splitPerm (π 0)) : ℤ) : ℝ) *
        ((AA.matrix 0).det * (AQ.matrix 0).det) := by
    have hu : u₀.map (C.d 0) = (uA.map (A.d 0) ++ [-p]).map (subIncl π 0) ++
        v₀.map (fun v => C.d 0 (iQ 1 v)) := by
      simp only [hu₀, List.map_append, List.map_map, Function.comp_def, List.map_cons, List.map_nil]
      congr 2
      · exact List.map_congr_left fun v _ => d_subIncl π hπ 0 v
      · exact congrArg (fun v => [v]) darc
    have hneg := rowDet_combine (uA.map (A.d 0)) [] (Matrix.of fun _ _ : Fin 1 => (-1 : ℝ))
      (fun _ => p) (fun _ => -p) fun i => by simp
    simp only [List.ofFn_succ, List.ofFn_zero, List.append_nil, det_fin_one, Matrix.of_apply]
      at hneg
    rw [hzero, List.append_nil, hu, blocks 0 _ _ (by simp [huA]; omega) (by simp [hv₀]; omega),
      hneg, eA₀, eQ₀, List.map_map, show (pQ 0 ∘ fun v => C.d 0 (iQ 1 v)) = Q.d 0 from
        funext (pQ_d 0)]
    ring
  -- Degree one.
  have e₁ : rowDet (u₁.map (C.d 1) ++ List.ofFn (fun j => (z 1 j : C.Chains 1)) ++ u₀) =
      (-1) ^ ((Q.boundaryRank 1 + n) * A.boundaryRank 0) *
        ((Equiv.Perm.sign (splitPerm (π 1)) : ℤ) : ℝ) *
        ((AA.matrix 1).det * (AQ.matrix 1).det) := by
    have hu : u₁.map (C.d 1) = [(core : A.Chains 1)].map (subIncl π 1) ++
        v₁.map (fun v => C.d 1 (iQ 2 v)) := by
      simp only [hu₁, List.map_append, List.map_map, Function.comp_def, List.map_cons, List.map_nil]
      rw [dsurface]
    have h := rowDet_swap ([(core : A.Chains 1)].map (subIncl π 1))
      ((v₁.map fun v => C.d 1 (iQ 2 v)) ++ List.ofFn fun a : Fin n =>
        (z 1 (a.cast bC₁.symm) : C.Chains 1))
      (uA.map (subIncl π 1)) ([lastArc] ++ v₀.map (iQ 1))
    simp only [List.append_assoc] at h
    rw [List.ofFn_congr bC₁]
    simp only [hu, hu₀, List.append_assoc]
    rw [h]
    rw [← List.append_assoc ([(core : A.Chains 1)].map _), ← List.map_append,
      blocks 1 _ _ (by simp [huA]; omega) (by simp [hv₀, hv₁]; omega), eA₁, eQ₁]
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j =>
      (if i = j then 1 else 0) - if i ≠ Fin.last n ∧ j = Fin.last n then 1 else 0
    have hM : M.det = 1 := by
      rw [Matrix.det_of_isUpperTriangular (fun i j (hji : j < i) => ?_)]
      · exact prod_eq_one fun i _ => by simp [M]
      · simp [M, hji.ne', (hji.trans_le (Fin.le_last i)).ne]
    have hT := rowDet_combine (v₁.map (Q.d 1)) v₀ M (fun a => (arc a : Q.Chains 1))
      (Fin.snoc (fun a => (arc a.castSucc : Q.Chains 1) - (arc (Fin.last n) : Q.Chains 1))
        (arc (Fin.last n) : Q.Chains 1)) fun i => by
        cases i using Fin.lastCases with
        | last => simp [M, Finset.sum_ite_eq]
        | cast i => simp [M, sub_smul, Finset.sum_sub_distrib, (Fin.castSucc_lt_last i).ne]
    rw [hM, one_mul, List.ofFn_succ', List.concat_eq_append] at hT
    simp only [Fin.snoc_castSucc, Fin.snoc_last, List.append_assoc] at hT
    simp only [List.map_append, List.map_map, List.map_ofFn, Function.comp_def, pQ_iQ, pQ_d,
      show pQ 1 lastArc = (arc (Fin.last n) : Q.Chains 1) from hlastArc,
      show ∀ j, pQ 1 (z 1 j : C.Chains 1) = _ from z₁, Fin.cast_cast, Fin.cast_eq_self,
      hv₁, huA, List.length_ofFn, List.length_append, List.map_cons, List.map_nil,
      List.map_id', List.append_assoc] at hT ⊢
    rw [hT]
    ring
  -- Degrees two and three.
  have e₂ : rowDet ((v₂.map (iQ 3)).map (C.d 2) ++
      List.ofFn (fun j => (z 2 j : C.Chains 2)) ++ u₁) =
        ((Equiv.Perm.sign (splitPerm (π 2)) : ℤ) : ℝ) * (AQ.matrix 2).det := by
    have h := blocks 2 [] ((v₂.map (iQ 3)).map (C.d 2) ++
      List.ofFn (fun j => (z 2 j : C.Chains 2)) ++ u₁)
      (by simp [hA₂]) (by simp [hu₁, hv₁, hv₂]; omega)
    simp only [List.map_nil, List.nil_append] at h
    rw [h, eQ₂, hempty 2 hA₂, mul_one, List.ofFn_congr bC₂,
      List.ofFn_succ' (fun a => (surface a : Q.Chains 2)), List.concat_eq_append]
    simp only [hu₁, List.map_append, List.map_map, Function.comp_def, pQ_iQ, pQ_d, List.map_id',
      List.map_ofFn, show ∀ j, pQ 2 (z 2 j : C.Chains 2) = _ from z₂, List.map_cons, List.map_nil,
      show pQ 2 lastSurface = (surface (Fin.last (n + 1)) : Q.Chains 2) from hlastSurface,
      Fin.cast_cast, Fin.cast_eq_self, List.append_assoc]
  have e₃ : rowDet (List.ofFn (fun j => (z 3 j : C.Chains 3)) ++ v₂.map (iQ 3)) =
      ((Equiv.Perm.sign (splitPerm (π 3)) : ℤ) : ℝ) * (AQ.matrix 3).det := by
    have h := blocks 3 [] (List.ofFn (fun j => (z 3 j : C.Chains 3)) ++ v₂.map (iQ 3))
      (by simp [hA₃]) (by simp [hv₂]; omega)
    simp only [List.map_nil, List.nil_append] at h
    rw [h, hempty 3 hA₃, eQ₃, mul_one, List.ofFn_congr bC₃, List.ofFn_succ, List.ofFn_zero]
    congr 2
    simp [Function.comp_def, pQ_iQ, show ∀ j, pQ 3 (z 3 j : C.Chains 3) = _ from z₃]
  -- The product of the three.
  have nA := AA.det_matrix_ne_zero
  have nQ := AQ.det_matrix_ne_zero
  have hτ := torsion_eq_of_rows hCL u₀ u₁ (v₂.map (iQ 3)) z hz e₀ e₁ e₂ e₃
    (by simp [nA, nQ]) (by simp [nA, nQ]) (by simp [nQ]) (by simp [nQ])
  have hA₂det : (AA.matrix 2).det = 1 := by
    have : IsEmpty (Fin (A.rank 2)) := by rw [hA₂]; infer_instance
    exact Matrix.det_isEmpty
  have hA₃det : (AA.matrix 3).det = 1 := by
    have : IsEmpty (Fin (A.rank 3)) := by rw [hA₃]; infer_instance
    exact Matrix.det_isEmpty
  have hτA : A.torsion hbA = (AA.matrix 0).det⁻¹ * (AA.matrix 1).det := by
    rw [← AA.value_eq_torsion, AA.value_eq_prod_range hAL]
    simp [prod_range_succ, hA₂det, hA₃det]
  have hτQ : Q.torsion hbQ = (AQ.matrix 0).det⁻¹ * (AQ.matrix 1).det * (AQ.matrix 2).det⁻¹ *
      (AQ.matrix 3).det := by
    rw [← AQ.value_eq_torsion, AQ.value_eq_prod_range hQL]
    simp [prod_range_succ]
  -- The parity of the exponents.
  have hrC : ∀ i, C.rank i = A.rank i + Q.rank i := fun i => rank_eq_add π i
  have hev : ∀ E : BasedChainComplex ℝ, E.length ≤ 3 →
      Even (E.rank 0 + E.rank 1 + E.rank 2 + E.rank 3) →
        Even (∑ i ∈ range (E.length + 1), E.rank i) := fun E hE h => by
    rw [sum_subset (range_subset_range.2 (Nat.succ_le_succ hE)) fun i _ hi =>
      E.rank_eq_zero i (by simp at hi; omega)]
    simpa [sum_range_succ] using h
  have hA₂b : A.betti 2 = 0 := hAhigh 0
  have hA₃b : A.betti 3 = 0 := hAhigh 1
  rw [signRefinedTorsion, signRefinedTorsion, signRefinedTorsion,
    neg_one_pow_signExponent hAL (hev A hAL (Nat.even_iff.2 (by omega))),
    neg_one_pow_signExponent hQL (hev Q hQL (Nat.even_iff.2 (by omega))),
    neg_one_pow_signExponent hCL (hev C hCL (Nat.even_iff.2 (by simp only [hrC]; omega))),
    hτ, hτA, hτQ, extensionSign]
  simp only [sum_range_succ, sum_range_zero, prod_range_succ, prod_range_zero, zero_add, one_mul,
    hrC, bA₀, bA₁, hA₂b, hA₃b, bQ₀, bQ₁, bQ₂, bQ₃, bC₀, bC₁, bC₂, bC₃]
  push_cast
  refine pos_of_parity _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ (nA 0) (nA 1) (nQ 0)
    (nQ 1) (nQ 2) (nQ 3) ?_
  iterate 4
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  rw [rA₀, rA₁, rQ₀, rQ₁, rQ₂, rQ₃, hA₂, hA₃]
  push_cast
  generalize (A.boundaryRank 0 : ZMod 2) = α
  generalize (Q.boundaryRank 0 : ZMod 2) = r₀
  generalize (Q.boundaryRank 1 : ZMod 2) = r₁
  generalize (Q.boundaryRank 2 : ZMod 2) = r₂
  generalize (n : ZMod 2) = m
  revert α r₀ r₁ r₂ m
  decide

end Canon.BasedChainComplex

end
