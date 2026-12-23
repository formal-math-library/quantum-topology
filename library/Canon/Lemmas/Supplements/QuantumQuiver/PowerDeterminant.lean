/-
The determinant of the matrix of powers of the reflection equation algebra.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.ReflectionLastRow
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.CentralCharacter.EdgeQDet

/-!
# The determinant of the matrix of `ℓ`-th powers

At a primitive root of unity of odd order `ℓ` the matrix `C` of `ℓ`-th powers of the reflection
equation algebra has central entries.  Its determinant is the `ℓ`-th power of the quantum
determinant (`det_reflectionCoeff`).  This is an induction on the corner blocks where these are
invertible, and holds everywhere as the algebra embeds in that of a loop
(`exists_injective_loopHom`), which is known by its representations.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Matrix TensorProduct QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver
  FurtherTheory.QuiverAzumaya FurtherProofs.QuiverAzumaya ShortProofs.QuiverFinite
  ShortProofs.QuiverMoment

namespace Supplements

section Corners

variable {k : Type*} [Field k] {q : kˣ} {N ℓ : ℕ} {B : Type*} [Ring B] [Algebra k B]

/-- The entries of the inverse of the matrix `C`, off the diagonal and in the first row. -/
theorem reflectionCoeffInv_eq_pow (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    {i j : Fin N} (hi : j ≠ i ∨ ∀ m, i ≤ m) :
    reflectionCoeffInv q N ℓ i j = reflInv q N i j ^ ℓ := by
  have hq' : IsPrimitiveRoot ((q⁻¹ : kˣ) : k) ℓ := by
    rw [Units.val_inv_eq_inv_val]
    exact hq.inv
  have hi' : Fin.rev j ≠ Fin.rev i ∨ ∀ m, m ≤ Fin.rev i :=
    hi.imp (fun h e => h (Fin.rev_injective e)) fun h m => Fin.le_rev_iff.2 (h _)
  refine (congrArg (reflectionMirror N rfl) (reflectionCoeff_eq_pow hq' hℓ hℓ1 hi')).trans ?_
  rw [map_pow, reflectionMirror, reflectionLift_gen]
  exact congrArg₂ (fun a b => reflInv q N a b ^ ℓ) (Fin.rev_rev i) (Fin.rev_rev j)

/-- The value of the matrix `C` under a homomorphism, read off the powers in the model. -/
theorem map_reflectionCoeff_eq (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (f : ReflectionAlgebra q N →ₐ[k] B) {T : Matrix (Fin N) (Fin N) B}
    (h : ∀ j, (modelRow (q := q) false ((reflGen q N).map f) 0 j ^ ℓ) (1 ⊗ₜ 1) =
      ∑ i, (planeGen q N 0 i ^ ℓ) ⊗ₜ[k] T i j) : (reflectionCoeff q N ℓ).map f = T := by
  ext i j
  refine sub_eq_zero.1 (eq_zero_of_sum_pow_tmul (q := q) hℓ.pos.ne' (c := fun i =>
    f (reflectionCoeff q N ℓ i j) - T i j) ?_ i)
  simp only [tmul_sub, Finset.sum_sub_distrib]
  rw [← modelRow_pow_one hq hℓ hℓ1 f j, sub_eq_zero]
  exact h j

/-- **The determinant of the matrix of `ℓ`-th powers** of a reflection matrix with invertible corner
blocks, if that matrix is a scalar one. -/
theorem reflectionQDet_pow_of_hasCorners [Nontrivial B] (hq : IsPrimitiveRoot (q : k) ℓ)
    (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) {A : Matrix (Fin N) (Fin N) B} (hA : IsReflection q A)
    (hc : HasCorners A) {T : Matrix (Fin N) (Fin N) k}
    (h : ∀ j, (modelRow (q := q) false A 0 j ^ ℓ) (1 ⊗ₜ 1) =
      ∑ i, (planeGen q N 0 i ^ ℓ) ⊗ₜ[k] algebraMap k B (T i j)) :
    reflectionQDet q A ^ ℓ = algebraMap k B T.det := by
  obtain ⟨s, hs⟩ := id hℓ
  have hqs : q ^ (2 * s + 1) = 1 := Units.ext (hs ▸ hq.pow_eq_one)
  obtain ⟨U, U', L, L', hUL⟩ := hc.exists_isUpperLower
  induction N with
  | zero => simp [reflectionQDet_eq_prod hUL hqs hA]
  | succ N ih =>
    have e := ih (isReflection_submatrix hA) hc.2
      (modelRow_pow_submatrix A hℓ.pos.ne' (T := T.map (algebraMap k B)) h) _ _ _ _
      (isUpperLower_submatrix_succ hUL)
    have hd : Commute (U 0 0) (reflectionQDet q (A.submatrix Fin.succ Fin.succ)) := by
      rw [reflectionQDet_eq_prod (isUpperLower_submatrix_succ hUL) hqs (isReflection_submatrix hA)]
      refine Commute.list_prod_right _ _ fun z hz => ?_
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hz
      exact commute_diagonal_self hUL hA 0 i.succ
    have hs : reflectionQDet q A = U 0 0 * reflectionQDet q (A.submatrix Fin.succ Fin.succ) := by
      rw [reflectionQDet_eq_prod hUL hqs hA, reflectionQDet_eq_prod
        (isUpperLower_submatrix_succ hUL) hqs (isReflection_submatrix hA), List.ofFn_succ,
        List.prod_cons]
      rfl
    obtain ⟨A', h₁, h₂⟩ := isUnit_iff_exists.1 hc.1
    let f := reflectionLift A A' hA h₁ h₂
    have hf : (reflGen q (N + 1)).map f = A := Matrix.ext fun i j => reflectionLift_gen _ _ _ i j
    have hC : (reflectionCoeff q (N + 1) ℓ).map f = T.map (algebraMap k B) :=
      map_reflectionCoeff_eq hq hℓ hℓ1 f (hf ▸ h)
    have hC' : (reflectionCoeffInv q (N + 1) ℓ).map f * T.map (algebraMap k B) = 1 := by
      rw [← hC, ← Matrix.map_mul, reflectionCoeffInv_mul hq hℓ hℓ1, map_one_matrix]
    have hT : IsUnit T.det := (isUnit_iff_isUnit_det T).1 (isUnit_of_mul_map_eq_one hC')
    have hi : A' 0 0 ^ ℓ = algebraMap k B (T⁻¹ 0 0) := by
      have e' : (reflectionCoeffInv q (N + 1) ℓ).map f = T⁻¹.map (algebraMap k B) :=
        left_inv_eq_right_inv hC' <| by
          rw [← Matrix.map_mul, mul_nonsing_inv _ hT, Matrix.map_one _ (map_zero _) (map_one _)]
      refine Eq.trans ?_ (congrFun (congrFun e' 0) 0)
      rw [Matrix.map_apply, reflectionCoeffInv_eq_pow hq hℓ hℓ1 (.inr Fin.zero_le), map_pow,
        reflectionLift_inv]
    have hU : A' 0 0 * U 0 0 = 1 := by
      have e' : A' * U = L' := by
        have : A * L' = U := by
          rw [hUL.eq_mul, Matrix.mul_assoc, hUL.mul_lower', Matrix.mul_one]
        rw [← this, ← Matrix.mul_assoc, h₂, Matrix.one_mul]
      have h0 : ∀ j : Fin N, U j.succ 0 = 0 := fun j => hUL.upper (Fin.succ_pos j)
      simpa [Matrix.mul_apply, Fin.sum_univ_succ, h0, hUL.apply_self'] using
        congrFun (congrFun e' 0) 0
    have hdet : (T.submatrix Fin.succ Fin.succ).det = T⁻¹ 0 0 * T.det := by
      have e' := adjugate_fin_succ_eq_det_submatrix T 0 0
      rw [Fin.succAbove_zero, Fin.val_zero, add_zero, pow_zero, one_mul] at e'
      rw [← e', Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, mul_right_comm,
        Ring.inverse_mul_cancel _ hT, one_mul]
    rw [hs, hd.mul_pow, e]
    refine (congrArg (U 0 0 ^ ℓ * algebraMap k B ·) hdet).trans ?_
    rw [map_mul, ← mul_assoc, ← Algebra.commutes (T⁻¹ 0 0), ← hi, pow_mul_pow_eq_one ℓ hU, one_mul]

end Corners

/-- The image of a determinant in a ring, as a sum of ordered products. -/
theorem map_det_eq_sum {R E : Type*} [CommRing R] [Ring E] {N : ℕ} (f : R →+* E)
    (M : Matrix (Fin N) (Fin N) R) : f M.det =
      ∑ σ : Equiv.Perm (Fin N), Equiv.Perm.sign σ • (List.ofFn fun i => M.map f (σ i) i).prod := by
  rw [Matrix.det_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← List.prod_ofFn, Units.smul_def, map_zsmul, map_list_prod, List.map_ofFn]
  rfl

section Loop

variable {q : ℂˣ} {ℓ N : ℕ}

/-- The reflection equation algebra embeds in the localised algebra of a loop, with the matrix of
`ℓ`-th powers made of the images of classical coordinates. -/
theorem exists_injective_loopHom (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ) :
    ∃ f : ReflectionAlgebra q N →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q oneLoop fun _ => N,
      Function.Injective f ∧ (reflectionCoeff q N ℓ).map f =
        (loopFst N).map (frobeniusEmbedding oneLoop (fun _ => N) hℓ hℓ1 hq) := by
  obtain ⟨f, -, hA, -, hC, -⟩ := (isPowerFamily_frobeniusEmbedding (Q := oneLoop)
    (d := fun _ => N) hℓ hℓ1 hq).loop 0 rfl
  refine ⟨f, ?_, hC.trans (dif_pos rfl)⟩
  have hs : ∀ e, sourceFactor ((q : ℂ) - ↑q⁻¹) (loopFamily (loopMatA q N) (loopMatD q N)) e =
    loopMatA q N := fun e => dif_pos rfl
  have ht : ∀ e, targetFactor ((q : ℂ) - ↑q⁻¹) (loopFamily (loopMatA q N) (loopMatD q N)) e =
    loopMatD q N := fun e => dif_pos rfl
  obtain ⟨π, hπ, -⟩ := exists_algHom_of_isLocalizedFamily (q := q) (Q := oneLoop)
    (G := loopFamily (loopMatA q N) (loopMatD q N))
    (Gs := fun _ => (reflInv q N).map (loopRepLeft q N)) (Gt := fun _ => loopMatDInv q N)
    { loop := fun _ _ => isLoopPair_loopRep
      edge := fun _ he => absurd rfl he
      braid := fun x y hxy => absurd (Subsingleton.elim (α := Fin 1) _ _) hxy.ne
      source_mul := fun e => (congrArg (· * _) (hs e)).trans (map_reflGen_mul (loopRepLeft q N))
      mul_source := fun e => (congrArg (_ * ·) (hs e)).trans (map_reflInv_mul (loopRepLeft q N))
      target_mul := fun e => (congrArg (· * _) (ht e)).trans loopMatD_mul_inv
      mul_target := fun e => (congrArg (_ * ·) (ht e)).trans loopMatDInv_mul }
  have hf : π.comp f = loopRepLeft q N := reflectionAlgHom_ext fun i j => by
    have e := congrArg (fun M => M.map π) (hA.trans (dif_pos rfl))
    exact (congrFun (congrFun e i) j).trans (congrFun (congrFun (hπ (.inl 0)) i) j)
  let ε : ReflectionAlgebra q N →ₐ[ℂ] ℂ := reflectionLift 1 1 (by simp [IsReflection])
    (one_mul _) (one_mul _)
  refine (injective_iff_map_eq_zero f).2 fun r hr => ?_
  have h : r ⊗ₜ[ℂ] (1 : ReflectionAlgebra q N) = 0 := by
    have e := LinearMap.congr_fun (DFunLike.congr_fun hf r) (1 ⊗ₜ 1)
    rw [AlgHom.comp_apply, hr, map_zero, loopRepLeft_tmul, mul_one] at e
    exact e.symm
  simpa using congrArg (fun y => TensorProduct.rid ℂ _ (LinearMap.lTensor _ ε.toLinearMap y)) h

/-- **The determinant of the matrix of `ℓ`-th powers** is the `ℓ`-th power of the quantum
determinant. -/
theorem det_reflectionCoeff (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)
    {R : Type*} [CommRing R] (g : R →+* ReflectionAlgebra q N) {T : Matrix (Fin N) (Fin N) R}
    (hT : T.map g = reflectionCoeff q N ℓ) : g T.det = reflectionQDet q (reflGen q N) ^ ℓ := by
  obtain ⟨f, hf, hC⟩ := exists_injective_loopHom (N := N) hℓ hℓ1 hq
  let F := frobeniusEmbedding oneLoop (fun _ => N) hℓ hℓ1 hq
  have hg : cornerMinors (loopFst N) ≠ 0 := fun h => by
    obtain ⟨φ, h₁, -⟩ := exists_map_loopFst (N := N) (B := ℂ) isUnit_one isUnit_one
    have e := map_cornerMinors φ.toRingHom (loopFst N)
    rw [h, map_zero] at e
    exact (isUnit_cornerMinors.2 ((congrArg HasCorners h₁).mpr hasCorners_one)).ne_zero e.symm
  have key : F (loopFst N).det = reflectionQDet q ((reflGen q N).map f) ^ ℓ := by
    refine sub_eq_zero.1 (eq_zero_of_forall_point hℓ hℓ1 hq hg fun r ρ x hr hx _ hxg => ?_)
    have : NeZero r := ⟨hr⟩
    have hc : HasCorners ((reflGen q N).map (ρ.comp f)) :=
      (hasCorners_comp_iff hℓ hℓ1 hq hx hC).2 <| isUnit_cornerMinors.1 <| isUnit_iff_ne_zero.2 <|
        (map_cornerMinors x.toRingHom _).symm ▸ hxg
    have e := reflectionQDet_pow_of_hasCorners hq hℓ hℓ1
      ((isReflection_reflGen q).1.map q (ρ.comp f)) hc (T := (loopFst N).map x) fun j =>
        (modelRow_pow_one hq hℓ hℓ1 (ρ.comp f) j).trans (Finset.sum_congr rfl fun i _ =>
          congrArg _ ((congrArg ρ (congrFun (congrFun hC i) j)).trans (hx _)))
    rw [map_sub, map_pow, map_reflectionQDet, sub_eq_zero]
    refine (hx _).trans (Eq.trans ?_ e.symm)
    exact congrArg (algebraMap ℂ (Matrix (Fin r) (Fin r) ℂ)) (RingHom.map_det x.toRingHom _)
  refine hf ?_
  rw [map_pow, map_reflectionQDet, ← key]
  refine (map_det_eq_sum (f.toRingHom.comp g) T).trans
    (Eq.trans ?_ (map_det_eq_sum F.toRingHom (loopFst N)).symm)
  have e : T.map (f.toRingHom.comp g) = (loopFst N).map F.toRingHom :=
    (congrArg (fun M => M.map f) hT).trans hC
  rw [e]

end Loop


end Supplements
