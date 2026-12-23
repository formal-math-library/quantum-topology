import Canon.Lemmas.StableMappingClass.RationalLoop.Derivative

/-!
# The rational homology of a simplicial vector space with one linear class

If the linear part of the identity of a connected simplicial rational vector space is zero outside
degree `n > 0` and has rank at most one there, then its homology is at most a line in the degrees
divisible by `n` and zero in the others.

## Main results

* `StableMappingClass.RationalLoop.rank_homol_le_of_linearPart`: the bound.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace StableMappingClass.RationalLoop

variable {V : SMod}

/-- The iterates of a map, on homology, are its powers. -/
theorem homolMap_opIter (T : reduced (underlying V) ⟶ reduced (underlying V)) (i : ℕ) :
    ∀ N, homolMap (opIter T N) i = homolMap T i ^ (N + 1)
  | 0 => (pow_one _).symm
  | N + 1 => by
    rw [opIter, homolMap_comp, homolMap_opIter T i N, pow_succ' _ (N + 1)]
    rfl

/-- The tensor powers of the iterates, on homology, are powers. -/
theorem homolMap_opPower_opIter (T : reduced (underlying V) ⟶ reduced (underlying V)) (r i : ℕ) :
    ∀ N, homolMap (opPower (opIter T N) r) i = homolMap (opPower T r) i ^ (N + 1)
  | 0 => (pow_one _).symm
  | N + 1 => by
    have h : ∀ r, opPower (opIter T (N + 1)) r = opPower (opIter T N) r ≫ opPower T r := by
      intro r
      induction r with
      | zero => exact (Category.comp_id _).symm
      | succ r ih =>
        show opPower (opIter T (N + 1)) r ⊗ₘ (opIter T N ≫ T) = _
        rw [ih, ← tensorHom_comp_tensorHom]
        rfl
    rw [h r, homolMap_comp, homolMap_opPower_opIter T r i N, pow_succ' _ (N + 1)]
    rfl

variable {n : ℕ} (hn : 0 < n) (hV : (linearMonoid V).IsConnected)
  (hl : ∀ d, RankLE ((linearMonoid V).linearPart (𝟙 _) d) (if d = n then 1 else 0))

/-- The weights of interpolation, as an operator on the reduced part. -/
abbrev linearOp (V : SMod) (D : ℕ) : reduced (underlying V) ⟶ reduced (underlying V) :=
  weightedOp V (fun i : Fin (D + 1) => (nodeBasis D (i : ℕ)).coeff 1) fun i => (i : ℕ)

include hV hl in
/-- The linear operator on the homology of the reduced part. -/
theorem rankLE_linearOp {D i : ℕ} (hi : i ≤ D) :
    RankLE (homolMap (linearOp V D) i) (if i = n then 1 else 0) := by
  let A := linearMonoid V
  refine (hl i).of_injective (homolMap (kerIncl (augment (underlying V))) i)
    (homolMap (kerIncl (augment (underlying V))) i) (homolMap_kerIncl_injective A.one i) ?_
  have h : linearOp V D ≫ kerIncl (augment (underlying V)) =
      kerIncl (augment (underlying V)) ≫ seqCoeff D 1 fun k => freeS.map (A.power k) := by
    simp only [linearOp, weightedOp, seqCoeff, Preadditive.sum_comp, Preadditive.comp_sum,
      Linear.smul_comp, Linear.comp_smul]
    rw [← Fin.sum_univ_eq_sum_range (fun i => (nodeBasis D i).coeff 1 •
      (kerIncl (augment (underlying V)) ≫ freeS.map (A.power i)))]
    exact Finset.sum_congr rfl fun j _ => by rw [reducedMap, kerLift_incl]
  rw [← homolMap_comp, h, homolMap_comp, homolMap_seqCoeff]
  exact congrArg (· ∘ₗ _) (A.seqCoeff_power_eq hV hi)

include hn hV hl in
/-- A power of the tensor power of the linear operator has rank at most one, in its degree. -/
theorem exists_rankLE_opPower (D : ℕ) : ∀ r, ∃ N, ∀ i ≤ D,
    RankLE (homolMap (opPower (linearOp V D) r) i ^ (N + 1)) (if i = r * n then 1 else 0)
  | 0 => ⟨0, fun i _ => by
      rw [pow_one]
      rcases i with - | i
      · rw [if_pos (Nat.zero_mul n).symm]
        refine (Submodule.rank_mono (t := ℚ ∙ zeroClass
          (M := (SimplicialObject.const _).obj (ModuleCat.of ℚ ℚ)) (1 : ℚ)) fun x _ => ?_).trans
          ((rank_span_le _).trans (by simp))
        obtain ⟨q, rfl⟩ := zeroClass_surjective
          (M := (SimplicialObject.const _).obj (ModuleCat.of ℚ ℚ)) x
        refine Submodule.mem_span_singleton.2 ⟨(show ℚ from q), ?_⟩
        rw [← map_smul]
        exact congrArg zeroClass (mul_one (show ℚ from q))
      · rw [if_neg (by simp)]
        rw [show homolMap (opPower (linearOp V D) 0) (i + 1) = 0 from
          LinearMap.ext fun x => homol_const_succ_eq_zero _ i _]
        exact rankLE_zero⟩
  | r + 1 => by
    obtain ⟨N, hN⟩ := exists_rankLE_opPower D r
    have := hn
    have hM : ∀ i ≤ D, ∃ M, RankLE (homolMap (opPower (linearOp V D) (r + 1)) i ^ ((N + 1) * M))
        (if i = (r + 1) * n then 1 else 0) := by
      intro i hi
      obtain ⟨M, hM⟩ := exists_rankLE_pow_tensor i (opPower (opIter (linearOp V D) N) r)
        (opIter (linearOp V D) N) (fun j => if j = r * n then 1 else 0)
        (fun j => if j = n then 1 else 0)
        (fun j hj => by rw [homolMap_opPower_opIter]; exact hN j (hj.trans hi))
        (fun j hj => by
          rw [homolMap_opIter]
          refine RankLE.pow_mono (N := 1) ?_ (Nat.le_add_left 1 N)
          rw [pow_one]
          exact rankLE_linearOp hV hl (hj.trans hi))
      refine ⟨M, ?_⟩
      have e : homolMap (opPower (opIter (linearOp V D) N) (r + 1)) i ^ M =
          homolMap (opPower (linearOp V D) (r + 1)) i ^ ((N + 1) * M) := by
        rw [homolMap_opPower_opIter, ← pow_mul]
      refine (e ▸ hM : RankLE _ _).mono ?_
      rw [Finset.sum_eq_single (r * n) (fun j _ hj => by simp [hj]) (fun h => by
        rw [if_neg (show ¬(i - r * n = n) from by
          simp only [Finset.mem_range, not_lt] at h; omega), mul_zero])]
      rw [Nat.succ_mul]
      split_ifs <;> omega
    choose M hM using hM
    refine ⟨(N + 1) * (Finset.range (D + 1)).sum (fun i => if h : i ≤ D then M i h else 0),
      fun i hi => (hM i hi).pow_mono (Nat.le_succ_of_le (Nat.mul_le_mul_left _ ?_))⟩
    refine le_trans (le_of_eq (dif_pos hi).symm) (Finset.single_le_sum
      (f := fun i => if h : i ≤ D then M i h else 0) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))

include hn hV hl in
/-- Each coefficient of the multiples has rank at most one, in the degree it occurs. -/
theorem rankLE_weightPart {d r : ℕ} (hr : r ≤ d) :
    RankLE (weightPart V d r) (if d = r * n then 1 else 0) := by
  obtain ⟨N, hN⟩ := exists_rankLE_opPower hn hV hl d r
  obtain ⟨κ, _, w, k, e, hw⟩ := exists_weightedOp_opIter (V := V) (extractsLinear_nodeBasis d) N
  have h := homolMap_derivTerm_zero hV hw hr
  rw [← e, derivTerm_zero_eq, homolMap_comp, homolMap_comp, homolMap_opPower_opIter] at h
  have hc := ((hN d le_rfl).comp_left (homolMap (evalZero r) d)).comp_right
    (homolMap ((linearMonoid V).spread (𝟙 (underlying V)) r) d)
  rw [h] at hc
  refine hc.of_range_le ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨(r.factorial : ℚ)⁻¹ • x, ?_⟩
  rw [LinearMap.smul_apply, map_smul, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 r.factorial_ne_zero), one_smul]

include hn hV hl in
/-- The homology is at most a line in the degrees divisible by `n` and zero in the others. -/
theorem rank_homol_le_of_linearPart (d : ℕ) :
    Module.rank ℚ (homol (freeS.obj (underlying V)) d) ≤
      ((if n ∣ d then 1 else 0 : ℕ) : Cardinal) := by
  have hid : (LinearMap.id : homol (freeS.obj (underlying V)) d →ₗ[ℚ] _) =
      ∑ r ∈ Finset.range (d + 1), weightPart V d r := by
    have h := ((linearMonoid V).isPolySeq_multiple hV d (𝟙 _)).eq_sum 1
    simp only [Nat.cast_one, one_pow, one_smul] at h
    exact ((((linearMonoid V).prod_unit (𝟙 _)).mapH_eq d).trans (mapH_id _ d)).symm.trans h
  have hr : RankLE (LinearMap.id : homol (freeS.obj (underlying V)) d →ₗ[ℚ] _)
      (if n ∣ d then 1 else 0) := by
    rw [hid]
    have hz : ∀ r ∈ Finset.range (d + 1), d ≠ r * n → weightPart V d r = 0 := fun r hr h => by
      have := rankLE_weightPart hn hV hl (Nat.lt_succ_iff.1 (Finset.mem_range.1 hr))
      rw [if_neg h] at this
      exact this.eq_zero
    by_cases hd : n ∣ d
    · obtain ⟨q, rfl⟩ := hd
      have hq : q ∈ Finset.range (n * q + 1) :=
        Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left q hn))
      rw [Finset.sum_eq_single q (fun r hr hrq => hz r hr fun h => hrq ?_) (absurd hq),
        if_pos (dvd_mul_right n q)]
      · exact (rankLE_weightPart hn hV hl (Nat.lt_succ_iff.1 (Finset.mem_range.1 hq))).mono
          (by split_ifs <;> omega)
      · exact (Nat.eq_of_mul_eq_mul_right hn (h.symm.trans (Nat.mul_comm n q)))
    · rw [Finset.sum_eq_zero fun r hr => hz r hr fun h => hd (h ▸ dvd_mul_left n r), if_neg hd]
      exact rankLE_zero
  unfold RankLE at hr
  rwa [LinearMap.range_id, rank_top] at hr

end StableMappingClass.RationalLoop
