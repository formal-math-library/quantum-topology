/-
Local chain endomorphisms of augmentation zero are null-homotopic after the round trip.
-/
import Canon.Lemmas.TopologicalTheories.Rho.Duality.Carrier
import Canon.Lemmas.TopologicalTheories.Rho.Duality.Homotopic
import Canon.Lemmas.TopologicalTheories.Rho.Duality.NerveMatrix

/-!
# Comparison of chain endomorphisms of a nerve

A rational matrix of degree zero on the tuples of a fine nerve which commutes with the boundary
`dᵀ`, is local and has column sums zero in degree zero becomes, after the round trip, locally
null-homotopic outside the top degree: after clearing denominators it is a local chain map into
singular chains, and the carrier theorem applies.

## Main definitions

* `FarTopology.Rho.Duality.IsTop`: the indices of top degree.

## Main results

* `FarTopology.Rho.Duality.exists_intOperator`: clearing denominators.
* `FarTopology.Rho.Duality.exists_comparison`: the null-homotopy.
-/

open Matrix Finsupp SingularSubdivision TopologicalFour.LTwo TopologicalFour.Twisted

noncomputable section

namespace FarTopology.Rho.Duality

variable {X : Type} [MetricSpace X] {ε : ℝ}

/-- An index of the top degree. -/
def IsTop {N : Nerve X ε} {m : ℕ} (i : Idx N m) : Prop :=
  (i.1 : ℕ) = m + 1

variable (N : Nerve X ε)

/-- Equal assembled matrices have equal blocks. -/
theorem assemble_inj {m : ℕ} {F G : ∀ k l, Matrix (N.Tuple k) (N.Tuple l) ℚ}
    (h : assemble N m F = assemble N m G) {k l : ℕ} (hk : k < m + 2) (hl : l < m + 2) :
    F k l = G k l :=
  Matrix.ext fun v w => congrFun (congrFun h ⟨⟨k, hk⟩, v⟩) ⟨⟨l, hl⟩, w⟩

/-- A linear map between based groups is determined by its matrix. -/
theorem opBlock_injective {I J : Type*} {D E : (I →₀ ℤ) →ₗ[ℤ] (J →₀ ℤ)}
    (h : opBlock D = opBlock E) : D = E :=
  Finsupp.lhom_ext' fun i => LinearMap.ext_ring
    (Finsupp.ext fun j => Int.cast_injective (α := ℚ) (congrFun (congrFun h i) j))

/-- Rational matrices in finitely many degrees have integral operators as common multiples. -/
theorem exists_intOperator (L : ℕ) (A : ∀ l, Matrix (N.Tuple l) (N.Tuple l) ℚ) :
    ∃ M : ℕ, M ≠ 0 ∧ ∃ g : ∀ l, (N.Tuple l →₀ ℤ) →ₗ[ℤ] (N.Tuple l →₀ ℤ),
      ∀ l ≤ L, opBlock (g l) = (M : ℚ) • (A l)ᵀ := by
  classical
  set M := ∏ l : Fin (L + 1), ∏ v, ∏ w, (A l v w).den with hM
  have hdvd : ∀ l ≤ L, ∀ v w, (A l v w).den ∣ M := fun l hl v w =>
    ((Finset.dvd_prod_of_mem (fun w => (A l v w).den) (Finset.mem_univ w)).trans
      (Finset.dvd_prod_of_mem (fun v => ∏ w, (A l v w).den) (Finset.mem_univ v))).trans
      (Finset.dvd_prod_of_mem (fun l : Fin (L + 1) => ∏ v, ∏ w, (A l v w).den)
        (Finset.mem_univ (⟨l, Nat.lt_succ_iff.2 hl⟩ : Fin (L + 1))))
  refine ⟨M, Finset.prod_ne_zero_iff.2 fun l _ => Finset.prod_ne_zero_iff.2 fun v _ =>
    Finset.prod_ne_zero_iff.2 fun w _ => (A l v w).den_nz, fun l => linearCombination ℤ fun w =>
      Finsupp.equivFunOnFinite.symm fun v => ((M : ℚ) * A l v w).num, fun l hl => ?_⟩
  ext w v
  obtain ⟨c, hc⟩ := hdvd l hl v w
  have hint : (M : ℚ) * A l v w = (((c : ℤ) * (A l v w).num : ℤ) : ℚ) := by
    rw [hc, Nat.cast_mul, mul_comm ((A l v w).den : ℚ), mul_assoc, mul_comm ((A l v w).den : ℚ),
      Rat.mul_den_eq_num]
    push_cast
    ring
  simp only [opBlock, Matrix.of_apply, linearCombination_single, one_smul,
    equivFunOnFinite_symm_apply_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul,
    hint, Rat.num_intCast]

variable {N}

/-- **The comparison.**  After the round trip, a local chain endomorphism of column sums zero in
degree zero is null-homotopic outside the top degree. -/
theorem exists_comparison [CompactSpace X] {d : ℕ}
    (hX : ∀ x : X, ∃ Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin d)), x ∈ Φ.source)
    (m : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ (ε : ℝ) (N : Nerve X ε), 0 < ε → ε ≤ δ → ∀ G : Matrix (Idx N m) (Idx N m) ℚ,
      IsLocal (idxPos N m) (idxPos N m) δ G → (∀ i j, G i j ≠ 0 → i.1 = j.1) →
      (coboundary N m)ᵀ * G = G * (coboundary N m)ᵀ →
      (∀ w : N.Tuple 0, ∑ v, G ⟨0, v⟩ ⟨0, w⟩ = 0) →
      ∃ H E, IsLocal (idxPos N m) (idxPos N m) r H ∧ IsSupportedIn IsTop E ∧
        (roundTrip N m)ᵀ * G = (coboundary N m)ᵀ * H + H * (coboundary N m)ᵀ + E := by
  classical
  obtain ⟨δ₀, hδ₀, hcar⟩ := exists_local_homotopy hX m (show 0 < r / 4 by linarith)
  refine ⟨min (δ₀ / 2) (r / 4), lt_min (half_pos hδ₀) (by linarith),
    fun ε N hε hεδ G hG hdeg hcomm haug => ?_⟩
  have hεδ₀ : ε ≤ δ₀ / 2 := hεδ.trans (min_le_left _ _)
  set A : ∀ l, Matrix (N.Tuple l) (N.Tuple l) ℚ := fun l =>
    if h : l < m + 2 then Matrix.of fun v w => G ⟨⟨l, h⟩, v⟩ ⟨⟨l, h⟩, w⟩ else 0 with hA
  have hAG : assemble N m (diagFam N A) = G := by
    ext ⟨⟨k, hk⟩, v⟩ ⟨⟨l, hl⟩, w⟩
    by_cases hkl : k = l
    · subst hkl
      simp [assemble, diagFam, hA]
    · rw [show assemble N m (diagFam N A) ⟨⟨k, hk⟩, v⟩ ⟨⟨l, hl⟩, w⟩ = diagFam N A k l v w from rfl,
        diagFam_of_ne A hkl]
      exact (not_not.1 fun h => hkl (congrArg Fin.val (hdeg ⟨⟨k, hk⟩, v⟩ ⟨⟨l, hl⟩, w⟩ (Ne.symm h))))
  obtain ⟨M, hM, g, hg⟩ := exists_intOperator N (m + 1) A
  have hblock : ∀ l < m, opBlock (g l ∘ₗ N.tupleBdry l) =
      opBlock (N.tupleBdry l ∘ₗ g (l + 1)) := fun l hl => by
    have h := hcomm
    rw [← hAG, coboundary, upFam_transpose_mul, mul_upFam_transpose] at h
    have h' := assemble_inj N h (k := l) (l := l + 1) (by omega) (by omega)
    simp only [if_pos (show l + 1 < m + 2 by omega), diagFam_self] at h'
    rw [opBlock_comp, opBlock_comp, hg l (by omega), hg (l + 1) (by omega), Matrix.mul_smul,
      Matrix.smul_mul, ← (opBlock (N.tupleBdry l)).transpose_transpose, ← Matrix.transpose_mul,
      ← Matrix.transpose_mul, h']
  set f : ∀ l, (N.Tuple l →₀ ℤ) →ₗ[ℤ] SChain X l := fun l => N.ofTuples l ∘ₗ g l with hf
  have hfl : IsLocalFamily N δ₀ m 0 f := fun l hl w => by
    show IsNear (N.tuplePos w) δ₀ (f l (single w 1))
    rw [hf, LinearMap.comp_apply, linearMap_apply_eq_sum]
    refine smallSupp_sum _ _ fun v hv => SmallSupp.zsmul (isNear_of_forall fun τ hτ t => ?_) _
    obtain ⟨rfl, -⟩ := N.eq_of_mem_ofTuples hτ
    have hne : A l v w ≠ 0 := fun h0 => Finsupp.mem_support_iff.1 hv (Int.cast_injective (α := ℚ)
      (by simpa [opBlock, h0] using congrFun (congrFun (hg l (by omega)) w) v))
    simp only [hA, dif_pos (show l < m + 2 by omega), Matrix.of_apply] at hne
    have h1 : dist (N.tuplePos v) (N.tuplePos w) ≤ δ₀ / 2 :=
      (hG _ _ hne).trans (min_le_left _ _)
    have h2 : dist (N.realise v.1 t) (N.tuplePos v) < ε := N.dist_realise v.2 t 0
    linarith [dist_triangle (N.realise v.1 t) (N.tuplePos v) (N.tuplePos w)]
  obtain ⟨H, hHn, hH0, hHs⟩ := hcar ε N f hε (by linarith) hfl
    (fun l hl w => by
      rw [hf, LinearMap.comp_apply, N.sbdry_ofTuples, LinearMap.comp_apply,
        ← LinearMap.comp_apply (g l) (N.tupleBdry l),
        opBlock_injective (hblock l hl), LinearMap.comp_apply])
    (fun w => by
      have h : (((g 0 (single w 1)).sum fun _ a => a : ℤ) : ℚ) = 0 := by
        rw [Finsupp.sum_fintype _ _ fun _ => rfl, Int.cast_sum]
        have h0 : ∀ v, ((g 0 (single w 1) v : ℤ) : ℚ) = M * A 0 v w := fun v => by
          simpa [opBlock] using congrFun (congrFun (hg 0 (by omega)) w) v
        simp only [h0, ← Finset.mul_sum]
        simp only [hA, dif_pos (show 0 < m + 2 by omega), Matrix.of_apply]
        exact mul_eq_zero_of_right _ (haug w)
      have e : linearCombination ℤ (fun _ : C(Splx 0, X) => (1 : ℤ)) ∘ₗ N.ofTuples 0 =
          linearCombination ℤ fun _ => 1 :=
        Finsupp.lhom_ext' fun v => LinearMap.ext_ring (by simp [N.ofTuples_single])
      have e' := LinearMap.congr_fun e (g 0 (single w 1))
      simp only [LinearMap.comp_apply, linearCombination_apply, smul_eq_mul, mul_one] at e'
      rw [hf, LinearMap.comp_apply, e', Int.cast_eq_zero.1 h])
  -- read on the nerve
  set D : ∀ l, (N.Tuple l →₀ ℤ) →ₗ[ℤ] (N.Tuple (l + 1) →₀ ℤ) :=
    fun l => N.toTuples (l + 1) ∘ₗ H l with hD
  set K : ∀ l, Matrix (N.Tuple (l + 1)) (N.Tuple l) ℚ := fun l =>
    if l ≤ m then (M : ℚ)⁻¹ • (opBlock (D l))ᵀ else 0 with hK
  have hMq : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM
  set H' := assemble N m (upFam N K) with hH'
  refine ⟨H', (roundTrip N m)ᵀ * G -
    ((coboundary N m)ᵀ * H' + H' * (coboundary N m)ᵀ),
    isLocal_assemble fun k l v w h => ?_, ?_, (add_sub_cancel _ _).symm⟩
  · by_cases hk : k = l + 1
    · subst hk
      rw [upFam_self] at h
      by_cases hl : l ≤ m
      · simp only [hK, if_pos hl, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul] at h
        have hv := mem_support_of_opBlock (right_ne_zero_of_mul h)
        obtain ⟨y, hy, hvy⟩ := N.dist_lt_of_mem_toTuples (V := Metric.ball (N.tuplePos w) (r / 4))
          (hHn l hl w) hv 0
        change dist (N.pos (v.1 0)) (N.tuplePos w) ≤ r
        linarith [Metric.mem_ball.1 hy, hεδ.trans (min_le_right (δ₀ / 2) (r / 4)),
          dist_triangle (N.pos (v.1 0)) y (N.tuplePos w)]
      · simp [hK, hl] at h
    · simp [upFam_of_ne _ hk] at h
  have hzero : (roundTrip N m)ᵀ * G - ((coboundary N m)ᵀ * H' + H' * (coboundary N m)ᵀ) =
      assemble N m (diagFam N fun l => if l = m + 1 then
        (opBlock (N.toTuples l ∘ₗ N.ofTuples l))ᵀ * A l - (match l with
          | 0 => 0
          | j + 1 => K j * (opBlock (N.tupleBdry j))ᵀ) else 0) := by
    rw [← hAG, hH', roundTrip, coboundary, diagFam_transpose_mul, upFam_transpose_mul,
      mul_upFam_transpose, assemble_add, assemble_sub]
    refine assemble_congr fun k l hk hl => ?_
    simp only [Pi.add_apply, Pi.sub_apply]
    by_cases hkl : k = l
    swap
    · rw [diagFam_of_ne _ hkl, diagFam_of_ne _ hkl, upFam_of_ne _ (by omega), Matrix.mul_zero,
        Matrix.mul_zero]
      rcases l with _ | j
      · simp
      · simp only
        rw [upFam_of_ne _ hkl]
        simp
    subst hkl
    rw [diagFam_self, diagFam_self, upFam_self]
    rcases eq_or_ne k (m + 1) with rfl | hkm
    · rw [if_pos rfl, if_neg (by omega)]
      simp only [upFam_self, zero_add]
    have hkm' : k ≤ m := by omega
    rw [if_neg hkm, if_pos (by omega), sub_eq_zero, show K k = (M : ℚ)⁻¹ • (opBlock (D k))ᵀ from
      if_pos hkm']
    have hD' : ∀ c, N.tupleBdry k (D k c) = N.toTuples k (sbdry X k (H k c)) := fun c =>
      N.tupleBdry_toTuples _
    rcases k with _ | j
    · have h : N.tupleBdry 0 ∘ₗ D 0 = (N.toTuples 0 ∘ₗ N.ofTuples 0) ∘ₗ g 0 :=
        Finsupp.lhom_ext' fun w => LinearMap.ext_ring (by
          simp only [LinearMap.comp_apply, lsingle_apply]
          rw [hD', hH0]
          rfl)
      have h' := congrArg (fun T => ((M : ℚ)⁻¹ • (opBlock T)ᵀ)) h
      simp only [opBlock_comp, hg 0 (Nat.zero_le _), Matrix.transpose_mul, Matrix.transpose_smul,
        Matrix.transpose_transpose, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hMq,
        one_smul] at h'
      simp only [Matrix.mul_smul, add_zero]
      exact h'.symm
    · simp only [upFam_self]
      rw [
        show K j = (M : ℚ)⁻¹ • (opBlock (D j))ᵀ from if_pos (by omega)]
      have h : N.tupleBdry (j + 1) ∘ₗ D (j + 1) + D j ∘ₗ N.tupleBdry j =
          (N.toTuples (j + 1) ∘ₗ N.ofTuples (j + 1)) ∘ₗ g (j + 1) :=
        Finsupp.lhom_ext' fun w => LinearMap.ext_ring (by
          simp only [LinearMap.add_apply, LinearMap.comp_apply, lsingle_apply]
          rw [hD']
          exact (map_add (N.toTuples (j + 1)) _ _).symm.trans
            (congrArg _ (hHs j (by omega) w)))
      have h' := congrArg (fun T => ((M : ℚ)⁻¹ • (opBlock T)ᵀ)) h
      simp only [opBlock_add, opBlock_comp, hg (j + 1) (by omega), Matrix.transpose_mul,
        Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_transpose, smul_add,
        Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hMq, one_smul] at h'
      simp only [Matrix.mul_smul, Matrix.smul_mul]
      exact h'.symm
  rw [hzero]
  rintro ⟨⟨k, hk⟩, v⟩ ⟨⟨l, hl⟩, w⟩ h
  rw [show ∀ F, assemble N m F ⟨⟨k, hk⟩, v⟩ ⟨⟨l, hl⟩, w⟩ = F k l v w from fun F => rfl] at h
  by_cases hkl : k = l
  · subst hkl
    by_cases hkm : k = m + 1
    · exact ⟨hkm, hkm⟩
    · simp [diagFam_self, hkm] at h
  · simp [diagFam_of_ne _ hkl] at h

end FarTopology.Rho.Duality

end
