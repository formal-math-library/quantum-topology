/-
Eigenbases of regular operators which commute with a complex structure.
-/
import Mathlib.Order.SuccPred.LinearLocallyFinite
import Mathlib.Data.Prod.Lex
import Canon.Lemmas.SpectralFlow.TrialSpaces

/-!
# Complex eigenbases of regular operators

A regular operator commutes with a complex structure, and its quadratic form is unbounded on both
sides.  Then its eigenvectors can be listed by the integers in the order of the eigenvalues, so that
they are orthonormal over the complex numbers and only zero is orthogonal to all of them.

## Main results

* `SpectralFlow.RegularOperator.exists_lt_eigenvalue`,
  `SpectralFlow.RegularOperator.exists_eigenvalue_lt`: eigenvalues beyond a value of the form.
* `SpectralFlow.RegularOperator.exists_complex_eigenbasis`: the list of eigenvectors.
-/

open Module Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T J : End ℝ S} {N : ℝ} {v : S}

namespace RegularOperator

/-- Only zero is orthogonal to all eigenvectors. -/
theorem eq_zero_of_forall_inner_eq_zero (hT : RegularOperator T)
    (hv : ∀ (μ : ℝ) (w : S), T w = μ • w → ⟪w, v⟫ = 0) : v = 0 := by
  by_contra h0
  have h1 : 0 < ‖v‖ := norm_pos_iff.2 h0
  obtain ⟨m, hm, -, h⟩ := hT.exists_lt_norm_sub_of_orthogonal 0 (‖T v‖ / ‖v‖)
  have h2 := h v ((Submodule.mem_orthogonal _ _).2 fun w hw => by
    have h3 : spectralSubspace (T.toPMap ⊤) (Set.Icc (0 - ‖T v‖ / ‖v‖) (0 + ‖T v‖ / ‖v‖)) ≤
        (Submodule.span ℝ {v})ᗮ := iSup₂_le fun μ _ w hw =>
      Submodule.mem_orthogonal_singleton_iff_inner_left.2
        (hv μ w (mem_eigenspace_toPMap_iff.1 hw))
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.1 (h3 hw))
  rw [zero_smul, sub_zero, ← le_div_iff₀ h1] at h2
  exact h2.not_gt hm

/-- The operator minus a number is regular. -/
theorem sub_smul_id (hT : RegularOperator T) (N : ℝ) :
    RegularOperator (T - N • LinearMap.id) where
  isSymmetric v w := by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right, hT.isSymmetric v w]
  exists_cauchySeq_subseq C u hu hTu := by
    refine hT.exists_cauchySeq_subseq (max C (C + |N| * C)) u (fun n => (hu n).trans
      (le_max_left _ _)) fun n => le_trans ?_ (le_max_right _ _)
    have h1 : T (u n) = (T - N • LinearMap.id : End ℝ S) (u n) + N • u n := by simp
    rw [h1]
    refine (norm_add_le _ _).trans (add_le_add (hTu n) ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hu n) (abs_nonneg N)
  exists_tendsto μ u hu h := hT.exists_tendsto (N + μ) u hu fun v => (h v).congr fun n => by
    simp [add_smul, sub_sub]

private theorem exists_eigenvalue_aux {s : Set ℝ}
    (h : 1 ≤ eigenCount ((T - N • LinearMap.id).toPMap ⊤) s) :
    ∃ μ, μ - N ∈ s ∧ ∃ w, w ≠ 0 ∧ T w = μ • w := by
  by_contra! hc
  have h1 : spectralSubspace ((T - N • LinearMap.id).toPMap ⊤) s = ⊥ := by
    refine eq_bot_iff.2 (iSup₂_le fun μ hμ w hw => ?_)
    have h2 := mem_eigenspace_toPMap_iff.1 hw
    by_contra h0
    refine hc (μ + N) (by rwa [add_sub_cancel_right]) w h0 ?_
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_iff_eq_add] at h2
    rw [h2, add_smul]
  rw [eigenCount, h1, finrank_bot] at h
  omega

/-- **Eigenvalues above a value** of the quadratic form. -/
theorem exists_lt_eigenvalue (hT : RegularOperator T) (hv : N * ‖v‖ ^ 2 < ⟪T v, v⟫) :
    ∃ μ, N < μ ∧ ∃ w, w ≠ 0 ∧ T w = μ • w := by
  set A := T - N • LinearMap.id with hA
  have h1 : 0 < ⟪A v, v⟫ := by
    rw [hA, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith
  have hv0 : v ≠ 0 := fun h => by simp [h] at h1
  set a := (‖A v‖ ^ 2 + 1) / ⟪A v, v⟫ with ha
  have ha0 : 0 < a := by positivity
  have h2 : ‖A v‖ ^ 2 < a * ⟪A v, v⟫ := by
    rw [ha, div_mul_cancel₀ _ h1.ne']
    linarith
  have h3 := (hT.sub_smul_id N).finrank_le_eigenCount_Ioc (X := Submodule.span ℝ {v}) ha0
    fun w hw hw0 => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
      have hc : 0 < c ^ 2 := by
        have : c ≠ 0 := fun h => hw0 (by rw [h, zero_smul])
        positivity
      rw [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left,
        real_inner_smul_right]
      nlinarith
  rw [finrank_span_singleton hv0] at h3
  obtain ⟨μ, hμ, h4⟩ := exists_eigenvalue_aux h3
  exact ⟨μ, sub_pos.1 hμ.1, h4⟩

/-- **Eigenvalues below a value** of the quadratic form. -/
theorem exists_eigenvalue_lt (hT : RegularOperator T) (hv : ⟪T v, v⟫ < N * ‖v‖ ^ 2) :
    ∃ μ, μ < N ∧ ∃ w, w ≠ 0 ∧ T w = μ • w := by
  set A := T - N • LinearMap.id with hA
  have h1 : ⟪A v, v⟫ < 0 := by
    rw [hA, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith
  have hv0 : v ≠ 0 := fun h => by simp [h] at h1
  set a := (‖A v‖ ^ 2 + 1) / -⟪A v, v⟫ with ha
  have h1' : 0 < -⟪A v, v⟫ := by linarith
  have ha0 : 0 < a := by positivity
  have h2 : ‖A v‖ ^ 2 < a * -⟪A v, v⟫ := by
    rw [ha, div_mul_cancel₀ _ h1'.ne']
    linarith
  have h3 := (hT.sub_smul_id N).finrank_le_eigenCount_Ico (X := Submodule.span ℝ {v}) ha0
    fun w hw hw0 => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
      have hc : 0 < c ^ 2 := by
        have : c ≠ 0 := fun h => hw0 (by rw [h, zero_smul])
        positivity
      rw [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left,
        real_inner_smul_right]
      nlinarith
  rw [finrank_span_singleton hv0] at h3
  obtain ⟨μ, hμ, h4⟩ := exists_eigenvalue_aux h3
  exact ⟨μ, sub_neg.1 hμ.2, h4⟩

end RegularOperator

/-- **Complex bases** of a finite-dimensional space with a complex structure. -/
theorem exists_complex_basis (hJ : ∀ v, J (J v) = -v) (hJJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫)
    (V : Submodule ℝ S) [FiniteDimensional ℝ V] :
    ∃ (n : ℕ) (b : Fin n → S), (∀ i, b i ∈ V) ∧ (∀ i j, ⟪b i, b j⟫ = if i = j then 1 else 0) ∧
      (∀ i j, ⟪J (b i), b j⟫ = 0) ∧ ∀ v ∈ V, (∀ i, ⟪b i, v⟫ = 0 ∧ ⟪J (b i), v⟫ = 0) → v = 0 := by
  set P : ℕ → Prop := fun n => ∃ b : Fin n → S, (∀ i, b i ∈ V) ∧
    (∀ i j, ⟪b i, b j⟫ = if i = j then 1 else 0) ∧ ∀ i j, ⟪J (b i), b j⟫ = 0 with hP
  have h0 : P 0 := ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have hle {n : ℕ} (hn : P n) : n ≤ finrank ℝ V := by
    obtain ⟨b, hb, h1, -⟩ := hn
    have h2 : LinearIndependent ℝ fun i => (⟨b i, hb i⟩ : V) :=
      (orthonormal_iff_ite.2 h1 : Orthonormal ℝ b).linearIndependent.of_comp V.subtype
    simpa using h2.fintype_card_le_finrank
  classical
  obtain ⟨b, hb, h1, h2⟩ : P (Nat.findGreatest P (finrank ℝ V)) :=
    Nat.findGreatest_spec (Nat.zero_le _) h0
  refine ⟨_, b, hb, h1, h2, fun v hv hbv => ?_⟩
  by_contra hv0
  set w := ‖v‖⁻¹ • v with hw
  have hw1 : ⟪w, w⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hw, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0), one_pow]
  have hJs (v w : S) : ⟪J v, w⟫ = -⟪v, J w⟫ := by
    rw [← hJJ (J v), hJ, inner_neg_left]
  have h3 : P (Nat.findGreatest P (finrank ℝ V) + 1) := by
    refine ⟨Fin.cons w b, Fin.cases (V.smul_mem _ hv) hb, fun i j => ?_, fun i j => ?_⟩
    · refine Fin.cases (Fin.cases ?_ (fun j => ?_) j) (fun i => Fin.cases ?_ (fun j => ?_) j) i
      · simpa using hw1
      · rw [if_neg (Fin.succ_ne_zero j).symm, Fin.cons_zero, Fin.cons_succ, hw,
          real_inner_smul_left, real_inner_comm, (hbv j).1, mul_zero]
      · rw [if_neg (Fin.succ_ne_zero i), Fin.cons_zero, Fin.cons_succ, hw,
          real_inner_smul_right, (hbv i).1, mul_zero]
      · rw [Fin.cons_succ, Fin.cons_succ, h1 i j]
        simp
    · refine Fin.cases (Fin.cases ?_ (fun j => ?_) j) (fun i => Fin.cases ?_ (fun j => ?_) j) i
      · have h4 := hJs w w
        rw [real_inner_comm w (J w)] at h4
        rw [Fin.cons_zero]
        linarith [real_inner_comm w (J w)]
      · rw [Fin.cons_zero, Fin.cons_succ, hJs, real_inner_comm, hw, real_inner_smul_right,
          (hbv j).2, mul_zero, neg_zero]
      · rw [Fin.cons_zero, Fin.cons_succ, hw, real_inner_smul_right, (hbv i).2, mul_zero]
      · exact h2 i j
  exact absurd (Nat.le_findGreatest (hle h3) h3) (by omega)

/-- **Complex eigenbases** in the order of the eigenvalues. -/
theorem RegularOperator.exists_complex_eigenbasis (hT : RegularOperator T)
    (hJ : ∀ v, J (J v) = -v) (hJJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) (hTJ : ∀ v, T (J v) = J (T v))
    (h₁ : ∀ N : ℝ, ∃ v, N * ‖v‖ ^ 2 < ⟪T v, v⟫) (h₂ : ∀ N : ℝ, ∃ v, ⟪T v, v⟫ < N * ‖v‖ ^ 2) :
    ∃ (φ : ℤ → S) (μ : ℤ → ℝ), Monotone μ ∧ Tendsto μ atTop atTop ∧ Tendsto μ atBot atBot ∧
      (∀ k, T (φ k) = μ k • φ k) ∧ (∀ j k, ⟪φ j, φ k⟫ = if j = k then 1 else 0) ∧
      (∀ j k, ⟪J (φ j), φ k⟫ = 0) ∧ ∀ v, (∀ k, ⟪φ k, v⟫ = 0 ∧ ⟪J (φ k), v⟫ = 0) → v = 0 := by
  classical
  have hK {μ : ℝ} {v : S} : v ∈ eigenspace (T.toPMap ⊤) μ ↔ T v = μ • v :=
    mem_eigenspace_toPMap_iff
  have hfin (μ : ℝ) : FiniteDimensional ℝ (eigenspace (T.toPMap ⊤) μ) := by
    have h := hT.finiteDimensional_spectralSubspace μ μ
    rwa [spectralSubspace_Icc_self] at h
  choose n b hb hbb hJb hbv using fun μ => exists_complex_basis hJ hJJ (eigenspace (T.toPMap ⊤) μ)
  set φ : (Σ μ, Fin (n μ)) → S := fun p => b p.1 p.2
  have hφ (p : Σ μ, Fin (n μ)) : T (φ p) = p.1 • φ p := hK.1 (hb _ _)
  have hJφ (p : Σ μ, Fin (n μ)) : T (J (φ p)) = p.1 • J (φ p) := by rw [hTJ, hφ, map_smul]
  have horth {μ ν : ℝ} {v w : S} (hv : T v = μ • v) (hw : T w = ν • w) (h : μ ≠ ν) :
      ⟪v, w⟫ = 0 := by
    have h1 := hT.isSymmetric v w
    rw [hv, hw, real_inner_smul_left, real_inner_smul_right, ← sub_eq_zero, ← sub_mul,
      mul_eq_zero] at h1
    exact h1.resolve_left (sub_ne_zero.2 h)
  have hon (p q : Σ μ, Fin (n μ)) : ⟪φ p, φ q⟫ = if p = q then 1 else 0 := by
    obtain ⟨x, i⟩ := p
    obtain ⟨y, j⟩ := q
    rcases eq_or_ne x y with rfl | h
    · exact (hbb x i j).trans (by simp)
    · rw [horth (hφ _) (hφ _) h, if_neg fun h' => h (congrArg Sigma.fst h')]
  let : LinearOrder (Σ μ, Fin (n μ)) := LinearOrder.lift'
    (fun p => toLex (p.1, (p.2 : ℕ)) : (Σ μ, Fin (n μ)) → ℝ ×ₗ ℕ) fun p q h => by
      obtain ⟨x, i⟩ := p
      obtain ⟨y, j⟩ := q
      obtain ⟨rfl, h⟩ := Prod.mk.inj (toLex.injective h)
      exact congrArg (Sigma.mk x) (Fin.ext h)
  have hle {p q : Σ μ, Fin (n μ)} (h : p ≤ q) : p.1 ≤ q.1 :=
    (Prod.Lex.toLex_le_toLex.1 h).elim le_of_lt fun h => h.1.le
  have hlt {p q : Σ μ, Fin (n μ)} (h : p.1 < q.1) : p < q := Prod.Lex.toLex_lt_toLex.2 (.inl h)
  have hn {μ : ℝ} {w : S} (hw : w ≠ 0) (h : T w = μ • w) : 0 < n μ := by
    refine Nat.pos_of_ne_zero fun h0 => hw (hbv μ w (hK.2 h) fun i => ?_)
    exact absurd i.2 (by omega)
  have h3 (N : ℝ) : ∃ p : Σ μ, Fin (n μ), N < p.1 := by
    obtain ⟨v, hv⟩ := h₁ N
    obtain ⟨μ, hμ, w, hw, h⟩ := hT.exists_lt_eigenvalue hv
    exact ⟨⟨μ, 0, hn hw h⟩, hμ⟩
  have h4 (N : ℝ) : ∃ p : Σ μ, Fin (n μ), p.1 < N := by
    obtain ⟨v, hv⟩ := h₂ N
    obtain ⟨μ, hμ, w, hw, h⟩ := hT.exists_eigenvalue_lt hv
    exact ⟨⟨μ, 0, hn hw h⟩, hμ⟩
  let : LocallyFiniteOrder (Σ μ, Fin (n μ)) := .ofFiniteIcc fun p q => by
    have := hT.finiteDimensional_spectralSubspace p.1 q.1
    have h5 (r : Set.Icc p q) : φ r ∈ spectralSubspace (T.toPMap ⊤) (Set.Icc p.1 q.1) :=
      eigenspace_le_spectralSubspace _ (Set.mem_Icc.2 ⟨hle r.2.1, hle r.2.2⟩) (hb _ _)
    have h6 : LinearIndependent ℝ fun r : Set.Icc p q =>
        (⟨φ r, h5 r⟩ : spectralSubspace (T.toPMap ⊤) (Set.Icc p.1 q.1)) :=
      ((orthonormal_iff_ite.2 hon).linearIndependent.comp _ Subtype.val_injective).of_comp
        (Submodule.subtype _)
    exact Set.finite_coe_iff.1 h6.finite
  let := LinearLocallyFiniteOrder.succOrder (Σ μ, Fin (n μ))
  let := LinearLocallyFiniteOrder.predOrder (Σ μ, Fin (n μ))
  have : NoMaxOrder (Σ μ, Fin (n μ)) := ⟨fun p => (h3 p.1).imp fun _ => hlt⟩
  have : NoMinOrder (Σ μ, Fin (n μ)) := ⟨fun p => (h4 p.1).imp fun _ => hlt⟩
  have : Nonempty (Σ μ, Fin (n μ)) := ⟨(h3 0).choose⟩
  set e : (Σ μ, Fin (n μ)) ≃o ℤ := orderIsoIntOfLinearSuccPredArch
  have hm : Monotone fun k => (e.symm k).1 := fun j k h => hle (e.symm.monotone h)
  refine ⟨fun k => φ (e.symm k), fun k => (e.symm k).1, hm, ?_, ?_, fun k => hφ _, fun j k => ?_,
    fun j k => ?_, fun v hv => hT.eq_zero_of_forall_inner_eq_zero fun μ w hw => ?_⟩
  · refine tendsto_atTop_atTop_of_monotone hm fun N => (h3 N).elim fun p hp => ⟨e p, ?_⟩
    rw [e.symm_apply_apply]
    exact hp.le
  · refine tendsto_atBot_atBot_of_monotone hm fun N => (h4 N).elim fun p hp => ⟨e p, ?_⟩
    rw [e.symm_apply_apply]
    exact hp.le
  · rw [hon]
    simp only [e.symm.injective.eq_iff]
  · show ⟪J (φ (e.symm j)), φ (e.symm k)⟫ = 0
    rcases eq_or_ne (e.symm j).1 (e.symm k).1 with h | h
    · generalize e.symm j = p at h
      generalize e.symm k = q at h
      obtain ⟨x, i⟩ := p
      obtain ⟨y, j⟩ := q
      obtain rfl : x = y := h
      exact hJb x i j
    · exact horth (hJφ _) (hφ _) h
  · obtain ⟨p, hp, q, hq, rfl⟩ := (eigenspace (T.toPMap ⊤) μ).exists_add_mem_mem_orthogonal v
    have hv' (i : Fin (n μ)) := hv (e ⟨μ, i⟩)
    simp only [e.symm_apply_apply, inner_add_right] at hv'
    have h7 : p = 0 := hbv μ p hp fun i => by
      have h8 := hv' i
      rwa [Submodule.inner_right_of_mem_orthogonal (hb μ i) hq, add_zero,
        Submodule.inner_right_of_mem_orthogonal (hK.2 (hJφ ⟨μ, i⟩)) hq, add_zero] at h8
    rw [h7, zero_add]
    exact Submodule.inner_right_of_mem_orthogonal (hK.2 hw) hq

end SpectralFlow
