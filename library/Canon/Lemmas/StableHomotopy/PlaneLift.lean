import Canon.Lemmas.StableHomotopy.PlaneTurn
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Lifts of plane rotations in a compact matrix group

For a faithful orthogonal representation of a compact group over `O(l)` with image containing
`SO(l)`, each generator of a plane rotation lifts to a unique generator of a one-parameter subgroup
perpendicular to those of the kernel. Conjugation carries these lifts to one another, so they
centralise the kernel and everything that fixes their plane rotations.
-/

noncomputable section

namespace SymmetryType.PlaneLift

open Filter Topology
open scoped Matrix Matrix.Norms.Operator

variable {G : Type*} [Group G] {N l : ℕ} (φ : G →* Matrix.orthogonalGroup (Fin N) ℝ)
    (ρ : G →* Matrix.orthogonalGroup (Fin l) ℝ)

/-- A pair of matrices generating a one-parameter subgroup of the graph of the homomorphisms. -/
def IsGenerator (X : Matrix (Fin N) (Fin N) ℝ) (J : Matrix (Fin l) (Fin l) ℝ) : Prop :=
  ∀ t : ℝ, ∃ g, (φ g).1 = NormedSpace.exp (t • X) ∧ (ρ g).1 = NormedSpace.exp (t • J)

/-- A generator perpendicular to the generators of the kernel. -/
def IsPerpGenerator (X : Matrix (Fin N) (Fin N) ℝ) (J : Matrix (Fin l) (Fin l) ℝ) : Prop :=
  IsGenerator φ ρ X J ∧ ∀ Z, IsGenerator φ ρ Z 0 → (Xᵀ * Z).trace = 0

variable {φ ρ}

theorem IsGenerator.smul {X : Matrix (Fin N) (Fin N) ℝ} {J : Matrix (Fin l) (Fin l) ℝ}
    (h : IsGenerator φ ρ X J) (c : ℝ) : IsGenerator φ ρ (c • X) (c • J) := fun t => by
  simpa only [smul_smul] using h (t * c)

theorem isGenerator_zero : IsGenerator φ ρ 0 0 := fun t => ⟨1, by simp, by simp⟩

theorem coe_inv_orthogonal {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ) : (A⁻¹).1 = A.1ᵀ :=
  rfl

theorem transpose_mul_self_orthogonal {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    A.1ᵀ * A.1 = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 A.2

theorem mul_transpose_self_orthogonal {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    A.1 * A.1ᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 A.2

theorem eq_zero_of_trace_transpose_mul_self {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (h : (Xᵀ * X).trace = 0) : X = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply] at h
  ext a b
  have hb := (Finset.sum_eq_zero_iff_of_nonneg
    fun c _ => Finset.sum_nonneg fun d _ => mul_self_nonneg (X d c)).1 h b (Finset.mem_univ b)
  exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
    fun d _ => mul_self_nonneg (X d b)).1 hb a (Finset.mem_univ a))

theorem exp_conj_orthogonal {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    NormedSpace.exp (A.1 * X * A.1ᵀ) = A.1 * NormedSpace.exp X * A.1ᵀ :=
  Matrix.exp_units_conj ⟨A.1, A.1ᵀ, mul_transpose_self_orthogonal A,
    transpose_mul_self_orthogonal A⟩ X

theorem IsGenerator.conj {X : Matrix (Fin N) (Fin N) ℝ} {J : Matrix (Fin l) (Fin l) ℝ}
    (h : IsGenerator φ ρ X J) (g : G) :
    IsGenerator φ ρ ((φ g).1 * X * (φ g).1ᵀ) ((ρ g).1 * J * (ρ g).1ᵀ) := fun t => by
  obtain ⟨a, ha, hb⟩ := h t
  refine ⟨g * a * g⁻¹, ?_, ?_⟩
  · rw [map_mul, map_mul, map_inv, Submonoid.coe_mul, Submonoid.coe_mul, coe_inv_orthogonal, ha,
      ← exp_conj_orthogonal, mul_smul_comm, smul_mul_assoc]
  · rw [map_mul, map_mul, map_inv, Submonoid.coe_mul, Submonoid.coe_mul, coe_inv_orthogonal, hb,
      ← exp_conj_orthogonal, mul_smul_comm, smul_mul_assoc]

theorem IsPerpGenerator.conj {X : Matrix (Fin N) (Fin N) ℝ} {J : Matrix (Fin l) (Fin l) ℝ}
    (h : IsPerpGenerator φ ρ X J) (g : G) :
    IsPerpGenerator φ ρ ((φ g).1 * X * (φ g).1ᵀ) ((ρ g).1 * J * (ρ g).1ᵀ) := by
  refine ⟨h.1.conj g, fun Z hZ => ?_⟩
  have hZ' := hZ.conj g⁻¹
  simp only [map_inv, coe_inv_orthogonal, Matrix.transpose_transpose, mul_zero, zero_mul] at hZ'
  refine Eq.trans ?_ (h.2 _ hZ')
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, mul_assoc,
    Matrix.trace_mul_comm]
  simp only [mul_assoc]

theorem IsPerpGenerator.neg {X : Matrix (Fin N) (Fin N) ℝ} {J : Matrix (Fin l) (Fin l) ℝ}
    (h : IsPerpGenerator φ ρ X J) : IsPerpGenerator φ ρ (-X) (-J) :=
  ⟨by simpa using h.1.smul (-1), fun Z hZ => by simp [h.2 Z hZ]⟩

variable [TopologicalSpace G] [CompactSpace G]

theorem isClosed_range_pair (hφ : Continuous φ) (hρ : Continuous ρ) :
    IsClosed (Set.range fun g => ((φ g).1, (ρ g).1)) :=
  (isCompact_range ((continuous_subtype_val.comp hφ).prodMk
    (continuous_subtype_val.comp hρ))).isClosed

/-- Rescaled approach to the unit within the group gives generators. -/
theorem isGenerator_of_tendsto (hφ : Continuous φ) (hρ : Continuous ρ) {g : ℕ → G} {c : ℕ → ℝ}
    (hc : Tendsto c atTop atTop) {X : Matrix (Fin N) (Fin N) ℝ} {J : Matrix (Fin l) (Fin l) ℝ}
    (hX : Tendsto (fun n => c n • ((φ (g n)).1 - 1)) atTop (𝓝 X))
    (hJ : Tendsto (fun n => c n • ((ρ (g n)).1 - 1)) atTop (𝓝 J)) : IsGenerator φ ρ X J := by
  have pos : ∀ t : ℝ, 0 < t →
      ∃ a, (φ a).1 = NormedSpace.exp (t • X) ∧ (ρ a).1 = NormedSpace.exp (t • J) := by
    intro t ht
    let m : ℕ → ℕ := fun n => ⌊t * c n⌋₊
    have hm : Tendsto m atTop atTop :=
      tendsto_nat_floor_atTop.comp (Tendsto.const_mul_atTop ht hc)
    have hr : Tendsto (fun n => (m n : ℝ) / c n) atTop (𝓝 t) :=
      (tendsto_nat_floor_mul_div_atTop ht.le).comp hc
    have hs : ∀ {k : ℕ} {u : ℕ → Matrix (Fin k) (Fin k) ℝ} {Y : Matrix (Fin k) (Fin k) ℝ},
        Tendsto (fun n => c n • (u n - 1)) atTop (𝓝 Y) →
        Tendsto (fun n => u n ^ m n) atTop (𝓝 (NormedSpace.exp (t • Y))) := by
      intro k u Y hY
      refine tendsto_pow_exp norm_one_le hm ((hr.smul hY).congr' ?_)
      filter_upwards [hc.eventually (eventually_gt_atTop 0)] with n hn
      rw [smul_smul, div_mul_cancel₀ _ hn.ne']
    have hlim : Tendsto (fun n => ((φ (g n ^ m n)).1, (ρ (g n ^ m n)).1)) atTop
        (𝓝 (NormedSpace.exp (t • X), NormedSpace.exp (t • J))) := by
      simp only [map_pow, SubmonoidClass.coe_pow]
      exact (hs hX).prodMk_nhds (hs hJ)
    obtain ⟨a, ha⟩ := (isClosed_range_pair hφ hρ).mem_of_tendsto hlim
      (Eventually.of_forall fun n => ⟨g n ^ m n, rfl⟩)
    exact ⟨a, congrArg Prod.fst ha, congrArg Prod.snd ha⟩
  intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · obtain ⟨a, ha, hb⟩ := pos (-t) (neg_pos.2 ht)
    have key : ∀ {k : ℕ} (A : Matrix.orthogonalGroup (Fin k) ℝ) (Y : Matrix (Fin k) (Fin k) ℝ),
        A.1 = NormedSpace.exp (-t • Y) → (A⁻¹).1 = NormedSpace.exp (t • Y) := by
      intro k A Y hA
      have hY : A.1 * NormedSpace.exp (t • Y) = 1 := by
        rw [hA, ← Matrix.exp_add_of_commute _ _
          ((Commute.refl Y).smul_left (-t) |>.smul_right t)]
        simp
      rw [coe_inv_orthogonal]
      exact left_inv_eq_right_inv (transpose_mul_self_orthogonal A) hY
    exact ⟨a⁻¹, by rw [map_inv]; exact key _ _ ha, by rw [map_inv]; exact key _ _ hb⟩
  · exact ⟨1, by simp, by simp⟩
  · exact pos t ht

theorem IsGenerator.add (hφ : Continuous φ) (hρ : Continuous ρ) {X Y : Matrix (Fin N) (Fin N) ℝ}
    {J K : Matrix (Fin l) (Fin l) ℝ} (hX : IsGenerator φ ρ X J) (hY : IsGenerator φ ρ Y K) :
    IsGenerator φ ρ (X + Y) (J + K) := by
  choose a ha hb using fun n : ℕ => hX (n : ℝ)⁻¹
  choose b ha' hb' using fun n : ℕ => hY (n : ℝ)⁻¹
  have key : ∀ {k : ℕ} (U V : Matrix (Fin k) (Fin k) ℝ), Tendsto (fun n : ℕ => (n : ℝ) •
      (NormedSpace.exp ((n : ℝ)⁻¹ • U) * NormedSpace.exp ((n : ℝ)⁻¹ • V) - 1)) atTop
      (𝓝 (U + V)) := by
    intro k U V
    have hd : ∀ W : Matrix (Fin k) (Fin k) ℝ, Tendsto (fun n : ℕ =>
        (n : ℝ) • (NormedSpace.exp ((n : ℝ)⁻¹ • W) - 1)) atTop (𝓝 W) := fun W => by
      have := tendsto_smul_sub_of_hasDerivAt (hasDerivAt_exp_smul_const (𝕂 := ℝ) W (0 : ℝ))
        (tendsto_natCast_atTop_atTop (R := ℝ))
      simp only [zero_smul, NormedSpace.exp_zero, one_mul] at this
      exact this
    have h1 : Tendsto (fun n : ℕ => NormedSpace.exp ((n : ℝ)⁻¹ • V)) atTop (𝓝 1) := by
      have := ((hasDerivAt_exp_smul_const (𝕂 := ℝ) V (0 : ℝ)).continuousAt.tendsto).comp
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
      simp only [zero_smul, NormedSpace.exp_zero] at this
      exact this
    have := ((hd U).mul h1).add (hd V)
    rw [mul_one] at this
    refine this.congr fun n => ?_
    rw [smul_mul_assoc, ← smul_add, sub_mul, one_mul, sub_add_sub_cancel]
  exact isGenerator_of_tendsto hφ hρ (g := fun n => a n * b n) tendsto_natCast_atTop_atTop
    ((key X Y).congr fun n => by simp [ha, ha']) ((key J K).congr fun n => by simp [hb, hb'])

theorem IsPerpGenerator.eq (hφ : Continuous φ) (hρ : Continuous ρ)
    {X Y : Matrix (Fin N) (Fin N) ℝ} {J : Matrix (Fin l) (Fin l) ℝ}
    (hX : IsPerpGenerator φ ρ X J) (hY : IsPerpGenerator φ ρ Y J) : X = Y := by
  have hk : IsGenerator φ ρ (X - Y) 0 := by
    simpa [sub_eq_add_neg] using hX.1.add hφ hρ hY.neg.1
  have h0 : ((X - Y)ᵀ * (X - Y)).trace = 0 := by
    rw [Matrix.transpose_sub, sub_mul, Matrix.trace_sub, hX.2 _ hk, hY.2 _ hk, sub_zero]
  refine sub_eq_zero.1 ?_
  exact eq_zero_of_trace_transpose_mul_self h0

/-- Every generator can be made perpendicular to the kernel. -/
theorem IsGenerator.exists_perp (hφ : Continuous φ) (hρ : Continuous ρ)
    {X : Matrix (Fin N) (Fin N) ℝ} {J : Matrix (Fin l) (Fin l) ℝ} (hX : IsGenerator φ ρ X J) :
    ∃ Y, IsPerpGenerator φ ρ Y J := by
  let k : Submodule ℝ (Matrix (Fin N) (Fin N) ℝ) :=
    { carrier := {Z | IsGenerator φ ρ Z 0}
      add_mem' := fun {a b} ha hb => by simpa using ha.add hφ hρ hb
      zero_mem' := isGenerator_zero
      smul_mem' := fun c a ha => by simpa using ha.smul c }
  let B : k →ₗ[ℝ] Module.Dual ℝ k := LinearMap.mk₂ ℝ (fun Z W => (Z.1ᵀ * W.1).trace)
    (fun a b c => by simp [add_mul]) (fun r a c => by simp)
    (fun a b c => by simp [mul_add]) (fun r a c => by simp)
  have hB : Function.Injective B := by
    refine (injective_iff_map_eq_zero B).2 fun Z hZ => Subtype.ext ?_
    exact eq_zero_of_trace_transpose_mul_self (LinearMap.congr_fun hZ Z)
  obtain ⟨Z, hZ⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 hB
      { toFun := fun W => (Xᵀ * W.1).trace
        map_add' := fun a b => by simp [mul_add]
        map_smul' := fun r a => by simp }
  have hneg : IsGenerator φ ρ (-Z.1) 0 := by
    simpa using IsGenerator.smul (Z.2 : IsGenerator φ ρ Z.1 0) (-1)
  refine ⟨X - Z.1, by simpa [sub_eq_add_neg] using hX.add hφ hρ hneg, fun W hW => ?_⟩
  have h : (Z.1ᵀ * W).trace = (Xᵀ * W).trace := LinearMap.congr_fun hZ ⟨W, hW⟩
  rw [Matrix.transpose_sub, sub_mul, Matrix.trace_sub, h, sub_self]

/-- The minimal distance to the unit of lifts of a sequence tending to the unit tends to zero. -/
theorem exists_lifts_tendsto (hφ : Continuous φ) (hρ : Continuous ρ) {A : ℕ → Matrix.orthogonalGroup (Fin l) ℝ}
    (hA : Tendsto (fun n => (A n).1) atTop (𝓝 1)) (hlift : ∀ n, ∃ g, ρ g = A n) :
    ∃ g : ℕ → G, (∀ n, ρ (g n) = A n) ∧
      (∀ n a, ρ a = A n → ‖(φ (g n)).1 - 1‖ ≤ ‖(φ a).1 - 1‖) ∧
      Tendsto (fun n => ‖(φ (g n)).1 - 1‖) atTop (𝓝 0) := by
  have hmin : ∀ n, ∃ g, ρ g = A n ∧ ∀ a, ρ a = A n → ‖(φ g).1 - 1‖ ≤ ‖(φ a).1 - 1‖ := fun n => by
    obtain ⟨g, hg, hg'⟩ := (isClosed_eq hρ continuous_const).isCompact.exists_isMinOn
      (s := {g | ρ g = A n}) (hlift n)
      ((continuous_subtype_val.comp hφ).sub continuous_const).norm.continuousOn
    exact ⟨g, hg, fun a ha => hg' ha⟩
  choose g hg hle using hmin
  refine ⟨g, hg, hle, tendsto_of_subseq_tendsto fun ns hns => ?_⟩
  have : ∀ k : ℕ, FirstCountableTopology (Matrix (Fin k) (Fin k) ℝ) := fun k =>
    inferInstanceAs (FirstCountableTopology (Fin k → Fin k → ℝ))
  obtain ⟨p, ⟨k, rfl⟩, ms, hms, hlim⟩ := (isCompact_range
    ((continuous_subtype_val.comp hφ).prodMk (continuous_subtype_val.comp hρ))).tendsto_subseq
    (x := fun n => ((φ (g (ns n))).1, (ρ (g (ns n))).1)) fun n => ⟨g (ns n), rfl⟩
  have hk : ρ k = 1 := Subtype.ext (tendsto_nhds_unique hlim.snd_nhds
    ((hA.comp (hns.comp hms.tendsto_atTop)).congr fun n => by simp [hg]))
  refine ⟨ms, squeeze_zero (fun _ => norm_nonneg _)
    (fun n => hle _ (k⁻¹ * g (ns (ms n))) (by simp [hg, hk])) ?_⟩
  have h1 := (((tendsto_const_nhds (x := (φ k).1ᵀ)).mul hlim.fst_nhds).sub
    (tendsto_const_nhds (x := (1 : Matrix (Fin N) (Fin N) ℝ)))).norm
  simp only [Function.comp_apply, transpose_mul_self_orthogonal, sub_self, norm_zero] at h1
  exact h1.congr fun n => by
    rw [map_mul, map_inv, Submonoid.coe_mul, coe_inv_orthogonal]

/-- The generators of plane rotations lift. -/
theorem exists_isGenerator (hφ : Continuous φ) (hρ : Continuous ρ)
    (hsurj : ∀ A : Matrix.orthogonalGroup (Fin l) ℝ, A.1.det = 1 → ∃ g, ρ g = A) {i j : Fin l} (hij : i ≠ j) :
    ∃ X, IsGenerator φ ρ X (planeGenerator i j) := by
  let θ : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ)⁻¹
  have hθ : Tendsto θ atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  let A : ℕ → Matrix.orthogonalGroup (Fin l) ℝ := fun n => ⟨planeTurn i j (θ n), planeTurn_mem hij _⟩
  have hA : Tendsto (fun n => (A n).1) atTop (𝓝 1) := by
    have hc : Continuous (planeTurn i j) := by unfold planeTurn; fun_prop
    have := (hc.tendsto 0).comp hθ
    rw [planeTurn_zero] at this
    exact this
  obtain ⟨g, hg, hle, hlim⟩ :=
    exists_lifts_tendsto hφ hρ hA fun n => hsurj (A n) (det_planeTurn hij _)
  let δ : ℕ → ℝ := fun n => max ‖(φ (g n)).1 - 1‖ ‖(A n).1 - 1‖
  have hδ0 : ∀ n, 0 < δ n := fun n => lt_max_of_lt_right <| norm_pos_iff.2 fun h => by
    have h' := congrFun (congrFun h j) i
    have hs : Real.sin (θ n) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (lt_of_le_of_lt (inv_le_one_of_one_le₀ (by exact_mod_cast n.succ_pos))
        (by linarith [Real.pi_gt_three]))).ne'
    simp [A, planeTurn, planeGenerator, Matrix.vecMulVec_apply, hij, hij.symm] at h'
    exact hs h'
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using hlim.max (tendsto_iff_norm_sub_tendsto_zero.1 hA)
  have hc : Tendsto (fun n => (δ n)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hδ, Eventually.of_forall hδ0⟩)
  obtain ⟨p, -, ns, hns, hp⟩ := (isCompact_closedBall
    (0 : Matrix (Fin N) (Fin N) ℝ × Matrix (Fin l) (Fin l) ℝ) 1).tendsto_subseq
    (x := fun n => ((δ n)⁻¹ • ((φ (g n)).1 - 1), (δ n)⁻¹ • ((A n).1 - 1))) fun n => by
      rw [mem_closedBall_zero_iff, Prod.norm_mk, norm_smul, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 (hδ0 n).le), ← mul_max_of_nonneg _ _
          (inv_nonneg.2 (hδ0 n).le)]
      exact (inv_mul_cancel₀ (hδ0 n).ne').le
  obtain ⟨V, W⟩ := p
  have hc' := hc.comp hns.tendsto_atTop
  have hV := hp.fst_nhds
  have hW := hp.snd_nhds
  have hgen : IsGenerator φ ρ V W := isGenerator_of_tendsto hφ hρ hc' hV
    (hW.congr fun n => by simp [hg, Function.comp_apply])
  have hW' : W = W j i • planeGenerator i j := by
    have hb : Tendsto (fun n => ((δ (ns n))⁻¹ • ((A (ns n)).1 - 1)) j i) atTop (𝓝 (W j i)) :=
      ((continuous_apply_apply j i).tendsto W).comp hW
    have hcos : Tendsto (fun n => -(Real.sin (θ (ns n)) / (1 + Real.cos (θ (ns n))))) atTop
        (𝓝 0) := by
      have h := ((((Real.continuous_sin.tendsto 0).comp (hθ.comp hns.tendsto_atTop)).div
        (tendsto_const_nhds.add ((Real.continuous_cos.tendsto 0).comp (hθ.comp hns.tendsto_atTop)))
        (by norm_num : (1 : ℝ) + Real.cos 0 ≠ 0))).neg
      simpa [Function.comp_def] using h
    refine tendsto_nhds_unique hW ?_
    have := ((hcos.mul hb).smul_const (Matrix.vecMulVec (basisVector i) (basisVector i) +
      Matrix.vecMulVec (basisVector j) (basisVector j))).add (hb.smul_const (planeGenerator i j))
    rw [zero_mul, zero_smul, zero_add] at this
    refine this.congr fun n => ?_
    have hcs : (0 : ℝ) < 1 + Real.cos (θ (ns n)) := by
      have : 0 < Real.cos (θ (ns n)) := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [Real.pi_pos, (inv_pos.2 (by positivity) : 0 < θ (ns n))],
          lt_of_le_of_lt (inv_le_one_of_one_le₀ (by exact_mod_cast (ns n).succ_pos))
            (by linarith [Real.pi_gt_three])⟩
      linarith
    have hji : ((δ (ns n))⁻¹ • ((A (ns n)).1 - 1)) j i = (δ (ns n))⁻¹ * Real.sin (θ (ns n)) := by
      simp [A, planeTurn, planeGenerator, Matrix.vecMulVec_apply, hij, hij.symm]
    rw [hji]
    simp only [Function.comp_apply, A, planeTurn, add_sub_cancel_left, add_assoc,
      add_sub_cancel_left, smul_add, smul_smul]
    have ha : -(Real.sin (θ (ns n)) / (1 + Real.cos (θ (ns n)))) *
        ((δ (ns n))⁻¹ * Real.sin (θ (ns n))) =
          (δ (ns n))⁻¹ * (Real.cos (θ (ns n)) - 1) := by
      rw [neg_mul, div_mul_eq_mul_div, neg_eq_iff_eq_neg, div_eq_iff hcs.ne']
      linear_combination (δ (ns n))⁻¹ * Real.sin_sq_add_cos_sq (θ (ns n))
    simp only [ha]
  by_cases hzero : W j i = 0
  · exfalso
    rw [hzero, zero_smul] at hW'
    subst hW'
    choose b hb hb' using fun n => hgen (-δ (ns n))
    have hb1 : ∀ n, ρ (b n) = 1 := fun n => Subtype.ext (by simp [hb'])
    have hd := tendsto_smul_sub_of_hasDerivAt
      (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-V) (0 : ℝ)) hc'
    simp only [Function.comp_apply, inv_inv, zero_smul, NormedSpace.exp_zero, one_mul] at hd
    have hone : Tendsto (fun n => (φ (b n)).1) atTop (𝓝 1) := by
      have := ((hasDerivAt_exp_smul_const (𝕂 := ℝ) (-V) (0 : ℝ)).continuousAt.tendsto).comp
        (hδ.comp hns.tendsto_atTop)
      simp only [zero_smul, NormedSpace.exp_zero] at this
      refine this.congr fun n => ?_
      simp only [Function.comp_apply, hb, neg_smul, smul_neg]
      rfl
    have h0 : Tendsto (fun n => (δ (ns n))⁻¹ • ((φ (g (ns n) * b n)).1 - 1)) atTop (𝓝 0) := by
      have hd' : Tendsto (fun n => (δ (ns n))⁻¹ • ((φ (b n)).1 - 1)) atTop (𝓝 (-V)) := by
        refine hd.congr fun n => ?_
        rw [hb, neg_smul, smul_neg]
        rfl
      have := (hV.mul hone).add hd'
      rw [mul_one, add_neg_cancel] at this
      refine this.congr fun n => ?_
      simp only [Function.comp_apply]
      rw [smul_mul_assoc, ← smul_add, sub_mul, one_mul, sub_add_sub_cancel, map_mul,
        Submonoid.coe_mul]
    have hmax : Tendsto (fun n => (δ (ns n))⁻¹ * δ (ns n)) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => mul_nonneg (inv_nonneg.2 (hδ0 _).le) (hδ0 _).le)
        (fun n => ?_) (by simpa using h0.norm.max hW.norm)
      rw [norm_smul, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 (hδ0 _).le), ← mul_max_of_nonneg _ _
          (inv_nonneg.2 (hδ0 _).le)]
      exact mul_le_mul_of_nonneg_left
        (max_le_max ((hle _ (g (ns n) * b n) (by simp [hg, hb1])).trans_eq
          (by rw [map_mul, Submonoid.coe_mul])) le_rfl) (inv_nonneg.2 (hδ0 _).le)
    exact one_ne_zero (tendsto_nhds_unique
      (tendsto_const_nhds.congr fun n => (inv_mul_cancel₀ (hδ0 _).ne').symm) hmax)
  · refine ⟨(W j i)⁻¹ • V, ?_⟩
    have hj : (W j i)⁻¹ • W = planeGenerator i j :=
      (congrArg _ hW').trans (inv_smul_smul₀ hzero _)
    exact hj ▸ hgen.smul (W j i)⁻¹

/-- Lifts of all plane rotations, moved to one another by conjugation. -/
theorem exists_planeLifts [T2Space G] (hφ : Continuous φ) (hρ : Continuous ρ)
    (hφi : Function.Injective φ)
    (hsurj : ∀ A : Matrix.orthogonalGroup (Fin l) ℝ, A.1.det = 1 → ∃ g, ρ g = A) :
    ∃ F : Fin l → Fin l → ℝ → G,
      (∀ i j, Continuous (F i j)) ∧
      (∀ i j θ, i ≠ j → (ρ (F i j θ)).1 = planeTurn i j θ) ∧
      (∀ i j θ, F j i θ = (F i j θ)⁻¹) ∧
      ∀ g i j k m θ, (ρ g).1 * planeGenerator i j * (ρ g).1ᵀ = planeGenerator k m →
        g * F i j θ * g⁻¹ = F k m θ := by
  have hex : ∀ i j : Fin l, ∃ X, IsPerpGenerator φ ρ X (planeGenerator i j) := fun i j => by
    by_cases hij : i = j
    · subst hij
      exact ⟨0, by simpa [planeGenerator] using isGenerator_zero, fun Z _ => by simp⟩
    · obtain ⟨X, hX⟩ := exists_isGenerator hφ hρ hsurj hij
      exact hX.exists_perp hφ hρ
  choose X hX using hex
  choose F hF hF' using fun i j θ => (hX i j).1 θ
  have hc : ∀ i j, Continuous (F i j) := fun i j => by
    refine (hφ.isClosedEmbedding hφi).isEmbedding.continuous_iff.2
      (continuous_induced_rng.2 ?_)
    show Continuous fun θ => (φ (F i j θ)).1
    simp only [hF]
    exact continuous_iff_continuousAt.2 fun θ =>
      (hasDerivAt_exp_smul_const (𝕂 := ℝ) (X i j) θ).continuousAt
  refine ⟨F, hc, fun i j θ hij => (hF' i j θ).trans (exp_smul_planeGenerator hij θ),
    fun i j θ => ?_, fun g i j k m θ h => hφi (Subtype.ext ?_)⟩
  · have e : X j i = -X i j := (hX j i).eq hφ hρ (planeGenerator_swap i j ▸ (hX i j).neg)
    refine eq_inv_of_mul_eq_one_left (hφi (Subtype.ext ?_))
    rw [map_mul, Submonoid.coe_mul, hF, hF, e, map_one, Submonoid.coe_one,
      ← Matrix.exp_add_of_commute _ _
        (((Commute.refl (X i j)).neg_left.smul_left θ).smul_right θ)]
    simp
  · have e : X k m = (φ g).1 * X i j * (φ g).1ᵀ := (hX k m).eq hφ hρ (h ▸ (hX i j).conj g)
    rw [map_mul, map_mul, map_inv, Submonoid.coe_mul, Submonoid.coe_mul, coe_inv_orthogonal, hF,
      hF, e, ← exp_conj_orthogonal, mul_smul_comm, smul_mul_assoc]

end SymmetryType.PlaneLift

end
