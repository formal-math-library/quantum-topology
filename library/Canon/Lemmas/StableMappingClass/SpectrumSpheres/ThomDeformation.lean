import Canon.Lemmas.StableMappingClass.SpectrumSpheres.ThomCell
import Mathlib.Topology.Homotopy.Equiv

/-!
# The Thom space over lines without the centre of its cell

Shrinking the last coordinate of the line and stretching the orthogonal vector deforms the model
over the lines of `ℂ^{k+1}`, its cell centre removed, onto the model over the lines of `ℂ^k`.

## Main results

* `StableMappingClass.nonempty_homotopyEquiv_thomModel`: the two are homotopy equivalent.
-/

noncomputable section

namespace StableMappingClass

open Set
open scoped InnerProductSpace ComplexConjugate unitInterval ContinuousMap

variable {M : ℕ}

/-- The factor of a coordinate at time `t`. -/
def lineFactor (k : ℕ) (t : ℝ) (j : Fin M) : ℝ :=
  if (j : ℕ) < k then 1 else 1 - t

/-- The line at time `t`. -/
def shrunkLine (k : ℕ) (t : ℝ) (u : EuclideanSpace ℂ (Fin M)) : EuclideanSpace ℂ (Fin M) :=
  WithLp.toLp 2 fun j => (lineFactor k t j : ℂ) * u j

/-- The length at which the orthogonal vector reaches the base point. -/
def shrunkLength (k : ℕ) (t : ℝ) (u : EuclideanSpace ℂ (Fin M)) : ℝ :=
  ∑ j, lineFactor k t j * ‖u j‖ ^ 2

/-- The unit vector of the line at time `t`. -/
def shrunkUnit (k : ℕ) (t : ℝ) (u : EuclideanSpace ℂ (Fin M)) : EuclideanSpace ℂ (Fin M) :=
  ((‖shrunkLine k t u‖⁻¹ : ℝ) : ℂ) • shrunkLine k t u

/-- The orthogonal vector turned with the line and stretched. -/
def turnedVector (k : ℕ) (t : ℝ) (p : VectorPair M) : EuclideanSpace ℂ (Fin M) :=
  (((shrunkLength k t p.1)⁻¹ : ℝ) : ℂ) • (p.2 - (⟪shrunkUnit k t p.1, p.2⟫_ℂ /
    (1 + ⟪p.1, shrunkUnit k t p.1⟫_ℂ)) • (p.1 + shrunkUnit k t p.1))

/-- The deformation in parameters. -/
def shrunkPoint (k : ℕ) (t : ℝ) (p : VectorPair M) : ThomTarget M :=
  if shrunkLength k t p.1 ≤ ‖p.2‖ then 0
    else cornerMap M (shrunkUnit k t p.1, turnedVector k t p)

variable {k : ℕ} {t : ℝ} {p : VectorPair M}

/-- The factors lie between zero and one. -/
theorem lineFactor_mem (ht : t ∈ Icc (0 : ℝ) 1) (j : Fin M) :
    lineFactor k t j ∈ Icc (0 : ℝ) 1 := by
  unfold lineFactor
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- The length is not negative. -/
theorem shrunkLength_nonneg (ht : t ∈ Icc (0 : ℝ) 1) (u : EuclideanSpace ℂ (Fin M)) :
    0 ≤ shrunkLength k t u :=
  Finset.sum_nonneg fun j _ => mul_nonneg (lineFactor_mem ht j).1 (sq_nonneg _)

/-- The length is at most one at a unit vector. -/
theorem shrunkLength_le_one (ht : t ∈ Icc (0 : ℝ) 1) {u : EuclideanSpace ℂ (Fin M)}
    (hu : ‖u‖ = 1) : shrunkLength k t u ≤ 1 := by
  refine (Finset.sum_le_sum fun j _ =>
    mul_le_of_le_one_left (sq_nonneg _) (lineFactor_mem ht j).2).trans_eq ?_
  rw [← EuclideanSpace.norm_sq_eq, hu, one_pow]

/-- The length is the inner product with the line at time `t`. -/
theorem inner_shrunkLine (u : EuclideanSpace ℂ (Fin M)) :
    ⟪u, shrunkLine k t u⟫_ℂ = (shrunkLength k t u : ℂ) := by
  rw [PiLp.inner_apply, shrunkLength, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [RCLike.inner_apply, shrunkLine, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj']
  ring

/-- A vector of positive length has a line. -/
theorem shrunkLine_ne_zero {u : EuclideanSpace ℂ (Fin M)} (h : shrunkLength k t u ≠ 0) :
    shrunkLine k t u ≠ 0 := fun e => h (by
  have := inner_shrunkLine (k := k) (t := t) u
  rw [e, inner_zero_right] at this
  exact Complex.ofReal_eq_zero.1 this.symm)

/-- At length zero the line has no coordinate below `k`. -/
theorem apply_eq_zero_of_shrunkLength (ht : t ∈ Icc (0 : ℝ) 1) {u : EuclideanSpace ℂ (Fin M)}
    (h : shrunkLength k t u = 0) {j : Fin M} (hj : (j : ℕ) < k) : u j = 0 := by
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (lineFactor_mem ht i).1 (sq_nonneg _)).1 h j (Finset.mem_univ j)
  rw [lineFactor, if_pos hj, one_mul] at this
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

/-- The turned vector is orthogonal to the new line and has the stretched length. -/
theorem shrunk_spec (hp : p ∈ thomParam M (k + 1))
    (hm : 0 < shrunkLength k t p.1) :
    ‖shrunkUnit k t p.1‖ = 1 ∧ ⟪shrunkUnit k t p.1, turnedVector k t p⟫_ℂ = 0 ∧
      ‖turnedVector k t p‖ = ‖p.2‖ / shrunkLength k t p.1 := by
  have hu : ‖p.1‖ = 1 := hp.2.2.2.resolve_right fun h => hm.ne' (by
    simp [shrunkLength, h.1])
  set b := shrunkUnit k t p.1 with hb
  have hw : ‖shrunkLine k t p.1‖ ≠ 0 := norm_ne_zero_iff.2 (shrunkLine_ne_zero hm.ne')
  have hbn : ‖b‖ = 1 := by
    rw [hb, shrunkUnit, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hw]
  set c : ℝ := ‖shrunkLine k t p.1‖⁻¹ * shrunkLength k t p.1 with hcdef
  have hc : 0 < c := mul_pos (inv_pos.2 ((norm_nonneg _).lt_of_ne' hw)) hm
  have hub : ⟪p.1, b⟫_ℂ = (c : ℂ) := by
    rw [hb, shrunkUnit, inner_smul_right, inner_shrunkLine, ← Complex.ofReal_mul]
  have hbu : ⟪b, p.1⟫_ℂ = (c : ℂ) := by
    rw [← inner_conj_symm, hub, Complex.conj_ofReal]
  have hne : (1 : ℂ) + c ≠ 0 := by
    exact_mod_cast (add_pos one_pos hc).ne'
  have hbb : ⟪b, b⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hbn]; norm_num
  refine ⟨hbn, ?_, ?_⟩
  · rw [turnedVector, ← hb, inner_smul_right, inner_sub_right, inner_smul_right, inner_add_right,
      hub, hbu, hbb]
    field_simp
    ring
  · rw [turnedVector, ← hb, norm_smul, Complex.norm_real, norm_inv, Real.norm_of_nonneg hm.le,
      inv_mul_eq_div]
    congr 1
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    set β := ⟪b, p.2⟫_ℂ
    have hβ : ⟪p.2, p.1 + b⟫_ℂ = conj β := by
      rw [inner_add_right, ← inner_conj_symm, hp.2.1, map_zero, zero_add, inner_conj_symm]
    have hsum : ‖p.1 + b‖ ^ 2 = 2 * (1 + c) := by
      rw [@norm_add_sq ℂ, hu, hbn, hub, RCLike.re_to_complex, Complex.ofReal_re]
      ring
    have h1c : (1 : ℝ) + c ≠ 0 := (add_pos one_pos hc).ne'
    rw [@norm_sub_sq ℂ, inner_smul_right, hβ, norm_smul, mul_pow, hsum, hub, norm_div,
      ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_of_nonneg (add_pos one_pos hc).le, RCLike.re_to_complex, div_mul_eq_mul_div,
      Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re]
    field_simp
    ring

/-- The new pair is a parameter; at time one over the lines of `ℂ^k`. -/
theorem shrunk_mem (hp : p ∈ thomParam M (k + 1))
    (hm : ‖p.2‖ < shrunkLength k t p.1) :
    (shrunkUnit k t p.1, turnedVector k t p) ∈ thomParam M (k + 1) ∧
      (t = 1 → (shrunkUnit k t p.1, turnedVector k t p) ∈ thomParam M k) ∧
        ‖turnedVector k t p‖ < 1 := by
  have h0 := (norm_nonneg p.2).trans_lt hm
  obtain ⟨hb, horth, hn⟩ := shrunk_spec hp h0
  have hlt : ‖turnedVector k t p‖ < 1 := by rwa [hn, div_lt_one h0]
  refine ⟨⟨hlt.le, horth, fun j hj => ?_, .inl hb⟩,
    fun h1 => ⟨hlt.le, horth, fun j hj => ?_, .inl hb⟩, hlt⟩
  · simp [shrunkUnit, shrunkLine, hp.2.2.1 j hj]
  · simp [shrunkUnit, shrunkLine, lineFactor, not_lt.2 hj, h1]

/-- The base point lies in every model. -/
theorem zero_mem_thomModel (hM : 0 < M) (l : ℕ) : (0 : ThomTarget M) ∈ thomModel M l :=
  ⟨(0, EuclideanSpace.single ⟨0, hM⟩ 1),
    ⟨by simp, inner_zero_left _, fun j _ => rfl, .inr ⟨rfl, by simp⟩⟩,
    cornerMap_eq_zero (by simp)⟩

/-- The deformation stays in the model. -/
theorem shrunkPoint_mem (hM : 0 < M) (hp : p ∈ thomParam M (k + 1)) :
    shrunkPoint k t p ∈ thomModel M (k + 1) ∧ (t = 1 → shrunkPoint k t p ∈ thomModel M k) := by
  unfold shrunkPoint
  split_ifs with h
  · exact ⟨zero_mem_thomModel hM _, fun _ => zero_mem_thomModel hM _⟩
  · obtain ⟨h1, h2, -⟩ := shrunk_mem hp (not_le.1 h)
    exact ⟨⟨_, h1, rfl⟩, fun e => ⟨_, h2 e, rfl⟩⟩

/-- The parameters of the centre of the cell. -/
theorem cornerMap_eq_cellPoint_iff (hk : k < M) (hp : p ∈ thomParam M (k + 1)) :
    cornerMap M p = (cellPoint hk).1 ↔
      p.2 = 0 ∧ ∀ j : Fin M, (j : ℕ) < k → p.1 j = 0 := by
  refine ⟨fun h => ?_, fun ⟨hv, hj⟩ => ?_⟩
  · have hq : ((EuclideanSpace.single ⟨k, hk⟩ 1, 0) : VectorPair M) ∈ thomParam M (k + 1) :=
      ⟨by simp, inner_zero_right _, fun j hj => by
        simp [show j ≠ ⟨k, hk⟩ from fun h => by subst h; simp at hj], .inl (by simp)⟩
    rcases eq_base_or_phase_of_cornerMap_eq hq hp h.symm with ⟨h1, -⟩ | ⟨-, -, h2, z, -, hz⟩
    · exact absurd h1 (by simp)
    · refine ⟨h2, fun j hj => ?_⟩
      rw [hz]
      simp [show j ≠ ⟨k, hk⟩ from fun e => hj.ne (congrArg Fin.val e)]
  · have hu : ‖p.1‖ = 1 := hp.2.2.2.resolve_right fun e => by simp [hv] at e
    have he : p.1 = p.1 ⟨k, hk⟩ • EuclideanSpace.single ⟨k, hk⟩ (1 : ℂ) := PiLp.ext fun j => by
      rcases lt_trichotomy (j : ℕ) k with h | h | h
      · simp [hj j h, show j ≠ ⟨k, hk⟩ from fun e => h.ne (congrArg Fin.val e)]
      · simp [show j = ⟨k, hk⟩ from Fin.ext h]
      · simp [hp.2.2.1 j h, show j ≠ ⟨k, hk⟩ from fun e => h.ne' (congrArg Fin.val e)]
    have hz : ‖p.1 ⟨k, hk⟩‖ = 1 := by
      have := congrArg norm he
      simpa [norm_smul, hu] using this.symm
    calc cornerMap M p = cornerMap M (p.1 ⟨k, hk⟩ • EuclideanSpace.single ⟨k, hk⟩ (1 : ℂ), 0) := by
          rw [← he, ← hv]
      _ = _ := cornerMap_smul hz _ _

/-- Away from the centre of the cell the deformation stays away from it. -/
theorem shrunkPoint_ne (hk : k < M) (hp : p ∈ thomParam M (k + 1))
    (h : cornerMap M p ≠ (cellPoint hk).1) : shrunkPoint k t p ≠ (cellPoint hk).1 := by
  unfold shrunkPoint
  split_ifs with h1
  · intro e
    have := cellPoint_mem hk
    rw [cellCarrier, mem_ofPred_eq, ← e] at this
    exact this rfl
  · have hm := (norm_nonneg p.2).trans_lt (not_le.1 h1)
    rw [Ne, cornerMap_eq_cellPoint_iff hk (shrunk_mem hp (not_le.1 h1)).1]
    rintro ⟨hv, hj⟩
    have hn := (shrunk_spec hp hm).2.2
    rw [show turnedVector k t p = 0 from hv, norm_zero, eq_comm, div_eq_zero_iff] at hn
    refine h ((cornerMap_eq_cellPoint_iff hk hp).2
      ⟨norm_eq_zero.1 (hn.resolve_right hm.ne'), fun j hjk => ?_⟩)
    have h1 : shrunkUnit k t p.1 j = ((‖shrunkLine k t p.1‖⁻¹ : ℝ) : ℂ) * p.1 j := by
      simp only [shrunkUnit, PiLp.smul_apply, smul_eq_mul]
      congr 1
      simp [shrunkLine, lineFactor, hjk]
    exact (mul_eq_zero.1 (h1.symm.trans (hj j hjk))).resolve_left (Complex.ofReal_ne_zero.2
      (inv_ne_zero (norm_ne_zero_iff.2 (shrunkLine_ne_zero hm.ne'))))

/-- The deformation does not see the phase. -/
theorem shrunkPoint_congr (ht : t ∈ Icc (0 : ℝ) 1) {q : VectorPair M}
    (hp : p ∈ thomParam M (k + 1)) (hq : q ∈ thomParam M (k + 1)) (hpu : ‖p.1‖ = 1)
    (hqu : ‖q.1‖ = 1) (h : cornerMap M p = cornerMap M q) :
    shrunkPoint k t p = shrunkPoint k t q := by
  rcases eq_base_or_phase_of_cornerMap_eq hp hq h with ⟨h1, h2⟩ | ⟨-, -, hv, z, hz, hu⟩
  · simp [shrunkPoint, h1, h2, shrunkLength_le_one ht hpu, shrunkLength_le_one ht hqu]
  have hm : shrunkLength k t q.1 = shrunkLength k t p.1 :=
    Finset.sum_congr rfl fun j _ => by rw [hu, PiLp.smul_apply, norm_smul, hz, one_mul]
  have hw : shrunkUnit k t q.1 = z • shrunkUnit k t p.1 := by
    have : shrunkLine k t q.1 = z • shrunkLine k t p.1 := PiLp.ext fun j => by
      simp [shrunkLine, hu, mul_left_comm]
    rw [shrunkUnit, this, norm_smul, hz, one_mul, smul_comm]
    rfl
  have hz1 : conj z * z = 1 := by
    rw [Complex.conj_mul', hz, Complex.ofReal_one, one_pow]
  have ht' : turnedVector k t q = turnedVector k t p := by
    rw [turnedVector, turnedVector, hm, hw, hv, hu, ← smul_add, inner_smul_left, inner_smul_left,
      inner_smul_right, ← mul_assoc (conj z), hz1, one_mul, smul_smul, div_mul_eq_mul_div,
      mul_right_comm, hz1, one_mul]
  rw [shrunkPoint, shrunkPoint, hm, hv, ht', hw, cornerMap_smul hz]

/-- Where the line factors are one nothing moves. -/
theorem shrunkPoint_eq_self (hp : p ∈ thomParam M (k + 1))
    (hpu : ‖p.1‖ = 1) (h : ∀ j : Fin M, lineFactor k t j = 1 ∨ p.1 j = 0) :
    shrunkPoint k t p = cornerMap M p := by
  have hw : shrunkLine k t p.1 = p.1 := PiLp.ext fun j => by
    rcases h j with e | e <;> simp [shrunkLine, e]
  have hm : shrunkLength k t p.1 = 1 := Complex.ofReal_injective (by
    rw [← inner_shrunkLine, hw, inner_self_eq_norm_sq_to_K, hpu]; norm_num)
  unfold shrunkPoint
  split_ifs with h1
  · exact (cornerMap_eq_zero (le_antisymm hp.1 (hm ▸ h1))).symm
  · simp [turnedVector, shrunkUnit, hw, hm, hpu, hp.2.1]

/-- The deformation is continuous away from the centre of the cell. -/
theorem continuous_shrunkPoint (hk : k < M) :
    Continuous fun x : {x : I × VectorPair M // x.2 ∈ thomParam M (k + 1) ∧ ‖x.2.1‖ = 1 ∧
        cornerMap M x.2 ≠ (cellPoint hk).1} =>
      shrunkPoint k (x.1.1 : ℝ) x.1.2 := by
  let T := {x : I × VectorPair M // x.2 ∈ thomParam M (k + 1) ∧ ‖x.2.1‖ = 1 ∧
        cornerMap M x.2 ≠ (cellPoint hk).1}
  have ht : Continuous fun x : T => (x.1.1 : ℝ) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have hu : Continuous fun x : T => x.1.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
  have hv : Continuous fun x : T => x.1.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
  have hf : ∀ j : Fin M, Continuous fun x : T => lineFactor k (x.1.1 : ℝ) j := fun j => by
    unfold lineFactor
    split_ifs <;> fun_prop
  have huj : ∀ j : Fin M, Continuous fun x : T => x.1.2.1 j := fun j =>
    (PiLp.continuous_apply 2 _ j).comp hu
  have hm : Continuous fun x : T => shrunkLength k (x.1.1 : ℝ) x.1.2.1 :=
    continuous_finsetSum _ fun j _ => (hf j).mul ((huj j).norm.pow 2)
  have hw : Continuous fun x : T => shrunkLine k (x.1.1 : ℝ) x.1.2.1 :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
      (Complex.continuous_ofReal.comp (hf j)).mul (huj j))
  have hpos : ∀ x : T, ‖x.1.2.2‖ ≤ shrunkLength k (x.1.1 : ℝ) x.1.2.1 →
      0 < shrunkLength k (x.1.1 : ℝ) x.1.2.1 := fun x h => by
    refine (shrunkLength_nonneg x.1.1.2 _).lt_of_ne fun e => x.2.2.2 ?_
    exact (cornerMap_eq_cellPoint_iff hk x.2.1).2 ⟨norm_le_zero_iff.1 (e ▸ h),
      fun j hj => apply_eq_zero_of_shrunkLength x.1.1.2 e.symm hj⟩
  refine continuous_if_le hm hv.norm continuousOn_const ?_ fun x hx => ?_
  · have hb : ContinuousOn (fun x : T => shrunkUnit k (x.1.1 : ℝ) x.1.2.1)
        {x | ‖x.1.2.2‖ ≤ shrunkLength k (x.1.1 : ℝ) x.1.2.1} :=
      (Complex.continuous_ofReal.comp_continuousOn (hw.norm.continuousOn.inv₀ fun x hx =>
        norm_ne_zero_iff.2 (shrunkLine_ne_zero (hpos x hx).ne'))).smul hw.continuousOn
    refine (map_continuous (cornerMap M)).comp_continuousOn (hb.prodMk ?_)
    refine (Complex.continuous_ofReal.comp_continuousOn (hm.continuousOn.inv₀ fun x hx =>
      (hpos x hx).ne')).smul (hv.continuousOn.sub (ContinuousOn.fun_smul ?_
        (hu.continuousOn.fun_add hb)))
    refine (hb.inner hv.continuousOn).div
      (continuousOn_const.add (hu.continuousOn.inner hb)) fun x hx => ?_
    have h0 := hpos x hx
    rw [shrunkUnit, inner_smul_right, inner_shrunkLine, ← Complex.ofReal_mul]
    exact_mod_cast (add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg (inv_nonneg.2 (norm_nonneg _)) h0.le)).ne'
  · have h0 := hpos x hx.ge
    refine (cornerMap_eq_zero ?_).symm
    rw [(shrunk_spec x.2.1 h0).2.2, hx, div_self (hx ▸ h0.ne')]

/-- **The model over `ℂ^{k+1}` without the centre of its cell is the model over `ℂ^k`**, up to
homotopy. -/
theorem nonempty_homotopyEquiv_thomModel (hM : 2 ≤ M) (hk : k < M) :
    Nonempty ({x : thomModel M (k + 1) // x ≠ cellPoint hk} ≃ₕ thomModel M k) := by
  let D : Set (VectorPair M) := thomParam M (k + 1) ∩ {p | ‖p.1‖ = 1}
  have : CompactSpace D := isCompact_iff_compactSpace.1
    ((isCompact_thomParam M (k + 1)).inter_right
      (isClosed_eq continuous_fst.norm continuous_const))
  let π : C(I × D, I × thomModel M (k + 1)) :=
    ⟨fun x => (x.1, ⟨cornerMap M x.2.1, _, x.2.2.1, rfl⟩), continuous_fst.prodMk
      (((map_continuous (cornerMap M)).comp
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _)⟩
  have hrep : ∀ y : thomModel M (k + 1), ∃ p : D, cornerMap M p.1 = y.1 := by
    rintro ⟨_, p, hp, rfl⟩
    by_cases hu : ‖p.1‖ = 1
    · exact ⟨⟨p, hp, hu⟩, rfl⟩
    · refine ⟨⟨(EuclideanSpace.single ⟨0, by omega⟩ 1, EuclideanSpace.single ⟨1, by omega⟩ 1),
        ⟨by simp, by simp [EuclideanSpace.inner_single_left, Fin.ext_iff], fun j hj => ?_,
          .inl (by simp)⟩, by simp⟩, ?_⟩
      · simp [show j ≠ ⟨0, by omega⟩ from fun e => by simp [e] at hj]
      · show cornerMap M _ = cornerMap M p
        rw [cornerMap_eq_zero (by simp), cornerMap_eq_zero (hp.2.2.2.resolve_left hu).2]
  have hπ : Topology.IsQuotientMap π :=
    π.continuous.isClosedMap.isQuotientMap π.continuous fun y => by
      obtain ⟨p, hp⟩ := hrep y.2
      exact ⟨(y.1, p), Prod.ext rfl (Subtype.ext hp)⟩
  let S : Set (I × thomModel M (k + 1)) := {y | y.2 ≠ cellPoint hk}
  let q : C(π ⁻¹' S, S) := ⟨S.restrictPreimage π, π.continuous.restrictPreimage⟩
  have hq : Topology.IsQuotientMap q :=
    hπ.restrictPreimage_isOpen (isOpen_ne_fun continuous_snd continuous_const)
  let F : C(π ⁻¹' S, {x : thomModel M (k + 1) // x ≠ cellPoint hk}) :=
    ⟨fun x => ⟨⟨shrunkPoint k (x.1.1 : ℝ) x.1.2.1, (shrunkPoint_mem (by omega) x.1.2.2.1).1⟩,
      fun e => shrunkPoint_ne hk x.1.2.2.1 (fun e' => x.2 (Subtype.ext e'))
        (congrArg Subtype.val e)⟩,
      (((continuous_shrunkPoint hk).comp (Continuous.subtype_mk
        ((continuous_fst.comp continuous_subtype_val).prodMk
          (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
        fun x => ⟨x.1.2.2.1, x.1.2.2.2, fun e' => x.2 (Subtype.ext e')⟩)).subtype_mk _).subtype_mk
            _⟩
  have hF : ∀ a b, q a = q b → F a = F b := fun a b h => by
    have h' : π a.1 = π b.1 := congrArg Subtype.val h
    have h1 : a.1.1 = b.1.1 :=
      (congrArg Prod.fst h' : (π a.1).1 = (π b.1).1)
    refine Subtype.ext (Subtype.ext ?_)
    show shrunkPoint k (a.1.1 : ℝ) a.1.2.1 = shrunkPoint k (b.1.1 : ℝ) b.1.2.1
    rw [h1]
    exact shrunkPoint_congr b.1.1.2 a.1.2.2.1 b.1.2.2.1 a.1.2.2.2 b.1.2.2.2
      (congrArg (fun y => y.2.1) h')
  let G : C(S, {x : thomModel M (k + 1) // x ≠ cellPoint hk}) := hq.lift F hF
  let H : C(I × {x : thomModel M (k + 1) // x ≠ cellPoint hk},
      {x : thomModel M (k + 1) // x ≠ cellPoint hk}) :=
    G.comp ⟨fun x => ⟨(x.1, x.2.1), x.2.2⟩,
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  have hH : ∀ (s : I) (x : {x : thomModel M (k + 1) // x ≠ cellPoint hk}) (p : D),
      cornerMap M p.1 = x.1.1 → (H (s, x)).1.1 = shrunkPoint k (s : ℝ) p.1 := fun s x p hp => by
    have e : q ⟨(s, p), fun e' => x.2 ((Subtype.ext hp).symm.trans e')⟩ =
        ⟨(s, x.1), x.2⟩ := Subtype.ext (Prod.ext rfl (Subtype.ext hp))
    show (G ⟨(s, x.1), x.2⟩).1.1 = _
    rw [← e]
    exact congrArg (fun z => z.1.1) (DFunLike.congr_fun (hq.lift_comp F hF) _)
  have hH0 : ∀ x, H (0, x) = x := fun x => by
    obtain ⟨p, hp⟩ := hrep x.1
    refine Subtype.ext (Subtype.ext ?_)
    rw [hH 0 x p hp, ← hp]
    exact shrunkPoint_eq_self p.2.1 p.2.2 fun j => .inl (by simp [lineFactor])
  have hr : ∀ x, (H (1, x)).1.1 ∈ thomModel M k := fun x => by
    obtain ⟨p, hp⟩ := hrep x.1
    rw [hH 1 x p hp]
    exact (shrunkPoint_mem (by omega) p.2.1).2 rfl
  let r : C({x : thomModel M (k + 1) // x ≠ cellPoint hk}, thomModel M k) :=
    ⟨fun x => ⟨(H (1, x)).1.1, hr x⟩,
      (continuous_subtype_val.comp (continuous_subtype_val.comp
        (H.continuous.comp (continuous_const.prodMk continuous_id)))).subtype_mk _⟩
  have hsub : thomParam M k ⊆ thomParam M (k + 1) := fun p hp =>
    ⟨hp.1, hp.2.1, fun j hj => hp.2.2.1 j (by omega), hp.2.2.2⟩
  let incl : C(thomModel M k, {x : thomModel M (k + 1) // x ≠ cellPoint hk}) :=
    ⟨fun y => ⟨⟨y.1, image_mono hsub y.2⟩, fun e => by
      obtain ⟨p, hp, hpy⟩ := y.2
      have h1 := cellPoint_mem hk
      rw [cellCarrier, mem_ofPred_eq, ← congrArg Subtype.val e] at h1
      refine h1 ?_
      rw [← hpy]
      simp [cornerMap, hp.2.2.1 ⟨k, hk⟩ le_rfl]⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  refine ⟨⟨r, incl, ⟨ContinuousMap.Homotopy.symm
    { toFun := H
      continuous_toFun := H.continuous
      map_zero_left := hH0
      map_one_left := fun x => rfl }⟩, ?_⟩⟩
  rw [show r.comp incl = ContinuousMap.id _ from ContinuousMap.ext fun y => Subtype.ext ?_]
  show (H (1, incl y)).1.1 = y.1
  obtain ⟨p, hp, hpy⟩ := y.2
  by_cases hu : ‖p.1‖ = 1
  · rw [hH 1 (incl y) ⟨p, hsub hp, hu⟩ hpy, ← hpy]
    refine shrunkPoint_eq_self (hsub hp) hu fun j => ?_
    by_cases hj : (j : ℕ) < k
    · exact .inl (if_pos hj)
    · exact .inr (hp.2.2.1 j (not_lt.1 hj))
  · obtain ⟨q, hq'⟩ := hrep (incl y).1
    have hy : y.1 = 0 := hpy ▸ cornerMap_eq_zero (hp.2.2.2.resolve_left hu).2
    rw [hH 1 (incl y) q hq', hy]
    refine if_pos ?_
    rw [norm_eq_one_of_cornerMap_eq_zero q.2.1 (hq'.trans hy)]
    exact shrunkLength_le_one (1 : I).2 q.2.2

end StableMappingClass
