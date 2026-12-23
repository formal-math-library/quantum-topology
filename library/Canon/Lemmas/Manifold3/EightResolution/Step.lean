/-
The stage obtained by prolonging one arm, and the last stage of the resolution.
-/
import Canon.Lemmas.Manifold3.EightResolution.Extension
import Canon.Lemmas.Manifold3.EightResolution.BaseStage

/-!
# The resolution

An arm of a stage that is shorter than in `E₈` can be prolonged by one sphere
(`Manifold3.EightResolution.Stage.step`).  From the central sphere, seven such steps give the
resolution: a stage with arms of lengths `1`, `2` and `4`
(`Manifold3.EightResolution.exists_resolution`).

## Main definitions and results

* `Manifold3.EightResolution.Stage.step`: the prolonged stage.
* `Manifold3.EightResolution.Stage.induction`: a property of the first stage that is inherited
  by prolonged stages holds for some stage with arms of lengths `1`, `2`, `4`.
-/

open Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

namespace EightResolution

/-- A node of the parent kind is a node. -/
theorem isNode_parent {m : Fin 3 → ℕ} {i : Fin 3} {k : ℕ} (h : k ≤ m i) :
    IsNode m (parent i k) := by
  cases k with
  | zero => trivial
  | succ k => exact h

/-- The nodes after prolonging an arm: the old ones and one more. -/
theorem isNode_update_iff {m : Fin 3 → ℕ} {i : Fin 3} {n : Node} :
    IsNode (Function.update m i (m i + 1)) n ↔ IsNode m n ∨ n = some (i, m i) := by
  rcases n with _ | ⟨j, k⟩
  · simp [IsNode]
  · by_cases hj : j = i
    · subst hj
      simp [IsNode]
      omega
    · simp [IsNode, hj]

/-- The last node of a prolonged arm. -/
theorem parent_succ (i : Fin 3) (k : ℕ) : parent i (k + 1) = some (i, k) := rfl

/-- The new node is not an old one. -/
theorem not_isNode_self (m : Fin 3 → ℕ) (i : Fin 3) : ¬ IsNode m (some (i, m i)) :=
  lt_irrefl (m i)

namespace Stage

variable (S : Stage) (i : Fin 3)

/-- The lengths of the arms after the step. -/
def stepLength : Fin 3 → ℕ := Function.update S.m i (S.m i + 1)

/-- The neighbourhoods of the spheres after the step. -/
def stepSphere (n : Node) : Ruled → S.Extended i :=
  if n = some (i, S.m i) then S.newSphere i else S.old i ∘ S.sphere n

/-- The planes at the free ends after the step. -/
def stepArm (j : Fin 3) : ℂ × ℂ → S.Extended i :=
  if j = i then S.newPlane i else S.old i ∘ S.arm j

/-- The neighbourhood of the sphere of an old node. -/
theorem stepSphere_old {n : Node} (hn : IsNode S.m n) :
    S.stepSphere i n = S.old i ∘ S.sphere n :=
  if_neg fun h => not_isNode_self S.m i (by subst h; exact hn)

/-- The neighbourhood of the new sphere. -/
theorem stepSphere_new : S.stepSphere i (some (i, S.m i)) = S.newSphere i := if_pos rfl

/-- The central neighbourhood. -/
theorem stepSphere_none : S.stepSphere i none = S.old i ∘ S.sphere none :=
  S.stepSphere_old i trivial

/-- The plane at the free end of the prolonged arm. -/
theorem stepArm_self : S.stepArm i i = S.newPlane i := if_pos rfl

/-- The planes at the other free ends. -/
theorem stepArm_of_ne {j : Fin 3} (h : j ≠ i) : S.stepArm i j = S.old i ∘ S.arm j := if_neg h

/-- The length of the prolonged arm. -/
theorem stepLength_self : S.stepLength i i = S.m i + 1 := Function.update_self _ _ _

/-- The lengths of the other arms. -/
theorem stepLength_of_ne {j : Fin 3} (h : j ≠ i) : S.stepLength i j = S.m j :=
  Function.update_of_ne h _ _

/-- The coordinate `τ` vanishes on the axis `a = 0`. -/
theorem transverse_axis (m : ℕ) (b : ℂ) : transverse m (0, b) = 0 := by simp [transverse]

/-- An arm meets a neighbouring arm's axis nowhere. -/
theorem arm_axis_ne {j : Fin 3} (h : j ≠ i) (b B : ℂ) : S.arm i (0, B) ≠ S.arm j (0, b) :=
  fun e => h (S.eq_of_arm_eq_arm i j (0, B) (0, b) (by simp [transverse_axis])
    (by simp [transverse_axis]) e).symm

/-- The new sphere meets an old one only at the old end of the arm. -/
theorem newSphere_eq_old_sphere {n : Node} (hn : IsNode S.m n) {x x' : Ruled}
    (hx : x ∈ Ruled.zeroSection) (hx' : x' ∈ Ruled.zeroSection)
    (h : S.newSphere i x = S.old i (S.sphere n x')) :
    S.newSphere i x = S.newSphere i (Ruled.inr 0) ∧ n = parent i (S.m i) := by
  rcases S.newSphere_mem_zeroSection i hx with h' | ⟨B, hB, h'⟩
  · exact absurd (h'.symm.trans h) (S.newPlane_zero_ne_old i 0 _)
  · have e := S.old_injective i (h'.symm.trans h)
    obtain ⟨rfl, hn'⟩ := S.arm_axis i B n hn ⟨x', hx', e.symm⟩
    exact ⟨by rw [hB]; rfl, hn'⟩

variable {i}

/-- The stage with the arm `i` prolonged by one sphere. -/
def step (hi : S.m i < bound i) : Stage where
  carrier := S.Extended i
  orientation := S.newOrientation i
  isInteriorPoint x := by
    refine ((𝓡∂ 4).isInteriorPoint_or_isBoundaryPoint x).resolve_right fun h => ?_
    have h' : x ∈ (𝓡∂ 4).boundary (S.Extended i) := h
    rw [Manifold.OpenGluing.boundary_eq (S.isSmooth_gluing i) (by simp)] at h'
    rcases h' with ⟨p, hp, -⟩ | ⟨y, hy, -⟩
    · simp [Plane.boundary_eq] at hp
    · exact (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint y).1 hy
        (S.isInteriorPoint y)
  m := S.stepLength i
  m_le j := by
    by_cases h : j = i
    · subst h; rw [stepLength_self]; exact hi
    · rw [stepLength_of_ne _ _ h]; exact S.m_le j
  sphere := S.stepSphere i
  arm := S.stepArm i
  flow := S.newFlow i
  val := S.newVal i
  contMDiff_flow := S.contMDiff_newFlow i
  flow_zero x := by
    rcases S.exists_eq_newPlane_or_old i x with ⟨p, rfl⟩ | ⟨y, rfl⟩
    · simp [newFlow_newPlane, scale]
    · rw [newFlow_old, S.flow_zero]
  flow_add u v x := by
    rcases S.exists_eq_newPlane_or_old i x with ⟨p, rfl⟩ | ⟨y, rfl⟩
    · simp only [newFlow_newPlane, scale, mul_add, Real.exp_add, Complex.ofReal_mul, mul_assoc]
    · rw [newFlow_old, newFlow_old, newFlow_old, S.flow_add]
  flow_arm j u p := by
    by_cases h : j = i
    · subst h
      rw [stepArm_self, stepLength_self]
      exact S.newFlow_newPlane j u p
    · simp only [stepArm_of_ne _ _ h, stepLength_of_ne _ _ h, Function.comp_apply, newFlow_old,
        S.flow_arm]
  flow_free u p := by
    simp only [stepSphere_none, Function.comp_apply, newFlow_old, S.flow_free]
  contMDiff_val := S.contMDiff_newVal hi
  val_flow u x j := by
    rcases S.exists_eq_newPlane_or_old i x with ⟨p, rfl⟩ | ⟨y, rfl⟩
    · by_cases hp : p.1 = 0
      · obtain ⟨a, b⟩ := p
        subst hp
        rw [newFlow_newPlane, newVal_newPlane, newVal_newPlane]
        simp only [scale, mul_zero, transverse_axis, mul_pow, ← Complex.ofReal_pow,
          ← Real.exp_nat_mul]
        rcases Nat.eq_zero_or_pos (fstExp i (S.m i + 1) j) with h0 | h0
        · have h1 : (sndExp i (S.m i + 1) j : ℝ) * (((S.m i + 1 : ℕ) + 1 : ℤ)) = weight j := by
            obtain ⟨-, h1, h2⟩ := fstExp_succ hi j
            have hle : S.m i + 1 ≤ bound i := hi
            revert h0
            generalize S.m i + 1 = m at hle ⊢
            fin_cases i <;> fin_cases j <;> simp [bound] at hle <;> interval_cases m <;>
              simp [fstExp, sndExp, order, weight] <;> norm_num
          rw [h0, ← mul_assoc (sndExp i (S.m i + 1) j : ℝ), h1]
          ring
        · simp [zero_pow h0.ne']
      · rw [S.newPlane_of_ne i hp, newFlow_old, newVal_old _ hi, newVal_old _ hi, S.val_flow]
    · rw [newFlow_old, newVal_old _ hi, newVal_old _ hi, S.val_flow]
  val_free p j := by
    rw [stepSphere_none, Function.comp_apply, newVal_old _ hi, S.val_free]
  val_arm j p k := by
    by_cases h : j = i
    · subst h
      rw [stepArm_self, stepLength_self, newVal_newPlane]
    · simp only [stepArm_of_ne _ _ h, stepLength_of_ne _ _ h, Function.comp_apply,
        newVal_old _ hi, S.val_arm]
  val_sphere n hn x hx j := by
    rcases isNode_update_iff.1 hn with hn | rfl
    · rw [stepSphere_old _ _ hn, Function.comp_apply, newVal_old _ hi]
      exact S.val_sphere n hn x hx j
    · rw [stepSphere_new]
      obtain ⟨h0, h1, -⟩ := fstExp_succ hi j
      rcases S.newSphere_mem_zeroSection i hx with h | ⟨B, -, h⟩
      · rw [h, newVal_newPlane, h1]
        simp [zero_pow h0.ne']
      · rw [h, newVal_old _ hi, S.val_arm]
        simp [zero_pow h0.ne']
  isLocalDiffeomorph_arm j := by
    by_cases h : j = i
    · subst h; rw [stepArm_self]; exact S.isLocalDiffeomorph_newPlane j
    · rw [stepArm_of_ne _ _ h]
      exact fun x => IsLocalDiffeomorphAt.comp _ _ (S.isLocalDiffeomorph_arm j x)
        (S.isLocalDiffeomorph_old i (S.arm j (Plane.coe x)))
  preserves_arm j := by
    by_cases h : j = i
    · subst h; rw [stepArm_self]; exact S.preserves_newPlane j
    · rw [stepArm_of_ne _ _ h]
      exact S.preserves_old_comp i (S.isLocalDiffeomorph_arm j) (S.preserves_arm j)
  injective_arm j := by
    by_cases h : j = i
    · subst h; rw [stepArm_self]; exact S.newPlane_injective j
    · rw [stepArm_of_ne _ _ h]; exact (S.old_injective i).comp (S.injective_arm j)
  isLocalDiffeomorph_sphere n := by
    by_cases h : n = some (i, S.m i)
    · rw [h, stepSphere_new]; exact S.isLocalDiffeomorph_newSphere i
    · rw [stepSphere, if_neg h]
      exact fun x => IsLocalDiffeomorphAt.comp _ _ (S.isLocalDiffeomorph_sphere n x)
        (S.isLocalDiffeomorph_old i (S.sphere n x))
  preserves_sphere n := by
    by_cases h : n = some (i, S.m i)
    · rw [h, stepSphere_new]; exact S.preserves_newSphere i
    · rw [stepSphere, if_neg h]
      exact S.preserves_old_comp i (S.isLocalDiffeomorph_sphere n) (S.preserves_sphere n)
  injective_sphere n := by
    by_cases h : n = some (i, S.m i)
    · rw [h, stepSphere_new]; exact S.newSphere_injective i
    · rw [stepSphere, if_neg h]; exact (S.old_injective i).comp (S.injective_sphere n)
  escape j x := by
    rcases S.exists_eq_newPlane_or_old i x with ⟨⟨a₀, b₀⟩, rfl⟩ | ⟨y, rfl⟩
    swap
    · obtain ⟨N, hN, R, hR⟩ := S.escape j y
      by_cases h : j = i
      · subst h
        refine ⟨S.old j '' N, (S.isOpenEmbedding_old j).image_mem_nhds.2 hN,
          (|R| + 1) ^ (S.m j + 2), fun p hp hpR ⟨z, hzN, hz⟩ => ?_⟩
        rw [stepArm_self] at hz
        rw [stepLength_self] at hp
        obtain ⟨hp0, rfl⟩ := (S.newPlane_eq_old_iff j).1 hz.symm
        refine hR _ (by rwa [transverse_blowup _ hp0]) ?_ hzN
        simp only [blowup, norm_inv]
        by_contra hlt
        have h1 : ‖p.1‖⁻¹ < |R| + 1 := lt_of_lt_of_le (not_le.1 hlt) (by linarith [le_abs_self R])
        have h2 : (|R| + 1)⁻¹ ≤ ‖p.1‖ := (inv_lt_comm₀ (norm_pos_iff.2 hp0) (by positivity)).1 h1
          |>.le
        have h3 : 1 ≤ ‖p.2‖ :=
          le_trans (one_le_pow₀ (by linarith [abs_nonneg R])) hpR
        have h4 : ((|R| + 1)⁻¹) ^ (S.m j + 2) * ‖p.2‖ ≤
            ‖p.1‖ ^ (S.m j + 2) * ‖p.2‖ ^ (S.m j + 1) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) h2 _) (le_self_pow₀ h3 (by omega))
            (by positivity) (by positivity)
        have h5 : 1 ≤ ((|R| + 1)⁻¹) ^ (S.m j + 2) * ‖p.2‖ := by
          rw [inv_pow, ← div_eq_inv_mul, one_le_div (by positivity)]
          exact hpR
        simp only [transverse, norm_mul, norm_pow] at hp
        linarith
      · refine ⟨S.old i '' N, (S.isOpenEmbedding_old i).image_mem_nhds.2 hN, R,
          fun p hp hpR ⟨z, hzN, hz⟩ => ?_⟩
        rw [stepArm_of_ne _ _ h] at hz
        rw [stepLength_of_ne _ _ h] at hp
        exact hR p hp hpR (S.old_injective i hz ▸ hzN)
    by_cases ha : a₀ = 0
    · subst ha
      have hc : Continuous fun q : ℂ × ℂ => ‖transverse (S.m i + 1) q‖ := by
        unfold transverse
        fun_prop
      refine ⟨S.newPlane i '' ({q | ‖q.2‖ < ‖b₀‖ + 1} ∩
          {q | ‖transverse (S.m i + 1) q‖ < 1 / 4}),
        ((S.isOpenEmbedding_newPlane i).isOpenMap _
          ((isOpen_lt continuous_snd.norm continuous_const).inter
            (isOpen_lt hc continuous_const))).mem_nhds
          ⟨(0, b₀), ⟨by simp, by simp [transverse_axis]⟩, rfl⟩,
        ‖b₀‖ + 1, fun p hp hpR ⟨q, ⟨hq1, hq2⟩, hq⟩ => ?_⟩
      by_cases h : j = i
      · subst h
        rw [stepArm_self] at hq
        rw [S.newPlane_injective j hq] at hq1
        exact absurd hpR (not_le.2 hq1)
      · rw [stepArm_of_ne _ _ h] at hq
        rw [stepLength_of_ne _ _ h] at hp
        obtain ⟨hq0, e⟩ := (S.newPlane_eq_old_iff i).1 hq
        exact h (S.eq_of_arm_eq_arm i j _ p (by rw [transverse_blowup _ hq0]; exact hq2.le) hp e).symm
    · obtain ⟨N, hN, R, hR⟩ := S.escape j (S.arm i (blowup (a₀, b₀)))
      rw [S.newPlane_of_ne i (p := (a₀, b₀)) ha]
      by_cases h : j = i
      · subst h
        refine ⟨S.newPlane j '' {q | ‖q.2‖ < ‖b₀‖ + 1}, ?_, ‖b₀‖ + 1,
          fun p _ hpR ⟨q, hq1, hq⟩ => ?_⟩
        · rw [← S.newPlane_of_ne j (p := (a₀, b₀)) ha]
          exact ((S.isOpenEmbedding_newPlane j).isOpenMap _
            (isOpen_lt (by fun_prop) continuous_const)).mem_nhds ⟨(a₀, b₀), by simp, rfl⟩
        · rw [stepArm_self] at hq
          rw [S.newPlane_injective j hq] at hq1
          exact absurd hpR (not_le.2 hq1)
      · refine ⟨S.old i '' N, (S.isOpenEmbedding_old i).image_mem_nhds.2 hN, R,
          fun p hp hpR ⟨z, hzN, hz⟩ => ?_⟩
        rw [stepArm_of_ne _ _ h] at hz
        rw [stepLength_of_ne _ _ h] at hp
        exact hR p hp hpR (S.old_injective i hz ▸ hzN)
  eq_of_arm_eq_arm j j' p p' hp hp' e := by
    have key : ∀ j, j ≠ i → ∀ p p', ‖transverse (S.m i + 1) p‖ ≤ 1 / 4 →
        ‖transverse (S.m j) p'‖ ≤ 1 / 4 → S.newPlane i p ≠ S.old i (S.arm j p') := by
      intro j hj p p' hp hp' h
      obtain ⟨h0, h'⟩ := (S.newPlane_eq_old_iff i).1 h
      exact hj (S.eq_of_arm_eq_arm i j _ p' (by rwa [transverse_blowup _ h0]) hp' h').symm
    by_cases h : j = i <;> by_cases h' : j' = i
    · rw [h, h']
    · subst h
      rw [stepArm_self, stepArm_of_ne _ _ h'] at e
      rw [stepLength_self] at hp
      rw [stepLength_of_ne _ _ h'] at hp'
      exact absurd e (key j' h' p p' hp hp')
    · subst h'
      rw [stepArm_self, stepArm_of_ne _ _ h] at e
      rw [stepLength_self] at hp'
      rw [stepLength_of_ne _ _ h] at hp
      exact absurd e.symm (key j h p' p hp' hp)
    · rw [stepArm_of_ne _ _ h, stepArm_of_ne _ _ h'] at e
      rw [stepLength_of_ne _ _ h] at hp
      rw [stepLength_of_ne _ _ h'] at hp'
      exact S.eq_of_arm_eq_arm j j' p p' hp hp' (S.old_injective i e)
  arm_eq j a b ha hb := by
    by_cases h : j = i
    · subst h
      rw [stepArm_self, stepLength_self, stepSphere_none,
        S.newPlane_of_ne j (p := (a, b)) ha, Function.comp_apply]
      refine congrArg (S.old j) ?_
      rw [show blowup (a, b) = (b * a ^ 2, a⁻¹) from rfl,
        S.arm_eq j _ _ (mul_ne_zero hb (pow_ne_zero 2 ha)) (inv_ne_zero ha)]
      refine congrArg (fun q => S.sphere none (Ruled.inr (basePoint j q))) (Prod.ext ?_ ?_)
      · exact transverse_blowup (S.m j) (p := (a, b)) ha
      · change (b * a ^ 2) ^ (-(S.m j : ℤ)) * a⁻¹ ^ (1 - (S.m j : ℤ)) =
          a ^ (-((S.m j + 1 : ℕ) : ℤ)) * b ^ (1 - ((S.m j + 1 : ℕ) : ℤ))
        push_cast
        rw [show (1 - ((S.m j : ℤ) + 1)) = -(S.m j : ℤ) by ring,
          show (-((S.m j : ℤ) + 1)) = -(S.m j : ℤ) + -1 by ring, mul_zpow, inv_zpow',
          neg_sub, sub_eq_add_neg (S.m j : ℤ), zpow_add₀ ha, zpow_add₀ ha, zpow_neg a (S.m j),
          ← zpow_natCast a 2, ← zpow_mul]
        field_simp
        push_cast
        rw [← zpow_natCast (a ^ (S.m j : ℤ)) 2, ← zpow_mul, ← zpow_add₀ ha]
        ring_nf
        simp
    · simp only [stepArm_of_ne _ _ h, stepLength_of_ne _ _ h, stepSphere_none,
        Function.comp_apply, S.arm_eq j a b ha hb]
  arm_zero j a := by
    by_cases h : j = i
    · subst h
      rw [stepArm_self, stepLength_self, parent_succ, stepSphere_new]
      rfl
    · rw [stepArm_of_ne _ _ h, stepLength_of_ne _ _ h, stepSphere_old _ _ (isNode_parent le_rfl),
        Function.comp_apply, S.arm_zero, Function.comp_apply]
  arm_axis j b n hn h := by
    by_cases hj : j = i
    · subst hj
      rw [stepArm_self] at h
      rw [stepLength_self, parent_succ]
      rcases isNode_update_iff.1 hn with hn | rfl
      · rw [stepSphere_old _ _ hn] at h
        obtain ⟨x, -, hx⟩ := h
        exact absurd hx.symm (S.newPlane_zero_ne_old j b _)
      · rw [stepSphere_new] at h
        obtain ⟨x, hx, e⟩ := h
        rw [← newSphere_inl] at e
        rw [S.newSphere_injective j e, Ruled.inl_mem_zeroSection] at hx
        exact ⟨hx, rfl⟩
    · rw [stepArm_of_ne _ _ hj] at h
      rw [stepLength_of_ne _ _ hj]
      rcases isNode_update_iff.1 hn with hn | rfl
      · rw [stepSphere_old _ _ hn] at h
        obtain ⟨x, hx, e⟩ := h
        exact S.arm_axis j b n hn ⟨x, hx, S.old_injective i e⟩
      · rw [stepSphere_new] at h
        obtain ⟨x, hx, e⟩ := h
        rcases S.newSphere_mem_zeroSection i hx with h' | ⟨B, -, h'⟩
        · exact absurd (h'.symm.trans e) (S.newPlane_zero_ne_old i 0 _)
        · exact absurd (S.old_injective i (h'.symm.trans e)) (S.arm_axis_ne i hj b B)
  axis_notMem_free j b p hp e := by
    rw [stepSphere_none] at e
    by_cases h : j = i
    · subst h
      rw [stepArm_self] at e
      exact S.newPlane_zero_ne_old j b _ e
    · rw [stepArm_of_ne _ _ h] at e
      exact S.axis_notMem_free j b p hp (S.old_injective i e)
  sphere_notMem_free n hn x hx p hp e := by
    rw [stepSphere_none] at e
    rcases isNode_update_iff.1 hn with hn | rfl
    · rw [stepSphere_old _ _ hn] at e
      exact S.sphere_notMem_free n hn x hx p hp (S.old_injective i e)
    · rw [stepSphere_new] at e
      rcases S.newSphere_mem_zeroSection i hx with h' | ⟨B, -, h'⟩
      · exact S.newPlane_zero_ne_old i 0 _ (h'.symm.trans e)
      · exact S.axis_notMem_free i B p hp (S.old_injective i (h'.symm.trans e))
  sphere_crossing j k a hk := by
    by_cases hj : j = i
    · subst hj
      rw [stepLength_self] at hk
      rw [stepSphere_old _ _ (isNode_parent (Nat.lt_succ_iff.1 hk))]
      rcases (Nat.lt_succ_iff.1 hk).lt_or_eq with hk' | rfl
      · rw [stepSphere_old _ _ (show IsNode S.m (some (j, k)) from hk'), Function.comp_apply,
          Function.comp_apply, S.sphere_crossing j k a hk']
      · rw [stepSphere_new, newSphere_inr, Function.comp_apply, S.arm_zero]
    · rw [stepLength_of_ne _ _ hj] at hk
      rw [stepSphere_old _ _ (isNode_parent hk.le),
        stepSphere_old _ _ (show IsNode S.m (some (j, k)) from hk), Function.comp_apply,
        Function.comp_apply, S.sphere_crossing j k a hk]
  inter_spheres n n' hn hn' hne x hx x' hx' e := by
    rcases isNode_update_iff.1 hn with hn | rfl <;> rcases isNode_update_iff.1 hn' with hn' | rfl
    · rw [stepSphere_old _ _ hn, stepSphere_old _ _ hn'] at e
      obtain ⟨j, k, h1, h2⟩ :=
        S.inter_spheres n n' hn hn' hne x hx x' hx' (S.old_injective i e)
      refine ⟨j, k, ?_, h2⟩
      have hjk : IsNode S.m (some (j, k)) := by
        rcases h2 with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact hn
        · exact hn'
      rw [stepSphere_old _ _ hn, stepSphere_old _ _ hjk]
      exact congrArg (S.old i) h1
    · rw [stepSphere_old _ _ hn, stepSphere_new] at e
      obtain ⟨h1, h2⟩ := S.newSphere_eq_old_sphere i hn hx' hx e.symm
      refine ⟨i, S.m i, ?_, Or.inr ⟨rfl, h2⟩⟩
      rw [stepSphere_old _ _ hn, stepSphere_new, ← h1]
      exact e
    · rw [stepSphere_old _ _ hn', stepSphere_new] at e
      obtain ⟨h1, h2⟩ := S.newSphere_eq_old_sphere i hn' hx hx' e
      exact ⟨i, S.m i, by rw [stepSphere_new]; exact h1, Or.inl ⟨rfl, h2⟩⟩
    · exact absurd rfl hne
  cover x := by
    have new_mem : ∀ y ∈ Ruled.zeroSection, ∃ n, IsNode (S.stepLength i) n ∧
        S.newSphere i y ∈ S.stepSphere i n '' Ruled.zeroSection := fun y hy =>
      ⟨some (i, S.m i), isNode_update_iff.2 (Or.inr rfl), y, hy, by rw [stepSphere_new]⟩
    have hold : ∀ y, (∃ n, IsNode (S.stepLength i) n ∧
          S.old i y ∈ S.stepSphere i n '' Ruled.zeroSection) ∨
        (∃ p ∈ centralFree, S.old i y = S.stepSphere i none (Ruled.inr p)) ∨
          ∃ j, ∃ b ≠ 0, S.old i y = S.stepArm i j (0, b) := by
      intro y
      rcases S.cover y with ⟨n, hn, z, hz, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨j, b, hb, rfl⟩
      · exact Or.inl ⟨n, isNode_update_iff.2 (Or.inl hn), z, hz, by rw [stepSphere_old _ _ hn]; rfl⟩
      · exact Or.inr (Or.inl ⟨p, hp, by rw [stepSphere_none]; rfl⟩)
      · by_cases hj : j = i
        · subst hj
          rw [← newSphere_inr]
          exact Or.inl (new_mem _ (Ruled.inr_mem_zeroSection.2 rfl))
        · exact Or.inr (Or.inr ⟨j, b, hb, by rw [stepArm_of_ne _ _ hj]; rfl⟩)
    rcases S.exists_eq_newPlane_or_old i x with ⟨⟨a, b⟩, rfl⟩ | ⟨y, rfl⟩
    · by_cases ha : a = 0
      · subst ha
        by_cases hb : b = 0
        · subst hb
          exact Or.inl (new_mem _ (Ruled.inl_mem_zeroSection (p := ((0 : ℂ), (0 : ℂ))) |>.2 rfl))
        · exact Or.inr (Or.inr ⟨i, b, hb, by rw [stepArm_self]⟩)
      · rw [S.newPlane_of_ne i (p := (a, b)) ha]
        exact hold _
    · exact hold y
  exists_isCompact := by
    obtain ⟨K, hK, hcov⟩ := S.exists_isCompact
    refine ⟨S.old i '' K ∪
        S.newPlane i '' (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1),
      (hK.image (S.isOpenEmbedding_old i).continuous).union
        (((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)).image
          (S.isOpenEmbedding_newPlane i).continuous), fun x hx => ?_⟩
    have tail : ∀ q : ℂ × ℂ, ‖q.1‖ ≤ 1 → ‖transverse (S.m i + 1) q‖ ≤ 1 / 4 →
        S.newPlane i q ∈ S.old i '' K ∪
            S.newPlane i '' (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1) ∨
          ∃ j p, ‖transverse (S.stepLength i j) p‖ ≤ 1 / 4 ∧ 1 ≤ ‖p.2‖ ∧
            S.newPlane i q = S.stepArm i j p := by
      intro q h1 h2
      rcases le_total ‖q.2‖ 1 with h | h
      · exact Or.inl (Or.inr ⟨q, ⟨by simpa using h1, by simpa using h⟩, rfl⟩)
      · exact Or.inr ⟨i, q, by rwa [stepLength_self], h, by rw [stepArm_self]⟩
    have hold : ∀ y, ‖S.val y 0‖ ^ 4 + ‖S.val y 1‖ ^ 6 + ‖S.val y 2‖ ^ 10 ≤ 1 →
        S.old i y ∈ S.old i '' K ∪
            S.newPlane i '' (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1) ∨
          ∃ j p, ‖transverse (S.stepLength i j) p‖ ≤ 1 / 4 ∧ 1 ≤ ‖p.2‖ ∧
            S.old i y = S.stepArm i j p := by
      intro y hy
      rcases hcov y hy with h | ⟨j, p, h1, h2, rfl⟩
      · exact Or.inl (Or.inl ⟨y, h, rfl⟩)
      by_cases hj : j = i
      · subst hj
        have hp : p.2 ≠ 0 := fun h => by simp [h] at h2; linarith
        have e : S.newPlane j (blowdown p) = S.old j (S.arm j p) :=
          (S.newPlane_eq_old_iff j).2 ⟨blowdown_fst_ne_zero hp, by rw [blowup_blowdown hp]⟩
        rw [← e]
        refine tail _ ?_ ?_
        · simpa [blowdown] using inv_le_one_of_one_le₀ h2
        · rw [← transverse_blowup _ (blowdown_fst_ne_zero hp), blowup_blowdown hp]
          exact h1
      · exact Or.inr ⟨j, p, by rwa [stepLength_of_ne _ _ hj], h2, by rw [stepArm_of_ne _ _ hj]; rfl⟩
    rcases S.exists_eq_newPlane_or_old i x with ⟨⟨a, b⟩, rfl⟩ | ⟨y, rfl⟩
    · by_cases ha : a = 0
      · exact tail (a, b) (by simp [ha]) (by simp [ha, transverse])
      · rw [S.newPlane_of_ne i (p := (a, b)) ha] at hx ⊢
        simp only [newVal_old _ hi] at hx
        exact hold _ hx
    · simp only [newVal_old _ hi] at hx
      exact hold y hx

end Stage

/-- A property of the first stage that passes to prolonged stages holds for a stage whose arms
have the lengths of `E₈`. -/
theorem Stage.induction {P : Stage → Prop} (h0 : P baseStage)
    (hs : ∀ (S : Stage) (i : Fin 3) (hi : S.m i < bound i), P S → P (S.step hi)) :
    ∃ S : Stage, S.m = bound ∧ P S := by
  have key : ∀ d (S : Stage), P S → ∑ i, (bound i - S.m i) = d → ∃ T : Stage, T.m = bound ∧ P T := by
    intro d
    induction d with
    | zero =>
      intro S hS h
      refine ⟨S, funext fun i => le_antisymm (S.m_le i) ?_, hS⟩
      have := (Finset.sum_eq_zero_iff.1 h) i (Finset.mem_univ i)
      omega
    | succ d ih =>
      intro S hS h
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
        (f := fun i => bound i - S.m i) (by omega)
      have hi' : S.m i < bound i := by omega
      refine ih (S.step hi') (hs S i hi' hS) ?_
      change ∑ j, (bound j - Function.update S.m i (S.m i + 1) j) = d
      rw [Fin.sum_univ_three] at h ⊢
      fin_cases i <;> simp at hi' ⊢ <;> omega
  exact key _ baseStage h0 rfl

end EightResolution

end Manifold3
