/-
Moving the marks inside their discs.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Discs
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Deformation.Interpolation
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Deformation.Transfer

/-!
# Moving the marks

For parameters near `w₀` a diffeomorphism of small dilatation of the curve, the identity outside
the discs at the marks, carries the marks of one parameter to those of the other.

## Main definitions

* `CoverDiscs.markDisc`, `CoverDiscs.moveDiscs`.

## Main results

* `CoverDiscs.eventually_markMove`.
-/

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli.CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} (F : CoverDiscs C)

/-- The closed unit disc at a mark. -/
def markDisc (i : Fin n) : Set C.carrier :=
  (F.coord (.inr i)).symm '' closedBall 0 1

open scoped Classical in
/-- Maps of the plane, applied in the discs at the marks. -/
def moveDiscs (T : Fin n → ℂ → ℂ) (x : C.carrier) : C.carrier :=
  if h : ∃ i, x ∈ F.markDisc i then
    (F.coord (.inr h.choose)).symm (T h.choose (F.coord (.inr h.choose) x))
  else x

variable {F}

/-- In a disc at a mark the moved point is read in the coordinate. -/
theorem moveDiscs_symm {T : Fin n → ℂ → ℂ} (hT : ∀ i z, 1 < ‖z‖ → T i z = z) (i : Fin n)
    {z : ℂ} (hz : ‖z‖ ≤ 2) :
    F.moveDiscs T ((F.coord (.inr i)).symm z) = (F.coord (.inr i)).symm (T i z) := by
  by_cases h : ∃ j, (F.coord (.inr i)).symm z ∈ F.markDisc j
  · rw [moveDiscs, dif_pos h]
    obtain ⟨v, hv, e⟩ := h.choose_spec
    obtain ⟨e', -⟩ :=
      F.eq_of_symm_eq ((mem_closedBall_zero_iff.1 hv).trans one_le_two) hz e
    rw [Sum.inr_injective e', (F.coord_symm hz).2]
  · rw [moveDiscs, dif_neg h, hT i z]
    exact not_le.1 fun hz1 => h ⟨i, z, mem_closedBall_zero_iff.2 hz1, rfl⟩

/-- A point outside the discs is not moved. -/
theorem moveDiscs_of_notMem {T : Fin n → ℂ → ℂ} {x : C.carrier} (hx : ∀ i, x ∉ F.markDisc i) :
    F.moveDiscs T x = x :=
  dif_neg (not_exists.2 hx)

/-- A point is fixed or moved inside one disc. -/
theorem moveDiscs_eq_or {T : Fin n → ℂ → ℂ} (hT : ∀ i z, 1 < ‖z‖ → T i z = z)
    (hT' : ∀ i z, ‖z‖ ≤ 1 → ‖T i z‖ ≤ 1) (x : C.carrier) :
    F.moveDiscs T x = x ∨ ∃ i, x ∈ F.markDisc i ∧ F.moveDiscs T x ∈ F.markDisc i := by
  by_cases h : ∃ i, x ∈ F.markDisc i
  · obtain ⟨i, z, hz, rfl⟩ := h
    rw [mem_closedBall_zero_iff] at hz
    refine Or.inr ⟨i, ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩, ?_⟩
    rw [moveDiscs_symm hT i (hz.trans one_le_two)]
    exact ⟨_, mem_closedBall_zero_iff.2 (hT' i z hz), rfl⟩
  · exact Or.inl (moveDiscs_of_notMem (not_exists.1 h))

/-- Inverse maps give inverse moves. -/
theorem moveDiscs_moveDiscs {T T' : Fin n → ℂ → ℂ} (hT : ∀ i z, 1 < ‖z‖ → T i z = z)
    (hT' : ∀ i z, ‖z‖ ≤ 1 → ‖T' i z‖ ≤ 1) (hT'' : ∀ i z, 1 < ‖z‖ → T' i z = z)
    (hinv : ∀ i z, T i (T' i z) = z) (x : C.carrier) :
    F.moveDiscs T (F.moveDiscs T' x) = x := by
  by_cases h : ∃ i, x ∈ F.markDisc i
  · obtain ⟨i, z, hz, rfl⟩ := h
    rw [mem_closedBall_zero_iff] at hz
    rw [moveDiscs_symm hT'' i (hz.trans one_le_two),
      moveDiscs_symm hT i ((hT' i z hz).trans one_le_two), hinv]
  · rw [moveDiscs_of_notMem (not_exists.1 h), moveDiscs_of_notMem (not_exists.1 h)]

variable (F) in
/-- The discs at the marks lie in the core and miss the collars. -/
theorem markDisc_subset (i : Fin n) :
    F.markDisc i ⊆ F.core ∧ ∀ s, Disjoint (F.markDisc i) (F.collar s) := by
  refine ⟨?_, fun s => disjoint_left.2 ?_⟩ <;> rintro _ ⟨z, hz, rfl⟩ <;>
    rw [mem_closedBall_zero_iff] at hz
  · exact (F.symm_mem_core_iff (hz.trans one_le_two)).2 fun h => absurd h (by simp)
  · rintro ⟨v, hv, e⟩
    exact Sum.inl_ne_inr
      (F.eq_of_symm_eq (mem_ball_zero_iff.1 hv.1).le (hz.trans one_le_two) e).1

variable (F) in
/-- **Moving the marks.** -/
theorem eventually_markMove {w₀ : Param F.crit C.nodes n} (hw₀ : ‖w₀‖ < 1 / 8) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ w in 𝓝 w₀, ∃ Φ : C.carrier → C.carrier, Bijective Φ ∧
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Φ ∧ HasDilatationLE Φ univ ε ∧
      (∀ x, Φ x = x ∨ ∃ i, x ∈ F.markDisc i ∧ Φ x ∈ F.markDisc i) ∧
      ∀ i, Φ ((F.coord (.inr i)).symm (w₀.2.2 i)) = (F.coord (.inr i)).symm (w.2.2 i) := by
  let χ : ContDiffBump (0 : ℂ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hG : ∀ i, ∀ᶠ w in 𝓝 w₀, ∃ T : ℂ ≃ₜ ℂ, ContDiff ℝ 1 T ∧ HasDilatationLE T univ ε ∧
      T (w₀.2.2 i) = w.2.2 i ∧ ∀ z, 1 / 2 ≤ ‖z‖ → T z = z := by
    intro i
    filter_upwards [eventually_interpolation (χ := χ) (O := univ)
      (g := fun (w : Param F.crit C.nodes n) z => z + (w.2.2 i - w₀.2.2 i)) isOpen_univ
      (Eventually.of_forall fun w => (differentiableOn_id.add_const _))
      (fun z _ => by
        exact (continuous_snd.add (Continuous.sub (by fun_prop) continuous_const)).continuousAt)
      (fun z _ => by simp) χ.contDiff χ.hasCompactSupport (subset_univ _) hε
      (show (0 : ℝ) < 1 by norm_num)] with w ⟨T, hT, hT1, hT0, _, hdil⟩
    refine ⟨T, hT, hdil, ?_, fun z hz => hT0 z (χ.zero_of_le_dist (by simpa [χ] using hz))⟩
    rw [hT1 _ (χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2
      ((Param.norm_mark_lt hw₀ i).le.trans (by norm_num [χ]))))]
    exact add_sub_cancel _ _
  filter_upwards [eventually_all.2 hG] with w hw
  choose T hT hdil hTw hTid using hw
  have hfix : ∀ i z, 1 < ‖z‖ → T i z = z := fun i z hz => hTid i z (by linarith)
  have hfix' : ∀ i z, 1 < ‖z‖ → (T i).symm z = z := fun i z hz =>
    (T i).symm_apply_eq.2 (hfix i z hz).symm
  have hball : ∀ i z, ‖z‖ ≤ 1 → ‖T i z‖ ≤ 1 := fun i z hz => not_lt.1 fun h =>
    (h.trans_eq (congrArg norm ((T i).injective (hfix i _ h)))).not_ge hz
  have hball' : ∀ i z, ‖z‖ ≤ 1 → ‖(T i).symm z‖ ≤ 1 := fun i z hz => not_lt.1 fun h =>
    h.not_ge (by rwa [← hfix i _ h, (T i).apply_symm_apply] at *)
  set Φ := F.moveDiscs fun i => T i
  have hbij : Bijective Φ := bijective_iff_has_inverse.2 ⟨F.moveDiscs fun i => (T i).symm,
    moveDiscs_moveDiscs hfix' hball hfix fun i z => (T i).symm_apply_apply z,
    moveDiscs_moveDiscs hfix hball' hfix' fun i z => (T i).apply_symm_apply z⟩
  have hloc : ∀ x, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Φ x ∧ HasDilatationLE Φ {x} ε := by
    intro x
    by_cases h : ∃ i, x ∈ (F.coord (.inr i)).symm '' ball 0 2
    · obtain ⟨i, z, hz, rfl⟩ := h
      have hz' : ‖z‖ < 2 := mem_ball_zero_iff.1 hz
      have hTz : ‖T i z‖ ≤ 2 := by
        by_cases h1 : ‖z‖ ≤ 1
        · exact (hball i z h1).trans one_le_two
        · rw [hfix i z (not_le.1 h1)]
          exact hz'.le
      have hπ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (F.coord (.inr i)).symm
          (F.coord (.inr i)).symm.source :=
        (F.contMDiffOn_coord_symm _).mdifferentiableOn (by simp)
      refine contMDiffAt_hasDilatationLE_of_coordinates hπ hπ
        (F.closedBall_subset _ (mem_closedBall_zero_iff.2 hz'.le))
        (F.closedBall_subset _ (mem_closedBall_zero_iff.2 hTz))
        (hT i).contMDiff.contMDiffAt ?_ ((hdil i).mono (subset_univ _) le_rfl)
      filter_upwards [isOpen_ball.mem_nhds hz] with v hv
      exact moveDiscs_symm hfix i (mem_ball_zero_iff.1 hv).le
    · have hU : IsOpen (⋃ i, F.markDisc i)ᶜ :=
        (isClosed_iUnion_of_finite fun i =>
          (F.isCompact_closedDisc _ one_le_two).isClosed).isOpen_compl
      have hx : x ∈ (⋃ i, F.markDisc i)ᶜ := fun hx => by
        obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hx
        exact h ⟨i, z, closedBall_subset_ball one_lt_two hz, rfl⟩
      have he : Φ =ᶠ[𝓝 x] id := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact moveDiscs_of_notMem fun i hi => hy (mem_iUnion.2 ⟨i, hi⟩)
      refine ⟨contMDiffAt_id.congr_of_eventuallyEq he, fun y hy L hL => ?_⟩
      obtain rfl := mem_singleton_iff.1 hy
      exact hasDilatationLE_of_isOpenEmbedding mdifferentiable_id IsOpenEmbedding.id univ hε.le _
        (mem_univ _) L (hL.trans he.mfderiv_eq)
  refine ⟨Φ, hbij, fun x => (hloc x).1, fun x _ => (hloc x).2 x rfl,
    moveDiscs_eq_or hfix hball, fun i => ?_⟩
  rw [show Φ = F.moveDiscs fun i => T i from rfl,
    moveDiscs_symm hfix i ((Param.norm_mark_lt hw₀ i).le.trans (by norm_num))]
  exact congrArg _ (hTw i)

end StableMappingClass.Moduli.CoverDiscs
