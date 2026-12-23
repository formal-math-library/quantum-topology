import Canon.Other.Proofs.Lemmas.Manifold.ProductBox
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.AdaptedFlows
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Differentials
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerAttach
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Raising a level above a height

A compact part of the zeros of a function is cut out by a second function being non-negative, and
below a height some vector tangent to the zeros raises the height and the second function. Then
the part shrinks onto what lies above the height, and below it only boundary points can have least
height among their neighbours.

## Main results

* `Canon.nonempty_homotopyEquiv_level_above`
* `Canon.exists_lt_of_level_raise`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff unitInterval ContinuousMap

namespace Canon

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {F f H : N → ℝ} {O A : Set N} {c : ℝ}

open Sutured in
/-- A flow that keeps the zeros, raises the height at unit speed and raises the bound. -/
theorem exists_flow_level_raise (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H) (hc : IsCompact A)
    (hmove : ∀ x ∈ A, H x ≤ c →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (F y, H y)) x) ∧
      ∃ v, mvfderiv (𝓡 3) F x v = 0 ∧ mvfderiv (𝓡 3) H x v = 1 ∧ 0 < mvfderiv (𝓡 3) f x v) :
    ∃ (Φ : ℝ → N → N) (X : N → EuclideanSpace ℝ (Fin 3)) (V : Set N), IsFlowOf Φ X ∧ IsOpen V ∧
      A ∩ {x | H x ≤ c} ⊆ V ∧ ∀ y ∈ V, mvfderiv (𝓡 3) F y (X y) = 0 ∧
        mvfderiv (𝓡 3) H y (X y) = 1 ∧ 0 < mvfderiv (𝓡 3) f y (X y) := by
  have hd : ∀ {q : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q → ∀ y,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) q y := fun hq y => (hq y).mdifferentiableAt (by simp)
  refine exists_flow_mem_of_local (hc.inter_right (isClosed_le hH.continuous continuous_const))
    (fun y => {v | mvfderiv (𝓡 3) F y v = 0 ∧ mvfderiv (𝓡 3) H y v = 1 ∧
      0 < mvfderiv (𝓡 3) f y v}) (fun y => ?_) fun x hx => ?_
  · intro v hv w hw s t hs ht hst
    simp only [mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hv hw ⊢
    refine ⟨by rw [hv.1, hw.1]; ring, by rw [hv.2.1, hw.2.1, mul_one, mul_one, hst], ?_⟩
    rcases hs.eq_or_lt with rfl | hs'
    · rw [zero_mul, zero_add, show t = 1 by linarith, one_mul]
      exact hw.2.2
    · exact add_pos_of_pos_of_nonneg (mul_pos hs' hv.2.2) (mul_nonneg ht hw.2.2.le)
  obtain ⟨hsur, v, hvF, hvH, hvf⟩ := hmove x hx.1 hx.2
  have hFH := hF.prodMk_space hH
  by_cases htri : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun y => ((F y, H y), f y)) x)
  · obtain ⟨U, Y, hU, hxU, -, hY, hYv⟩ := exists_local_field_mfderiv_eq isOpen_univ
      (hFH.prodMk_space hf).contMDiffOn (mem_univ x) htri ((((0 : ℝ), (1 : ℝ)), (1 : ℝ)))
    refine ⟨U, Y, hU, hxU, hY, fun y hy => ?_⟩
    have h := (mfderiv_pair_apply ((hFH y).mdifferentiableAt (by simp)) (hd hf y) (Y y)).symm.trans
      (hYv y hy)
    have h' := (mfderiv_pair_apply (hd hF y) (hd hH y) (Y y)).symm.trans (congrArg Prod.fst h)
    exact ⟨congrArg Prod.fst h', congrArg Prod.snd h',
      one_pos.trans_eq (congrArg Prod.snd h).symm⟩
  obtain ⟨U, Y, hU, hxU, -, hY, hYv⟩ := exists_local_field_mfderiv_eq isOpen_univ
    hFH.contMDiffOn (mem_univ x) hsur (((0 : ℝ), (1 : ℝ)))
  have hval : ∀ y ∈ U, mvfderiv (𝓡 3) F y (Y y) = 0 ∧ mvfderiv (𝓡 3) H y (Y y) = 1 :=
    fun y hy =>
      have h := (mfderiv_pair_apply (hd hF y) (hd hH y) (Y y)).symm.trans (hYv y hy)
      ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  -- without a third direction all solutions raise the bound alike
  have hsame : mvfderiv (𝓡 3) f x (Y x) = mvfderiv (𝓡 3) f x v := by
    by_contra hne
    refine htri ?_
    rintro ⟨p, t⟩
    obtain ⟨w, hw⟩ := hsur p
    have hwp := (mfderiv_pair_apply (hd hF x) (hd hH x) w).symm.trans hw
    let a : EuclideanSpace ℝ (Fin 3) := Y x
    let b : EuclideanSpace ℝ (Fin 3) := v
    let u : EuclideanSpace ℝ (Fin 3) := w
    let DF : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mvfderiv (𝓡 3) F x
    let DH : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mvfderiv (𝓡 3) H x
    let Df : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mvfderiv (𝓡 3) f x
    have hn : Df (a - b) ≠ 0 := by rw [map_sub, sub_ne_zero]; exact hne
    let k : ℝ := ((show ℝ from t) - Df u) / Df (a - b)
    refine ⟨u + k • (a - b), (mfderiv_pair_apply ((hFH x).mdifferentiableAt (by simp))
      (hd hf x) _).trans ?_⟩
    refine Prod.ext ?_ ?_
    · refine (mfderiv_pair_apply (hd hF x) (hd hH x) _).trans ?_
      show ((DF (u + k • (a - b)), DH (u + k • (a - b))) : ℝ × ℝ) = p
      rw [map_add, map_add, map_smul, map_smul, map_sub, map_sub,
        show DF a = 0 from (hval x hxU).1, show DF b = 0 from hvF,
        show DH a = 1 from (hval x hxU).2, show DH b = 1 from hvH, sub_self, sub_self, smul_zero,
        add_zero, add_zero]
      exact hwp
    · show Df (u + k • (a - b)) = t
      rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hn, add_sub_cancel]
  have hcf := continuousOn_mfderiv_apply hU hf.contMDiffOn hY
  refine ⟨_, Y, hcf.isOpen_inter_preimage hU isOpen_Ioi,
    ⟨hxU, (hvf.trans_eq hsame.symm : (0 : ℝ) < mvfderiv (𝓡 3) f x (Y x))⟩,
    hY.mono inter_subset_left, fun y hy => ⟨(hval y hy.1).1, (hval y hy.1).2, hy.2⟩⟩

omit [T2Space N] [SigmaCompactSpace N] in
/-- Short orbits of such a flow from a point of the part. -/
theorem exists_forall_orbit_level_raise (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H) (hO : IsOpen O)
    (hA : A = {x | x ∈ O ∧ 0 ≤ f x ∧ F x = 0}) {Φ : ℝ → N → N}
    {X : N → EuclideanSpace ℝ (Fin 3)} (hΦ : IsFlowOf Φ X) {V : Set N} (hV : IsOpen V)
    (hXV : ∀ y ∈ V, mvfderiv (𝓡 3) F y (X y) = 0 ∧ mvfderiv (𝓡 3) H y (X y) = 1 ∧
      0 < mvfderiv (𝓡 3) f y (X y)) {w : N} (hw : w ∈ A) (hwV : w ∈ V) :
    ∃ ρ > (0 : ℝ), ∀ r, |r| ≤ ρ → H (Φ r w) = H w + r ∧ (0 ≤ r ∨ 0 < f w → Φ r w ∈ A) := by
  subst hA
  have hc : Continuous fun r : ℝ => Φ r w :=
    hΦ.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
  have hw0 : Φ 0 w = w := hΦ.map_zero w
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), Φ r w ∈ V ∩ O ∧ (0 < f w → 0 < f (Φ r w)) := by
    refine ((hc.tendsto' 0 w hw0).eventually_mem ((hV.inter hO).mem_nhds ⟨hwV, hw.1⟩)).and ?_
    by_cases h : 0 < f w
    · exact (((hf.continuous.comp hc).tendsto' 0 (f w) (congrArg f hw0)).eventually_const_lt h).mono
        fun r hr _ => hr
    · exact Eventually.of_forall fun r h' => absurd h' h
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ρ / 2, half_pos hρ, fun r hr => ?_⟩
  have hin : ∀ s ∈ uIcc 0 r, Φ s w ∈ V ∩ O ∧ (0 < f w → 0 < f (Φ s w)) := fun s hs => by
    refine hball (y := s) ?_
    have : |s - 0| ≤ |r - 0| := abs_sub_left_of_mem_uIcc hs
    rw [Real.dist_eq]
    simp only [sub_zero] at this ⊢
    linarith
  have hHr : H (Φ r w) = H w + r := by
    simpa using hΦ.apply_eq_add_mul hH (c := 1) fun s hs => (hXV _ (hin s hs).1.1).2.1
  refine ⟨hHr, fun hcase => ⟨(hin r right_mem_uIcc).1.2, ?_, ?_⟩⟩
  · by_cases h : 0 < f w
    · exact ((hin r right_mem_uIcc).2 h).le
    have hr0 : 0 ≤ r := hcase.resolve_right h
    have hmono : MonotoneOn (fun s => f (Φ s w)) (Icc 0 r) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 r) (hf.continuous.comp hc).continuousOn
        (f' := fun s => mvfderiv (𝓡 3) f (Φ s w) (X (Φ s w)))
        (fun s _ => (hasDerivAt_comp_integralCurve (hΦ.isIntegralCurve w)
          ((hf _).mdifferentiableAt (by simp))).hasDerivWithinAt)
        fun s hs => (hXV _ (hin s (by
          rw [uIcc_of_le hr0]
          exact interior_subset hs)).1.1).2.2.le
    have h' := hmono (left_mem_Icc.2 hr0) (right_mem_Icc.2 hr0) hr0
    simp only [hw0] at h'
    exact hw.2.1.trans h'
  · simpa [hw.2.2] using hΦ.apply_eq_add_mul hF (c := 0) fun s hs => (hXV _ (hin s hs).1.1).1

/-- Below the height only boundary points can have least height among their neighbours. -/
theorem exists_lt_of_level_raise (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H) (hO : IsOpen O)
    (hA : A = {x | x ∈ O ∧ 0 ≤ f x ∧ F x = 0}) (hc : IsCompact A)
    (hmove : ∀ x ∈ A, H x ≤ c →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (F y, H y)) x) ∧
      ∃ v, mvfderiv (𝓡 3) F x v = 0 ∧ mvfderiv (𝓡 3) H x v = 1 ∧ 0 < mvfderiv (𝓡 3) f x v)
    {z : N} (hz : z ∈ A) (hzc : H z ≤ c) (hzf : 0 < f z) {U : Set N} (hU : U ∈ 𝓝 z) :
    ∃ y ∈ A ∩ U, H y < H z := by
  obtain ⟨Φ, X, V, hΦ, hV, hAV, hXV⟩ := exists_flow_level_raise hF hf hH hc hmove
  obtain ⟨ρ, hρ, horb⟩ :=
    exists_forall_orbit_level_raise hF hf hH hO hA hΦ hV hXV hz (hAV ⟨hz, hzc⟩)
  have hc' : Continuous fun r : ℝ => Φ r z :=
    hΦ.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨a, ha, haU⟩ := Metric.eventually_nhds_iff.1
    ((hc'.tendsto' 0 z (hΦ.map_zero z)).eventually_mem hU)
  set r := -(min (a / 2) ρ)
  have hr : |r| ≤ ρ ∧ r < 0 ∧ |r| < a := by
    have h1 : 0 < min (a / 2) ρ := lt_min (half_pos ha) hρ
    rw [abs_neg, abs_of_pos h1]
    exact ⟨min_le_right _ _, neg_neg_of_pos h1, (min_le_left _ _).trans_lt (by linarith)⟩
  obtain ⟨h1, h2⟩ := horb r hr.1
  exact ⟨Φ r z, ⟨h2 (Or.inr hzf), haU (by rw [Real.dist_eq, sub_zero]; exact hr.2.2)⟩,
    by rw [h1]; linarith [hr.2.1]⟩

/-- The part shrinks onto what lies above the height. -/
theorem nonempty_homotopyEquiv_level_above (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H) (hO : IsOpen O)
    (hA : A = {x | x ∈ O ∧ 0 ≤ f x ∧ F x = 0}) (hc : IsCompact A)
    (hmove : ∀ x ∈ A, H x ≤ c →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (F y, H y)) x) ∧
      ∃ v, mvfderiv (𝓡 3) F x v = 0 ∧ mvfderiv (𝓡 3) H x v = 1 ∧ 0 < mvfderiv (𝓡 3) f x v) :
    Nonempty (↥(A ∩ {x | c ≤ H x}) ≃ₕ A) := by
  obtain ⟨Φ, X, V, hΦ, hV, hAV, hXV⟩ := exists_flow_level_raise hF hf hH hc hmove
  have hall : ∀ z ∈ A, H z ≤ c →
      Icc 0 (c - H z) ⊆ {r | Φ r z ∈ A ∧ H (Φ r z) = H z + r} := by
    intro z hz hzc
    have hcz : Continuous fun r : ℝ => Φ r z :=
      hΦ.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
    set s := {r | Φ r z ∈ A ∧ H (Φ r z) = H z + r}
    refine IsClosed.Icc_subset_of_forall_exists_gt ?_ ?_ fun r hr y hy => ?_
    · exact ((hc.isClosed.preimage hcz).inter (isClosed_eq (hH.continuous.comp hcz)
        (continuous_const.add continuous_id))).inter isClosed_Icc
    · exact ⟨by rw [hΦ.map_zero]; exact hz, by simp [hΦ.map_zero]⟩
    obtain ⟨⟨hrA, hrH⟩, hr0, hrc⟩ := hr
    obtain ⟨ρ, hρ, horb⟩ := exists_forall_orbit_level_raise hF hf hH hO hA hΦ hV hXV hrA
      (hAV ⟨hrA, show H (Φ r z) ≤ c by rw [hrH]; linarith⟩)
    set d := min ρ (y - r)
    have hd : 0 < d := lt_min hρ (sub_pos.2 hy)
    obtain ⟨h1, h2⟩ := horb d (by rw [abs_of_pos hd]; exact min_le_left _ _)
    rw [← hΦ.map_add] at h1 h2
    refine ⟨d + r, ⟨h2 (Or.inl hd.le), ?_⟩, ?_, ?_⟩
    · rw [h1, hrH]; ring
    · linarith
    · linarith [min_le_right ρ (y - r)]
  set A' : Set A := {z | c ≤ H z.1}
  set P : Set A := {z | H z.1 ≤ c}
  have hHA : Continuous fun z : A => H z.1 := hH.continuous.comp continuous_subtype_val
  have hpt : ∀ q : I × P, q.1.1 * (c - H q.2.1.1) ∈ Icc 0 (c - H q.2.1.1) := fun q =>
    have h : H q.2.1.1 ≤ c := q.2.2
    ⟨mul_nonneg q.1.2.1 (sub_nonneg.2 h), mul_le_of_le_one_left (sub_nonneg.2 h) q.1.2.2⟩
  let G : C(I × P, P) := ⟨fun q =>
    ⟨⟨Φ (q.1.1 * (c - H q.2.1.1)) q.2.1.1, (hall _ q.2.1.2 q.2.2 (hpt q)).1⟩, by
      show H (Φ _ _) ≤ c
      rw [(hall _ q.2.1.2 q.2.2 (hpt q)).2]
      linarith [(hpt q).2]⟩, by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact hΦ.contMDiff.continuous.comp
      (((continuous_subtype_val.comp continuous_fst).mul (continuous_const.sub
        (hHA.comp (continuous_subtype_val.comp continuous_snd)))).prodMk
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))⟩
  obtain ⟨E⟩ := exists_homotopyEquiv_of_part (A := A') (P := P)
    (isClosed_le continuous_const hHA) (isClosed_le hHA continuous_const)
    (eq_univ_of_forall fun z => le_total c (H z.1)) G
    (fun z => Subtype.ext (Subtype.ext (by simp [G, hΦ.map_zero])))
    (fun z => by
      show c ≤ H (Φ _ _)
      rw [(hall _ z.1.2 z.2 (hpt (1, z))).2]
      simp)
    fun s z hz => Subtype.ext (Subtype.ext (by
      show Φ _ _ = _
      have he : H z.1.1 = c := le_antisymm z.2 hz
      rw [he, sub_self, mul_zero, hΦ.map_zero]))
  let e : ↥(A ∩ {x | c ≤ H x}) ≃ₜ A' :=
    { toFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
      invFun := fun z => ⟨z.1.1, z.1.2, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨e.toHomotopyEquiv.trans E⟩

end Canon

end
