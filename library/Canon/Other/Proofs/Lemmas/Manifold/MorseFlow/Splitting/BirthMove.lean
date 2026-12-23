import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BirthDefs
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BirthFlatCoord
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.GenusStability

/-!
# Moving a birth into a small ball

The coordinates `(u ^ 3 / 3 + u + s v ^ 2 + s' w ^ 2, v, w)` turn the function without critical
points of the birth model into a linear one. Contracting an inserted birth in these coordinates
towards a nearby point gives a path of Morse functions, so the birth can be put into any
neighbourhood of that point without changing the splittings.

## Main results

* `IsBirth.exists_shrink`: the birth moved into a neighbourhood of a nearby point.
-/

noncomputable section

open Set Filter Function Metric Real
open scoped Manifold ContDiff Topology

namespace Canon

namespace BirthModel

variable {s s' k : ℝ} {q y : Space}

/-- The dilation by `k⁻¹` about the point with coordinates `q`, in the coordinates `flatCoord`. -/
def dilate (s s' : ℝ) (q : Space) (k : ℝ) (y : Space) : Space :=
  (flatCoord s s').symm (k⁻¹ • (flatCoord s s' y - (1 - k) • q))

/-- The contraction by `k` about the point with coordinates `q`, in the coordinates
`flatCoord`. -/
def contract (s s' : ℝ) (q : Space) (k : ℝ) (y : Space) : Space :=
  (flatCoord s s').symm (k • flatCoord s s' y + (1 - k) • q)

/-- Dilation and contraction by one factor, as a homeomorphism. -/
def dilation (s s' : ℝ) (q : Space) (hk : k ≠ 0) : Space ≃ₜ Space where
  toFun := dilate s s' q k
  invFun := contract s s' q k
  left_inv y := by simp [dilate, contract, smul_smul, hk]
  right_inv y := by simp [dilate, contract, smul_smul, hk]
  continuous_toFun := by unfold dilate; fun_prop
  continuous_invFun := by unfold contract; fun_prop

theorem dilate_one (s s' : ℝ) (q y : Space) : dilate s s' q 1 y = y := by simp [dilate]

/-- A dilation changes the function without critical points by an affine map. -/
theorem flat_dilate (s s' : ℝ) (q : Space) (k : ℝ) (y : Space) :
    flat s s' (dilate s s' q k y) = k⁻¹ * (flat s s' y - (1 - k) * q 0) := by
  rw [← flatCoord_apply_zero (s := s) (s' := s'), dilate, Homeomorph.apply_symm_apply]
  simp [flatCoord_apply_zero]

/-- A convex set in the coordinates `flatCoord` between the balls of radius `46` and `128`. -/
def shrinkBox : Set Space := {η | |η 0| ≤ 35000 ∧ η 1 ^ 2 + η 2 ^ 2 ≤ 2116}

theorem flatCoord_mem_shrinkBox (hs : s ^ 2 = 1) (hs' : s' ^ 2 = 1) (hy : ‖y‖ ≤ 46) :
    flatCoord s s' y ∈ shrinkBox := by
  have hn : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have hn' : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 ≤ 2116 := by nlinarith [norm_nonneg y]
  refine ⟨?_, show y 1 ^ 2 + y 2 ^ 2 ≤ 2116 by nlinarith [sq_nonneg (y 0)]⟩
  have h0 : |y 0| ≤ 46 := abs_le_of_sq_le_sq
    (by nlinarith [sq_nonneg (y 1), sq_nonneg (y 2)]) (by norm_num)
  obtain ⟨hl, hu⟩ := abs_le.1 h0
  have hmono := fun {a b : ℝ} (h : a ≤ b) => strictMono_cubic.monotone h
  have hlo := hmono hl
  have hhi := hmono hu
  norm_num at hlo hhi
  rw [flatCoord_apply_zero, flat, abs_le]
  rcases sq_eq_one_iff.1 hs with rfl | rfl <;> rcases sq_eq_one_iff.1 hs' with rfl | rfl <;>
    constructor <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]

/-- A point of the unit ball stays in the box when its coordinates are at most doubled. -/
theorem smul_flatCoord_mem_shrinkBox (hs : s ^ 2 = 1) (hs' : s' ^ 2 = 1) (hy : ‖y‖ ≤ 1)
    (hk : |k| ≤ 2) : k • flatCoord s s' y ∈ shrinkBox := by
  have hn : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have hn' : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
  obtain ⟨hl, hu⟩ := abs_le.1 (show |y 0| ≤ 1 from
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (y 1), sq_nonneg (y 2)]) zero_le_one)
  have hlo := strictMono_cubic.monotone hl
  have hhi := strictMono_cubic.monotone hu
  norm_num at hlo hhi
  have hf : |flat s s' y| ≤ 3 := by
    rw [flat, abs_le]
    rcases sq_eq_one_iff.1 hs with rfl | rfl <;> rcases sq_eq_one_iff.1 hs' with rfl | rfl <;>
      constructor <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]
  have hk2 : k ^ 2 ≤ 4 := by nlinarith [abs_nonneg k, sq_abs k]
  refine ⟨?_, ?_⟩ <;>
    simp only [PiLp.smul_apply, smul_eq_mul, flatCoord_apply_zero, flatCoord_apply_one,
      flatCoord_apply_two]
  · rw [abs_mul]
    nlinarith [abs_nonneg k, abs_nonneg (flat s s' y)]
  · nlinarith [mul_le_mul_of_nonneg_right hk2 (add_nonneg (sq_nonneg (y 1)) (sq_nonneg (y 2))),
      sq_nonneg (y 0)]

theorem norm_le_of_flatCoord_mem_shrinkBox (hs : s ^ 2 = 1) (hs' : s' ^ 2 = 1)
    (hy : flatCoord s s' y ∈ shrinkBox) : ‖y‖ ≤ 128 := by
  obtain ⟨h0, h12⟩ := hy
  change y 1 ^ 2 + y 2 ^ 2 ≤ 2116 at h12
  rw [flatCoord_apply_zero, flat, abs_le] at h0
  have hq : |s * y 1 ^ 2 + s' * y 2 ^ 2| ≤ 2116 := by
    rcases sq_eq_one_iff.1 hs with rfl | rfl <;> rcases sq_eq_one_iff.1 hs' with rfl | rfl <;>
      rw [abs_le] <;> constructor <;> nlinarith [sq_nonneg (y 1), sq_nonneg (y 2)]
  obtain ⟨hql, hqu⟩ := abs_le.1 hq
  have hu : |y 0| ≤ 49 := by
    rw [abs_le]
    constructor <;> by_contra! h
    · have := strictMono_cubic h
      norm_num at this
      linarith
    · have := strictMono_cubic h
      norm_num at this
      linarith
  refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [abs_le.1 hu]

theorem combo_mem_shrinkBox {η η' : Space} (h : η ∈ shrinkBox) (h' : η' ∈ shrinkBox)
    (hk : 0 ≤ k) (hk1 : k ≤ 1) : k • η + (1 - k) • η' ∈ shrinkBox := by
  obtain ⟨a, b⟩ := h
  obtain ⟨a', b'⟩ := h'
  rw [abs_le] at a a'
  have hk' : 0 ≤ 1 - k := sub_nonneg.2 hk1
  refine ⟨abs_le.2 ?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  · exact ⟨by nlinarith, by nlinarith⟩
  · nlinarith [mul_nonneg (mul_nonneg hk hk') (sq_nonneg (η 1 - η' 1)),
      mul_nonneg (mul_nonneg hk hk') (sq_nonneg (η 2 - η' 2))]

/-- The change made by the birth after dilation by `k⁻¹`, for the scale `a`. -/
def bump (s s' a : ℝ) (q : Space) (k : ℝ) (y : Space) : ℝ :=
  a * k * (height s s' 0 (dilate s s' q k y) - flat s s' (dilate s s' q k y))

/-- The change happens inside the box. -/
theorem flatCoord_mem_of_bump_ne_zero (hs : s ^ 2 = 1) (hs' : s' ^ 2 = 1) {a : ℝ}
    (hq : q ∈ shrinkBox) (hk : 0 < k) (hk1 : k ≤ 1) (hb : bump s s' a q k y ≠ 0) :
    ‖dilate s s' q k y‖ ≤ 46 ∧ flatCoord s s' y ∈ shrinkBox := by
  have hn : ‖dilate s s' q k y‖ ≤ 46 := by
    by_contra! h
    exact hb (by rw [bump, height_zero_eq_flat s s' (by nlinarith), sub_self, mul_zero])
  have h := combo_mem_shrinkBox (flatCoord_mem_shrinkBox hs hs' hn) hq hk.le hk1
  rw [dilate, Homeomorph.apply_symm_apply, smul_smul, mul_inv_cancel₀ hk.ne', one_smul,
    sub_add_cancel] at h
  exact ⟨hn, h⟩

end BirthModel

open BirthModel

section Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- A function which in a chart is the model with a birth, and near the other points a Morse
function, is Morse. -/
theorem isMorseFunction_of_height {f g : M → ℝ} {s s' a c : ℝ} {e : OpenPartialHomeomorph M Space}
    (hs : s ^ 2 = 1) (hs' : s' ^ 2 = 1) (ha : a ≠ 0)
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hg : IsMorseFunction (𝓡 3) g) (hev : ∀ x ∈ e.source, f x = a * height s s' 0 (e x) + c)
    (hout : ∀ x ∉ e.source, f =ᶠ[𝓝 x] g) : IsMorseFunction (𝓡 3) f := by
  refine ⟨hf, fun x hx => ?_⟩
  by_cases hxs : x ∈ e.source
  swap
  · exact (hg.2 x ((isCriticalPoint_iff_of_eventuallyEq (hout x hxs)).1 hx)).congr_of_eventuallyEq
      (hout x hxs)
  have h2 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) 2 f x :=
    hf.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  rw [isNondegenerateCriticalPoint_iff_of_mem_maximalAtlas he hxs
    BoundarylessManifold.isInteriorPoint h2]
  have h0 := (isCriticalPoint_iff_fderiv_extend_eq_zero he hxs
    BoundarylessManifold.isInteriorPoint h2).1 hx
  refine ⟨h0, ?_⟩
  simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, CompTriple.comp_eq, comp_apply,
    id_eq] at h0 ⊢
  have hd : Differentiable ℝ (height s s' 0) := (contDiff_height s s' 0).differentiable (by simp)
  have hd2 : Differentiable ℝ (fderiv ℝ (height s s' 0)) :=
    ((contDiff_height s s' 0).fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiable
      (by simp)
  have hev' : f ∘ e.symm =ᶠ[𝓝 (e x)] fun z => a * height s s' 0 z + c :=
    eventually_of_mem (e.open_target.mem_nhds (e.map_source hxs)) fun z hz => by
      simp [hev _ (e.map_target hz), e.right_inv hz]
  have hD : fderiv ℝ (fun z => a * height s s' 0 z + c) =
      fun z => a • fderiv ℝ (height s s' 0) z := funext fun z => by
    rw [fderiv_add_const, fderiv_const_mul (hd z)]
  rw [hev'.fderiv_eq, hD] at h0
  obtain ⟨u, hu, hxu⟩ : ∃ u : ℝ, u ^ 2 = 1 ∧ e x = axisPoint u := by
    by_contra! hne
    have := fderiv_height_field_pos hs hs' (m := 0) ⟨le_rfl, zero_le_one⟩
      (hne 1 (one_pow 2)) (hne (-1) (by norm_num))
    simp [(smul_eq_zero.1 h0).resolve_left ha] at this
  intro v hv
  rw [hev'.fderiv.fderiv_eq, hD] at hv
  have hv' := hv !₂[u * v 0, s * v 1, s' * v 2]
  rw [fderiv_fun_const_smul (hd2 _), hxu] at hv'
  simp only [FunLike.coe_smul, Pi.smul_apply, (fderiv_height_point s s' 0 hu).2, smul_eq_mul,
    mul_eq_zero, ha, false_or] at hv'
  have hsum : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 0 := by
    simp at hv'
    linear_combination hv' / 2 - v 0 ^ 2 * hu - v 1 ^ 2 * hs - v 2 ^ 2 * hs'
  ext i
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

variable [T2Space M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The family contracting an inserted birth is smooth. -/
theorem contMDiff_shrinkFamily {G : M → ℝ} {s s' a : ℝ} {q : Space} {k : ℝ → ℝ}
    {ψ : OpenPartialHomeomorph M Space} (hs : s ^ 2 = 1) (hs' : s' ^ 2 = 1)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hball : closedBall 0 128 ⊆ ψ.target)
    (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G) (hq : q ∈ shrinkBox) (hk : ContDiff ℝ ∞ k)
    (hk0 : ∀ t, 0 < k t) (hk1 : ∀ t, k t ≤ 1) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × M =>
        G z.2 + ψ.source.indicator (fun x => bump s s' a q (k z.1) (ψ x)) z.2) ∧
      ∀ t, ∀ x ∉ ψ.source, ∀ᶠ x' in 𝓝 x,
        ψ.source.indicator (fun x => bump s s' a q (k t) (ψ x)) x' = 0 := by
  set K : Set M := ψ.symm '' closedBall 0 128
  have hK : IsClosed K := ((isCompact_closedBall _ _).image_of_continuousOn
    (ψ.continuousOn_symm.mono hball)).isClosed
  have hzero : ∀ t, ∀ x ∉ K, ψ.source.indicator (fun x => bump s s' a q (k t) (ψ x)) x = 0 :=
    fun t x hx => indicator_apply_eq_zero.2 fun hxs => by
    by_contra hb
    exact hx ⟨ψ x, mem_closedBall_zero_iff.2 (norm_le_of_flatCoord_mem_shrinkBox hs hs'
      (flatCoord_mem_of_bump_ne_zero hs hs' hq (hk0 t) (hk1 t) hb).2), ψ.left_inv hxs⟩
  have hKs : K ⊆ ψ.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact ψ.map_target (hball hz)
  refine ⟨(hG.comp contMDiff_snd).add fun z => ?_, fun t x hx =>
    eventually_of_mem (hK.isOpen_compl.mem_nhds fun h => hx (hKs h)) (hzero t)⟩
  by_cases hz : z.2 ∈ ψ.source
  · have hb : ContDiff ℝ ∞ fun w : ℝ × Space => bump s s' a q (k w.1) w.2 := by
      have h1 := contDiff_flatCoord s s'
      have h2 := contDiff_flatCoord_symm s s'
      have h3 := contDiff_height s s' 0
      have h4 := contDiff_flat s s'
      have hinv : ContDiff ℝ ∞ fun w : ℝ × Space => (k w.1)⁻¹ :=
        (hk.comp contDiff_fst).inv fun w => (hk0 w.1).ne'
      have hd : ContDiff ℝ ∞ fun w : ℝ × Space => dilate s s' q (k w.1) w.2 :=
        h2.comp (hinv.smul ((h1.comp contDiff_snd).sub
          ((contDiff_const.sub (hk.comp contDiff_fst)).smul contDiff_const)))
      exact (contDiff_const.mul (hk.comp contDiff_fst)).mul ((h3.comp hd).sub (h4.comp hd))
    refine ((hb.contMDiff.contMDiffAt.comp z
      (contMDiffAt_fst.prodMk_space ((contMDiffAt_of_mem_maximalAtlas hψ hz).comp z
        contMDiffAt_snd))).congr_of_eventuallyEq ?_)
    filter_upwards [continuousAt_snd.eventually (ψ.open_source.mem_nhds hz)] with w hw
    rw [indicator_of_mem hw]
    rfl
  · refine contMDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually (hK.isOpen_compl.mem_nhds fun h => hz (hKs h))]
      with w hw using hzero _ _ hw

end Manifold

/-- An inserted birth can be moved along Morse functions into any neighbourhood of any point near
the centre, and centred there, with the genus and the splitting sets unchanged up to flows. -/
theorem IsBirth.exists_shrink {M : ClosedOrientedManifold 3} {G G' : M.carrier → ℝ}
    {s s' a c : ℝ} {ψ : OpenPartialHomeomorph M.carrier Space} (h : IsBirth G G' s s' a c ψ)
    (hG : IsMorseFunction (𝓡 3) G) :
    ∃ O, IsOpen O ∧ O ⊆ ψ.source ∧ ψ.symm 0 ∈ O ∧ ∀ p ∈ O, ∀ N ∈ 𝓝 p, ∃ ψ' a' c' G'',
      IsBirth G G'' s s' a' c' ψ' ∧ ψ'.source ⊆ N ∧ ψ'.symm 0 = p ∧ (0 : Space) ∈ ψ'.target ∧
      IsMorseFunction (𝓡 3) G'' ∧
      (∀ U V, IsSplittingSet G' U → IsSplittingSet G'' V → IsFlowMovable 3 U V) ∧
      splittingGenus G' = splittingGenus G'' := by
  have h0t : (0 : Space) ∈ ψ.target := h.closedBall_subset (mem_closedBall_self (by norm_num))
  refine ⟨ψ.source ∩ ψ ⁻¹' ball 0 1, ψ.isOpen_inter_preimage isOpen_ball, inter_subset_left,
    ⟨ψ.map_target h0t, by simp [ψ.right_inv h0t]⟩, fun p ⟨hp, hpb⟩ N hN => ?_⟩
  set q₀ := flatCoord s s' (ψ p)
  set W := ψ.target ∩ ψ.symm ⁻¹' interior N
  have hW : W ∈ 𝓝 (ψ p) := by
    refine (ψ.isOpen_inter_preimage_symm isOpen_interior).mem_nhds ⟨ψ.map_source hp, ?_⟩
    rw [mem_preimage, ψ.left_inv hp]
    exact mem_interior_iff_mem_nhds.2 hN
  have hev : ∀ᶠ k in 𝓝 (0 : ℝ), ∀ z ∈ closedBall (0 : Space) 128,
      (flatCoord s s').symm (k • flatCoord s s' z + q₀) ∈ W :=
    (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
      (P := fun k z => (flatCoord s s').symm (k • flatCoord s s' z + q₀) ∈ W) fun z _ => by
      have hc : Continuous fun w : ℝ × Space =>
          (flatCoord s s').symm (w.1 • flatCoord s s' w.2 + q₀) := by
        fun_prop
      refine (hc.tendsto (0, z)).eventually
        (?_ : W ∈ 𝓝 ((flatCoord s s').symm ((0 : ℝ) • flatCoord s s' z + q₀)))
      simpa [q₀] using hW
  obtain ⟨k₁, ⟨hk₁W', hk₁h⟩, hk₁⟩ :=
    (((hev.and (eventually_le_nhds one_half_pos)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hk₁l : k₁ ≤ 1 := by linarith
  set q := (1 - k₁)⁻¹ • q₀
  have hq : q ∈ shrinkBox := smul_flatCoord_mem_shrinkBox h.sq h.sq'
    (mem_ball_zero_iff.1 hpb).le (by
      rw [abs_inv, abs_of_pos (by linarith : 0 < 1 - k₁),
        inv_le_comm₀ (by linarith) two_pos]
      linarith)
  have hcontract : ∀ z, contract s s' q k₁ z = (flatCoord s s').symm (k₁ • flatCoord s s' z + q₀) :=
    fun z => by
    rw [contract, smul_smul, mul_inv_cancel₀ (by linarith : (1 - k₁) ≠ 0), one_smul]
  have hk₁W : ∀ z ∈ closedBall (0 : Space) 128, contract s s' q k₁ z ∈ W := fun z hz =>
    (hcontract z).symm ▸ hk₁W' z hz
  set k : ℝ → ℝ := fun t => 1 - smoothTransition t * (1 - k₁)
  have hk0 : ∀ t, 0 < k t := fun t => by
    have : 0 < k₁ := hk₁
    simp only [k]
    nlinarith [smoothTransition.nonneg t, smoothTransition.le_one t]
  have hk1 : ∀ t, k t ≤ 1 := fun t => by
    simp only [k]
    nlinarith [smoothTransition.nonneg t]
  set F : ℝ → M.carrier → ℝ :=
    fun t x => G x + ψ.source.indicator (fun x => bump s s' a q (k t) (ψ x)) x
  obtain ⟨hF, hout⟩ := contMDiff_shrinkFamily h.sq h.sq' h.mem_atlas h.closedBall_subset hG.1 hq
    (show ContDiff ℝ ∞ k from
      contDiff_const.sub (smoothTransition.contDiff.mul contDiff_const)) hk0 hk1 (a := a)
  have heq : ∀ t, ∀ x ∈ ψ.source, F t x =
      a * k t * height s s' 0 (dilate s s' q (k t) (ψ x)) + (c + a * (1 - k t) * q 0) :=
    fun t x hx => by
    simp only [F, indicator_of_mem hx, bump, flat_dilate, h.eq_flat x hx]
    field_simp [(hk0 t).ne']
    ring
  have hatlas : ∀ {e : OpenPartialHomeomorph M.carrier Space} {r : ℝ} (hr : r ≠ 0),
      e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier →
      e.transHomeomorph (dilation s s' q hr) ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier :=
    fun {e r} hr he => transHomeomorph_mem_maximalAtlas_of_contDiff he _
      ((contDiff_flatCoord_symm s s').comp
        (((contDiff_flatCoord s s').sub contDiff_const).const_smul r⁻¹))
      ((contDiff_flatCoord_symm s s').comp
        (((contDiff_flatCoord s s').const_smul r).add contDiff_const))
  have hm : ∀ t, IsMorseFunction (𝓡 3) (F t) := fun t =>
    isMorseFunction_of_height h.sq h.sq' (mul_pos h.scale_pos (hk0 t)).ne'
      (hatlas (hk0 t).ne' h.mem_atlas) (hF.comp (contMDiff_const.prodMk contMDiff_id)) hG
      (fun x hx => heq t x hx) fun x hx => (hout t x hx).mono fun x' hx' => by simp [F, hx']
  have hF0 : F 0 = G' := funext fun x => by
    by_cases hx : x ∈ ψ.source
    · rw [heq 0 x hx, h.eq_height x hx]
      simp [k, smoothTransition.zero, dilate_one]
    · simp [F, hx, h.eq_outside x hx]
  have hkone : k 1 = k₁ := by simp [k, smoothTransition.one]
  set ψ' := (ψ.restr (interior N)).transHomeomorph (dilation s s' q (k := k₁) (ne_of_gt hk₁))
  have hsrc : ψ'.source = ψ.source ∩ interior N := ψ.restr_source' _ isOpen_interior
  refine ⟨ψ', a * k₁, c + a * (1 - k₁) * q 0, F 1,
    ⟨h.sq, h.sq', mul_pos h.scale_pos hk₁,
      hatlas _ (restr_mem_maximalAtlas _ h.mem_atlas isOpen_interior), fun z hz => ?_,
      fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩,
    hsrc.subset.trans (inter_subset_right.trans interior_subset), ?_, ?_, hm 1,
    fun U V hU hV => ?_, ?_⟩
  · change contract s s' q k₁ z ∈ (ψ.restr (interior N)).target
    simpa [W] using hk₁W z hz
  · rw [hsrc] at hx
    change G x = a * k₁ * flat s s' (dilate s s' q k₁ (ψ x)) + (c + a * (1 - k₁) * q 0)
    rw [flat_dilate, h.eq_flat x hx.1]
    field_simp [(ne_of_gt hk₁ : k₁ ≠ 0)]
    ring
  · rw [hsrc] at hx
    rw [heq 1 x hx.1, hkone]
    rfl
  · rw [hsrc] at hx
    simp only [F, hkone, add_eq_left, indicator_apply_eq_zero]
    intro hxs
    by_contra hb
    have h46 := (flatCoord_mem_of_bump_ne_zero h.sq h.sq' hq hk₁ hk₁l hb).1
    have := hk₁W _ (mem_closedBall_zero_iff.2 (h46.trans (by norm_num)))
    rw [contract, dilate, Homeomorph.apply_symm_apply, smul_smul, mul_inv_cancel₀ (ne_of_gt hk₁),
      one_smul, sub_add_cancel, Homeomorph.symm_apply_apply] at this
    exact hx ⟨hxs, by simpa [ψ.left_inv hxs] using this.2⟩
  · change ψ.symm (contract s s' q k₁ 0) = p
    rw [hcontract, flatCoord_zero, smul_zero, zero_add, Homeomorph.symm_apply_apply, ψ.left_inv hp]
  · change contract s s' q k₁ 0 ∈ (ψ.restr (interior N)).target
    simpa [W] using hk₁W 0 (mem_closedBall_self (by norm_num))
  · exact (isFlowMovable_of_isSplittingSet_path isPreconnected_univ hF (fun t _ => hm t)
      (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) (hF0.symm ▸ hU) hV).1
  · obtain ⟨U, hU⟩ := (hm 0).exists_isSplittingSet
    obtain ⟨V, hV⟩ := (hm 1).exists_isSplittingSet
    rw [← hF0]
    exact (isFlowMovable_of_isSplittingSet_path isPreconnected_univ hF (fun t _ => hm t)
      (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) hU hV).2

end Canon

end
