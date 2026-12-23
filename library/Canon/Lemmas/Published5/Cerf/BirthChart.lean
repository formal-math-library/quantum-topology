/-
Charts in which the cutting function of an attaching link is the model of a birth.
-/
import Canon.Lemmas.Published5.Cerf.Birth

/-!
# Existence of charts for births

About every point of the level of an attaching link, outside the solid tori, there is a chart in
which the cutting function is the model of a birth.

## Main results

* `Published5.Cerf.exists_isBirthChart`: existence of the charts.
-/

open Manifold Metric Set Module Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published5.Cerf

/-! ### The inverse of a cubic function -/

/-- The homeomorphism `t ↦ t³ + η t` of the line. -/
def cubicHomeomorph {η : ℝ} (hη : 0 < η) : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective (fun t => t ^ 3 + η * t)
    ((Odd.strictMono_pow (by decide)).add fun _ _ h => mul_lt_mul_of_pos_left h hη) fun y => by
      refine mem_range_of_exists_le_of_exists_ge (by fun_prop) ⟨-(|y| / η), ?_⟩ ⟨|y| / η, ?_⟩
      · have h1 : η * -(|y| / η) = -|y| := by field_simp
        have h2 : 0 ≤ (|y| / η) ^ 3 := by positivity
        rw [h1, Odd.neg_pow (by decide)]
        linarith [neg_abs_le y]
      · have h1 : η * (|y| / η) = |y| := by field_simp
        have h2 : 0 ≤ (|y| / η) ^ 3 := by positivity
        rw [h1]
        linarith [le_abs_self y]).toHomeomorph

/-- The values of the cubic function. -/
theorem cubicHomeomorph_apply {η : ℝ} (hη : 0 < η) (t : ℝ) :
    cubicHomeomorph hη t = t ^ 3 + η * t := rfl

/-- The inverse of the cubic function is smooth. -/
theorem contDiff_cubicHomeomorph_symm {η : ℝ} (hη : 0 < η) :
    ContDiff ℝ ∞ (cubicHomeomorph hη).symm := by
  refine (cubicHomeomorph hη).contDiff_symm_deriv (f' := fun t => 3 * t ^ 2 + η)
    (fun t => by positivity) (fun t => ?_) ?_
  · exact ((hasDerivAt_pow 3 t).add ((hasDerivAt_id t).const_mul η)).congr_deriv (by simp)
  · exact (contDiff_id.pow 3).add (contDiff_const.mul contDiff_id)

/-! ### The model of a birth as a coordinate -/

/-- The map of four-space that has the model of a birth as its first coordinate and keeps the other
coordinates. -/
def straighten {η : ℝ} (hη : 0 < η) : EuclideanSpace ℝ (Fin 4) ≃ₜ EuclideanSpace ℝ (Fin 4) where
  toFun x := !₂[birthModel η x, x 1, x 2, x 3]
  invFun y := !₂[(cubicHomeomorph hη).symm (y 0 + y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2), y 1, y 2, y 3]
  left_inv x := by
    have h : birthModel η x + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2 = cubicHomeomorph hη (x 0) := by
      rw [cubicHomeomorph_apply]
      unfold birthModel
      ring
    ext i
    fin_cases i
    · simp [h]
    · simp
    · simp
    · simp
  right_inv y := by
    have h := (cubicHomeomorph hη).apply_symm_apply (y 0 + y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2)
    rw [cubicHomeomorph_apply] at h
    ext i
    fin_cases i
    · simp [birthModel, h]
      ring
    · simp
    · simp
    · simp
  continuous_toFun := by
    have := (contDiff_birthModel η).continuous
    fun_prop
  continuous_invFun := by
    have := (cubicHomeomorph hη).symm.continuous
    fun_prop

/-- The straightening map is smooth. -/
theorem contDiff_straighten {η : ℝ} (hη : 0 < η) : ContDiff ℝ ∞ (straighten hη) := by
  have hp : ∀ i : Fin 4, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) => x i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_birthModel η
  · exact hp 1
  · exact hp 2
  · exact hp 3

/-- The inverse of the straightening map is smooth. -/
theorem contDiff_straighten_symm {η : ℝ} (hη : 0 < η) : ContDiff ℝ ∞ (straighten hη).symm := by
  have hp : ∀ i : Fin 4, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) => x i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (contDiff_cubicHomeomorph_symm hη).comp
      ((((hp 0).add ((hp 1).pow 2)).sub ((hp 2).pow 2)).sub ((hp 3).pow 2))
  · exact hp 1
  · exact hp 2
  · exact hp 3

/-- Coordinates of four-space of which the first one is given. -/
theorem exists_coordinates : ∃ A : (EuclideanSpace ℝ
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)) - finrank ℝ ℝ)) × ℝ) ≃L[ℝ]
      EuclideanSpace ℝ (Fin 4), ∀ p, A p 0 = p.2 := by
  have B : EuclideanSpace ℝ (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)) - finrank ℝ ℝ)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin 3) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let L : (EuclideanSpace ℝ (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)) - finrank ℝ ℝ)) × ℝ) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 4) :=
    { toFun := fun p => !₂[p.2, B p.1 0, B p.1 1, B p.1 2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp
      map_smul' := fun a p => by ext i; fin_cases i <;> simp }
  have hL : Function.Injective L := fun p q h => by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 0) h
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 1) h
    have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 2) h
    have h3 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 3) h
    simp [L] at h0 h1 h2 h3
    refine Prod.ext (B.injective ?_) h0
    ext i
    fin_cases i
    · exact h1
    · exact h2
    · exact h3
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq L hL (by simp)).toContinuousLinearEquiv, fun p => rfl⟩

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

/-- A neighbourhood of a point outside a solid torus does not meet the solid torus, not even if the
disc is slightly enlarged. -/
theorem exists_notMem_tube (L : AttachingLink M) (i : Fin L.numTubes) {x : M}
    (hx : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → L.tube i (t, w) ≠ x) :
    ∃ r : ℝ, 1 < r ∧ ∃ U ∈ 𝓝 x, ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ r → L.tube i (t, w) ∉ U := by
  have hcont : Continuous (L.tube i) := (L.isTubeFamily.contMDiff i).continuous
  have hA : IsCompact (Icc (0 : ℝ) (2 * Real.pi) ×ˢ closedBall (0 : ℂ) 1) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨δ, hδ, hδA⟩ := hA.exists_thickening_subset_open
    (isOpen_compl_singleton.preimage hcont : IsOpen (L.tube i ⁻¹' {x}ᶜ)) fun p hp =>
      hx p.1 p.2 (mem_closedBall_zero_iff.1 hp.2)
  have hK : IsCompact (L.tube i '' (Icc (0 : ℝ) (2 * Real.pi) ×ˢ closedBall (0 : ℂ) (1 + δ / 2))) :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).image hcont
  refine ⟨1 + δ / 2, by linarith, _, hK.isClosed.isOpen_compl.mem_nhds ?_, fun t w hw h => h ?_⟩
  · rintro ⟨⟨t, w⟩, ⟨ht, hw⟩, htw⟩
    rw [mem_closedBall_zero_iff] at hw
    refine hδA ?_ htw
    rw [mem_thickening_iff]
    rcases le_or_gt ‖w‖ 1 with h1 | h1
    · exact ⟨(t, w), ⟨ht, mem_closedBall_zero_iff.2 h1⟩, by rwa [dist_self]⟩
    · have h2 : (0 : ℝ) < ‖w‖ := one_pos.trans h1
      refine ⟨(t, (‖w‖⁻¹ : ℝ) • w), ⟨ht, mem_closedBall_zero_iff.2 ?_⟩, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h2.ne']
      · have h3 : w - (‖w‖⁻¹ : ℝ) • w = (1 - ‖w‖⁻¹ : ℝ) • w := by rw [sub_smul, one_smul]
        rw [Prod.dist_eq, dist_self, dist_eq_norm, h3, norm_smul, Real.norm_of_nonneg
          (sub_nonneg.2 (inv_le_one_of_one_le₀ h1.le)), sub_mul, one_mul, inv_mul_cancel₀ h2.ne']
        exact max_lt hδ (by linarith)
  · obtain ⟨s, hs, hst⟩ := (show Function.Periodic (fun t => L.tube i (t, w)) (2 * Real.pi) from
      fun t => L.isTubeFamily.periodic i t w).exists_mem_Ico₀ Real.two_pi_pos t
    exact ⟨(s, w), ⟨⟨hs.1, hs.2.le⟩, mem_closedBall_zero_iff.2 hw⟩, hst.symm⟩

/-- A neighbourhood of a point outside the solid tori does not meet them. -/
theorem exists_nhds_notMem_tube (L : AttachingLink M) {x : M}
    (hx : ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → L.tube i (t, w) ≠ x) :
    ∃ U ∈ 𝓝 x, ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → L.tube i (t, w) ∉ U := by
  choose r hr U hU hUT using fun i => exists_notMem_tube L i (hx i)
  exact ⟨_, iInter_mem.2 hU, fun i t w hw h => hUT i t w (hw.trans (hr i).le) (mem_iInter.1 h i)⟩

/-- About every point of the level outside the solid tori there is a chart for a birth. -/
theorem exists_isBirthChart (L : AttachingLink M) {x : M} (hx : L.cut x = 0)
    (hx' : ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → L.tube i (t, w) ≠ x) :
    ∃ r ρ c, IsBirthChart L r ρ c ∧ c.symm 0 = x := by
  -- a neighbourhood that does not meet the solid tori
  choose r₀ hr₀ U hU hUT using fun i => exists_notMem_tube L i (hx' i)
  obtain ⟨r, hr, hr1⟩ : ∃ r, (∀ i, r < r₀ i) ∧ 1 < r :=
    ((eventually_all.2 fun i => mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds (hr₀ i))).and
      self_mem_nhdsWithin : ∀ᶠ r in 𝓝[>] (1 : ℝ), (∀ i, r < r₀ i) ∧ 1 < r).exists
  obtain ⟨W, hW, hWo, hxW⟩ := mem_nhds_iff.1 (iInter_mem.2 hU)
  -- a chart with the cutting function as a coordinate
  obtain ⟨P, e, hpe, -, -, hev, he, he'⟩ :=
    exists_submersionChart L.contMDiff_cut (L.isRegularValue_cut x hx).2
  have hsnd : ∀ y ∈ e.source, (e y).2 = L.cut y := fun y hy => congrArg Prod.snd (hev y hy)
  obtain ⟨A, hA⟩ := exists_coordinates
  set e₁ := e.restrOpen W hWo with he₁
  have hpe₁ : x ∈ e₁.source := ⟨hpe, hxW⟩
  -- a small ball
  have hF : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 4) =>
      A.symm !₂[birthModel p.1 p.2, p.2 1, p.2 2, p.2 3] + e x := by
    unfold birthModel
    fun_prop
  have hF0 : A.symm !₂[birthModel 0 0, (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (0 : EuclideanSpace ℝ (Fin 4)) 2, (0 : EuclideanSpace ℝ (Fin 4)) 3] + e x = e x := by
    have h0 : !₂[birthModel 0 0, (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (0 : EuclideanSpace ℝ (Fin 4)) 2, (0 : EuclideanSpace ℝ (Fin 4)) 3] = 0 := by
      ext i
      fin_cases i <;> simp [birthModel]
    rw [h0, map_zero, zero_add]
  obtain ⟨δ, hδ, hδF⟩ := Metric.mem_nhds_iff.1 (hF.continuousAt.preimage_mem_nhds
    (x := ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin 4)))) (by
      rw [hF0]
      exact e₁.open_target.mem_nhds (e₁.map_source hpe₁)))
  set ρ : ℝ := min (δ / 4) (1 / 2) with hρ
  have hρ0 : 0 < ρ := lt_min (by linarith) (by norm_num)
  have hρδ : ρ ≤ δ / 4 := min_le_left _ _
  have hρ1 : ρ ≤ 1 / 2 := min_le_right _ _
  have hη := birthSize_pos hρ0
  have hη' : birthSize ρ < δ := by
    have h1 := birthSize_mul ρ
    nlinarith [bumpSlope_nonneg, mul_nonneg hη.le bumpSlope_nonneg]
  -- the chart
  set G := (Homeomorph.addRight (-(e x))).trans (A.toHomeomorph.trans (straighten hη).symm) with hG
  have hGs : ∀ y, G.symm y = A.symm (straighten hη y) + e x := fun y => by
    show A.symm (straighten hη y) + - -(e x) = _
    rw [neg_neg]
  refine ⟨r, ρ, e₁.transHomeomorph G, ⟨?_, hρ0, by linarith, fun y hy => ?_, fun y hy => ?_,
    fun i t w hw h => ?_, hr1⟩, ?_⟩
  · have hGd : ContDiff ℝ ∞ G :=
      (contDiff_straighten_symm hη).comp (A.contDiff.comp (contDiff_id.add contDiff_const))
    have hGd' : ContDiff ℝ ∞ G.symm := by
      rw [show (G.symm : EuclideanSpace ℝ (Fin 4) → _) = _ from funext hGs]
      exact (A.symm.contDiff.comp (contDiff_straighten hη)).add contDiff_const
    refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
    · exact hGd.contMDiff.comp_contMDiffOn (he.mono inter_subset_left)
    · exact he'.comp hGd'.contMDiff.contMDiffOn fun y hy => hy.1
  · rw [mem_closedBall_zero_iff] at hy
    show G.symm y ∈ e₁.target
    rw [hGs]
    refine hδF (mem_ball.2 ?_) (a := (birthSize ρ, y))
    rw [Prod.dist_eq, dist_zero_right, dist_zero_right, Real.norm_of_nonneg hη.le]
    exact max_lt hη' (by linarith)
  · have h1 : G.symm y ∈ e.target := hy.1
    show L.cut (e.symm (G.symm y)) = _
    rw [← hsnd _ (e.map_target h1), e.right_inv h1, hGs, Prod.snd_add, hsnd x hpe, hx, add_zero,
      ← hA, A.apply_symm_apply]
    rfl
  · exact hUT i t w (hw.trans (hr i).le) (mem_iInter.1 (hW h.2) i)
  · show e.symm (G.symm 0) = x
    have h0 : straighten hη 0 = 0 := by
      ext i
      fin_cases i <;> simp [straighten, birthModel]
    rw [hGs, h0, map_zero, zero_add, e.left_inv hpe]

end Published5.Cerf
