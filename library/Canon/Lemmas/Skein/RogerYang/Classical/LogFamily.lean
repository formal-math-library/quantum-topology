/-
The chord ends of curves near a puncture in the logarithmic coordinate.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.ChartFrame
import Canon.Lemmas.Skein.RogerYang.Classical.ChordEnd

/-!
# Chords near a puncture

The lift of the exponential disc of an end model is injective, as one turn is a translation in
the coordinate of the cusp.  A family of curves in the logarithmic coordinate of the disc gives a
family of lifted curves whose chord ends change continuously up to the signs of the frames of
their first vectors, which are the chart signs of the point and the angle.  So an entry of the
chord ends, read in a coordinate, keeps its sign times the chart sign as long as it cannot
vanish.

## Main definitions

* `Skein.RogerYang.Classical.EndModel.IsLogVec`: a vector given in the logarithmic coordinate.

## Main statements

* `Skein.RogerYang.Classical.EndModel.injOn_lift`: the lift is injective.
* `Skein.RogerYang.Classical.EndModel.exists_logFamily`: the chord ends of a family.
* `Skein.RogerYang.Classical.EndModel.entry_mul_pos`: the signs of the entries.
-/

open scoped Manifold ContDiff MatrixGroups
open UpperHalfPlane Set Topology Filter Teichmuller FundamentalGroup Skein.FrameSign
open Manifold Manifold.PuncturedTangentBundle

noncomputable section

namespace Skein.RogerYang.Classical

/-- A sign multiplies every entry. -/
theorem entry_mul_signMatrix_mul (g M : SL(2, ℝ)) (σ : ℤˣ) (i k : Fin 2) :
    (g * (signMatrix σ * M)) i k = ((σ : ℤ) : ℝ) * (g * M) i k := by
  rw [← mul_assoc, ← signMatrix_mul_comm, mul_assoc]
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [signMatrix]

/-- An entry of a continuous path of matrices that does not vanish keeps its sign. -/
theorem entry_mul_pos_of_continuousOn {a b : ℝ} (hab : a ≤ b) {M : ℝ → SL(2, ℝ)}
    (hM : ContinuousOn M (Icc a b)) (g : SL(2, ℝ)) {i k : Fin 2}
    (h : ∀ x ∈ Icc a b, (g * M x) i k ≠ 0) : 0 < (g * M a) i k * (g * M b) i k := by
  have hc : ContinuousOn (fun x => (g * M x) i k) (Icc a b) :=
    (show Continuous fun A : SL(2, ℝ) => A i k from
      (continuous_apply k).comp ((continuous_apply i).comp
        continuous_induced_dom)).comp_continuousOn (continuousOn_const.mul hM)
  have ha := h a (left_mem_Icc.2 hab)
  have hb := h b (right_mem_Icc.2 hab)
  rcases lt_or_gt_of_ne (mul_ne_zero ha hb) with hneg | hpos
  · exfalso
    have h0 : (0 : ℝ) ∈ uIcc ((g * M a) i k) ((g * M b) i k) := by
      rcases mul_neg_iff.1 hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact mem_uIcc_of_ge h2.le h1.le
      · exact mem_uIcc_of_le h1.le h2.le
    have hu : ContinuousOn (fun x => (g * M x) i k) (uIcc a b) := by rwa [uIcc_of_le hab]
    obtain ⟨x, hx, e⟩ := intermediate_value_uIcc hu h0
    rw [uIcc_of_le hab] at hx
    exact h x hx e
  · exact hpos

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] {S : Type*} [TopologicalSpace S] {ι : S → Sbar}
  {j N : Sbar → EuclideanSpace ℝ (Fin 3)} {p : ℍ → S}
  {D : ℍ × PuncturedTangentBundle (𝓡 2) Sbar → ℂ}
  {Φ : ℍ → PuncturedTangentBundle (𝓡 2) Sbar → (ℝ → Sbar) → ℝ → ℝ → ℂ}
  {Ψ : ℍ × PuncturedTangentBundle (𝓡 2) Sbar → SL(2, ℝ)}
  {Γ : Subgroup SL(2, ℝ)} {v : Puncture ι} {h : ℝ}

omit [TopologicalSpace S] in
/-- The chord end depends on the lifted curve on the unit interval alone. -/
theorem IsChordEnd.congr (hΦ : IsChordField ι p D Φ) {c c' : ℝ → ℍ}
    {V : PuncturedTangentBundle (𝓡 2) Sbar} {M : SL(2, ℝ)} (hM : IsChordEnd ι p Φ Ψ c V M)
    (e : ∀ u ∈ Icc (0 : ℝ) 1, c' u = c u) : IsChordEnd ι p Φ Ψ c' V M := by
  simpa using hM.smul hΦ (one_mem (spinLifts ι p Ψ)) (c' := c') fun u hu => by
    rw [one_smul, e u hu]

namespace EndModel

/-- The vector `V` has in the logarithmic coordinate of the disc the point `w` and the
coordinate `q`. -/
def IsLogVec (E : EndModel ι j N p Γ v h) (w q : ℂ)
    (V : PuncturedTangentBundle (𝓡 2) Sbar) : Prop :=
  V.1 = chartVec v.1 (chartAt (EuclideanSpace ℝ (Fin 2)) v.1 v.1 + E.coord (Complex.exp w),
    E.coord (Complex.exp w * q))

omit [IsManifold (𝓡 2) ∞ Sbar] [TopologicalSpace S] in
/-- The points of the disc lie in the chart. -/
theorem mem_target (E : EndModel ι j N p Γ v h) {w : ℂ} (hw : w.re < Real.log E.radius) :
    chartAt (EuclideanSpace ℝ (Fin 2)) v.1 v.1 + E.coord (Complex.exp w) ∈
      (chartAt (EuclideanSpace ℝ (Fin 2)) v.1).target :=
  E.ball_subset_target <| by
    rw [mem_ball_iff_norm, add_sub_cancel_left, LinearIsometryEquiv.norm_map, Complex.norm_exp,
      ← Real.exp_log E.radius_pos]
    exact Real.exp_lt_exp.2 hw

omit [IsManifold (𝓡 2) ∞ Sbar] [TopologicalSpace S] in
/-- In the coordinate of the cusp one turn is a translation. -/
theorem coord_lift_add_int (E : EndModel ι j N p Γ v h) {g : SL(2, ℝ)}
    (hg : E.turn = g * -Teichmuller.trans 1 * g⁻¹) (k : ℤ) (w : ℂ) :
    ((g⁻¹ • E.lift (w + k * (2 * Real.pi * Complex.I)) : ℍ) : ℂ) =
      ((g⁻¹ • E.lift w : ℍ) : ℂ) + k := by
  have step : ∀ w, ((g⁻¹ • E.lift (w + 2 * Real.pi * Complex.I) : ℍ) : ℂ) =
      ((g⁻¹ • E.lift w : ℍ) : ℂ) + 1 := fun w => by
    rw [E.lift_add, hg, mul_smul, mul_smul, inv_smul_smul, neg_smul_eq, trans_smul_coe]
    simp
  induction k using Int.induction_on generalizing w with
  | zero => simp
  | succ n ih =>
    rw [show w + ((n : ℤ) + 1 : ℤ) * (2 * Real.pi * Complex.I) =
      w + 2 * Real.pi * Complex.I + (n : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring, ih,
      step]
    push_cast
    ring
  | pred n ih =>
    have h1 := step (w + (-(n : ℤ) - 1 : ℤ) * (2 * Real.pi * Complex.I))
    rw [show w + (-(n : ℤ) - 1 : ℤ) * (2 * Real.pi * Complex.I) + 2 * Real.pi * Complex.I =
      w + (-(n : ℤ) : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring, ih] at h1
    push_cast at h1 ⊢
    linear_combination -h1

omit [IsManifold (𝓡 2) ∞ Sbar] [TopologicalSpace S] in
/-- **The lift of the disc is injective.** -/
theorem injOn_lift (E : EndModel ι j N p Γ v h) :
    InjOn E.lift {w : ℂ | w.re < Real.log E.radius} := by
  intro w hw w' hw' e
  have h1 : chartPoint v.1 E.coord (Complex.exp w) = chartPoint v.1 E.coord (Complex.exp w') := by
    rw [← E.proj_lift w hw, ← E.proj_lift w' hw', e]
  have h2 := E.coord.injective (add_left_cancel
    ((chartAt (EuclideanSpace ℝ (Fin 2)) v.1).symm.injOn (E.mem_target hw) (E.mem_target hw') h1))
  obtain ⟨k, rfl⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
  obtain ⟨g, -, -, hg, -⟩ := E.exists_coord
  have h3 := E.coord_lift_add_int hg k w'
  rw [e] at h3
  have hk : (k : ℂ) = 0 := by linear_combination -h3
  simp [hk]

omit [TopologicalSpace S] in
/-- **The chord ends of a family in the logarithmic coordinate.** -/
theorem exists_logFamily (E : EndModel ι j N p Γ v h) (hΨ : IsSpinor ι j N p D Ψ)
    (hΦ : IsChordField ι p D Φ) (hF : Continuous (vectorFrame j N)) {a b : ℝ} (hab : a ≤ b)
    {W W' : ℝ → ℝ → ℂ} (hW : ContinuousOn (fun q : ℝ × ℝ => W q.1 q.2) (Icc a b ×ˢ Icc 0 1))
    (hW' : ContinuousOn (fun q : ℝ × ℝ => W' q.1 q.2) (Icc a b ×ˢ Icc 0 1))
    (hd : ∀ x ∈ Icc a b, ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt (W x) (W' x u) u)
    (hre : ∀ x ∈ Icc a b, ∀ u ∈ Icc (0 : ℝ) 1, (W x u).re < Real.log E.radius)
    (hne : ∀ x ∈ Icc a b, ∀ u ∈ Ioc (0 : ℝ) 1, W x u ≠ W x 0)
    (h0 : ∀ x ∈ Icc a b, W' x 0 ≠ 0) {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Icc a b))
    (hθe : ∀ x ∈ Icc a b, ∃ s : ℝ, 0 < s ∧
      Complex.exp (W x 0) * W' x 0 = (s : ℂ) * Complex.exp (θ x * Complex.I)) :
    ∃ M : ℝ → SL(2, ℝ), ContinuousOn M (Icc a b) ∧ ∀ x ∈ Icc a b,
      CarriesFrame (M x) UpperHalfPlane.I Complex.I (E.lift (W x 0))
        (secantDir (E.lift (W x 0)) (E.lift (W x 1))) ∧
      ∃ V, E.IsLogVec (W x 0) (W' x 0) V ∧ IsChordEnd ι p Φ Ψ (fun u => E.lift (W x u)) V
        (signMatrix (chartSign j N v.1 E.coord (Complex.exp (W a 0)) (θ a) *
          chartSign j N v.1 E.coord (Complex.exp (W x 0)) (θ x)) * M x) := by
  set φ := chartAt (EuclideanSpace ℝ (Fin 2)) v.1
  have h0' : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  let c : ℝ → ℝ → ℍ := fun x u => E.lift (W x u)
  let y : ℝ → ℝ → Sbar := fun x u => chartPoint v.1 E.coord (Complex.exp (W x u))
  let X : ℝ → ℝ := fun x => max a (min b x)
  have hX : ∀ x, X x ∈ Icc a b := fun x => ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hXid : ∀ x ∈ Icc a b, X x = x := fun x hx => by
    simp [X, min_eq_right hx.2, max_eq_right hx.1]
  let Q : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := fun x =>
    (φ v.1 + E.coord (Complex.exp (W x 0)), E.coord (Complex.exp (W x 0) * W' x 0))
  have hQne : ∀ x ∈ Icc a b, (Q x).2 ≠ 0 := fun x hx e =>
    mul_ne_zero (Complex.exp_ne_zero _) (h0 x hx) (E.coord.map_eq_zero_iff.1 e)
  let V : ℝ → PuncturedTangentBundle (𝓡 2) Sbar := fun x =>
    ⟨chartVec v.1 (Q (X x)),
      chartVec_ne_zero (E.mem_target (hre _ (hX x) 0 h0')) (hQne _ (hX x))⟩
  have hVQ : ∀ x ∈ Icc a b, (V x).1 = chartVec v.1 (Q x) := fun x hx => by
    show chartVec v.1 (Q (X x)) = _
    rw [hXid x hx]
  have hvel : ∀ x ∈ Icc a b, ∀ u ∈ Icc (0 : ℝ) 1,
      MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (y x) u ∧
      (⟨y x u, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (y x) u (1 : ℝ)⟩ : TangentBundle (𝓡 2) Sbar) =
        chartVec v.1 (φ v.1 + E.coord (Complex.exp (W x u)),
          E.coord (Complex.exp (W x u) * W' x u)) := fun x hx u hu => by
    have hγ : HasDerivAt (fun u => φ v.1 + E.coord (Complex.exp (W x u)))
        (E.coord (Complex.exp (W x u) * W' x u)) u :=
      (E.coord.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u
        (hd x hx u hu).cexp).const_add _
    exact chartVec_eq_velocity (x₀ := v.1)
      (γ := fun u => φ v.1 + E.coord (Complex.exp (W x u))) (E.mem_target (hre x hx u hu)) hγ
  have hexp : ContinuousOn (fun q : ℝ × ℝ => Complex.exp (W q.1 q.2)) (Icc a b ×ˢ Icc 0 1) :=
    Complex.continuous_exp.comp_continuousOn hW
  have hyc : ContinuousOn (fun q : ℝ × ℝ =>
      (⟨y q.1 q.2, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (y q.1) q.2 (1 : ℝ)⟩ : TangentBundle (𝓡 2) Sbar))
      (Icc a b ×ˢ Icc 0 1) :=
    ((continuousOn_chartVec v.1).comp ((continuousOn_const.add
      (E.coord.continuous.comp_continuousOn hexp)).prodMk
        (E.coord.continuous.comp_continuousOn (hexp.mul hW')))
      fun q hq => ⟨E.mem_target (hre q.1 hq.1 q.2 hq.2), mem_univ _⟩).congr
      fun q hq => (hvel q.1 hq.1 q.2 hq.2).2
  have hVc : ContinuousOn V (Icc a b) := by
    have hm : MapsTo (fun x : ℝ => ((x, 0) : ℝ × ℝ)) (Icc a b) (Icc a b ×ˢ Icc 0 1) :=
      fun x hx => ⟨hx, h0'⟩
    have h1 : ContinuousOn (fun x => chartVec v.1 (Q x)) (Icc a b) :=
      (hyc.comp (f := fun x : ℝ => ((x, 0) : ℝ × ℝ)) (by fun_prop) hm).congr fun x hx =>
        (hvel x hx 0 h0').2.symm
    exact Topology.IsInducing.subtypeVal.continuousOn_iff.2 (h1.congr fun x hx => hVQ x hx)
  have hy : ∀ x ∈ Icc a b, IsChordCurve ι p (c x) (V x) (y x) := fun x hx =>
    { mdiff := fun u hu => (hvel x hx u hu).1
      continuousOn_velocity := hyc.comp (f := fun u : ℝ => ((x, u) : ℝ × ℝ)) (by fun_prop)
        fun u hu => ⟨hx, hu⟩
      velocity_zero := (hvel x hx 0 h0').2.trans (hVQ x hx).symm
      continuousOn_lift := E.continuous_lift.comp_continuousOn
        (hW.comp (f := fun u : ℝ => ((x, u) : ℝ × ℝ)) (by fun_prop) fun u hu => ⟨hx, hu⟩)
      proj := fun u hu => E.proj_lift _ (hre x hx u hu)
      ne_start := fun u hu e => hne x hx u hu
        (E.injOn_lift (hre x hx u (Ioc_subset_Icc_self hu)) (hre x hx 0 h0') e) }
  obtain ⟨M, hM, H⟩ := exists_chordEnd_family hΨ hΦ hab
    (E.continuous_lift.comp_continuousOn hW) hVc hy hyc
  refine ⟨M, hM, fun x hx => ⟨(H x hx).2, V x, hVQ x hx, ?_⟩⟩
  have hframe : ∀ t ∈ Icc a b, vectorFrame j N (V t) =
      chartFrame j N v.1 E.coord (Complex.exp (W t 0), θ t) := fun t ht => by
    obtain ⟨s, hs, e⟩ := hθe t ht
    rw [vectorFrame, hVQ t ht]
    refine immersionFrame_chartVec_eq_chartFrame hs ?_
    show E.coord (Complex.exp (W t 0) * W' t 0) = s • planeDir E.coord (θ t)
    rw [e, planeDir, ← map_smul, Circle.coe_exp, Complex.real_smul]
  have hseg : seg (fun t => vectorFrame j N (V t)) a x =
      chartSign j N v.1 E.coord (Complex.exp (W a 0)) (θ a) *
        chartSign j N v.1 E.coord (Complex.exp (W x 0)) (θ x) := by
    have hsub : Icc a x ⊆ Icc a b := Icc_subset_Icc_right hx.2
    have hc : ContinuousOn (fun t => ((Complex.exp (W t 0), θ t) : ℂ × ℝ)) (Icc a x) :=
      ((hexp.comp (f := fun t : ℝ => ((t, 0) : ℝ × ℝ)) (by fun_prop)
        fun t ht => ⟨ht, h0'⟩).prodMk hθ).mono hsub
    have key := chartSign_mul_seg (j := j) (N := N) hF E.ball_subset_target (κ := E.coord)
      (v := v.1) hx.1 hc fun t ht => by
        show ‖Complex.exp (W t 0)‖ < E.radius
        rw [Complex.norm_exp, ← Real.exp_log E.radius_pos]
        exact Real.exp_lt_exp.2 (hre t (hsub ht) 0 h0')
    have hs : seg (fun t => vectorFrame j N (V t)) a x =
        seg (fun t => chartFrame j N v.1 E.coord (Complex.exp (W t 0), θ t)) a x :=
      segValue_congr fun t ht => hframe t (hsub (by rwa [uIcc_of_le hx.1] at ht))
    rw [hs, ← key, ← mul_assoc, Int.units_mul_self, one_mul]
  exact hseg ▸ (H x hx).1

omit [TopologicalSpace S] in
/-- **The entries of chord ends in a family keep their signs.** -/
theorem entry_mul_pos (E : EndModel ι j N p Γ v h) (hΨ : IsSpinor ι j N p D Ψ)
    (hΦ : IsChordField ι p D Φ) (hF : Continuous (vectorFrame j N)) {a b : ℝ} (hab : a ≤ b)
    {W W' : ℝ → ℝ → ℂ} (hW : ContinuousOn (fun q : ℝ × ℝ => W q.1 q.2) (Icc a b ×ˢ Icc 0 1))
    (hW' : ContinuousOn (fun q : ℝ × ℝ => W' q.1 q.2) (Icc a b ×ˢ Icc 0 1))
    (hd : ∀ x ∈ Icc a b, ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt (W x) (W' x u) u)
    (hre : ∀ x ∈ Icc a b, ∀ u ∈ Icc (0 : ℝ) 1, (W x u).re < Real.log E.radius)
    (hne : ∀ x ∈ Icc a b, ∀ u ∈ Ioc (0 : ℝ) 1, W x u ≠ W x 0)
    (h0 : ∀ x ∈ Icc a b, W' x 0 ≠ 0) {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Icc a b))
    (hθe : ∀ x ∈ Icc a b, ∃ s : ℝ, 0 < s ∧
      Complex.exp (W x 0) * W' x 0 = (s : ℂ) * Complex.exp (θ x * Complex.I))
    (g : SL(2, ℝ)) {i : Fin 2}
    (hnz : ∀ x ∈ Icc a b, ∀ M, CarriesFrame M UpperHalfPlane.I Complex.I (E.lift (W x 0))
      (secantDir (E.lift (W x 0)) (E.lift (W x 1))) → (g * M) 1 i ≠ 0)
    {Va Vb : PuncturedTangentBundle (𝓡 2) Sbar} (hVa : E.IsLogVec (W a 0) (W' a 0) Va)
    (hVb : E.IsLogVec (W b 0) (W' b 0) Vb) {ca cb : ℝ → ℍ} {Ma Mb : SL(2, ℝ)}
    (hca : ∀ u ∈ Icc (0 : ℝ) 1, ca u = E.lift (W a u))
    (hcb : ∀ u ∈ Icc (0 : ℝ) 1, cb u = E.lift (W b u))
    (hMa : IsChordEnd ι p Φ Ψ ca Va Ma) (hMb : IsChordEnd ι p Φ Ψ cb Vb Mb) :
    0 < (((chartSign j N v.1 E.coord (Complex.exp (W a 0)) (θ a) : ℤˣ) : ℤ) * (g * Ma) 1 i) *
      (((chartSign j N v.1 E.coord (Complex.exp (W b 0)) (θ b) : ℤˣ) : ℤ) * (g * Mb) 1 i) := by
  obtain ⟨M, hM, H⟩ := E.exists_logFamily hΨ hΦ hF hab hW hW' hd hre hne h0 hθ hθe
  have key : ∀ {x}, x ∈ Icc a b → ∀ {c V M'}, E.IsLogVec (W x 0) (W' x 0) V →
      (∀ u ∈ Icc (0 : ℝ) 1, c u = E.lift (W x u)) → IsChordEnd ι p Φ Ψ c V M' →
      (g * M') 1 i = ((chartSign j N v.1 E.coord (Complex.exp (W a 0)) (θ a) *
        chartSign j N v.1 E.coord (Complex.exp (W x 0)) (θ x) : ℤˣ) : ℤ) * (g * M x) 1 i := by
    intro x hx c V M' hV hc hM'
    obtain ⟨-, V', hV', h'⟩ := H x hx
    obtain rfl : V = V' := Subtype.ext (hV.trans hV'.symm)
    rw [hM'.unique hΦ (h'.congr hΦ hc), entry_mul_signMatrix_mul]
  have hpos := entry_mul_pos_of_continuousOn hab hM g (i := 1) (k := i)
    fun x hx => hnz x hx _ (H x hx).1
  rw [key (left_mem_Icc.2 hab) hVa hca hMa, key (right_mem_Icc.2 hab) hVb hcb hMb]
  rcases Int.units_eq_one_or (chartSign j N v.1 E.coord (Complex.exp (W a 0)) (θ a)) with e | e <;>
    rcases Int.units_eq_one_or (chartSign j N v.1 E.coord (Complex.exp (W b 0)) (θ b))
      with e' | e' <;> rw [e, e'] <;> simpa using hpos

end EndModel

end Skein.RogerYang.Classical
