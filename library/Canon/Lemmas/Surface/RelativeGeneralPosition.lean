/-
General position of two curves of a surface relative to a third.
-/
import Canon.Lemmas.Surface.CrossingOrPush

/-!
# General position relative to a curve

Finitely many points of a flat curve are slid along it off a closed set that meets it finitely
often, and off a closed set that is fixed pointwise a diagram is moved to meet a flat curve
finitely often.

## Main results

* `Surface.exists_slide_off`
* `Surface.exists_finite_crossings_fixing`
-/

open Set Function Filter Topology Metric
open scoped unitInterval

namespace Surface

open MarkedSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S]

/-- A homeomorphism of the plane supported in the unit disc moves the centre along the axis. -/
private theorem exists_homeomorph_shift : ∃ G : ℂ ≃ₜ ℂ, (∀ z : ℂ, 1 ≤ ‖z‖ → G z = z) ∧
    (∀ z : ℂ, (G z).im = z.im) ∧ G 0 = (1 / 2 : ℝ) := by
  set c : ℂ := ((1 / 2 : ℝ) : ℂ)
  have hc : ‖c‖ < 1 := by simp [c]; norm_num
  let f : ℂ → ℂ := fun p => p + max (1 - ‖p‖) 0 • c
  have happ : ApproximatesLinearOn f ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ)
      univ ⟨‖c‖, norm_nonneg c⟩ := by
    intro x _ y _
    have h1 : f x - f y - ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) (x - y) =
        (max (1 - ‖x‖) 0 - max (1 - ‖y‖) 0) • c := by
      simp only [f, sub_smul, ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.coe_id', id_eq]
      abel
    rw [h1, norm_smul, Real.norm_eq_abs, mul_comm]
    refine mul_le_mul_of_nonneg_left ((abs_max_sub_max_le_abs _ _ _).trans ?_) (norm_nonneg c)
    rw [show 1 - ‖x‖ - (1 - ‖y‖) = ‖y‖ - ‖x‖ by ring, norm_sub_rev]
    exact abs_norm_sub_norm_le y x
  refine ⟨happ.toHomeomorph f (Or.inr ?_), fun z hz => ?_, fun z => ?_, ?_⟩
  · have h1 : ‖(((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ).symm : ℂ ≃L[ℝ] ℂ) :
        ℂ →L[ℝ] ℂ)‖₊ = 1 := by
      rw [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl]
      exact ContinuousLinearMap.nnnorm_id
    rw [h1, inv_one]
    exact_mod_cast hc
  · show f z = z
    simp only [f, max_eq_right (sub_nonpos.2 hz), zero_smul, add_zero]
  · show (f z).im = z.im
    simp [f, c]
  · show f 0 = c
    simp [f]

/-- One point of a flat curve is slid along it off a closed set, finitely many others resting. -/
private theorem exists_slide_point {β Z : Set S} (hβ : ∀ x ∈ β, PlanarAt β x {w | w.im = 0})
    (hfin : (Z ∩ β).Finite) {Q : Set S} (hQ : Q.Finite) {q : S}
    (hq : q ∈ β) (hqQ : q ∉ Q) :
    ∃ H : I → S ≃ₜ S, Continuous (fun p : I × S => H p.1 p.2) ∧ H 0 = Homeomorph.refl S ∧
      H 1 '' β = β ∧ (∀ x ∈ Q, H 1 x = x) ∧ H 1 q ∉ Z := by
  obtain ⟨e₀, hqe, he0, heβ⟩ := hβ q hq
  rw [image_inter_source_eq_iff] at heβ
  set O := (Q ∪ (Z ∩ β) \ {q})ᶜ
  have hO : IsOpen O := (hQ.union hfin.sdiff).isClosed.isOpen_compl
  set e₁ := e₀.restr O
  have hs₁ : e₁.source = e₀.source ∩ O := e₀.restr_source' _ hO
  have hq₁ : q ∈ e₁.source := hs₁ ▸ ⟨hqe, fun h => h.elim hqQ fun h => h.2 rfl⟩
  obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.1 e₁.open_target 0
    (show (0 : ℂ) ∈ e₁.target from he0 ▸ e₁.map_source hq₁)
  set ρ : ℂ := ((r / 2 : ℝ) : ℂ)
  have hρ : ρ ≠ 0 := by simp [ρ, hr.ne']
  set e := e₁.transHomeomorph (Homeomorph.mulRight₀ ρ⁻¹ (inv_ne_zero hρ))
  have hsub : closedBall (0 : ℂ) 1 ⊆ e.target := by
    intro z hz
    have hz1 : z * ρ ∈ e₁.target := hrt (by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      nlinarith [mem_closedBall_zero_iff.1 hz, norm_nonneg z])
    simpa [e, OpenPartialHomeomorph.transHomeomorph_target, mul_assoc, hρ] using hz1
  have hex : ∀ x, e x = e₁ x * ρ⁻¹ := fun x => rfl
  have heq : e q = 0 := by rw [hex, show e₁ q = 0 from he0, zero_mul]
  have heax : ∀ x ∈ e.source, x ∈ β ↔ (e x).im = 0 := fun x hx => by
    rw [heβ x (hs₁ ▸ hx : x ∈ e₀.source ∩ O).1, hex, ← Complex.ofReal_inv,
      Complex.im_mul_ofReal]
    simp [hr.ne', show e₁ x = e₀ x from rfl]
  obtain ⟨G, hG, hGim, hG0⟩ := exists_homeomorph_shift
  obtain ⟨Ψ, hΨc, hΨ0, hΨ1, hΨfix⟩ := Jordan.exists_isotopy_of_forall_one_le_norm G hG
  obtain ⟨H, hHc, hH0, hHout, hHon⟩ := MarkedSurface.exists_isotopy_of_chart e
    (isCompact_closedBall (0 : ℂ) 1) hsub (fun t => Ψ t) (fun t => (Ψ t).symm) hΨc
    (fun t => (Ψ t).symm.continuous) (fun t z => (Ψ t).symm_apply_apply z)
    (fun t z => (Ψ t).apply_symm_apply z)
    (fun t z hz => hΨfix t z (le_of_lt (by simpa using hz))) (fun z => by simp [hΨ0])
  have hGball : ∀ z ∈ closedBall (0 : ℂ) 1, G z ∈ closedBall (0 : ℂ) 1 := fun z hz => by
    by_contra h
    have h' : G z = z := G.injective (hG _ (le_of_lt (by simpa using h)))
    rw [h'] at h
    exact h hz
  have hrest : ∀ x ∉ e.source, H 1 x = x := fun x hx => hHout 1 x fun ⟨z, hz, hzx⟩ =>
    hx (hzx ▸ e.map_target (hsub hz))
  have hiff : ∀ x, H 1 x ∈ β ↔ x ∈ β := fun x => by
    by_cases hx : x ∈ e.symm '' closedBall 0 1
    · obtain ⟨z, hz, rfl⟩ := hx
      have hs := e.map_target (hsub hz)
      rw [hHon 1 _ hs, e.right_inv (hsub hz), hΨ1,
        heax _ (e.map_target (hsub (hGball z hz))), e.right_inv (hsub (hGball z hz)), heax _ hs,
        e.right_inv (hsub hz), hGim]
    · rw [hHout 1 x hx]
  refine ⟨H, hHc, hH0, ?_, fun x hx => hrest x fun h => (hs₁ ▸ h : x ∈ e₀.source ∩ O).2 (Or.inl hx),
    fun hZ => ?_⟩
  · ext x
    refine ⟨?_, fun hx => ⟨(H 1).symm x, (hiff _).1 (by rwa [(H 1).apply_symm_apply]),
      (H 1).apply_symm_apply x⟩⟩
    rintro ⟨y, hy, rfl⟩
    exact (hiff y).2 hy
  · have hmem := (hiff q).2 hq
    have hv : H 1 q = e.symm (1 / 2 : ℝ) := by rw [hHon 1 q hq₁, heq, hΨ1, hG0]
    have hhalf : ((1 / 2 : ℝ) : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp; norm_num
    have hs := e.map_target (hsub hhalf)
    have hne : H 1 q ≠ q := fun h => by
      rw [hv] at h
      have := congrArg e h
      rw [e.right_inv (hsub hhalf), heq] at this
      norm_num at this
    exact (hs₁ ▸ (hv ▸ hs : H 1 q ∈ e.source) : H 1 q ∈ e₀.source ∩ O).2
      (Or.inr ⟨⟨hZ, hmem⟩, hne⟩)

/-- **Finitely many points slide along a flat curve off a closed set.** -/
theorem exists_slide_off {β Z P : Set S} (hβ : ∀ x ∈ β, PlanarAt β x {w | w.im = 0})
    (hfin : (Z ∩ β).Finite) (hP : P.Finite) (hPβ : P ⊆ β) :
    ∃ H : I → S ≃ₜ S, Continuous (fun p : I × S => H p.1 p.2) ∧ H 0 = Homeomorph.refl S ∧
      H 1 '' β = β ∧ Disjoint (H 1 '' P) Z := by
  induction P, hP using Set.Finite.induction_on with
  | empty => exact ⟨fun _ => Homeomorph.refl S, continuous_snd, rfl, image_id β, by simp⟩
  | @insert q P hqP hP ih =>
    obtain ⟨H, hc, h0, hHβ, hd⟩ := ih ((subset_insert q P).trans hPβ)
    obtain ⟨G, hGc, hG0, hGβ, hGfix, hGq⟩ := exists_slide_point hβ hfin (hP.image (H 1))
      (q := H 1 q) (hHβ.le (mem_image_of_mem _ (hPβ (mem_insert q P))))
      (fun ⟨x, hx, h⟩ => hqP ((H 1).injective h ▸ hx))
    refine ⟨fun t => (H t).trans (G t), hGc.comp (continuous_fst.prodMk hc),
      Homeomorph.ext fun x => by simp [h0, hG0], ?_, ?_⟩
    · show (G 1 ∘ H 1) '' β = β
      rw [image_comp, hHβ, hGβ]
    · rw [disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ hZ
      rcases hx with rfl | hx
      · exact hGq hZ
      · exact disjoint_left.1 hd (mem_image_of_mem _ hx)
          (hGfix _ (mem_image_of_mem _ hx) ▸ hZ : H 1 x ∈ Z)

omit [T2Space S] in
/-- A flat curve that holds finitely many marked points is a diagram. -/
theorem isCurveDiagram_of_planarAt {M L : Set S} (hL : IsCompact L)
    (hL' : ∀ x ∈ L, PlanarAt L x {w | w.im = 0}) (hfin : (L ∩ M).Finite) :
    IsCurveDiagram M L where
  isCompact := hL
  unmarked x hx _ := Or.inl (hL' x hx)
  marked x hx _ := by
    classical
    refine ⟨{1, -1}, Finset.insert_nonempty _ _, fun u hu => ?_, Or.inl ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> simp
    · have h : star {1, -1} = {w : ℂ | w.im = 0} := by
        ext z
        constructor
        · rintro ⟨u, hu, t, -, rfl⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl <;> simp
        · intro hz
          rcases le_total 0 z.re with h | h
          · exact ⟨1, by simp, z.re, h, Complex.ext (by simp) (by simpa using hz)⟩
          · exact ⟨-1, by simp, -z.re, by linarith, Complex.ext (by simp) (by simpa using hz)⟩
      rw [h]
      exact hL' x hx
  finite_marked := hfin

/-- **General position relative to a fixed set.** Off a closed set that an isotopy fixes, a
diagram is moved to meet a flat compact curve finitely often, if the three have no common point. -/
theorem exists_finite_crossings_fixing {M K L : Set S} (hM : IsClosed M) (hK : IsCompact K)
    (hK' : ∀ x ∈ K, PlanarAt K x {w | w.im = 0}) (hL : IsCurveDiagram M L)
    (htri : ∀ x ∈ K, x ∈ M → x ∉ L) :
    ∃ H : I → S ≃ₜ S, Continuous (fun p : I × S => H p.1 p.2) ∧ H 0 = Homeomorph.refl S ∧
      (∀ x ∈ M, H 1 x = x) ∧ (K ∩ H 1 '' L).Finite := by
  classical
  have hBc : IsCompact (K ∩ {x | ¬IsGeneralAt M K L x}) := by
    refine hK.of_isClosed_subset ?_ inter_subset_left
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    by_cases hxK : x ∈ K
    · have hg : IsGeneralAt M K L x := by_contra fun h => hx ⟨hxK, h⟩
      obtain ⟨V, hV, hVK⟩ :=
        mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hg.eventually hL.isCompact.isClosed)
      exact mem_of_superset hV fun y hy hyB => hyB.2 (hVK ⟨hy, hyB.1⟩)
    · exact mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds hxK) fun y hy hyB => hy hyB.1
  have hchart : ∀ x ∈ K ∩ {x | ¬IsGeneralAt M K L x}, ∃ e : OpenPartialHomeomorph S ℂ,
      x ∈ e.source ∧ e x = 0 ∧ diamond 1 ⊆ e.target ∧ (∀ y ∈ e.source ∩ M, e y ∉ diamond 1) ∧
      e '' (K ∩ e.source) = {z | z.im = 0} ∩ e.target := by
    intro x hx
    have hxM : x ∉ M := fun h => hx.2 (Or.inl (htri x hx.1 h))
    obtain ⟨e₀, hx₀, hx0, hK₀⟩ := hK' x hx.1
    obtain ⟨e, r, hr, hxe, hxe0, hd, hsrc, hsc⟩ :=
      exists_chart_diamond e₀ hx₀ hx0 hM.isOpen_compl hxM
    refine ⟨e, hxe, hxe0, hd, fun y hy => absurd hy.2 (hsrc hy.1).2, ?_⟩
    rw [image_inter_source_eq_iff] at hK₀ ⊢
    intro y hy
    rw [hK₀ y (hsrc hy).1, hsc y hy]
    simp [hr.ne']
  choose e hxe hxe0 hd hMe hKe using hchart
  have hO : IsOpen {z : ℂ | |z.re| + |z.im| < 1 / 2} :=
    isOpen_lt ((continuous_abs.comp Complex.continuous_re).add
      (continuous_abs.comp Complex.continuous_im)) continuous_const
  obtain ⟨t, ht⟩ := hBc.elim_nhds_subcover'
    (fun x hx => (e x hx).symm '' {z | |z.re| + |z.im| < 1 / 2}) fun x hx => by
      have hsub : {z : ℂ | |z.re| + |z.im| < 1 / 2} ⊆ (e x hx).target := fun z hz =>
        hd x hx (show |z.re| + |z.im| ≤ 1 by linarith [show |z.re| + |z.im| < 1 / 2 from hz])
      refine ((e x hx).isOpen_image_symm_of_subset_target hO hsub).mem_nhds ⟨0, ?_, ?_⟩
      · show |(0 : ℂ).re| + |(0 : ℂ).im| < 1 / 2
        simp
      · rw [← hxe0 x hx, (e x hx).left_inv (hxe x hx)]
  obtain ⟨L', hLL', hg, hgood⟩ := exists_ambientIsotopic_isGeneralAt_charts_of
    (fun _ hL' e he hMe hKe h1 h2 =>
      exists_ambientIsotopic_isGeneralAt_of_line hL' e he hMe hKe h1 h2) hL t
    (fun x => e x x.2) (fun x _ => hd x x.2) (fun x _ => hMe x x.2) (fun x _ => hKe x x.2)
  obtain ⟨H, hc, h0, hfix, rfl⟩ := hLL'
  refine ⟨H, hc, h0, hfix 1, ?_⟩
  have hgen : ∀ x ∈ K, IsGeneralAt M K (H 1 '' L) x := fun x hxK => by
    by_cases hx : IsGeneralAt M K L x
    · exact hg x hxK hx
    · obtain ⟨i, hi, z, hz, hzx⟩ : ∃ i ∈ t, x ∈ (e i i.2).symm '' {z | |z.re| + |z.im| < 1 / 2} := by
        simpa using ht ⟨hxK, hx⟩
      exact hgood i hi x ⟨hxK, z, show |z.re| + |z.im| ≤ 1 / 2 from le_of_lt hz, hzx⟩
  -- a common point is isolated
  have hKL : IsCompact (K ∩ H 1 '' L) :=
    hK.inter_right (hL.isCompact.image (H 1).continuous).isClosed
  have hnhds : ∀ x ∈ K ∩ H 1 '' L, ∃ U ∈ 𝓝 x, K ∩ H 1 '' L ∩ U ⊆ {x} := by
    rintro x ⟨hxK, hxL⟩
    rcases hgen x hxK with h | ⟨-, c, hxc, hc0, hcK, hcL⟩ | ⟨hxM, -⟩
    · exact absurd hxL h
    · rw [image_inter_source_eq_iff] at hcK hcL
      refine ⟨c.source, c.open_source.mem_nhds hxc, fun y ⟨⟨hyK, hyL⟩, hyc⟩ => ?_⟩
      exact c.injOn hyc hxc (Complex.ext (by rw [hc0]; exact (hcL y hyc).1 hyL)
        (by rw [hc0]; exact (hcK y hyc).1 hyK))
    · obtain ⟨y, hy, hyx⟩ := hxL
      rw [(H 1).injective (hyx.trans (hfix 1 x hxM).symm)] at hy
      exact absurd hy (htri x hxK hxM)
  choose U hU hUs using hnhds
  obtain ⟨s, hs⟩ := hKL.elim_nhds_subcover' U hU
  refine (s.finite_toSet.image Subtype.val).subset fun y hy => ?_
  obtain ⟨i, hi, hiy⟩ : ∃ i ∈ s, y ∈ U i i.2 := by simpa using hs hy
  exact ⟨i, hi, (hUs i i.2 ⟨hy, hiy⟩).symm⟩

end Surface
