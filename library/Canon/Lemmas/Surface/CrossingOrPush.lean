/-
An isolated common point of two flat curves is a crossing or can be pushed off.
-/
import Canon.Lemmas.Surface.CircleDiagrams
import Canon.Lemmas.Jordan.PushAcross
import Canon.Lemmas.MarkedSurface.GeneralPosition.Cone
import Canon.Lemmas.MarkedSurface.PlanarImplant
import Canon.Lemmas.MarkedSurface.SphereCharts
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

/-!
# Crossings or touchings

Two curves of a surface, each flat at every point, with finitely many common points, cross at
each of these, or an isotopy supported near one of them lowers their number by one. So the two
curves cross wherever they meet if no isotopy of the surface lowers the number of common points.

Route: at a common point the second curve leaves on two branches that avoid the first, so each
keeps to a side. On equal sides a small lift frees the point; on opposite sides the four arms are
straightened by the cone lemma and sheared onto the axes.

## Main results

* `Surface.crossing_or_exists_fewer`
* `Surface.transverse_of_least`, `Surface.transverse_of_least_fixing`
-/

open Set Function Topology Metric
open scoped unitInterval

namespace Surface

open MarkedSurface

/-- A homeomorphism of the plane supported in the unit disc raises every point of it. -/
private theorem exists_homeomorph_lift : ∃ G : ℂ ≃ₜ ℂ, (∀ z : ℂ, 1 ≤ ‖z‖ → G z = z) ∧
    ∀ z : ℂ, ‖z‖ < 1 → z.im < (G z).im := by
  set c : ℂ := (1 / 2 : ℝ) • Complex.I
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
  refine ⟨happ.toHomeomorph f (Or.inr ?_), fun z hz => ?_, fun z hz => ?_⟩
  · have h1 : ‖(((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ).symm : ℂ ≃L[ℝ] ℂ) :
        ℂ →L[ℝ] ℂ)‖₊ = 1 := by
      rw [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl]
      exact ContinuousLinearMap.nnnorm_id
    rw [h1, inv_one]
    exact_mod_cast hc
  · show f z = z
    simp only [f, max_eq_right (sub_nonpos.2 hz), zero_smul, add_zero]
  · show z.im < (f z).im
    have : 0 < 1 - ‖z‖ := by linarith
    simp only [f, max_eq_left this.le, Complex.add_im, Complex.smul_im, c, Complex.I_im,
      smul_eq_mul]
    linarith

/-- Two arms on opposite sides of the real axis are carried onto the imaginary axis, the real one
staying real. -/
private theorem exists_axes {β β' : ℝ → ℂ} (hc : ContinuousOn β (Icc 0 1))
    (hc' : ContinuousOn β' (Icc 0 1)) (hi : InjOn β (Icc 0 1)) (hi' : InjOn β' (Icc 0 1))
    (h0 : β 0 = 0) (h0' : β' 0 = 0) (h1 : ‖β 1‖ = 1) (h1' : ‖β' 1‖ = 1)
    (hlt : ∀ t ∈ Ico (0 : ℝ) 1, ‖β t‖ < 1) (hlt' : ∀ t ∈ Ico (0 : ℝ) 1, ‖β' t‖ < 1)
    (hup : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < (β t).im) (hdn : ∀ t ∈ Ioc (0 : ℝ) 1, (β' t).im < 0) :
    ∃ (Φ : ℂ ≃ₜ ℂ) (r : ℝ), 0 < r ∧ Φ 0 = 0 ∧ (∀ z, (Φ z).im = 0 ↔ z.im = 0) ∧
      ∀ z ∈ ball (0 : ℂ) r, (Φ z).re = 0 ↔ z ∈ β '' Icc 0 1 ∪ β' '' Icc 0 1 := by
  set u := β 1
  set v := β' 1
  have hu : 0 < u.im := hup 1 (by simp)
  have hv : v.im < 0 := hdn 1 (by simp)
  let q : Fin 4 → ℂ := ![1, -1, u, v]
  let a : Fin 4 → Set ℂ :=
    ![segment ℝ 0 1, segment ℝ 0 (-1), β '' Icc 0 1, β' '' Icc 0 1]
  have harc : Jordan.IsArc (β '' Icc 0 1) 0 u := ⟨β, hc, hi, rfl, h0, rfl⟩
  have harc' : Jordan.IsArc (β' '' Icc 0 1) 0 v := ⟨β', hc', hi', rfl, h0', rfl⟩
  have hsim : ∀ {w : ℂ}, (w = 1 ∨ w = -1) → ∀ z ∈ segment ℝ 0 w, z.im = 0 := by
    intro w hw z hz
    obtain ⟨t, -, -, -, him⟩ := Jordan.exists_of_mem_segment hz
    rcases hw with rfl | rfl <;> simpa using him
  have hreal : ∀ z ∈ β '' Icc 0 1, z ≠ 0 → 0 < z.im := by
    rintro _ ⟨t, ht, rfl⟩ hne
    exact hup t ⟨lt_of_le_of_ne ht.1 (fun h => hne (by rw [← h, h0])), ht.2⟩
  have hreal' : ∀ z ∈ β' '' Icc 0 1, z ≠ 0 → z.im < 0 := by
    rintro _ ⟨t, ht, rfl⟩ hne
    exact hdn t ⟨lt_of_le_of_ne ht.1 (fun h => hne (by rw [← h, h0'])), ht.2⟩
  have h0mem : ∀ i, (0 : ℂ) ∈ a i := by
    intro i
    fin_cases i
    exacts [left_mem_segment ℝ 0 1, left_mem_segment ℝ 0 (-1), ⟨0, by simp, h0⟩,
      ⟨0, by simp, h0'⟩]
  have hpos : ∀ z ∈ segment ℝ (0 : ℂ) 1, 0 ≤ z.re := by
    intro z hz
    obtain ⟨t, ht0, -, hre, -⟩ := Jordan.exists_of_mem_segment hz
    simp at hre; linarith
  have hneg : ∀ z ∈ segment ℝ (0 : ℂ) (-1), z.re ≤ 0 := by
    intro z hz
    obtain ⟨t, ht0, -, hre, -⟩ := Jordan.exists_of_mem_segment hz
    simp at hre; linarith
  have hside : ∀ z ≠ 0, ∀ i j, i ≠ j → z ∈ a i → z ∈ a j → False := by
    intro z hz i j hij hi hj
    have key : ∀ i, z ∈ a i → (i = 0 → z.im = 0 ∧ 0 < z.re) ∧ (i = 1 → z.im = 0 ∧ z.re < 0) ∧
        (i = 2 → 0 < z.im) ∧ (i = 3 → z.im < 0) := by
      intro i hi
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl
      · refine ⟨hsim (Or.inl rfl) z hi, lt_of_le_of_ne (hpos z hi) fun h => hz ?_⟩
        exact Complex.ext (by simp [← h]) (by simp [hsim (Or.inl rfl) z hi])
      · refine ⟨hsim (Or.inr rfl) z hi, lt_of_le_of_ne (hneg z hi) fun h => hz ?_⟩
        exact Complex.ext (by simp [h]) (by simp [hsim (Or.inr rfl) z hi])
      · exact hreal z hi hz
      · exact hreal' z hi hz
    have ki := key i hi
    have kj := key j hj
    fin_cases i <;> fin_cases j <;> simp at hij ki kj <;> linarith
  obtain ⟨H, hH, hH0, hHq⟩ := exists_homeomorph_cone q (fun j => by fin_cases j <;> simp [q, h1, h1'])
    (by
      intro i j hij
      have e := congrArg Complex.im hij
      have e' := congrArg Complex.re hij
      fin_cases i <;> fin_cases j <;> first | rfl | (simp [q] at e e'; linarith))
    a (fun j => by
      fin_cases j
      exacts [Jordan.isArc_segment zero_ne_one, Jordan.isArc_segment (by simp), harc, harc'])
    (fun j => by
      have hseg : ∀ {w : ℂ}, ‖w‖ = 1 → segment ℝ 0 w ⊆ ball 0 1 ∪ {w} := by
        intro w hw z hz
        rw [segment_eq_image'] at hz
        obtain ⟨t, ht, rfl⟩ := hz
        rcases ht.2.lt_or_eq with h | rfl
        · exact Or.inl (by simpa [norm_smul, hw, abs_of_nonneg ht.1] using h)
        · exact Or.inr (by simp)
      have harm : ∀ {γ : ℝ → ℂ}, (∀ t ∈ Ico (0 : ℝ) 1, ‖γ t‖ < 1) →
          γ '' Icc 0 1 ⊆ ball 0 1 ∪ {γ 1} := by
        rintro γ hγ _ ⟨t, ht, rfl⟩
        rcases ht.2.lt_or_eq with h | rfl
        exacts [Or.inl (by simpa using hγ t ⟨ht.1, h⟩), Or.inr rfl]
      fin_cases j
      exacts [hseg (by simp), hseg (by simp), harm hlt, harm hlt'])
    (fun i j hij => Subset.antisymm (fun z hz => by_contra fun hne => hside z hne i j hij hz.1 hz.2)
      (singleton_subset_iff.2 ⟨h0mem i, h0mem j⟩))
  have hHu : H '' segment ℝ 0 u = β '' Icc 0 1 := hHq 2
  have hHv : H '' segment ℝ 0 v = β' '' Icc 0 1 := hHq 3
  have hHp : H '' segment ℝ 0 1 = segment ℝ 0 1 := hHq 0
  have hHn : H '' segment ℝ 0 (-1) = segment ℝ 0 (-1) := hHq 1
  have hax : ∀ z : ℂ, z.im = 0 → ‖z‖ ≤ 1 → z ∈ segment ℝ 0 1 ∪ segment ℝ 0 (-1) := by
    intro z hz hle
    have hre := Complex.abs_re_le_norm z
    rw [segment_eq_image', segment_eq_image']
    rcases le_total 0 z.re with h | h
    · exact Or.inl ⟨z.re, ⟨h, by linarith [le_abs_self z.re]⟩,
        Complex.ext (by simp) (by simp [hz])⟩
    · exact Or.inr ⟨-z.re, ⟨by linarith, by linarith [neg_abs_le z.re]⟩,
        Complex.ext (by simp) (by simp [hz])⟩
  have hHaxis : ∀ w : ℂ, (H w).im = 0 ↔ w.im = 0 := by
    intro w
    constructor <;> intro h
    · rcases le_or_gt ‖H w‖ 1 with hle | hgt
      · rcases hax _ h hle with hs | hs
        · obtain ⟨x, hx, e⟩ := hHp.ge hs
          exact H.injective e ▸ hsim (Or.inl rfl) x hx
        · obtain ⟨x, hx, e⟩ := hHn.ge hs
          exact H.injective e ▸ hsim (Or.inr rfl) x hx
      · have e := H.injective (hH _ hgt.le)
        rwa [e] at h
    · rcases le_or_gt ‖w‖ 1 with hle | hgt
      · rcases hax _ h hle with hs | hs
        · exact hsim (Or.inl rfl) _ (hHp.le ⟨w, hs, rfl⟩)
        · exact hsim (Or.inr rfl) _ (hHn.le ⟨w, hs, rfl⟩)
      · rwa [hH _ hgt.le]
  let κ : ℝ → ℝ := fun y => u.re / u.im * max y 0 + v.re / v.im * min y 0
  have hκ : Continuous κ := by fun_prop
  let T : ℂ ≃ₜ ℂ :=
    { toFun := fun z => ((z.re - κ z.im : ℝ) : ℂ) + (z.im : ℂ) * Complex.I
      invFun := fun z => ((z.re + κ z.im : ℝ) : ℂ) + (z.im : ℂ) * Complex.I
      left_inv := fun z => Complex.ext (by simp) (by simp)
      right_inv := fun z => Complex.ext (by simp) (by simp)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hTre : ∀ z, (T z).re = z.re - κ z.im := fun z => by simp [T]
  have hTim : ∀ z, (T z).im = z.im := fun z => by simp [T]
  obtain ⟨r, hr, hrs⟩ := Metric.continuousAt_iff.1 H.symm.continuous.continuousAt
    (min 1 (min u.im (-v.im))) (lt_min one_pos (lt_min hu (by linarith)))
  have hs0 : H.symm 0 = 0 := by rw [Homeomorph.symm_apply_eq, hH0]
  refine ⟨H.symm.trans T, r, hr, Complex.ext (by simp [hTre, hs0, κ]) (by simp [hTim, hs0]),
    fun z => ?_, fun z hz => ?_⟩
  · rw [Homeomorph.trans_apply, hTim, ← hHaxis, H.apply_symm_apply]
  · obtain ⟨w, rfl⟩ := H.surjective z
    have hw := hrs hz
    rw [hs0, dist_zero_right, H.symm_apply_apply, lt_min_iff, lt_min_iff] at hw
    obtain ⟨-, hwu, hwv⟩ := hw
    have him := abs_le.1 (Complex.abs_im_le_norm w)
    rw [Homeomorph.trans_apply, H.symm_apply_apply, hTre, ← hHu, ← hHv, mem_union,
      H.injective.mem_set_image, H.injective.mem_set_image, segment_eq_image', segment_eq_image']
    constructor
    · intro h
      rcases le_total 0 w.im with hp | hn
      · refine Or.inl ⟨w.im / u.im, ⟨div_nonneg hp hu.le, (div_le_one hu).2 (by linarith)⟩,
          Complex.ext ?_ (by simp [div_mul_cancel₀ _ hu.ne'])⟩
        simp only [κ, max_eq_left hp, min_eq_right hp, mul_zero, add_zero] at h
        simp only [zero_add, sub_zero, Complex.smul_re, smul_eq_mul]
        field_simp at h ⊢
        linarith
      · refine Or.inr ⟨w.im / v.im, ⟨div_nonneg_of_nonpos hn hv.le,
          (div_le_one_of_neg hv).2 (by linarith)⟩,
          Complex.ext ?_ (by simp [div_mul_cancel₀ _ hv.ne])⟩
        simp only [κ, max_eq_right hn, min_eq_left hn, mul_zero, zero_add] at h
        simp only [zero_add, sub_zero, Complex.smul_re, smul_eq_mul]
        have e := hv.ne
        field_simp at h ⊢
        linarith
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) <;>
        simp only [zero_add, sub_zero, Complex.smul_re, Complex.smul_im, smul_eq_mul, κ]
      · rw [max_eq_left (mul_nonneg ht.1 hu.le), min_eq_right (mul_nonneg ht.1 hu.le)]
        field_simp
        ring
      · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos ht.1 hv.le),
          min_eq_left (mul_nonpos_of_nonneg_of_nonpos ht.1 hv.le)]
        have e := hv.ne
        field_simp
        ring

/-- A point of the first arc at the height `ρ` before which the norm is below it. -/
private theorem exists_first_norm {g : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 1)) (h0 : g 0 = 0)
    {ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ < ‖g 1‖) :
    ∃ s ∈ Ioc (0 : ℝ) 1, ‖g s‖ = ρ ∧ ∀ t ∈ Ico 0 s, ‖g t‖ < ρ := by
  set C := Icc (0 : ℝ) 1 ∩ (fun t => ‖g t‖) ⁻¹' Ici ρ
  have hC : IsCompact C := isCompact_Icc.of_isClosed_subset
    (hg.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨s, ⟨hs, hsρ⟩, hmin⟩ := hC.exists_isLeast ⟨1, by simp, h1.le⟩
  have hlt : ∀ t ∈ Ico 0 s, ‖g t‖ < ρ := fun t ht =>
    not_le.1 fun h => ht.2.not_ge (hmin ⟨⟨ht.1, ht.2.le.trans hs.2⟩, h⟩)
  have hs0 : 0 < s := lt_of_le_of_ne hs.1 fun h => by
    simp [← h, h0] at hsρ
    linarith
  obtain ⟨t, ht, hte⟩ := intermediate_value_Icc hs.1 (hg.norm.mono (Icc_subset_Icc_right hs.2))
    (show ρ ∈ Icc ‖g 0‖ ‖g s‖ from ⟨by simp [h0, hρ.le], hsρ⟩)
  rcases ht.2.lt_or_eq with h | rfl
  · exact absurd hte (hlt t ⟨ht.1, h⟩).ne
  · exact ⟨t, ⟨hs0, hs.2⟩, hte, hlt⟩

variable {S : Type*} [TopologicalSpace S] [T2Space S]

/-- **Crossing or push.** At a common point of two flat curves with finitely many common points
either they cross, or the second one stays on one side of the first and an isotopy of the surface,
at rest on a given closed set off the point, frees the point and keeps the others. -/
theorem crossing_or_exists_fewer {A B C : Set S} (hA' : ∀ x ∈ A, PlanarAt A x {w | w.im = 0})
    (hB' : ∀ x ∈ B, PlanarAt B x {w | w.im = 0}) (hfin : (A ∩ B).Finite) (hC : IsClosed C) {p : S}
    (hp : p ∈ A ∩ B) (hpC : p ∉ C) :
    (∃ e : OpenPartialHomeomorph S ℂ, p ∈ e.source ∧ e p = 0 ∧
      e '' (A ∩ e.source) = {z | z.im = 0} ∩ e.target ∧
      e '' (B ∩ e.source) = {z | z.re = 0} ∩ e.target) ∨
    (∃ e : OpenPartialHomeomorph S ℂ, p ∈ e.source ∧ e p = 0 ∧ closedBall 0 1 ⊆ e.target ∧
        (∀ x ∈ e.source, x ∈ A ↔ (e x).im = 0) ∧
        ∀ x ∈ B, x ∈ e.source → e x ∈ closedBall (0 : ℂ) 1 → 0 ≤ (e x).im) ∧
    ∃ H : I → S ≃ₜ S, Continuous (fun q : I × S => H q.1 q.2) ∧ H 0 = Homeomorph.refl S ∧
      (∀ x ∈ C, H 1 x = x) ∧ A ∩ H 1 '' B = (A ∩ B) \ {p} := by
  classical
  obtain ⟨e₀, hpe₀, he₀0, he₀A⟩ := hA' p hp.1
  obtain ⟨f, hpf, hf0, hfB⟩ := hB' p hp.2
  rw [image_inter_source_eq_iff] at he₀A hfB
  -- a chart of `A` without other common points
  set e₁ := e₀.restr (((A ∩ B) \ {p}) ∪ C)ᶜ with he₁
  have hopen : IsOpen (((A ∩ B) \ {p}) ∪ C)ᶜ := (hfin.sdiff.isClosed.union hC).isOpen_compl
  have hs₁ : e₁.source = e₀.source ∩ (((A ∩ B) \ {p}) ∪ C)ᶜ := e₀.restr_source' _ hopen
  have hpe : p ∈ e₁.source := hs₁ ▸ ⟨hpe₀, fun h => h.elim (fun h => h.2 rfl) hpC⟩
  have hA₁ : ∀ x ∈ e₁.source, x ∈ A ↔ (e₁ x).im = 0 := fun x hx => he₀A x (hs₁ ▸ hx).1
  have honly : ∀ x ∈ e₁.source, x ∈ A → x ∈ B → x = p := fun x hx ha hb =>
    by_contra fun h => (hs₁ ▸ hx).2 (Or.inl ⟨⟨ha, hb⟩, h⟩)
  -- the two branches of `B`
  set W := e₁.source ∩ f.source
  have hW : IsOpen W := e₁.open_source.inter f.open_source
  obtain ⟨δ, hδ, hδW⟩ := Metric.isOpen_iff.1
    (f.isOpen_image_of_subset_source hW inter_subset_right) 0 ⟨p, ⟨hpe, hpf⟩, hf0⟩
  set γ : ℝ → ℂ := fun t => e₁ (f.symm ((t * (δ / 2) : ℝ) : ℂ))
  have hmem : ∀ t ∈ Icc (-1 : ℝ) 1, ((t * (δ / 2) : ℝ) : ℂ) ∈ f '' W := by
    intro t ht
    refine hδW (mem_ball_zero_iff.2 ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (half_pos hδ)]
    have : |t| ≤ 1 := abs_le.2 ht
    nlinarith
  have hback : ∀ t ∈ Icc (-1 : ℝ) 1, f.symm ((t * (δ / 2) : ℝ) : ℂ) ∈ W ∧
      ((t * (δ / 2) : ℝ) : ℂ) ∈ f.target := by
    intro t ht
    obtain ⟨x, hx, hxe⟩ := hmem t ht
    rw [← hxe, f.left_inv hx.2]
    exact ⟨hx, f.map_source hx.2⟩
  have hγc : ContinuousOn γ (Icc (-1) 1) :=
    e₁.continuousOn.comp (f.symm.continuousOn.comp
      (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).continuousOn
      fun t ht => (hback t ht).2) fun t ht => (hback t ht).1.1
  have hf0' : f.symm 0 = p := by rw [← hf0, f.left_inv hpf]
  have hγ0 : γ 0 = 0 := by
    simp only [γ, zero_mul, Complex.ofReal_zero, hf0']
    exact he₀0
  have hγi : InjOn γ (Icc (-1) 1) := by
    intro t ht s hs h
    have := f.symm.injOn (hback t ht).2 (hback s hs).2
      (e₁.injOn (hback t ht).1.1 (hback s hs).1.1 h)
    exact mul_right_cancel₀ (half_pos hδ).ne' (Complex.ofReal_injective this)
  have hγB : ∀ t ∈ Icc (-1 : ℝ) 1, f.symm ((t * (δ / 2) : ℝ) : ℂ) ∈ B := fun t ht => by
    rw [hfB _ (hback t ht).1.2, f.right_inv (hback t ht).2]
    exact Complex.ofReal_im _
  have hne : ∀ t ∈ Icc (-1 : ℝ) 1, t ≠ 0 → (γ t).im ≠ 0 := by
    intro t ht ht0 h
    have hx := (hback t ht).1.1
    have := honly _ hx ((hA₁ _ hx).2 h) (hγB t ht)
    exact ht0 (hγi ht (by norm_num) (by rw [hγ0]; simp only [γ, this]; exact he₀0))
  have hsign : ∀ c : ℝ, c = 1 ∨ c = -1 → ∀ t ∈ Ioc (0 : ℝ) 1,
      0 < (γ (c * t)).im * (γ c).im := by
    intro c hc t ht
    have hin : ∀ u ∈ Icc t 1, c * u ∈ Icc (-1 : ℝ) 1 ∧ c * u ≠ 0 := by
      intro u hu
      rcases hc with rfl | rfl <;>
        exact ⟨⟨by linarith [ht.1, hu.1, hu.2], by linarith [ht.1, hu.1, hu.2]⟩,
          by intro h; linarith [ht.1, hu.1]⟩
    have h1 := hne _ (hin t ⟨le_rfl, ht.2⟩).1 (hin t ⟨le_rfl, ht.2⟩).2
    have h2 := hne _ (hin 1 ⟨ht.2, le_rfl⟩).1 (hin 1 ⟨ht.2, le_rfl⟩).2
    rw [mul_one] at h2
    by_contra hcon
    rw [not_lt] at hcon
    have hc : ContinuousOn (fun u => (γ (c * u)).im) (Icc t 1) :=
      Complex.continuous_im.comp_continuousOn
        (hγc.comp (by fun_prop) fun u hu => (hin u hu).1)
    obtain ⟨u, hu, hu0⟩ : ∃ u ∈ Icc t 1, (γ (c * u)).im = 0 := by
      rcases lt_or_gt_of_ne h1 with h | h
      · exact intermediate_value_Icc ht.2 hc ⟨h.le, by rw [mul_one]; nlinarith⟩
      · exact intermediate_value_Icc' ht.2 hc ⟨by rw [mul_one]; nlinarith, h.le⟩
    exact hne _ (hin u hu).1 (hin u hu).2 hu0
  -- the picture of `B` near the point
  have hnear : ∀ τ > 0, τ ≤ (1 : ℝ) → ∃ r > 0, ball (0 : ℂ) r ⊆ e₁.target ∧
      ∀ x ∈ e₁.source, e₁ x ∈ ball (0 : ℂ) r → x ∈ B → e₁ x ∈ γ '' Icc (-τ) τ := by
    intro τ hτ hτ1
    set U := e₁.source ∩ (f.source ∩ f ⁻¹' ball 0 (τ * (δ / 2)))
    have hU : IsOpen U := e₁.open_source.inter
      (f.continuousOn.isOpen_inter_preimage f.open_source isOpen_ball)
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1
      (e₁.isOpen_image_of_subset_source hU inter_subset_left) 0
      ⟨p, ⟨hpe, hpf, by simp [hf0, hτ, hδ]⟩, he₀0⟩
    refine ⟨r, hr, fun z hz => ?_, fun x hx hxr hxB => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := hrU hz
      exact e₁.map_source hx.1
    obtain ⟨y, hy, hye⟩ := hrU hxr
    obtain rfl := e₁.injOn hy.1 hx hye
    have him : (f y).im = 0 := (hfB y hy.2.1).1 hxB
    have hn := mem_ball_zero_iff.1 hy.2.2
    have hfy : f y = (((f y).re / (δ / 2) * (δ / 2) : ℝ) : ℂ) := by
      rw [div_mul_cancel₀ _ (half_pos hδ).ne']
      exact Complex.ext rfl (by simp [him])
    refine ⟨(f y).re / (δ / 2), abs_le.1 ?_, ?_⟩
    · rw [abs_div, abs_of_pos (half_pos hδ), div_le_iff₀ (half_pos hδ)]
      exact (Complex.abs_re_le_norm _).trans hn.le
    · simp only [γ, ← hfy, f.left_inv hy.2.1]
  have h1 := hne 1 (by norm_num) one_ne_zero
  have h1' := hne (-1) (by norm_num) (by norm_num)
  -- turn the first branch up
  obtain ⟨J, hJ0, hJaxis, hJup⟩ : ∃ J : ℂ ≃ₜ ℂ, J 0 = 0 ∧ (∀ z, (J z).im = 0 ↔ z.im = 0) ∧
      ∀ z, (J z).im = Real.sign (γ 1).im * z.im := by
    rcases lt_or_gt_of_ne h1 with h | h
    · exact ⟨Complex.conjCLE.toHomeomorph, by simp, fun z => by simp, fun z => by
        simp [Real.sign_of_neg h]⟩
    · exact ⟨Homeomorph.refl ℂ, rfl, fun z => Iff.rfl, fun z => by simp [Real.sign_of_pos h]⟩
  have hscale : ∀ {ρ : ℝ} (hρ : 0 < ρ), ∃ e : OpenPartialHomeomorph S ℂ, e.source = e₁.source ∧
      e p = 0 ∧ (∀ x, e x = J (e₁ x) / (ρ : ℂ)) ∧ (∀ x ∈ e.source, x ∈ A ↔ (e x).im = 0) ∧
      e.target = (fun z => J z / (ρ : ℂ)) '' e₁.target := by
    intro ρ hρ
    have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    refine ⟨e₁.transHomeomorph (J.trans (Homeomorph.mulRight₀ ((ρ : ℂ))⁻¹ (inv_ne_zero hρ'))),
      rfl, ?_, fun x => by simp [div_eq_mul_inv], fun x hx => ?_, ?_⟩
    · show J (e₁ p) * (ρ : ℂ)⁻¹ = 0
      rw [show e₁ p = 0 from he₀0, hJ0, zero_mul]
    · rw [hA₁ x hx]
      show _ ↔ (J (e₁ x) * (ρ : ℂ)⁻¹).im = 0
      rw [← Complex.ofReal_inv, Complex.im_mul_ofReal, mul_eq_zero, hJaxis]
      simp [hρ.ne']
    · ext z
      simp only [OpenPartialHomeomorph.transHomeomorph_target, mem_preimage, mem_image]
      constructor
      · intro hz
        exact ⟨_, hz, by simp [div_eq_mul_inv, mul_assoc, mul_inv_cancel₀ hρ']⟩
      · rintro ⟨w, hw, rfl⟩
        simpa [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hρ'] using hw
  have hJpos : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < (J (γ t)).im := by
    intro t ht
    have := hsign 1 (Or.inl rfl) t ht
    rw [one_mul] at this
    rw [hJup]
    rcases lt_or_gt_of_ne h1 with h | h
    · rw [Real.sign_of_neg h]; nlinarith
    · rw [Real.sign_of_pos h]; nlinarith
  rcases lt_or_gt_of_ne (mul_ne_zero h1 h1') with hop | heq
  · -- opposite sides: a crossing
    left
    have hJneg : ∀ t ∈ Ioc (0 : ℝ) 1, (J (γ (-t))).im < 0 := by
      intro t ht
      have := hsign (-1) (Or.inr rfl) t ht
      rw [neg_one_mul] at this
      rw [hJup]
      rcases lt_or_gt_of_ne h1 with h | h
      · rw [Real.sign_of_neg h]
        nlinarith [show 0 < (γ (-1)).im by nlinarith]
      · rw [Real.sign_of_pos h]
        nlinarith [show (γ (-1)).im < 0 by nlinarith]
    set ρ := min ‖J (γ 1)‖ ‖J (γ (-1))‖ / 2
    have hn : ∀ z : ℂ, (J z).im ≠ 0 → 0 < ‖J z‖ := fun z h =>
      norm_pos_iff.2 fun h' => h (by simp [h'])
    have hp1 := hn _ (hJpos 1 (by simp)).ne'
    have hp2 := hn _ (hJneg 1 (by simp)).ne
    have hρ : 0 < ρ := half_pos (lt_min hp1 hp2)
    have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    have hmapsP : MapsTo id (Icc (0 : ℝ) 1) (Icc (-1) 1) :=
      fun t ht => ⟨show -1 ≤ t by linarith [ht.1], ht.2⟩
    have hmapsN : MapsTo Neg.neg (Icc (0 : ℝ) 1) (Icc (-1) 1) :=
      fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hcp : ContinuousOn (fun t => J (γ t)) (Icc 0 1) :=
      J.continuous.comp_continuousOn (hγc.mono fun t ht => hmapsP ht)
    have hcn : ContinuousOn (fun t => J (γ (-t))) (Icc 0 1) :=
      J.continuous.comp_continuousOn (hγc.comp (by fun_prop) hmapsN)
    obtain ⟨s, hs, hse, hslt⟩ := exists_first_norm hcp (by rw [hγ0, hJ0]) hρ
      (by simp only [ρ]; linarith [min_le_left ‖J (γ 1)‖ ‖J (γ (-1))‖])
    obtain ⟨s', hs', hse', hslt'⟩ := exists_first_norm hcn (by rw [neg_zero, hγ0, hJ0]) hρ
      (by simp only [ρ]; linarith [min_le_right ‖J (γ 1)‖ ‖J (γ (-1))‖])
    have hu : ∀ {c : ℝ}, c ∈ Ioc (0 : ℝ) 1 → MapsTo (fun u => u * c) (Icc 0 1) (Icc 0 1) :=
      fun hc u hu => ⟨mul_nonneg hu.1 hc.1.le, mul_le_one₀ hu.2 hc.1.le hc.2⟩
    have hnorm : ∀ z : ℂ, ‖z / (ρ : ℂ)‖ = ‖z‖ / ρ := fun z => by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    obtain ⟨Φ, r, hr, hΦ0, hΦax, hΦarms⟩ := exists_axes
      (β := fun u => J (γ (u * s)) / (ρ : ℂ)) (β' := fun u => J (γ (-(u * s'))) / (ρ : ℂ))
      ((hcp.comp (by fun_prop) (hu hs)).div_const _)
      ((hcn.comp (by fun_prop) (hu hs')).div_const _)
      (fun u hu' v hv h => mul_right_cancel₀ hs.1.ne'
        (hγi (hmapsP (hu hs hu')) (hmapsP (hu hs hv)) (J.injective ((div_left_inj' hρ').1 h))))
      (fun u hu' v hv h => mul_right_cancel₀ hs'.1.ne' (neg_injective
        (hγi (hmapsN (hu hs' hu')) (hmapsN (hu hs' hv))
          (J.injective ((div_left_inj' hρ').1 h)))))
      (by simp [hγ0, hJ0]) (by simp [hγ0, hJ0])
      (by rw [hnorm, one_mul, hse, div_self hρ.ne'])
      (by rw [hnorm, one_mul, hse', div_self hρ.ne'])
      (fun u hu' => by
        rw [hnorm, div_lt_one hρ]
        exact hslt _ ⟨mul_nonneg hu'.1 hs.1.le, by nlinarith [hu'.2, hs.1]⟩)
      (fun u hu' => by
        rw [hnorm, div_lt_one hρ]
        exact hslt' _ ⟨mul_nonneg hu'.1 hs'.1.le, by nlinarith [hu'.2, hs'.1]⟩)
      (fun u hu' => by
        rw [Complex.div_ofReal_im]
        exact div_pos (hJpos _ ⟨mul_pos hu'.1 hs.1, mul_le_one₀ hu'.2 hs.1.le hs.2⟩) hρ)
      (fun u hu' => by
        rw [Complex.div_ofReal_im]
        exact div_neg_of_neg_of_pos
          (hJneg _ ⟨mul_pos hu'.1 hs'.1, mul_le_one₀ hu'.2 hs'.1.le hs'.2⟩) hρ)
    obtain ⟨r₁, hr₁, -, hB₁⟩ := hnear (min s s') (lt_min hs.1 hs'.1)
      ((min_le_left _ _).trans hs.2)
    obtain ⟨e, hes, hep, hex, heA, -⟩ := hscale hρ
    set U := e₁.source ∩ e₁ ⁻¹' ball 0 r₁ ∩ (e.source ∩ e ⁻¹' ball 0 r)
    have hU : IsOpen U := (e₁.continuousOn.isOpen_inter_preimage e₁.open_source isOpen_ball).inter
      (e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball)
    refine ⟨(e.transHomeomorph Φ).restr U, ?_, ?_, ?_, ?_⟩
    · rw [OpenPartialHomeomorph.restr_source' _ _ hU]
      exact ⟨hes ▸ hpe, ⟨hpe, by simp [show e₁ p = 0 from he₀0, hr₁]⟩, hes ▸ hpe,
        by simp [hep, hr]⟩
    · show Φ (e p) = 0
      rw [hep, hΦ0]
    all_goals
      rw [image_inter_source_eq_iff]
      intro x hx
      rw [OpenPartialHomeomorph.restr_source' _ _ hU] at hx
      obtain ⟨hx, ⟨hx₁, hxr₁⟩, -, hxr⟩ := hx
    · show x ∈ A ↔ (Φ (e x)).im = 0
      rw [hΦax, heA x hx]
    · show x ∈ B ↔ (Φ (e x)).re = 0
      rw [hΦarms _ hxr]
      constructor
      · intro hxB
        obtain ⟨t, ht, hte⟩ := hB₁ x hx₁ hxr₁ hxB
        rw [hex, ← hte]
        rcases le_total 0 t with h | h
        · exact Or.inl ⟨t / s, ⟨div_nonneg h hs.1.le,
            (div_le_one hs.1).2 (ht.2.trans (min_le_left _ _))⟩, by
              simp only [div_mul_cancel₀ _ hs.1.ne']⟩
        · exact Or.inr ⟨-t / s', ⟨div_nonneg (neg_nonneg.2 h) hs'.1.le,
            (div_le_one hs'.1).2 (by linarith [ht.1, min_le_right s s'])⟩, by
              simp only [div_mul_cancel₀ _ hs'.1.ne', neg_neg]⟩
      · intro h
        obtain ⟨t, ht, he⟩ : ∃ t ∈ Icc (-1 : ℝ) 1, e₁ x = γ t := by
          rw [hex] at h
          rcases h with ⟨u, hu', he⟩ | ⟨u, hu', he⟩
          · exact ⟨_, hmapsP (hu hs hu'), (J.injective ((div_left_inj' hρ').1 he)).symm⟩
          · exact ⟨_, hmapsN (hu hs' hu'), (J.injective ((div_left_inj' hρ').1 he)).symm⟩
        have := e₁.injOn hx₁ (hback t ht).1.1 he
        rw [this]
        exact hγB t ht
  · -- one side: lift
    right
    obtain ⟨r₁, hr₁, hr₁t, hB₁⟩ := hnear 1 one_pos le_rfl
    obtain ⟨δ', hδ', hδJ⟩ := Metric.continuousAt_iff.1 J.symm.continuous.continuousAt r₁ hr₁
    have hJs0 : J.symm 0 = 0 := by rw [Homeomorph.symm_apply_eq, hJ0]
    set ρ := δ' / 2
    have hρ : 0 < ρ := half_pos hδ'
    have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    obtain ⟨e, hes, hep, hex, heA, het⟩ := hscale hρ
    have hball : ∀ z ∈ closedBall (0 : ℂ) 1, J.symm (z * (ρ : ℂ)) ∈ ball (0 : ℂ) r₁ := by
      intro z hz
      rw [← hJs0]
      refine hδJ ?_
      rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
      nlinarith [mem_closedBall_zero_iff.1 hz, show ρ = δ' / 2 from rfl]
    have hsub : closedBall (0 : ℂ) 1 ⊆ e.target := fun z hz => by
      rw [het]
      exact ⟨_, hr₁t (hball z hz), by simp [mul_div_cancel_right₀ _ hρ']⟩
    obtain ⟨G, hG, hGup⟩ := exists_homeomorph_lift
    obtain ⟨Ψ, hΨc, hΨ0, hΨ1, hΨfix⟩ := Jordan.exists_isotopy_of_forall_one_le_norm G hG
    obtain ⟨H, hHc, hH0, hHout, hHon⟩ := MarkedSurface.exists_isotopy_of_chart e
      (isCompact_closedBall (0 : ℂ) 1) hsub (fun t => Ψ t) (fun t => (Ψ t).symm) hΨc
      (fun t => (Ψ t).symm.continuous) (fun t z => (Ψ t).symm_apply_apply z)
      (fun t z => (Ψ t).apply_symm_apply z)
      (fun t z hz => hΨfix t z (le_of_lt (by simpa using hz))) (fun z => by simp [hΨ0])
    -- `B` is above the axis in the disc
    have habove : ∀ x ∈ B, x ∈ e.source → e x ∈ closedBall (0 : ℂ) 1 → 0 ≤ (e x).im := by
      intro x hxB hx hxd
      have hxr : e₁ x ∈ ball (0 : ℂ) r₁ := by
        have := hball _ hxd
        rwa [hex, div_mul_cancel₀ _ hρ', J.symm_apply_apply] at this
      obtain ⟨t, ht, hte⟩ := hB₁ x (hes ▸ hx) hxr hxB
      rw [hex, ← hte, Complex.div_ofReal_im]
      refine div_nonneg ?_ hρ.le
      rcases lt_trichotomy t 0 with h | rfl | h
      · have := hsign (-1) (Or.inr rfl) (-t) ⟨by linarith, by linarith [ht.1]⟩
        rw [neg_one_mul, neg_neg] at this
        rw [hJup]
        rcases lt_or_gt_of_ne h1 with h' | h'
        · rw [Real.sign_of_neg h']
          nlinarith [show (γ (-1)).im < 0 by nlinarith]
        · rw [Real.sign_of_pos h']
          nlinarith [show 0 < (γ (-1)).im by nlinarith]
      · rw [hγ0, hJ0, Complex.zero_im]
      · exact (hJpos t ⟨h, ht.2⟩).le
    have hstay : ∀ y, y ∉ e.symm '' ball 0 1 → H 1 y = y := by
      intro y hy
      by_cases hyC : y ∈ e.symm '' closedBall 0 1
      · obtain ⟨z, hz, rfl⟩ := hyC
        have hz1 : 1 ≤ ‖z‖ := not_lt.1 fun h => hy ⟨z, mem_ball_zero_iff.2 h, rfl⟩
        rw [hHon 1 _ (e.map_target (hsub hz)), e.right_inv (hsub hz), hΨ1, hG z hz1]
      · exact hHout 1 y hyC
    refine ⟨⟨e, hes ▸ hpe, hep, hsub, heA, habove⟩, H, hHc, hH0, fun x hx => hstay x ?_, ?_⟩
    · rintro ⟨z, hz, rfl⟩
      exact (hs₁ ▸ hes ▸ e.map_target (hsub (ball_subset_closedBall hz))).2 (Or.inr hx)
    have hpd : e.symm 0 = p := by rw [← hep, e.left_inv (hes ▸ hpe)]
    have hfree : ∀ y ∈ B, y ∈ e.symm '' ball 0 1 → H 1 y ∉ A := by
      rintro _ hyB ⟨z, hz, rfl⟩ hA
      have hz' := ball_subset_closedBall hz
      have hs := e.map_target (hsub hz')
      rw [hHon 1 _ hs, e.right_inv (hsub hz'), hΨ1] at hA
      have hGz : G z ∈ closedBall (0 : ℂ) 1 := by
        by_contra h
        have h' : G z = z :=
          G.injective (hG _ (le_of_lt (by simpa using h)))
        rw [h'] at h
        exact h hz'
      have := (heA _ (e.map_target (hsub hGz))).1 hA
      rw [e.right_inv (hsub hGz)] at this
      have hab := habove _ hyB hs (by rwa [e.right_inv (hsub hz')])
      rw [e.right_inv (hsub hz')] at hab
      linarith [hGup z (mem_ball_zero_iff.1 hz)]
    ext x
    constructor
    · rintro ⟨hxA, y, hyB, rfl⟩
      by_cases hy : y ∈ e.symm '' ball 0 1
      · exact absurd hxA (hfree y hyB hy)
      · rw [hstay y hy] at hxA ⊢
        exact ⟨⟨hxA, hyB⟩, fun h : y = p => hy ⟨0, by simp, hpd.trans h.symm⟩⟩
    · rintro ⟨⟨hxA, hxB⟩, hxp⟩
      refine ⟨hxA, x, hxB, hstay x ?_⟩
      rintro ⟨z, hz, rfl⟩
      exact hxp (honly _ (hes ▸ e.map_target (hsub (ball_subset_closedBall hz))) hxA hxB)

/-- **Least common points are crossings**, also when only isotopies at rest on a closed set off
the common points compete. -/
theorem transverse_of_least_fixing {A B C : Set S} (hA' : ∀ x ∈ A, PlanarAt A x {w | w.im = 0})
    (hB' : ∀ x ∈ B, PlanarAt B x {w | w.im = 0}) (hfin : (A ∩ B).Finite) (hC : IsClosed C)
    (hoff : Disjoint (A ∩ B) C)
    (hleast : ∀ H : I → S ≃ₜ S, Continuous (fun q : I × S => H q.1 q.2) →
      H 0 = Homeomorph.refl S → (∀ x ∈ C, H 1 x = x) →
      (A ∩ B).encard ≤ (A ∩ H 1 '' B).encard) :
    Transverse ∅ A B := by
  refine ⟨fun p hp _ => ?_, fun p _ h => absurd h (notMem_empty p)⟩
  rcases crossing_or_exists_fewer hA' hB' hfin hC hp (hoff.notMem_of_mem_left hp) with
    h | ⟨-, H, hc, h0, hfix, hH⟩
  · exact h
  · have := hleast H hc h0 hfix
    rw [hH] at this
    exact absurd this (not_le.2 (Set.Finite.encard_lt_encard hfin.sdiff
      (sdiff_singleton_ssubset.2 hp)))

/-- **Least common points are crossings.** -/
theorem transverse_of_least {A B : Set S} (hA' : ∀ x ∈ A, PlanarAt A x {w | w.im = 0})
    (hB' : ∀ x ∈ B, PlanarAt B x {w | w.im = 0}) (hfin : (A ∩ B).Finite)
    (hleast : ∀ H : I → S ≃ₜ S, Continuous (fun q : I × S => H q.1 q.2) →
      H 0 = Homeomorph.refl S → (A ∩ B).encard ≤ (A ∩ H 1 '' B).encard) :
    Transverse ∅ A B :=
  transverse_of_least_fixing hA' hB' hfin isClosed_empty (disjoint_empty _)
    fun H hc h0 _ => hleast H hc h0

end Surface
