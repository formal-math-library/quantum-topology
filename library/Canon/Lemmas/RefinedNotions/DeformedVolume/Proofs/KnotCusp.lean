/-
The cusp of a complete hyperbolic structure at a tube.
-/
import Canon.Bridge.Proofs.Hyperbolic.CuspData
import Canon.Bridge.Proofs.Hyperbolic.Ends
import Canon.Lemmas.Hyperbolic.ClosedHoroballs
import Canon.Lemmas.Manifold3.LevelTorus
import Canon.Lemmas.Manifold3.StandardTorus
import Canon.Lemmas.RefinedNotions.DeformedVolume.Basic

/-!
# The cusp at a tube

Let `K` be the core of a tube in a compact space and let its complement have a complete hyperbolic
structure of finite volume.  The tube without its core is a torus end, so the structure has one cusp
there, and no other.  The turn about the core is one of two generators of the group of the cusp.

## Main results

* `RefinedNotions.exists_tubeEnd`: the torus end.
* `RefinedNotions.exists_cusp_of_end`: the cusp, with a lift of the end.
* `RefinedNotions.isMeridian_of_lift`: the turn about the core is a meridian.
-/

noncomputable section

open Set Filter Function Topology Manifold3 Hyperbolic Hyperbolic.CompleteStructure
open scoped MatrixGroups

namespace RefinedNotions

variable {N : Type*} [TopologicalSpace N] {K : Set N} {f : Circle × ℂ → N}

/-- A tube without its core is a torus end of the complement of the core. -/
theorem exists_tubeEnd [T2Space N] [CompactSpace N] (hf : IsOpenEmbedding f)
    (hK : f '' {q | q.2 = 0} = K) : ∃ e : (Circle × Circle) × ℝ → ↥Kᶜ, IsTorusEnd e ∧
      (∀ q, (e q : N) = f (q.1.2, (Real.exp (-Real.exp q.2) : ℂ) * q.1.1)) ∧
      ∀ t, IsCompact (e '' {q | t < q.2})ᶜ := by
  let P : (Circle × Circle) × ℝ → Circle × ℂ := fun q =>
    (q.1.2, (Real.exp (-Real.exp q.2) : ℂ) * q.1.1)
  have hP : IsOpenEmbedding P := by
    have h1 : IsOpenEmbedding fun t : ℝ => -Real.exp t :=
      (Homeomorph.neg ℝ).isOpenEmbedding.comp Real.isOpenEmbedding_exp
    let σ : (Circle × Circle) × ℝ ≃ₜ Circle × (Circle × ℝ) :=
      { toFun := fun q => (q.1.2, (q.1.1, q.2))
        invFun := fun q => ((q.2.1, q.1), q.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact (IsOpenEmbedding.id.prodMap (Manifold3.StandardTorus.isOpenEmbedding_coe_polar.comp
      (IsOpenEmbedding.id.prodMap h1))).comp σ.isOpenEmbedding
  have hnorm : ∀ q, ‖(P q).2‖ = Real.exp (-Real.exp q.2) := fun q => by
    show ‖(Real.exp (-Real.exp q.2) : ℂ) * (q.1.1 : ℂ)‖ = _
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have hKf : ∀ q, f q ∈ K ↔ q.2 = 0 := fun q => by
    rw [← hK, hf.injective.mem_set_image]
    rfl
  have hmem : ∀ q, f (P q) ∈ Kᶜ := fun q h => by
    have := hnorm q
    rw [(hKf _).1 h, norm_zero] at this
    exact (Real.exp_pos _).ne this
  let e : (Circle × Circle) × ℝ → ↥Kᶜ := fun q => ⟨f (P q), hmem q⟩
  have hfP : IsOpenEmbedding (Subtype.val ∘ e) := hf.comp hP
  -- the points of the tube near the core
  have hpre : ∀ (s : Set ℝ), Subtype.val '' (e '' {q | q.2 ∈ s}) =
      f '' {q | q.2 ≠ 0 ∧ ∃ t ∈ s, ‖q.2‖ = Real.exp (-Real.exp t)} := fun s => by
    rw [image_image]
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨P q, ⟨fun h => hmem q ((hKf _).2 h), q.2, hq, hnorm q⟩, rfl⟩
    · rintro ⟨q, ⟨hq, t, ht, hqt⟩, rfl⟩
      refine ⟨((Circle.ofNonzero ⟨q.2, hq⟩, q.1), t), ht, congrArg f (Prod.ext rfl ?_)⟩
      show (Real.exp (-Real.exp t) : ℂ) * (q.2 / (‖q.2‖ : ℂ)) = q.2
      rw [← hqt, mul_div_cancel₀]
      exact_mod_cast norm_ne_zero_iff.2 hq
  have hexp : ∀ r : ℝ, 0 < r → ∀ t, r ≤ Real.exp (-Real.exp t) →
      ∃ t', t ≤ t' ∧ r = Real.exp (-Real.exp t') := fun r hr t hrt => by
    have h1 : Real.exp t ≤ -Real.log r := by
      have := Real.log_le_log hr hrt
      rw [Real.log_exp] at this
      linarith
    have h2 : 0 < -Real.log r := (Real.exp_pos t).trans_le h1
    exact ⟨Real.log (-Real.log r), (Real.le_log_iff_exp_le h2).2 h1, by
      rw [Real.exp_log h2, neg_neg, Real.exp_log hr]⟩
  refine ⟨e, ⟨?_, fun t => ?_⟩, fun q => rfl, fun t => ?_⟩
  · refine ⟨hfP.isEmbedding.of_comp ?_ continuous_subtype_val, ?_⟩
    · exact (hf.continuous.comp hP.continuous).subtype_mk _
    · rw [← preimage_image_eq (range e) Subtype.val_injective, ← range_comp]
      exact hfP.isOpen_range.preimage continuous_subtype_val
  · have hc : IsCompact (f '' (univ ×ˢ Metric.closedBall 0 (Real.exp (-Real.exp t)))) :=
      (isCompact_univ.prod (isCompact_closedBall _ _)).image hf.continuous
    convert hc.isClosed.preimage (continuous_subtype_val (p := (· ∈ Kᶜ))) using 1
    refine Subtype.val_injective.image_injective ?_
    rw [show {q : (Circle × Circle) × ℝ | t ≤ q.2} = {q | q.2 ∈ Ici t} from rfl, hpre,
      Subtype.image_preimage_coe]
    ext y
    constructor
    · rintro ⟨q, ⟨hq, t', ht', hqt⟩, rfl⟩
      refine ⟨fun h => hq ((hKf _).1 h), q, ⟨trivial, ?_⟩, rfl⟩
      rw [mem_closedBall_zero_iff, hqt, Real.exp_le_exp, neg_le_neg_iff, Real.exp_le_exp]
      exact ht'
    · rintro ⟨hy, q, ⟨-, hq⟩, rfl⟩
      have hq0 : q.2 ≠ 0 := fun h => hy ((hKf _).2 h)
      obtain ⟨t', ht', hqt⟩ := hexp _ (norm_pos_iff.2 hq0) t (mem_closedBall_zero_iff.1 hq)
      exact ⟨q, ⟨hq0, t', ht', hqt⟩, rfl⟩
  · have hc : IsClosed (f '' (univ ×ˢ Metric.ball 0 (Real.exp (-Real.exp t))))ᶜ :=
      (hf.isOpenMap _ (isOpen_univ.prod Metric.isOpen_ball)).isClosed_compl
    refine IsEmbedding.subtypeVal.isCompact_iff.2 ?_
    convert hc.isCompact using 1
    rw [image_compl_eq_range_sdiff_image Subtype.val_injective, Subtype.range_coe,
      show {q : (Circle × Circle) × ℝ | t < q.2} = {q | q.2 ∈ Ioi t} from rfl, hpre]
    ext y
    constructor
    · rintro ⟨hyK, hy⟩ ⟨q, ⟨-, hq⟩, rfl⟩
      have hq0 : q.2 ≠ 0 := fun h => hyK ((hKf _).2 h)
      have hq' := mem_ball_zero_iff.1 hq
      obtain ⟨t', ht', hqt⟩ := hexp _ (norm_pos_iff.2 hq0) t hq'.le
      refine hy ⟨q, ⟨hq0, t', lt_of_le_of_ne ht' ?_, hqt⟩, rfl⟩
      rintro rfl
      exact hq'.ne hqt
    · refine fun hy => ⟨fun hyK => ?_, ?_⟩
      · rw [← hK] at hyK
        obtain ⟨q, hq, rfl⟩ := hyK
        have hq0 : q.2 = 0 := hq
        exact hy ⟨q, ⟨trivial, by rw [hq0]; exact Metric.mem_ball_self (Real.exp_pos _)⟩, rfl⟩
      · rintro ⟨q, ⟨-, t', ht', hqt⟩, rfl⟩
        refine hy ⟨q, ⟨trivial, mem_ball_zero_iff.2 ?_⟩, rfl⟩
        rw [hqt, Real.exp_lt_exp, neg_lt_neg_iff, Real.exp_lt_exp]
        exact ht'

/-- **The cusp at a torus end.**  A complete structure of finite volume on a space with one torus
end has one cusp.  The end lifts to the horoball of the cusp, equivariantly under two generators of
its group, which belong to the two circles of the torus. -/
theorem exists_cusp_of_end {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
    (hΓ : S.Γ ≤ orientationPreserving) (hS : S.volume < ⊤) {e : (Circle × Circle) × ℝ → X}
    (he : IsTorusEnd e) (hc : ∀ t, IsCompact (e '' {q | t < q.2})ᶜ) :
    ∃ (M L : S.Γ) (g : SL(2, ℂ)) (a b : ℂ),
      S.IsCuspCoordinates (fun _ : Fin 1 => M) (fun _ => L) (fun _ => g) (fun _ => a) (fun _ => b) ∧
      (∀ γ ∈ S.Γ, (γ '' closedHoroball g ∩ closedHoroball g).Nonempty →
        γ ∈ Subgroup.closure {M.1, L.1}) ∧ S.IsEndAtCusp g e ∧
      ∃ (F : C(ℝ × ℝ × ℝ, UpperHalfSpace)) (t₀ : ℝ),
        (∀ x y t : ℝ, S.proj (F (x, y, t)) =
          e ((Circle.exp (2 * Real.pi * x), Circle.exp (2 * Real.pi * y)), t₀ + Real.exp t)) ∧
        (∀ (p q : ℤ) (x y t : ℝ), F (x + p, y + q, t) = (M.1 ^ p * L.1 ^ q) (F (x, y, t))) ∧
        ∀ v, F v ∈ horoball g := by
  obtain ⟨n, ⟨B⟩⟩ := S.exists_cuspBasis_of_le hΓ hS
  obtain ⟨g₀, a₀, b₀, h₀⟩ := B.isCuspBasis.exists_isCuspCoordinates
  -- smaller horoballs, which are disjoint with their boundaries
  obtain ⟨K, hK, hcov⟩ := h₀.exists_cover
  obtain ⟨h1, hsep, hcov'⟩ := S.closed_cusps_mul_dilationMatrix h₀.linearIndependent
    h₀.shift_meridian h₀.shift_longitude h₀.eq_of_nonempty hK hcov (fun _ => 2) fun _ => one_lt_two
  choose a₁ b₁ hli hm hl using h1
  set g₁ : Fin n → SL(2, ℂ) := fun i => g₀ i * dilationMatrix 2 (one_pos.trans one_lt_two) with hg₁
  have hsub : ∀ i, horoball (g₁ i) ⊆ closedHoroball (g₁ i) := fun i =>
    image_mono fun p hp => show 1 ≤ p.t from le_of_lt hp
  have h : S.IsCuspCoordinates B.meridian B.longitude g₁ a₁ b₁ :=
    ⟨hli, hm, hl, fun i j γ hγ hne => hsep i j γ hγ
      (hne.mono (inter_subset_inter (image_mono (hsub i)) (hsub j))), hcov'⟩
  obtain ⟨i, hi⟩ := h.exists_isEndAtCusp he
  obtain ⟨F, t₀, M, L, hF, hFe, hFg, hML⟩ := h.exists_lift he hi
  -- there is no other cusp
  have hone : ∀ j, j = i := fun j => by
    by_contra hji
    obtain ⟨t, ht⟩ := hi.exists_end_subset 1 le_rfl
    obtain ⟨T, hT, hTd⟩ := h.exists_forall_disjoint_deepCusp (hc t)
    let p : UpperHalfSpace := UpperHalfSpace.mk 0 (T + 1) (by linarith)
    have hp : S.proj (g₁ j • p) ∈ S.deepCusp (g₁ j) T := ⟨_, ⟨p, lt_add_one T, rfl⟩, rfl⟩
    exact disjoint_left.1 (h.disjoint_deepCusp hji hT le_rfl) hp
      (ht (not_notMem.1 (disjoint_left.1 (hTd j) hp)))
  let _ : Unique (Fin n) := ⟨⟨i⟩, hone⟩
  let σ : Fin 1 ≃ Fin n := Equiv.ofUnique (Fin 1) (Fin n)
  obtain ⟨-, -, -, a, b, hab⟩ := h.exists_cuspBasis_of_closure_eq σ (M := fun _ => M)
    (L := fun _ => L) fun j => by rw [hone (σ j)]; exact hML
  refine ⟨M, L, g₁ i, a 0, b 0, ?_, fun γ hγ hne => hML.symm ▸ (hsep i i γ hγ hne).2, hi, F, t₀, hF,
    hFe, hFg⟩
  rwa [show g₁ ∘ σ = fun _ => g₁ i from funext fun j => congrArg g₁ (hone _),
    show a = fun _ => a 0 from funext fun j => congrArg a (Subsingleton.elim _ _),
    show b = fun _ => b 0 from funext fun j => congrArg b (Subsingleton.elim _ _)] at hab

/-- The generator that belongs to the turn about the core of a tube is a meridian. -/
theorem isMeridian_of_lift (hf : IsOpenEmbedding f) (hK : f '' {q | q.2 = 0} = K)
    {S : CompleteStructure ↥Kᶜ} {e : (Circle × Circle) × ℝ → ↥Kᶜ}
    (he : ∀ q, (e q : N) = f (q.1.2, (Real.exp (-Real.exp q.2) : ℂ) * q.1.1)) {M L : S.Γ}
    {F : C(ℝ × ℝ × ℝ, UpperHalfSpace)} {t₀ : ℝ}
    (hF : ∀ x y t : ℝ, S.proj (F (x, y, t)) =
      e ((Circle.exp (2 * Real.pi * x), Circle.exp (2 * Real.pi * y)), t₀ + Real.exp t))
    (hFe : ∀ (p q : ℤ) (x y t : ℝ), F (x + p, y + q, t) = (M.1 ^ p * L.1 ^ q) (F (x, y, t))) :
    IsMeridian S M := by
  set R : ℝ := Real.exp (-Real.exp t₀) with hR
  have hR0 : 0 < R := Real.exp_pos _
  let D : ℂ → ℂ := fun w => R • OpenPartialHomeomorph.univUnitBall w
  have hD : IsOpenEmbedding D := (Homeomorph.smulOfNeZero R hR0.ne').isOpenEmbedding.comp
    (OpenPartialHomeomorph.univUnitBall.isOpenEmbedding rfl)
  have h0 : D 0 = 0 := by simp [D]
  have hD0 : ∀ w, D w = 0 ↔ w = 0 := fun w =>
    ⟨fun h => hD.injective (h.trans h0.symm), fun h => h ▸ h0⟩
  have hc : IsOpenEmbedding fun p : ℂ × ℝ => f (Circle.exp (Real.arctan p.2), D p.1) :=
    hf.comp ((TorusSlice.isOpenEmbedding_circle_exp_arctan.prodMap hD).comp
      (Homeomorph.prodComm ℂ ℝ).isOpenEmbedding)
  let c := (hc.toOpenPartialHomeomorph _).symm
  have hcs : ∀ p, c.symm p = f (Circle.exp (Real.arctan p.2), D p.1) := fun p => rfl
  -- the radius of the point with the coordinate `exp w`
  let r : ℂ → ℝ := fun w => (√(1 + Real.exp w.re ^ 2))⁻¹ * Real.exp w.re
  have hr0 : ∀ w, 0 < r w := fun w => by positivity
  have hr1 : ∀ w, r w < 1 := fun w => by
    rw [inv_mul_lt_one₀ (by positivity)]
    exact Real.lt_sqrt_of_sq_lt (by linarith)
  have hrc : Continuous r := by
    refine Continuous.mul (Continuous.inv₀ (by fun_prop) fun w => ?_) (by fun_prop)
    positivity
  have hDr : ∀ w, D (Complex.exp w) = ((R * r w : ℝ) : ℂ) * Circle.exp w.im := fun w => by
    have h1 : Complex.exp w = (Real.exp w.re : ℂ) * Circle.exp w.im := by
      rw [Circle.coe_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
    show R • ((√(1 + ‖Complex.exp w‖ ^ 2))⁻¹ • Complex.exp w) = _
    rw [Complex.norm_exp, Complex.real_smul, Complex.real_smul, h1]
    simp only [r]
    push_cast
    ring
  -- the height in the end of the tube
  have hlog : ∀ w, Real.exp t₀ < -Real.log (R * r w) := fun w => by
    rw [Real.log_mul hR0.ne' (hr0 w).ne', hR, Real.log_exp]
    linarith [Real.log_neg (hr0 w) (hr1 w)]
  have hlog0 : ∀ w, 0 < -Real.log (R * r w) := fun w => (Real.exp_pos _).trans (hlog w)
  have hh : ∀ w, 0 < Real.log (-Real.log (R * r w)) - t₀ := fun w =>
    sub_pos.2 ((Real.lt_log_iff_exp_lt (hlog0 w)).2 (hlog w))
  let τ : ℂ → ℝ := fun w => Real.log (Real.log (-Real.log (R * r w)) - t₀)
  have hτ : ∀ w, Real.exp (-Real.exp (t₀ + Real.exp (τ w))) = R * r w := fun w => by
    rw [Real.exp_log (hh w), add_sub_cancel, Real.exp_log (hlog0 w), neg_neg,
      Real.exp_log (mul_pos hR0 (hr0 w))]
  have hτc : Continuous τ := by
    refine Continuous.log (Continuous.sub (Continuous.log (Continuous.neg (Continuous.log
      (continuous_const.mul hrc) fun w => (mul_pos hR0 (hr0 w)).ne')) fun w => (hlog0 w).ne')
      continuous_const) fun w => (hh w).ne'
  refine ⟨c, fun p => F (p.1.im / (2 * Real.pi), Real.arctan p.2 / (2 * Real.pi), τ p.1), rfl,
    fun x hx => ?_, F.continuous.comp (by fun_prop), fun w s => ?_, fun w s => ?_⟩
  · obtain ⟨p, -, rfl⟩ :
        x ∈ (fun p : ℂ × ℝ => f (Circle.exp (Real.arctan p.2), D p.1)) '' univ := hx
    have h1 : c (f (Circle.exp (Real.arctan p.2), D p.1)) = p :=
      hc.toOpenPartialHomeomorph_left_inv _
    rw [h1, ← hK, hf.injective.mem_set_image]
    exact hD0 _
  · rw [hF, he, hcs, hDr, hτ]
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    rw [mul_div_cancel₀ _ hpi, mul_div_cancel₀ _ hpi]
  · have h1 : (w + 2 * Real.pi * Complex.I).im / (2 * Real.pi) =
        w.im / (2 * Real.pi) + (1 : ℤ) := by
      have hpi : (2 * Real.pi) ≠ 0 := by positivity
      have : (w + 2 * Real.pi * Complex.I).im = w.im + 2 * Real.pi := by simp
      rw [this, add_div, div_self hpi, Int.cast_one]
    have h2 : τ (w + 2 * Real.pi * Complex.I) = τ w := by
      have : (w + 2 * Real.pi * Complex.I).re = w.re := by simp
      simp only [τ, r, this]
    have h3 := hFe 1 0 (w.im / (2 * Real.pi)) (Real.arctan s / (2 * Real.pi)) (τ w)
    rw [Int.cast_zero, add_zero, zpow_one, zpow_zero, mul_one] at h3
    show F (_, _, _) = _
    rw [h1, h2]
    exact h3

end RefinedNotions
