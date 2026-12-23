import Canon.Other.Proofs.Knot.BridgeNumber
import Canon.Other.Proofs.Lemmas.Analysis.SignedSquareRoot
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.Descending
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Knots with one maximum

If the height of a Morse knot has one maximum a turn then it has one minimum, and in a suitable
parameter it is an affine function of `cos 2πt`. After a translation and a scaling of the height
the knot is the standard unknot.
-/

noncomputable section

open Set Filter Topology Real
open scoped ContDiff

namespace Canon

/-- A periodic function with simple critical points and one local maximum a period becomes an
affine function of `cos 2πt` after a change of parameter. -/
theorem exists_cos_reparam {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hper : Function.Periodic f 1)
    (hM : ∀ t, deriv f t = 0 → deriv (deriv f) t ≠ 0)
    (huniq : ∀ s u, IsLocalMax f s → IsLocalMax f u → ∃ k : ℤ, u = s + k) :
    ∃ (φ : CircleReparam) (c r : ℝ), 0 < r ∧ ∀ t, f t = c + r * cos (2 * π * φ.toFun t) := by
  have hd := contDiff_infty_iff_deriv.1 hf
  have noConst : ∀ {l r : ℝ} (v : ℝ), l < r → ¬ ∀ x ∈ Ioo l r, f x = v := fun {l r} v hlr h => by
    have h' : ∀ x ∈ Ioo l r, deriv f x = 0 := fun x hx => by
      rw [(Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) h : f =ᶠ[𝓝 x] fun _ => v).deriv_eq,
        deriv_const]
    have hm : (l + r) / 2 ∈ Ioo l r := ⟨by linarith, by linarith⟩
    refine hM _ (h' _ hm) ?_
    rw [(Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hm) h' :
      deriv f =ᶠ[𝓝 _] fun _ => 0).deriv_eq, deriv_const]
  have nearConst : ∀ {x : ℝ}, IsLocalMin f x → ¬ IsLocalMax f x := fun {x} h₁ h₂ => by
    obtain ⟨l, r, hx, hlr⟩ := mem_nhds_iff_exists_Ioo_subset.1 (h₁.and h₂)
    exact noConst (f x) (hx.1.trans hx.2) fun y hy => le_antisymm (hlr hy).2 (hlr hy).1
  obtain ⟨a, -, ha'⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le_one (α := ℝ)))
    hf.continuous.continuousOn
  have ha : ∀ t, f t ≤ f a := fun t => by
    obtain ⟨y, hy, e⟩ := hper.exists_mem_Ico₀ one_pos t
    exact e ▸ ha' (Ico_subset_Icc_self hy)
  obtain ⟨b, hbI, hb'⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by linarith : a ≤ a + 1))
    hf.continuous.continuousOn
  have hb : ∀ t, f b ≤ f t := fun t => by
    obtain ⟨y, hy, e⟩ := hper.exists_mem_Ico one_pos t a
    exact e ▸ hb' (Ico_subset_Icc_self hy)
  have hamax : IsLocalMax f a := Eventually.of_forall ha
  have hbmin : IsLocalMin f b := Eventually.of_forall hb
  have hab0 : f b < f a := (hb a).lt_of_ne fun e =>
    noConst (f a) zero_lt_one fun x _ => le_antisymm (ha x) (e ▸ hb x)
  have hba : a < b := hbI.1.lt_of_ne fun e => hab0.ne (e ▸ rfl)
  have hba' : b < a + 1 := hbI.2.lt_of_ne fun e => hab0.ne (by rw [e, hper a])
  have hnotmax : ∀ d ∈ Ioo a (a + 1), ¬ IsLocalMax f d := fun d hd' h => by
    obtain ⟨k, hk⟩ := huniq a d hamax h
    have h₁ : ((0 : ℤ) : ℝ) < k := by push_cast; linarith [hd'.1]
    have h₂ : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hd'.2]
    rw [Int.cast_lt] at h₁ h₂
    omega
  have hcrit : ∀ c ∈ Ioo a (a + 1), c ≠ b → deriv f c ≠ 0 := fun c hc hcb h0 => by
    rcases (hM c h0).lt_or_gt with h | h
    · exact hnotmax c hc (isLocalMax_of_deriv_deriv_neg h h0 hf.continuous.continuousAt)
    have hmin := isLocalMin_of_deriv_deriv_pos h h0 hf.continuous.continuousAt
    obtain ⟨d, hdI, hdmax⟩ := isCompact_uIcc.exists_isMaxOn
      (nonempty_uIcc (a := c) (b := b)) hf.continuous.continuousOn
    have hsub : uIcc c b ⊆ Ioo a (a + 1) := ordConnected_Ioo.uIcc_subset hc ⟨hba, hba'⟩
    have hlt : min c b < max c b := min_lt_max.2 hcb
    rcases eq_or_ne d b with rfl | hdb
    · exact noConst (f d) hlt fun x hx => le_antisymm (hdmax (Ioo_subset_Icc_self hx)) (hb x)
    rcases eq_or_ne d c with rfl | hdc
    · obtain ⟨l, r, hdlr, hlr⟩ := mem_nhds_iff_exists_Ioo_subset.1 hmin
      have hI : max l (min d b) < min r (max d b) := by
        rcases hdb.lt_or_gt with h' | h'
        · rw [min_eq_left h'.le, max_eq_right h'.le, max_eq_right hdlr.1.le]
          exact lt_min hdlr.2 h'
        · rw [min_eq_right h'.le, max_eq_left h'.le, min_eq_right hdlr.2.le]
          exact max_lt hdlr.1 h'
      exact noConst (f d) hI fun x hx => le_antisymm
        (hdmax ⟨((le_max_right _ _).trans_lt hx.1).le, (hx.2.trans_le (min_le_right _ _)).le⟩)
        (hlr ⟨(le_max_left _ _).trans_lt hx.1, hx.2.trans_le (min_le_left _ _)⟩)
    have hin : d ∈ Ioo (min c b) (max c b) := by
      refine ⟨hdI.1.lt_of_ne fun e => ?_, hdI.2.lt_of_ne fun e => ?_⟩
      · rcases min_choice c b with h' | h'
        exacts [hdc (e.symm.trans h'), hdb (e.symm.trans h')]
      · rcases max_choice c b with h' | h'
        exacts [hdc (e.trans h'), hdb (e.trans h')]
    exact hnotmax d (hsub hdI) (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hin)
      fun x hx => hdmax (Ioo_subset_Icc_self hx))
  have hsign : ∀ l r, l < r → Ioo l r ⊆ Ioo a (a + 1) → b ∉ Ioo l r →
      (∀ t ∈ Ioo l r, deriv f t < 0) ∨ ∀ t ∈ Ioo l r, 0 < deriv f t := fun l r hlr hsub hbn => by
    by_contra! h
    obtain ⟨⟨s, hs, hs'⟩, ⟨u, hu, hu'⟩⟩ := h
    obtain ⟨z, hz, hz0⟩ := intermediate_value_uIcc (a := u) (b := s) hd.2.continuous.continuousOn
      (mem_uIcc.2 (Or.inl ⟨hu', hs'⟩))
    have hzI : z ∈ Ioo l r := ordConnected_Ioo.uIcc_subset hu hs hz
    exact hcrit z (hsub hzI) (fun e => hbn (e ▸ hzI)) hz0
  have hneg : ∀ t ∈ Ioo a b, deriv f t < 0 := by
    refine (hsign a b hba (Ioo_subset_Ioo_right hba'.le) (fun h => lt_irrefl b h.2)).resolve_right
      fun h => ?_
    exact hab0.not_gt (strictMonoOn_of_deriv_pos (convex_Icc a b) hf.continuous.continuousOn
      (fun t ht => h t (by rwa [interior_Icc] at ht)) (left_mem_Icc.2 hba.le)
      (right_mem_Icc.2 hba.le) hba)
  have hpos : ∀ t ∈ Ioo b (a + 1), 0 < deriv f t := by
    refine (hsign b (a + 1) hba' (Ioo_subset_Ioo_left hba.le) fun h => lt_irrefl b h.1).resolve_left
      fun h => ?_
    have := strictAntiOn_of_deriv_neg (convex_Icc b (a + 1)) hf.continuous.continuousOn
      (fun t ht => h t (by rwa [interior_Icc] at ht)) (left_mem_Icc.2 hba'.le)
      (right_mem_Icc.2 hba'.le) hba'
    rw [hper a] at this
    exact hab0.not_gt this
  have hfa'' : deriv (deriv f) a < 0 := (hM a hamax.deriv_eq_zero).lt_or_gt.resolve_right fun h =>
    nearConst (isLocalMin_of_deriv_deriv_pos h hamax.deriv_eq_zero hf.continuous.continuousAt) hamax
  have hfb'' : 0 < deriv (deriv f) b := (hM b hbmin.deriv_eq_zero).lt_or_gt.resolve_left fun h =>
    nearConst hbmin (isLocalMax_of_deriv_deriv_neg h hbmin.deriv_eq_zero hf.continuous.continuousAt)
  set r := f a - f b with hr
  have hr0 : 0 < r := sub_pos.2 hab0
  set g : ℝ → ℝ := fun t => (f t - f b) / r with hg
  have hg' : deriv g = fun t => deriv f t / r := funext fun t => by
    rw [hg, deriv_div_const, deriv_sub_const]
  obtain ⟨C, hC, hCsq, hC1, hCb, hCb', hCpos⟩ := exists_signed_sqrt (g := g)
    ((hf.sub contDiff_const).div_const r) (fun t => by simp [g, hper t]) (b := b) (by simp [g])
    (by simp [hg', hbmin.deriv_eq_zero]) (by rw [hg', deriv_div_const]; positivity) fun t ht => by
      refine div_pos (sub_pos.2 ((hb t).lt_of_ne fun e => ?_)) hr0
      have hmin : IsLocalMin f t := Eventually.of_forall fun x => e ▸ hb x
      rcases lt_trichotomy t (a + 1) with h | rfl | h
      · exact hcrit t ⟨hba.trans ht.1, h⟩ ht.1.ne' hmin.deriv_eq_zero
      · exact hab0.ne (e.trans (hper a))
      · have hmin' : IsLocalMin f (t - 1) := Eventually.of_forall fun x => by
          rw [hper.sub_eq]; exact e ▸ hb x
        exact hcrit (t - 1) ⟨by linarith, by linarith [ht.2]⟩ (by linarith [ht.2])
          hmin'.deriv_eq_zero
  have hg1' : deriv (fun t => 1 - g t) = fun t => -(deriv f t / r) := funext fun t => by
    rw [deriv_const_sub, hg']
  obtain ⟨S, hS, hSsq, hS1, hSa, hSa', hSpos⟩ := exists_signed_sqrt (g := fun t => 1 - g t)
    (contDiff_const.sub ((hf.sub contDiff_const).div_const r))
    (fun t => by simp [g, hper t]) (b := a)
    (by simp only [g, ← hr]; rw [div_self hr0.ne', sub_self])
    (by simp [hg1', hamax.deriv_eq_zero])
    (by rw [hg1', deriv.fun_neg, deriv_div_const]; exact neg_pos.2 (div_neg_of_neg_of_pos hfa'' hr0))
    fun t ht => by
      rw [sub_pos, hg, div_lt_one hr0, hr]
      have : f t < f a := (ha t).lt_of_ne fun e => hnotmax t ht
        (Eventually.of_forall fun x => e ▸ ha x)
      linarith
  have hone : ∀ t, (-C t) ^ 2 + S t ^ 2 = 1 := fun t => by rw [neg_sq, hCsq, hSsq]; ring
  have hCa : -C a = 1 := by
    have h1 : 0 < C (a + 1) := hCpos _ ⟨hba', by linarith⟩
    rw [hC1] at h1
    have h2 := hCsq a
    simp only [g, ← hr, div_self hr0.ne'] at h2
    nlinarith
  obtain ⟨θ, hθ, hθa, hθ', hθcs⟩ := exists_turning_angle hC.neg hS hone hCa
  have hd1 : ∀ {F : ℝ → ℝ}, (∀ t, F (t + 1) = -F t) → ∀ t, deriv F (t + 1) = -deriv F t :=
    fun {F} h t => by rw [← deriv_comp_add_const, funext h, deriv.fun_neg]
  have hD : ∀ t, deriv θ t = -C t * deriv S t + S t * deriv C t := fun t => by
    rw [hθ', deriv.fun_neg]; ring
  have hDper : Function.Periodic (deriv θ) 1 := fun t => by
    rw [hD, hD, hC1, hS1, hd1 hC1, hd1 hS1]; ring
  have hDpos : ∀ t, 0 < deriv θ t := fun t => by
    obtain ⟨y, hy, e⟩ := hDper.exists_mem_Ico one_pos t a
    rw [e, hD]
    rcases hy.1.eq_or_lt with rfl | hay
    · rw [hSa, hCa]; simpa using hSa'
    rcases eq_or_ne y b with rfl | hyb
    · have h1 : 0 < S y := hSpos y ⟨hay, hy.2⟩
      rw [hCb]; simp only [neg_zero, zero_mul, zero_add]
      exact mul_pos h1 hCb'
    have hCd : 2 * C y * deriv C y = deriv f y / r := by
      have h := ((hC.differentiable (by simp) y).hasDerivAt.fun_pow 2).deriv
      rw [funext hCsq, hg'] at h
      simp only at h
      rw [h]; ring
    have hSd : 2 * S y * deriv S y = -(deriv f y / r) := by
      have h := ((hS.differentiable (by simp) y).hasDerivAt.fun_pow 2).deriv
      rw [funext hSsq, hg1'] at h
      simp only at h
      rw [h]; ring
    have hkey : 2 * (S y * C y) * (-C y * deriv S y + S y * deriv C y) = deriv f y / r := by
      linear_combination (-(C y) ^ 2) * hSd + S y ^ 2 * hCd + (deriv f y / r) * hone y
    have hS0 : 0 < S y := hSpos y ⟨hay, hy.2⟩
    rcases hyb.lt_or_gt with h | h
    · have hC0 : 0 < C (y + 1) := hCpos _ ⟨by linarith, by linarith⟩
      rw [hC1] at hC0
      have : deriv f y / r < 0 := div_neg_of_neg_of_pos (hneg y ⟨hay, h⟩) hr0
      rw [← hkey] at this
      by_contra hle
      nlinarith [mul_neg_of_pos_of_neg hS0 (neg_pos.1 hC0)]
    · have hC0 : 0 < C y := hCpos _ ⟨h, by linarith [hy.2]⟩
      have : 0 < deriv f y / r := div_pos (hpos y ⟨h, hy.2⟩) hr0
      rw [← hkey] at this
      exact (mul_pos_iff_of_pos_left (by positivity)).1 this
  have hθd : Differentiable ℝ θ := hθ.differentiable (by simp)
  have hmono : StrictMono θ := strictMono_of_deriv_pos hDpos
  have hstep : ∀ t, θ (t + 1) = θ t + θ (a + 1) := fun t => by
    have h := is_const_of_deriv_eq_zero (f := fun s => θ (s + 1) - θ s)
      ((hθd.comp (differentiable_id.add_const 1)).sub hθd)
      (fun s => by
        have h' := ((hθd (s + 1)).hasDerivAt.comp_add_const s 1).sub (hθd s).hasDerivAt
        exact h'.deriv.trans (by rw [hDper, sub_self])) t a
    simp only [hθa] at h
    linarith
  have hT : θ (a + 1) = π := by
    have hcos : cos (θ (a + 1)) = -1 := by rw [← (hθcs _).1, hC1, neg_neg, ← hCa, neg_neg]
    have h0 : 0 < θ (a + 1) := hθa ▸ hmono (lt_add_one a)
    have hle : θ (a + 1) ≤ π := by
      by_contra! hgt
      obtain ⟨z, hz, hzπ⟩ := intermediate_value_Ioo (le_add_of_nonneg_right zero_le_one)
        hθ.continuous.continuousOn (show π ∈ Ioo (θ a) (θ (a + 1)) from ⟨hθa ▸ pi_pos, hgt⟩)
      exact (hSpos z hz).ne' (by rw [(hθcs z).2, hzπ, sin_pi])
    exact injOn_cos ⟨h0.le, hle⟩ ⟨pi_pos.le, le_rfl⟩ (hcos.trans cos_pi.symm)
  refine ⟨⟨fun t => θ t / π, hθ.div_const π, fun t => ?_, fun t => ?_⟩, f b + r / 2, r / 2,
    half_pos hr0, fun t => ?_⟩
  · rw [deriv_div_const]; exact div_pos (hDpos t) pi_pos
  · rw [hstep, hT]; field_simp
  · have h := hCsq t
    rw [← neg_sq, (hθcs t).1, cos_sq, eq_div_iff hr0.ne'] at h
    rw [show 2 * π * (θ t / π) = 2 * θ t by field_simp]
    linear_combination -h

namespace Knot

/-- A Morse knot with a single maximum is an unknot. -/
theorem isUnknot_of_numMaxima_eq_one {K : Knot} (hK : K.1.IsMorse) (h : K.numMaxima = 1) :
    K.1.IsUnknot := by
  set f := Kontsevich.height ∘ K.curve with hf'
  have hper : Function.Periodic f 1 := K.1.periodic_height _
  obtain ⟨v, hv⟩ := ncard_eq_one.1 h
  have hfract : ∀ s, IsLocalMax f s → Int.fract s = v := fun s hs => by
    have : Int.fract s ∈ {s ∈ Ico (0 : ℝ) 1 | IsLocalMax f s} := by
      refine ⟨⟨Int.fract_nonneg s, Int.fract_lt_one s⟩, ?_⟩
      have ht : Tendsto (fun x : ℝ => x + (⌊s⌋ : ℝ)) (𝓝 (Int.fract s)) (𝓝 s) := by
        have h' := (continuous_id.add (continuous_const (y := (⌊s⌋ : ℝ)))).tendsto (Int.fract s)
        simp only [Pi.add_apply, id, Int.fract_add_floor] at h'
        exact h'
      filter_upwards [ht.eventually hs] with x hx
      have e : ∀ y : ℝ, f (y + ⌊s⌋) = f y := fun y => by simpa using hper.int_mul ⌊s⌋ y
      rw [← e x, ← e (Int.fract s), Int.fract_add_floor]
      exact hx
    rwa [hv, mem_singleton_iff] at this
  obtain ⟨φ, c, r, hr, hφ⟩ := exists_cos_reparam (K.1.contDiff_height _) hper
    (fun t => hK _ t) fun s u hs hu => ⟨⌊u⌋ - ⌊s⌋, by
      push_cast; linarith [Int.fract_add_floor s, Int.fract_add_floor u, hfract s hs, hfract u hu]⟩
  obtain ⟨L, hL, e, he⟩ := K.1.exists_isIsotopic_reparam fun _ => φ.symm
  let T : AmbientIsotopy := .ofFlow (fun u p => !₂[p 0, p 1, p 2 - u * c])
    (contDiff_euclidean.2 fun j => by fin_cases j <;> simp [Function.uncurry] <;> fun_prop)
    (fun x => by ext j; fin_cases j <;> simp)
    (fun s t x => by ext j; fin_cases j <;> simp; ring)
  let U : AmbientIsotopy := .ofFlow (fun u p => !₂[p 0, p 1, exp (u * log r⁻¹) * p 2])
    (contDiff_euclidean.2 fun j => by fin_cases j <;> simp [Function.uncurry] <;> fun_prop)
    (fun x => by ext j; fin_cases j <;> simp)
    (fun s t x => by ext j; fin_cases j <;> simp [add_mul, exp_add]; ring)
  have hn : L.numComponents = 1 := hL.numComponents_eq.symm.trans K.2
  have hone : ∀ i : Fin L.numComponents, (i : ℕ) = 0 := fun i => by omega
  have hfin := SlabLink.isIsotopic_unlink ((L.move T).move U) (Equiv.refl _)
    fun (i : Fin L.numComponents) t => by
    have hh := hφ (φ.symm.toFun t)
    rw [show φ.toFun (φ.symm.toFun t) = t from φ.toFun_symm t] at hh
    change exp (1 * log r⁻¹) * (L.curve i t 2 - 1 * c) = 3 * ((i : ℕ) : ℝ) + SlabLink.turnCos t
    rw [hone, show L.curve i t = L.curve (e (e.symm i)) t by simp, he, K.curve_apply]
    change _ * (f (φ.symm.toFun t) - _) = _
    rw [show f (φ.symm.toFun t) = c + r * cos (2 * π * t) from hh, one_mul,
      exp_log (inv_pos.2 hr)]
    field_simp
    simp [SlabLink.turnCos]
  have h1 := ((hL.trans (L.isIsotopic_move T)).trans ((L.move T).isIsotopic_move U)).trans hfin
  rw [show ((L.move T).move U).numComponents = 1 from hn] at h1
  exact h1.isIsotopicUnoriented

end Knot

end Canon

end
