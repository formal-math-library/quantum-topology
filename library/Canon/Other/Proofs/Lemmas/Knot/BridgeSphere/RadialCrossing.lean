import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.Crossing
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.RadialShell

/-!
# The rays from the origin cross an outer leaf

An isotopy keeping the norm turns an outer leaf, from which the knot descends inside, so that
every ray from the origin crosses it towards the pole, and the knot near its punctures is radial.

## Main definitions

* `Canon.BridgeSphere.IsRadiallyCrossed`: that situation.

## Main results

* `Canon.BridgeSphere.exists_isRadiallyCrossed`.
-/

noncomputable section

open scoped ContDiff Topology RealInnerProductSpace
open Set Filter Function

namespace Canon.BridgeSphere

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {M : Knot} {down : Bool} {φ φ' : AmbientIsotopy} {σ m : E} {D : Set E} {o : ℝ}
  {Z : E → ℝ}

/-- The rays from the origin cross the placed leaf `D`, its sides told apart by `Z`, towards the
side where `Z` is positive, and the placed knot is radial near its punctures. -/
structure IsRadiallyCrossed (M : Knot) (down : Bool) (φ : AmbientIsotopy) (σ : E) (D : Set E)
    (o : ℝ) (Z : E → ℝ) : Prop where
  sign_sq : o * o = 1
  continuousOn : ContinuousOn Z (beyondLevel down (directedHeight down φ σ))
  eq_zero_iff : ∀ y ∈ beyondLevel down (directedHeight down φ σ),
    Z y = 0 ↔ y ∈ φ.toFun 1 '' D
  eventually_sign : ∀ y ∈ φ.toFun 1 '' D, ∀ᶠ z in 𝓝 y,
    (0 < Z z ↔ 0 < o * insideFun φ z) ∧ (Z z < 0 ↔ o * insideFun φ z < 0)
  crossing : ∀ x ∈ closure D,
    0 < sign down * (o * fderiv ℝ (insideFun φ) (φ.toFun 1 x) (φ.toFun 1 x))
  knot : ∀ t, M.curve t ∈ closure D →
    (∀ᶠ s in 𝓝 t, ‖φ.toFun 1 (M.curve s)‖⁻¹ • φ.toFun 1 (M.curve s) =
      ‖φ.toFun 1 (M.curve t)‖⁻¹ • φ.toFun 1 (M.curve t)) ∧
    ∀ᶠ r in 𝓝 ‖φ.toFun 1 (M.curve t)‖,
      r • ‖φ.toFun 1 (M.curve t)‖⁻¹ • φ.toFun 1 (M.curve t) ∈ φ.toFun 1 '' range M.curve

/-- Where the knot leaves an outer leaf upwards it is on the side of the pole, so there the sphere
and the height rise together along it. -/
theorem IsSideFun.mul_deriv_pos (hs : IsSideFun down φ σ m D o Z) (h : IsPosition M φ)
    (hl : IsLeaf (directedHeight down φ) σ m D) (hout : IsOuter down φ σ D)
    (hd : DescendsInside down M φ σ D)
    (ht : ∀ t, ‖M.curve t‖ = 1 → ⟪M.curve t, deriv M.curve t⟫ ≠ 0)
    (hp : (range M.curve ∩ closure D).Subsingleton) {t : ℝ} (htD : M.curve t ∈ closure D) :
    0 < deriv (fun u => directedHeight down φ (M.curve u)) t *
      (o * ⟪M.curve t, deriv M.curve t⟫) := by
  have hn : ‖M.curve t‖ = 1 := (hl.of_mem (h.curve_mem_of_mem_closure hl htD)).1
  have ho : o ≠ 0 := left_ne_zero_of_mul_eq_one hs.sign_sq
  have hsg : sign down ≠ 0 := left_ne_zero_of_mul_eq_one (sign_mul_self down)
  have hc := (descendsInside_iff_crossesAlike h hl hout ht hp htD).1 hd
  rw [CrossesAlike, hs.risesOutward_iff hl (h.ne_zero σ hl.norm_saddle),
    ((M.contDiff_curve.differentiable (by simp) t).hasDerivAt.norm_sq).deriv] at hc
  show 0 < deriv (fun u => sign down * radialHeight φ (M.curve u)) t * _
  rw [deriv_const_mul_field']
  set A := ⟪M.curve t, deriv M.curve t⟫
  set B := deriv (fun u => radialHeight φ (M.curve u)) t
  rw [show sign down * B * (o * A) = sign down * o * (A * B) by ring]
  rw [mul_assoc (2 : ℝ), mul_pos_iff_of_pos_left two_pos] at hc
  rcases (mul_ne_zero hsg ho).lt_or_gt with h1 | h1
  · exact mul_pos_of_neg_of_neg h1 ((mul_ne_zero (ht t hn) (h.deriv_ne_zero t hn)).lt_or_gt
      |>.resolve_right fun h2 => h1.not_gt (hc.1 h2))
  · exact mul_pos h1 (hc.2 h1)

/-- Some field orthogonal to the position, added to the unit position, crosses the placed leaf
towards the pole and follows the placed knot near its punctures. -/
theorem IsSideFun.exists_crossingField (hs : IsSideFun down φ σ m D o Z) (h : IsPosition M φ)
    (hl : IsLeaf (directedHeight down φ) σ m D) (hout : IsOuter down φ σ D)
    (hd : DescendsInside down M φ σ D)
    (ht : ∀ t, ‖M.curve t‖ = 1 → ⟪M.curve t, deriv M.curve t⟫ ≠ 0)
    (hp : (range M.curve ∩ closure D).Subsingleton) :
    ∃ w : E → E, ContDiff ℝ ∞ w ∧ (∀ y, ⟪y, w y⟫ = 0) ∧
      (∀ x ∈ closure D, 0 < sign down * (o * fderiv ℝ (insideFun φ) (φ.toFun 1 x)
        (‖φ.toFun 1 x‖⁻¹ • φ.toFun 1 x + w (φ.toFun 1 x)))) ∧
      ∀ t, M.curve t ∈ closure D → ⟪(M.move φ).curve t, deriv (M.move φ).curve t⟫ ≠ 0 ∧
        ∀ᶠ s in 𝓝 t, w ((M.move φ).curve s) ∈ followSet (M.move φ) ((M.move φ).curve s) := by
  set K := M.move φ with hK
  have hKc : ∀ s, K.curve s = φ.toFun 1 (M.curve s) := fun s => Knot.move_curve_apply M φ s
  have hgc : Continuous (directedHeight down φ) :=
    (contDiff_const.mul (contDiff_radialHeight φ)).continuous
  have hn1 : ∀ {x}, x ∈ closure D → ‖x‖ = 1 := fun hx => (hl.mem_closure_imp hgc hx).1
  set A := φ.toFun 1 '' closure D
  have hA : IsCompact A := hl.isCompact_closure.image (φ.smooth_at 1).continuous
  -- punctures, and knot points where the height is not critical
  set Bad : Set E := K.curve '' ({s | ⟪K.curve s, deriv K.curve s⟫ = 0} ∩ Icc 0 1)
  have hBad : IsClosed Bad := ((isCompact_Icc.inter_left (isClosed_eq
    (K.contDiff_curve.continuous.inner (contDiff_infty_iff_deriv.1 K.contDiff_curve).2.continuous)
    continuous_const)).image K.contDiff_curve.continuous).isClosed
  have hinner : ∀ s, ⟪K.curve s, deriv K.curve s⟫ = 0 → K.curve s ∈ Bad := fun s hs0 => by
    refine ⟨Int.fract s, ⟨?_, Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩
    · have hp' : (fun x => K.curve (x + (-⌊s⌋ : ℤ))) = K.curve := funext fun x => by
        simpa using (K.periodic_curve.int_mul (-⌊s⌋)) x
      show ⟪K.curve (Int.fract s), deriv K.curve (Int.fract s)⟫ = 0
      rw [show Int.fract s = s + ((-⌊s⌋ : ℤ) : ℝ) by simp [Int.fract, sub_eq_add_neg],
        ← deriv_comp_add_const, hp', congrFun hp' s]
      exact hs0
    · simpa [Int.fract, sub_eq_add_neg] using (K.periodic_curve.int_mul (-⌊s⌋)) s
  have hgood : ∀ t, M.curve t ∈ closure D → ⟪K.curve t, deriv K.curve t⟫ ≠ 0 := fun t htD hi => by
    have hd2 := (K.contDiff_curve.differentiable (by simp) t).hasDerivAt.norm_sq
    have he : (fun u => radialHeight φ (M.curve u)) = fun u => ‖K.curve u‖ ^ 2 :=
      funext fun u => by rw [hKc]; rfl
    exact h.deriv_ne_zero t (hn1 htD) (by rw [he, hd2.deriv, hi, mul_zero])
  set Pc := φ.toFun 1 '' (range M.curve ∩ closure D)
  have hPc : IsCompact Pc := (hl.isCompact_closure.inter_left
    (M.periodic_curve.compact_of_continuous one_ne_zero M.contDiff_curve.continuous).isClosed).image
      (φ.smooth_at 1).continuous
  obtain ⟨r, hr, hrB⟩ := hPc.exists_cthickening_subset_open hBad.isOpen_compl (by
    rintro _ ⟨_, ⟨⟨t, rfl⟩, htD⟩, rfl⟩ ⟨s, ⟨hs0, -⟩, he⟩
    rw [hKc] at he
    have hst : (s : UnitAddCircle) = t := M.coe_eq_of_curve_eq (φ.injective_at 1 he)
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq).1 hst)
    have hp' : (fun x => K.curve (x + k)) = K.curve := funext fun x => by
      simpa using (K.periodic_curve.int_mul k) x
    refine hgood t htD ?_
    rw [show t = s + k by simp at hk; linarith, ← deriv_comp_add_const, hp', congrFun hp' s]
    exact hs0)
  set P := range K.curve ∩ Metric.cthickening r Pc
  have hP : IsClosed P :=
    (K.periodic_curve.compact_of_continuous one_ne_zero K.contDiff_curve.continuous).isClosed.inter
      Metric.isClosed_cthickening
  have hPA : ∀ s, K.curve s ∈ P → ⟪K.curve s, deriv K.curve s⟫ ≠ 0 := fun s hs0 hi =>
    hrB hs0.2 (hinner s hi)
  have hfd : Continuous fun p : E × E => sign down * (o * fderiv ℝ (insideFun φ) p.1 p.2) :=
    continuous_const.mul (continuous_const.mul
      ((((contDiff_insideFun φ).continuous_fderiv (by simp)).comp continuous_fst).clm_apply
        continuous_snd))
  have hAne : ∀ y ∈ A, y ≠ 0 := by rintro _ ⟨x, hx, rfl⟩; exact h.ne_zero x (hn1 hx)
  have hopen : ∀ {U : Set E} {s : E → E} {y : E}, y ∈ A → U ∈ 𝓝 y → ContinuousAt s y →
      0 < sign down * (o * fderiv ℝ (insideFun φ) y (‖y‖⁻¹ • y + s y)) → U ∩ {z | 0 < sign down *
        (o * fderiv ℝ (insideFun φ) z (‖z‖⁻¹ • z + s z))} ∈ 𝓝 y := fun {U s y} hy hU hs0 h0 =>
    inter_mem hU (((hfd.continuousAt).comp (continuousAt_id.prodMk
      (((continuousAt_id.norm.inv₀ (norm_ne_zero_iff.2 (hAne y hy))).smul continuousAt_id).add
        hs0))).eventually (lt_mem_nhds h0))
  obtain ⟨w, hw, hperp, hwt⟩ := exists_radialField
    (t := fun y => {v | y ∈ A → 0 < sign down * (o * fderiv ℝ (insideFun φ) y (‖y‖⁻¹ • y + v))} ∩
      {v | y ∈ P → v ∈ followSet K y})
    (fun y => by
      refine Convex.inter ?_ ?_
      · by_cases hy : y ∈ A
        · have : {v | y ∈ A → 0 < sign down *
              (o * fderiv ℝ (insideFun φ) y (‖y‖⁻¹ • y + v))} =
              {v | -(sign down * (o * fderiv ℝ (insideFun φ) y (‖y‖⁻¹ • y))) <
                ((sign down * o) • fderiv ℝ (insideFun φ) y) v} := by
            ext v; simp [hy, map_add, mul_add, mul_assoc, neg_lt_iff_pos_add']
          rw [this]
          exact convex_halfSpace_gt (ContinuousLinearMap.toLinearMap _).isLinear _
        · simp [hy, convex_univ]
      · by_cases hy : y ∈ P
        · simpa [hy] using convex_followSet K y
        · simp [hy, convex_univ])
    fun y => by
      by_cases hyP : y ∈ P
      · obtain ⟨⟨t, rfl⟩, hyr⟩ := hyP
        obtain ⟨U, hU, s, hs1, hst⟩ := exists_followSelection K t (hPA t ⟨⟨t, rfl⟩, hyr⟩)
        have hsc : ContinuousAt s (K.curve t) := hs1.continuousOn.continuousAt hU
        by_cases hyA : K.curve t ∈ A
        · -- at a puncture
          have htD : M.curve t ∈ closure D := by
            obtain ⟨x, hx, hxe⟩ := hyA
            rw [hKc, (φ.injective_at 1).eq_iff] at hxe
            exact hxe ▸ hx
          have hi := hgood t htD
          have hy0 : K.curve t ≠ 0 := hAne _ hyA
          have hD : fderiv ℝ (insideFun φ) (K.curve t) (deriv K.curve t) =
              2 * ⟪M.curve t, deriv M.curve t⟫ := by
            have hd1 : HasDerivAt (fun u => insideFun φ (K.curve u))
                (2 * ⟪M.curve t, deriv M.curve t⟫) t :=
              (((M.contDiff_curve.differentiable (by simp) t).hasDerivAt.norm_sq).sub_const
                1).congr_of_eventuallyEq (Eventually.of_forall fun u => by
                  simp [insideFun, hKc, φ.left_inv])
            exact ((((contDiff_insideFun φ).differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt
              t (K.contDiff_curve.differentiable (by simp) t).hasDerivAt).unique hd1
          have hg : deriv (fun u => directedHeight down φ (M.curve u)) t =
              sign down * (2 * ⟪K.curve t, deriv K.curve t⟫) := by
            have hd2 := (K.contDiff_curve.differentiable (by simp) t).hasDerivAt.norm_sq
            refine (hd2.const_mul (sign down)).congr_of_eventuallyEq
              (Eventually.of_forall fun u => ?_) |>.deriv
            simp [directedHeight, radialHeight, hKc]
          have hpos : 0 < sign down * (o * fderiv ℝ (insideFun φ) (K.curve t)
              (‖K.curve t‖⁻¹ • K.curve t + s (K.curve t))) := by
            have hm := hs.mul_deriv_pos h hl hout hd ht hp htD
            rw [hg] at hm
            have hv := (hst _ (mem_of_mem_nhds hU)).2 t rfl
            have e : fderiv ℝ (insideFun φ) (K.curve t)
                (‖K.curve t‖⁻¹ • K.curve t + s (K.curve t)) =
                ‖K.curve t‖ / ⟪K.curve t, deriv K.curve t⟫ *
                  (2 * ⟪M.curve t, deriv M.curve t⟫) := by
              have h5 := (congrArg (fderiv ℝ (insideFun φ) (K.curve t)) hv).symm.trans hD
              rw [map_smul, smul_eq_mul] at h5
              rw [← h5]
              have := norm_ne_zero_iff.2 hy0
              field_simp
            rw [e]
            have hN : 0 < ‖K.curve t‖ := norm_pos_iff.2 hy0
            have h4 : 0 < (sign down * (2 * ⟪K.curve t, deriv K.curve t⟫) *
                (o * ⟪M.curve t, deriv M.curve t⟫)) * ‖K.curve t‖ *
                (⟪K.curve t, deriv K.curve t⟫⁻¹) ^ 2 := by
              have := inv_ne_zero hi
              positivity
            refine h4.trans_eq ?_
            field_simp
          refine ⟨_, hopen hyA hU hsc hpos, s, hs1.mono inter_subset_left, fun z hz => ?_⟩
          exact ⟨(hst z hz.1).1, fun _ => hz.2, fun _ => (hst z hz.1).2⟩
        refine ⟨U ∩ Aᶜ, inter_mem hU (hA.isClosed.isOpen_compl.mem_nhds hyA), s,
          hs1.mono inter_subset_left, fun z hz => ?_⟩
        exact ⟨(hst z hz.1).1, fun h' => absurd h' hz.2, fun _ => (hst z hz.1).2⟩
      by_cases hyA : y ∈ A
      · obtain ⟨x, hx, rfl⟩ := hyA
        obtain ⟨v, hv, hpos⟩ := hs.exists_crossing hl h.ne_zero h.injOn hx
        set y := φ.toFun 1 x
        have hy0 : y ≠ 0 := h.ne_zero x (hn1 hx)
        set s : E → E := fun z => (‖y‖ ^ 2)⁻¹ • tangential z v
        have hs1 : ContDiff ℝ ∞ s := (contDiff_tangential contDiff_id contDiff_const).const_smul _
        have hsy : s y = v := by
          simp [s, tangential, hv, smul_smul, hy0]
        refine ⟨_, hopen ⟨x, hx, rfl⟩ (hP.isOpen_compl.mem_nhds hyP)
          hs1.continuous.continuousAt (by rwa [hsy]), s, hs1.contDiffOn, fun z hz => ?_⟩
        exact ⟨by simp [s, real_inner_smul_right, inner_tangential], fun _ => hz.2,
          fun h' => absurd h' hz.1⟩
      exact ⟨(A ∪ P)ᶜ, (hA.isClosed.union hP).isOpen_compl.mem_nhds (not_or.2 ⟨hyA, hyP⟩),
        fun _ => 0, contDiffOn_const, fun z hz => ⟨inner_zero_right _,
          fun h' => absurd (Or.inl h') hz, fun h' => absurd (Or.inr h') hz⟩⟩
  refine ⟨w, hw, hperp, fun x hx => (hwt _).1 ⟨x, hx, rfl⟩, fun t htD => ⟨hgood t htD, ?_⟩⟩
  have hint : K.curve t ∈ interior (Metric.cthickening r Pc) :=
    Metric.thickening_subset_interior_cthickening r _ (Metric.self_subset_thickening hr _
      ⟨_, ⟨mem_range_self t, htD⟩, (hKc t).symm⟩)
  filter_upwards [K.contDiff_curve.continuous.continuousAt.eventually_mem
    (isOpen_interior.mem_nhds hint)] with s hs0
  exact (hwt _).2 ⟨mem_range_self s, interior_subset hs0⟩

/-- An isotopy keeping the norm turns an outer leaf so that the rays from the origin cross it
towards the pole and the knot is radial near its punctures. -/
theorem exists_isRadiallyCrossed (h : IsPosition M φ)
    (hl : IsLeaf (directedHeight down φ) σ m D) (ho : IsOuter down φ σ D)
    (hd : DescendsInside down M φ σ D)
    (ht : ∀ t, ‖M.curve t‖ = 1 → ⟪M.curve t, deriv M.curve t⟫ ≠ 0)
    (hp : (range M.curve ∩ closure D).Subsingleton) :
    ∃ φ' o Z, radialHeight φ' = radialHeight φ ∧ IsRadiallyCrossed M down φ' σ D o Z := by
  obtain ⟨o, Z, hs⟩ := exists_isSideFun h.ne_zero hl ho
  obtain ⟨w, hw, hperp, hcross, hknot⟩ := hs.exists_crossingField h hl ho hd ht hp
  have hgc : Continuous (directedHeight down φ) :=
    (contDiff_const.mul (contDiff_radialHeight φ)).continuous
  obtain ⟨x₁, hx₁, hmin⟩ := hl.isCompact_closure.exists_isMinOn ⟨m, subset_closure hl.summit_mem⟩
    (φ.smooth_at 1).continuous.norm.continuousOn
  obtain ⟨x₂, hx₂, hmax⟩ := hl.isCompact_closure.exists_isMaxOn ⟨m, subset_closure hl.summit_mem⟩
    (φ.smooth_at 1).continuous.norm.continuousOn
  set l := ‖φ.toFun 1 x₁‖ / 2
  set u := ‖φ.toFun 1 x₂‖ + 1
  have hl0 : 0 < ‖φ.toFun 1 x₁‖ := norm_pos_iff.2 (h.ne_zero _ (hl.mem_closure_imp hgc hx₁).1)
  have hI : ∀ x ∈ closure D, ‖φ.toFun 1 x‖ ∈ Ioo l u := fun x hx => by
    have h1 : ‖φ.toFun 1 x₁‖ ≤ ‖φ.toFun 1 x‖ := hmin hx
    have h2 : ‖φ.toFun 1 x‖ ≤ ‖φ.toFun 1 x₂‖ := hmax hx
    constructor <;> simp only [l, u] <;> linarith
  have hlu : l ≤ u :=
    (hI σ hl.mem_closure).1.le.trans (hI σ hl.mem_closure).2.le
  obtain ⟨ψ, hψn, -, hψ⟩ := exists_radialFlow hw hperp (half_pos hl0) le_rfl hlu
  have hinv : ∀ x, ‖ψ.invFun 1 x‖ = ‖x‖ := fun x => by
    conv_rhs => rw [← ψ.right_inv 1 x]
    exact (hψn 1 _).symm
  set φ' := φ.trans ψ.symm
  have hφ' : ∀ x, φ'.toFun 1 x = ψ.invFun 1 (φ.toFun 1 x) := fun x => rfl
  have hin : insideFun φ' = insideFun φ ∘ ψ.toFun 1 := funext fun y => rfl
  have hrh : radialHeight φ' = radialHeight φ :=
    funext fun x => by simp [radialHeight, hφ', hinv]
  have hdh : directedHeight down φ' = directedHeight down φ :=
    funext fun x => by simp [directedHeight, hrh]
  have himg : ∀ A : Set E, φ'.toFun 1 '' A = ψ.toFun 1 ⁻¹' (φ.toFun 1 '' A) := fun A => by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, by rw [hφ', ψ.right_inv]⟩
    · rintro ⟨x, hx, he⟩
      exact ⟨x, hx, by rw [hφ', he, ψ.left_inv]⟩
  have hU : ∀ y, y ∈ beyondLevel down (directedHeight down φ σ) →
      ψ.toFun 1 y ∈ beyondLevel down (directedHeight down φ σ) := fun y hy => by
    simpa [beyondLevel, hψn 1] using hy
  refine ⟨φ', o, Z ∘ ψ.toFun 1, hrh, hs.sign_sq, ?_, fun y hy => ?_, fun y hy => ?_,
    fun x hx => ?_, fun t htD => ?_⟩
  · rw [hdh]
    exact hs.continuousOn.comp (ψ.smooth_at 1).continuous.continuousOn hU
  · rw [hdh] at hy
    rw [himg]
    exact hs.eq_zero_iff _ (hU y hy)
  · rw [himg] at hy
    rw [hin]
    exact (ψ.smooth_at 1).continuous.continuousAt.eventually (hs.eventually_sign _ hy)
  · have hr := hI x hx
    set y := φ.toFun 1 x
    have hy0 : 0 < ‖y‖ := (half_pos hl0).trans hr.1
    set v := ‖y‖⁻¹ • ψ.invFun 1 y
    have hv : ‖v‖ = 1 := by simp [v, norm_smul, hinv, hy0.ne']
    have hrv : ‖y‖ • v = ψ.invFun 1 y := by simp [v, smul_smul, hy0.ne']
    have hd1 := hψ v hv ‖y‖ ⟨hr.1.le, hr.2.le⟩
    rw [hrv, ψ.right_inv] at hd1
    have hd2 : HasDerivAt (fun r => ψ.toFun 1 (r • v))
        (fderiv ℝ (ψ.toFun 1) (ψ.invFun 1 y) v) ‖y‖ := by
      have := ((ψ.smooth_at 1).differentiable (by simp) (‖y‖ • v)).hasFDerivAt.comp_hasDerivAt ‖y‖
        ((hasDerivAt_id ‖y‖).smul_const v)
      simpa [hrv, Function.comp_def] using this
    have e : fderiv ℝ (insideFun φ') (φ'.toFun 1 x) (φ'.toFun 1 x) =
        ‖y‖ * fderiv ℝ (insideFun φ) y (‖y‖⁻¹ • y + w y) := by
      rw [hφ', hin, fderiv_comp _ ((contDiff_insideFun φ).differentiable (by simp) _)
        ((ψ.smooth_at 1).differentiable (by simp) _), ContinuousLinearMap.comp_apply]
      rw [show ψ.invFun 1 (φ.toFun 1 x) = ‖y‖ • v from hrv.symm, map_smul, map_smul, hrv,
        ψ.right_inv, hd2.unique hd1, smul_eq_mul]
    rw [e, mul_left_comm o, mul_left_comm (sign down)]
    exact mul_pos hy0 (hcross x hx)
  · obtain ⟨hi, hw'⟩ := hknot t htD
    have hKc : ∀ s, (M.move φ).curve s = φ.toFun 1 (M.curve s) := fun s =>
      Knot.move_curve_apply M φ s
    obtain ⟨h1, h2⟩ := eventually_radial_of_follows (half_pos hl0) (hψn 1) hψ (M.move φ)
      (by rw [hKc]; exact hI _ htD) hi hw'
    simp only [hKc] at h1 h2
    simp only [hφ', hinv]
    refine ⟨h1, h2.mono ?_⟩
    rintro r ⟨s, hs'⟩
    rw [hKc] at hs'
    refine ⟨_, mem_range_self s, ?_⟩
    show ψ.invFun 1 (φ.toFun 1 (M.curve s)) = _
    rw [hs', ψ.left_inv]

end Canon.BridgeSphere
