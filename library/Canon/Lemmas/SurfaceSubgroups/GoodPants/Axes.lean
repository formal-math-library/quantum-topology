/-
Axes of the elements of a cocompact discrete subgroup of SL(2, ℂ).
-/
import Canon.Lemmas.Hyperbolic.FrameFlow.Periodisation
import Canon.Lemmas.SurfaceSubgroups.GoodPants.Volume
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.GroupTheory.Archimedean
import Mathlib.GroupTheory.OrderOfElement

/-!
# Axes in a cocompact discrete subgroup

For a discrete subgroup `Γ` of `SL(2, ℂ)` with compact quotient:

* `Hyperbolic.GoodPants.exists_isCompact_forall_mul_mem`: a compact set meets every left coset;
* `Hyperbolic.GoodPants.exists_finite_conj_classes`: bounded traces give finitely many classes;
* `Hyperbolic.GoodPants.exists_forall_le_abs_re`: translation lengths are bounded below;
* `Hyperbolic.GoodPants.exists_period`: the periods along an axis are `ℤ τ + ℤ 2πi`;
* `Hyperbolic.GoodPants.exists_eq_conj_axisShift`: the centraliser is the group of periods;
* `Hyperbolic.GoodPants.conj_ne_inv`: an element is no conjugate of its inverse;
* `Hyperbolic.GoodPants.finite_setOf_isFrame_foot`: finitely many pairs with a bounded foot.
-/

noncomputable section

open Complex Matrix MatrixGroups Set
open scoped Topology Pointwise

namespace Hyperbolic.GoodPants

variable {a b g : SL(2, ℂ)} {u : ℂ}

/-- The translations along the axis compose by adding the distances. -/
theorem axisShift_mul_axisShift (z w : ℂ) : axisShift z * axisShift w = axisShift (z + w) :=
  Subtype.ext (by simp [coe_axisShift, add_div, Complex.exp_add, mul_comm])

/-- The translation by `0` is the identity. -/
theorem axisShift_zero_eq_one : axisShift 0 = 1 :=
  Subtype.ext (by simp [coe_axisShift, one_fin_two])

/-- The inverse of a translation. -/
theorem axisShift_inv (z : ℂ) : (axisShift z)⁻¹ = axisShift (-z) :=
  (eq_inv_of_mul_eq_one_left (by
    rw [axisShift_mul_axisShift, neg_add_cancel, axisShift_zero_eq_one])).symm

/-- Translations along the axis depend continuously on the distance. -/
theorem continuous_axisShift : Continuous axisShift := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

/-- A translation is `±1` exactly when the distance is a multiple of a full turn. -/
theorem axisShift_eq_one_or_eq_neg_one_iff (z : ℂ) :
    (axisShift z = 1 ∨ axisShift z = -1) ↔ ∃ n : ℤ, z = n * (2 * Real.pi * I) := by
  rw [← exp_eq_one_iff]
  have hsq : exp z = exp (z / 2) * exp (z / 2) := by rw [← Complex.exp_add, add_halves]
  constructor
  · intro h
    rw [hsq]
    rcases h with h | h <;>
    · have h00 := congrArg (fun m : SL(2, ℂ) => m.1 0 0) h
      simp [coe_axisShift] at h00
      simp [h00]
  · intro h
    rcases mul_self_eq_one_iff.1 (hsq ▸ h) with e | e
    · exact Or.inl (Subtype.ext (by simp [coe_axisShift, one_fin_two, Complex.exp_neg, e]))
    · exact Or.inr (Subtype.ext (by simp [coe_axisShift, one_fin_two, Complex.exp_neg, e]))

/-- The two distances from `±2` of the trace of a translation give its translation length. -/
theorem norm_add_two_add_norm_sub_two (z : ℂ) :
    ‖exp (z / 2) + exp (-(z / 2)) + 2‖ + ‖exp (z / 2) + exp (-(z / 2)) - 2‖ =
      4 * Real.cosh (z.re / 2) := by
  have h1 : exp (z / 2) = exp (z / 4) ^ 2 := by rw [← Complex.exp_nat_mul]; ring_nf
  have h2 : exp (-(z / 2)) = exp (-(z / 4)) ^ 2 := by rw [← Complex.exp_nat_mul]; ring_nf
  have h3 : exp (z / 4) * exp (-(z / 4)) = 1 := by rw [← Complex.exp_add]; simp
  have hp : exp (z / 2) + exp (-(z / 2)) + 2 = (exp (z / 4) + exp (-(z / 4))) ^ 2 := by
    rw [h1, h2]; linear_combination -2 * h3
  have hm : exp (z / 2) + exp (-(z / 2)) - 2 = (exp (z / 4) - exp (-(z / 4))) ^ 2 := by
    rw [h1, h2]; linear_combination 2 * h3
  have hn : ‖exp (z / 4)‖ ^ 2 + ‖exp (-(z / 4))‖ ^ 2 = 2 * Real.cosh (z.re / 2) := by
    rw [Complex.norm_exp, Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.cosh_eq]
    simp
    ring_nf
  rw [hp, hm, norm_pow, norm_pow]
  have := parallelogram_law_with_norm ℝ (exp (z / 4)) (exp (-(z / 4)))
  linear_combination this + 2 * hn

/-- The negated trace of a conjugate of a translation. -/
theorem negTrace_conj_axisShift (g : SL(2, ℂ)) (z : ℂ) :
    negTrace (g * axisShift z * g⁻¹) = -(exp (z / 2) + exp (-(z / 2))) := by
  rw [negTrace_conj, negTrace]
  simp [coe_axisShift]

/-- A matrix diagonalised with the eigenvalues of its trace is minus a translation. -/
theorem eq_neg_conj_axisShift (hu : negTrace a ≠ 0)
    (hg : (g⁻¹ * a * g).1 = !![-eigen (negTrace a), 0; 0, -(eigen (negTrace a))⁻¹]) :
    a = -(g * axisShift (2 * halfLength (negTrace a)) * g⁻¹) := by
  have h : g⁻¹ * a * g = -axisShift (2 * halfLength (negTrace a)) := by
    refine Subtype.ext ?_
    rw [hg]
    simp [coe_axisShift, exp_halfLength hu, Complex.exp_neg]
  calc a = g * (g⁻¹ * a * g) * g⁻¹ := by group
    _ = _ := by rw [h, mul_neg, neg_mul]

/-- The eigenvalue and its inverse are bounded by the trace. -/
theorem norm_eigen_le (hu : u ≠ 0) : ‖eigen u‖ ≤ ‖u‖ + 1 ∧ ‖(eigen u)⁻¹‖ ≤ ‖u‖ + 1 := by
  have key : ∀ l : ℂ, l ≠ 0 → l + l⁻¹ = u → ‖l‖ ≤ ‖u‖ + 1 := by
    intro l hl h
    by_cases h1 : ‖l‖ ≤ 1
    · linarith [norm_nonneg u]
    · have h2 : ‖l⁻¹‖ ≤ 1 := by
        rw [norm_inv]
        exact inv_le_one_of_one_le₀ (le_of_not_ge h1)
      have h3 := norm_sub_le u l⁻¹
      rw [show u - l⁻¹ = l by linear_combination -h] at h3
      linarith
  refine ⟨key _ (eigen_ne_zero hu) (eigen_add_inv hu), key _ (inv_ne_zero (eigen_ne_zero hu)) ?_⟩
  rw [inv_inv, add_comm, eigen_add_inv hu]

/-- For a trace of size at least `3` the chosen eigenvalue is the large one. -/
theorem half_norm_le_norm_eigen (hu : 3 ≤ ‖u‖) : ‖u‖ / 2 ≤ ‖eigen u‖ := by
  have hs : (0 : ℝ) ≤ ((1 - 4 / u ^ 2).sqrt).re := by
    rw [Complex.sqrt, Complex.cpow_inv_two_re]
    exact Real.sqrt_nonneg _
  have h1 : (1 : ℝ) ≤ ‖1 + (1 - 4 / u ^ 2).sqrt‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp only [add_re, one_re]
    linarith
  rw [eigen, norm_div, norm_mul, RCLike.norm_ofNat]
  have : (0 : ℝ) ≤ ‖u‖ := norm_nonneg u
  nlinarith

variable (Γ : Subgroup SL(2, ℂ))

/-- A cocompact subgroup has a compact set that meets each of its left cosets. -/
theorem exists_isCompact_forall_mul_mem [CompactSpace (SL(2, ℂ) ⧸ Γ)] :
    ∃ K : Set SL(2, ℂ), IsCompact K ∧ ∀ h, ∃ γ ∈ Γ, γ * h ∈ K := by
  have := FrameFlow.locallyCompactSpace_G
  obtain ⟨K₀, hK₀, h1⟩ := exists_compact_mem_nhds (1 : SL(2, ℂ))
  have hcov : (univ : Set (SL(2, ℂ) ⧸ Γ)) ⊆
      ⋃ g : SL(2, ℂ), QuotientGroup.mk '' interior ((g * ·) '' K₀) := by
    rintro q -
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    refine mem_iUnion.2 ⟨g, mem_image_of_mem _ (mem_interior_iff_mem_nhds.2 ?_)⟩
    simpa using (Homeomorph.mulLeft g).isOpenMap.image_mem_nhds h1
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _
    (fun g => QuotientGroup.isOpenMap_coe _ isOpen_interior) hcov
  refine ⟨(⋃ g ∈ s, (g * ·) '' K₀)⁻¹,
    (s.isCompact_biUnion fun g _ => hK₀.image (continuous_const_mul g)).inv, fun h => ?_⟩
  obtain ⟨g, hgs, k, hk, hkh⟩ : ∃ g ∈ s, ∃ k ∈ interior ((g * ·) '' K₀),
      (k : SL(2, ℂ) ⧸ Γ) = ((h⁻¹ : SL(2, ℂ)) : SL(2, ℂ) ⧸ Γ) := by
    simpa using hs (mem_univ ((h⁻¹ : SL(2, ℂ)) : SL(2, ℂ) ⧸ Γ))
  refine ⟨k⁻¹ * h⁻¹, QuotientGroup.eq.1 hkh, ?_⟩
  rw [mem_inv, inv_mul_cancel_right, inv_inv]
  exact mem_iUnion₂.2 ⟨g, hgs, interior_subset hk⟩

/-- The periods of a frame: the distances by which the translation along its axis is in `Γ`. -/
def periods (g : SL(2, ℂ)) : AddSubgroup ℂ where
  carrier := {z | g * axisShift z * g⁻¹ ∈ Γ}
  zero_mem' := by simp [axisShift_zero_eq_one, Γ.one_mem]
  add_mem' {z w} hz hw := by
    have := Γ.mul_mem hz hw
    simpa [← axisShift_mul_axisShift, mul_assoc] using this
  neg_mem' {z} hz := by
    have := Γ.inv_mem hz
    simpa [_root_.mul_inv_rev, axisShift_inv, mul_assoc] using this

/-- Membership in the periods. -/
theorem mem_periods_iff {g : SL(2, ℂ)} {z : ℂ} :
    z ∈ periods Γ g ↔ g * axisShift z * g⁻¹ ∈ Γ :=
  Iff.rfl

variable {Γ}

/-- Powers of the conjugate of a translation. -/
theorem conj_axisShift_pow (g : SL(2, ℂ)) (z : ℂ) (n : ℕ) :
    (g * axisShift z * g⁻¹) ^ n = g * axisShift (n * z) * g⁻¹ := by
  induction n with
  | zero => simp [axisShift_zero_eq_one]
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ, add_one_mul, ← axisShift_mul_axisShift]
    group

/-- In a discrete subgroup without torsion other than `±1` a period without translation part is
a multiple of a full turn. -/
theorem exists_eq_two_pi_of_mem_periods [DiscreteTopology Γ]
    (htf : ∀ γ ∈ Γ, IsOfFinOrder γ → γ = 1 ∨ γ = -1) {z : ℂ} (hz : z ∈ periods Γ g)
    (hre : z.re = 0) : ∃ n : ℤ, z = n * (2 * Real.pi * I) := by
  rw [← axisShift_eq_one_or_eq_neg_one_iff]
  set C : Set SL(2, ℂ) := (fun θ : ℝ => g * axisShift (θ * I) * g⁻¹) '' Icc 0 (4 * Real.pi)
  have hC : IsCompact C := isCompact_Icc.image ((continuous_const.mul
    (continuous_axisShift.comp (by fun_prop))).mul continuous_const)
  have hper : (4 * Real.pi : ℝ) > 0 := by positivity
  have hfin : IsOfFinOrder (g * axisShift z * g⁻¹) := by
    rw [← finite_powers]
    refine ((FrameFlow.finite_setOf_mem Γ hC).image (↑·)).subset ?_
    rintro _ ⟨n, rfl⟩
    refine ⟨⟨_, Γ.pow_mem hz n⟩, ?_, rfl⟩
    refine ⟨toIcoMod hper 0 (n * z.im), ?_, ?_⟩
    · have := toIcoMod_mem_Ico hper 0 (n * z.im)
      exact ⟨this.1, by linarith [this.2]⟩
    · have e := self_sub_toIcoMod hper 0 ((n : ℝ) * z.im)
      set k := toIcoDiv hper 0 ((n : ℝ) * z.im)
      have hz' : z = (z.im : ℂ) * I := Complex.ext (by simp [hre]) (by simp)
      have hk : axisShift ((k : ℂ) * (4 * Real.pi * I)) = 1 := by
        have h1 : exp ((k : ℂ) * (4 * Real.pi * I) / 2) = 1 :=
          exp_eq_one_iff.2 ⟨k, by ring⟩
        exact Subtype.ext (by simp [coe_axisShift, one_fin_two, Complex.exp_neg, h1])
      have hn : (n : ℂ) * z =
          ((toIcoMod hper 0 ((n : ℝ) * z.im) : ℝ) : ℂ) * I + k * (4 * Real.pi * I) := by
        have e' : (n : ℂ) * z.im - ((toIcoMod hper 0 ((n : ℝ) * z.im) : ℝ) : ℂ) =
            k * (4 * Real.pi) := by
          rw [zsmul_eq_mul] at e
          exact_mod_cast e
        conv_lhs => rw [hz']
        linear_combination I * e'
      dsimp only
      rw [conj_axisShift_pow, hn, ← axisShift_mul_axisShift, hk, mul_one]
  rcases htf _ hz hfin with h | h
  · rw [mul_inv_eq_one] at h
    exact Or.inl (mul_left_cancel (h.trans (mul_one g).symm))
  · rw [mul_inv_eq_iff_eq_mul, neg_one_mul] at h
    exact Or.inr (mul_left_cancel (h.trans (mul_neg_one g).symm))

/-- The translation lengths in a cocompact discrete subgroup are bounded below. -/
theorem exists_forall_le_abs_re [DiscreteTopology Γ] [CompactSpace (SL(2, ℂ) ⧸ Γ)] :
    ∃ c > 0, ∀ g z, z ∈ periods Γ g → z.re ≠ 0 → c ≤ |z.re| := by
  obtain ⟨K, hK, hKΓ⟩ := exists_isCompact_forall_mul_mem Γ
  set D := axisShift '' (Icc (-1 : ℝ) 1 ×ℂ Icc 0 (4 * Real.pi))
  have hD : IsCompact D :=
    (isCompact_Icc.reProdIm isCompact_Icc).image continuous_axisShift
  have hfin := FrameFlow.finite_setOf_mem Γ (C := K * D * K⁻¹) ((hK.mul hD).mul hK.inv)
  let L : Γ → ℝ := fun γ => ‖-negTrace (γ : SL(2, ℂ)) + 2‖ + ‖-negTrace (γ : SL(2, ℂ)) - 2‖
  set S := L '' ({γ : Γ | (γ : SL(2, ℂ)) ∈ K * D * K⁻¹} ∩ {γ | 4 < L γ})
  have hS : S.Finite := (hfin.inter_of_left _).image L
  obtain ⟨m, hm4, hm⟩ : ∃ m > (4 : ℝ), ∀ x ∈ S, m ≤ x := by
    rcases S.eq_empty_or_nonempty with he | hne
    · exact ⟨5, by norm_num, by simp [he]⟩
    · obtain ⟨x, ⟨γ, ⟨-, hγ⟩, rfl⟩, hx⟩ := hS.exists_minimalFor id S hne
      exact ⟨L γ, hγ, fun y hy => (le_total (L γ) y).elim id fun h => hx hy h⟩
  obtain ⟨d, hd0, hd⟩ : ∃ d > 0, ∀ x : ℝ, |x| < d → 4 * Real.cosh (x / 2) < m := by
    have hc : Continuous fun x : ℝ => 4 * Real.cosh (x / 2) := by fun_prop
    obtain ⟨d, hd0, hd⟩ := Metric.eventually_nhds_iff.1
      ((hc.tendsto 0).eventually_lt_const (u := m) (by simpa using hm4))
    exact ⟨d, hd0, fun x hx => hd (by simpa using hx)⟩
  refine ⟨min 1 d, lt_min one_pos hd0, fun g z hz hne => ?_⟩
  by_contra hlt
  rw [not_le, lt_min_iff] at hlt
  obtain ⟨γ₀, hγ₀, hk⟩ := hKΓ g
  have hmem : γ₀ * g * axisShift z * (γ₀ * g)⁻¹ ∈ Γ := by
    have := Γ.mul_mem (Γ.mul_mem hγ₀ hz) (Γ.inv_mem hγ₀)
    simpa [mul_assoc, _root_.mul_inv_rev] using this
  have hper : (4 * Real.pi : ℝ) > 0 := by positivity
  have hDz : axisShift z ∈ D := by
    refine ⟨⟨z.re, toIcoMod hper 0 z.im⟩, ⟨abs_le.1 hlt.1.le, ?_⟩, ?_⟩
    · have := toIcoMod_mem_Ico hper 0 z.im
      exact ⟨this.1, by linarith [this.2]⟩
    · set k := toIcoDiv hper 0 z.im
      have e := self_sub_toIcoMod hper 0 z.im
      have hk : axisShift ((k : ℂ) * (4 * Real.pi * I)) = 1 := by
        have h1 : exp ((k : ℂ) * (4 * Real.pi * I) / 2) = 1 :=
          exp_eq_one_iff.2 ⟨k, by ring⟩
        exact Subtype.ext (by simp [coe_axisShift, one_fin_two, Complex.exp_neg, h1])
      have hz' : z = (⟨z.re, toIcoMod hper 0 z.im⟩ : ℂ) + k * (4 * Real.pi * I) := by
        refine Complex.ext (by simp) ?_
        simp only [add_im, mul_im, intCast_re, intCast_im, mul_re, ofReal_re, ofReal_im, I_re, I_im]
        rw [zsmul_eq_mul] at e
        norm_num
        linarith
      conv_rhs => rw [hz']
      rw [← axisShift_mul_axisShift, hk, mul_one]
  have hL : L ⟨_, hmem⟩ = 4 * Real.cosh (z.re / 2) := by
    simp only [L, negTrace_conj_axisShift, neg_neg]
    exact norm_add_two_add_norm_sub_two z
  have h4 : 4 < L ⟨_, hmem⟩ := by
    rw [hL]
    linarith [Real.one_lt_cosh.2 (show z.re / 2 ≠ 0 by simpa using hne)]
  have := hm _ ⟨⟨_, hmem⟩, ⟨mul_mem_mul (mul_mem_mul hk hDz) (inv_mem_inv.2 hk), h4⟩, rfl⟩
  rw [hL] at this
  linarith [hd z.re hlt.2]

/-- The periods of a frame with a translation among them: the integral combinations of a period
`τ` of least positive translation length and of the full turn. -/
theorem exists_periods_eq [DiscreteTopology Γ] (hneg : -1 ∈ Γ)
    (htf : ∀ γ ∈ Γ, IsOfFinOrder γ → γ = 1 ∨ γ = -1) {c : ℝ} (hc : 0 < c)
    (hcle : ∀ g z, z ∈ periods Γ g → z.re ≠ 0 → c ≤ |z.re|) {z₀ : ℂ}
    (hz₀ : z₀ ∈ periods Γ g) (hre₀ : 0 < z₀.re) :
    ∃ τ : ℂ, c ≤ τ.re ∧ τ.re ≤ z₀.re ∧
      ∀ z, z ∈ periods Γ g ↔ ∃ m n : ℤ, z = m * τ + n * (2 * Real.pi * I) := by
  set H := (periods Γ g).map Complex.reAddGroupHom
  have hH : ∀ x, x ∈ H ↔ ∃ z ∈ periods Γ g, z.re = x := fun x => Iff.rfl
  have hdisj : Disjoint (H : Set ℝ) (Ioo 0 c) := disjoint_left.2 fun x hx hx' => by
    obtain ⟨z, hz, rfl⟩ := (hH x).1 hx
    have := hcle g z hz (ne_of_gt hx'.1)
    rw [abs_of_pos hx'.1] at this
    linarith [hx'.2]
  have hne : H ≠ ⊥ := fun h => hre₀.ne' (by
    simpa [h] using (hH z₀.re).2 ⟨z₀, hz₀, rfl⟩)
  obtain ⟨t, ht⟩ := AddSubgroup.exists_isLeast_pos hne hc hdisj
  obtain ⟨τ, hτ, rfl⟩ := (hH t).1 ht.1.1
  have hturn : (2 * Real.pi * I : ℂ) ∈ periods Γ g := by
    rcases (axisShift_eq_one_or_eq_neg_one_iff (2 * Real.pi * I)).2 ⟨1, by simp⟩ with h | h
    · simp [mem_periods_iff, h, Γ.one_mem]
    · simp [mem_periods_iff, h, hneg]
  refine ⟨τ, ?_, ht.2 ⟨(hH _).2 ⟨z₀, hz₀, rfl⟩, hre₀⟩, fun z => ⟨fun hz => ?_, ?_⟩⟩
  · exact (hcle g τ hτ ht.1.2.ne').trans_eq (abs_of_pos ht.1.2)
  · have hmem : z.re ∈ AddSubgroup.closure {τ.re} :=
      AddSubgroup.cyclic_of_min ht ▸ (hH _).2 ⟨z, hz, rfl⟩
    obtain ⟨m, hm⟩ := AddSubgroup.mem_closure_singleton.1 hmem
    obtain ⟨n, hn⟩ := exists_eq_two_pi_of_mem_periods htf (z := z - m • τ)
      ((periods Γ g).sub_mem hz ((periods Γ g).zsmul_mem hτ m))
      (by rw [sub_re, ← hm]; simp)
    exact ⟨m, n, by rw [← hn]; simp [zsmul_eq_mul]⟩
  · rintro ⟨m, n, rfl⟩
    rw [← zsmul_eq_mul, ← zsmul_eq_mul]
    exact (periods Γ g).add_mem ((periods Γ g).zsmul_mem hτ m)
      ((periods Γ g).zsmul_mem hturn n)

/-- The periods of the axis of an element whose trace is near `-e^R`: a lattice, with twice the
half length among them. -/
theorem exists_period [DiscreteTopology Γ] (hneg : -1 ∈ Γ)
    (htf : ∀ γ ∈ Γ, IsOfFinOrder γ → γ = 1 ∨ γ = -1) {c : ℝ} (hc : 0 < c)
    (hcle : ∀ g z, z ∈ periods Γ g → z.re ≠ 0 → c ≤ |z.re|) {R : ℝ} (hR : 3 ≤ R)
    (hu : ‖negTrace a / (Real.exp R : ℂ) - 1‖ ≤ 1 / 4) (ha : a ∈ Γ)
    (hg : (g⁻¹ * a * g).1 = !![-eigen (negTrace a), 0; 0, -(eigen (negTrace a))⁻¹]) :
    ∃ τ : ℂ, c ≤ τ.re ∧ τ.re ≤ 2 * R + 2 ∧ 2 * halfLength (negTrace a) ∈ periods Γ g ∧
      ∀ z, z ∈ periods Γ g ↔ ∃ m n : ℤ, z = m * τ + n * (2 * Real.pi * I) := by
  have he : (4 : ℝ) ≤ Real.exp R := by linarith [Real.add_one_le_exp R]
  have hexp : ‖(Real.exp R : ℂ)‖ = Real.exp R := by
    rw [norm_real, Real.norm_of_nonneg (Real.exp_pos R).le]
  have hsub : ‖negTrace a - Real.exp R‖ ≤ Real.exp R / 4 := by
    have hne : (Real.exp R : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos R).ne'
    rw [show negTrace a - Real.exp R = (negTrace a / (Real.exp R : ℂ) - 1) * Real.exp R by
      field_simp, norm_mul, hexp]
    nlinarith [Real.exp_pos R]
  have hlow : 3 * Real.exp R / 4 ≤ ‖negTrace a‖ := by
    have := norm_sub_norm_le (Real.exp R : ℂ) (Real.exp R - negTrace a)
    rw [norm_sub_rev (Real.exp R : ℂ) (negTrace a), sub_sub_cancel, hexp] at this
    linarith
  have hupp : ‖negTrace a‖ ≤ 5 * Real.exp R / 4 := by
    have := norm_le_norm_add_norm_sub (Real.exp R : ℂ) (negTrace a)
    rw [hexp, norm_sub_rev] at this
    linarith
  have hne : negTrace a ≠ 0 := norm_pos_iff.1 (by linarith)
  have hmem : 2 * halfLength (negTrace a) ∈ periods Γ g := by
    have h := eq_neg_conj_axisShift hne hg
    rw [mem_periods_iff, ← neg_neg (g * axisShift _ * g⁻¹), ← h, ← neg_one_mul]
    exact Γ.mul_mem hneg ha
  have hlog : (2 * halfLength (negTrace a)).re = 2 * Real.log ‖eigen (negTrace a)‖ := by
    simp [halfLength, log_re]
  have hbig := half_norm_le_norm_eigen (u := negTrace a) (by linarith)
  have hpos : 0 < Real.log ‖eigen (negTrace a)‖ := Real.log_pos (by linarith)
  have hle : Real.log ‖eigen (negTrace a)‖ ≤ R + 1 := by
    rw [Real.log_le_iff_le_exp (by linarith), Real.exp_add]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    nlinarith [(norm_eigen_le hne).1, Real.exp_pos R]
  obtain ⟨τ, h1, h2, h3⟩ := exists_periods_eq hneg htf hc hcle hmem (by rw [hlog]; linarith)
  exact ⟨τ, h1, by rw [hlog] at h2; linarith, hmem, h3⟩

/-- The elements of `Γ` commuting with an element are the translations by its periods. -/
theorem exists_eq_conj_axisShift (hu : negTrace a ≠ 0) (hu' : negTrace a ^ 2 ≠ 4)
    (hg : (g⁻¹ * a * g).1 = !![-eigen (negTrace a), 0; 0, -(eigen (negTrace a))⁻¹])
    {γ : SL(2, ℂ)} (hγ : γ ∈ Γ) (hcomm : γ * a = a * γ) :
    ∃ z ∈ periods Γ g, γ = g * axisShift z * g⁻¹ := by
  have hxy : -eigen (negTrace a) ≠ -(eigen (negTrace a))⁻¹ := fun e =>
    eigen_sub_inv_ne_zero hu hu' (by linear_combination -e)
  obtain ⟨z, hz⟩ := eq_axisShift_of_commute hxy (k := g⁻¹ * γ * g) (by
    rw [← hg, ← SpecialLinearGroup.coe_mul, ← SpecialLinearGroup.coe_mul]
    refine congrArg Subtype.val ?_
    calc g⁻¹ * γ * g * (g⁻¹ * a * g) = g⁻¹ * (γ * a) * g := by group
      _ = g⁻¹ * (a * γ) * g := by rw [hcomm]
      _ = _ := by group)
  have hγ' : γ = g * axisShift z * g⁻¹ := by rw [← hz]; group
  exact ⟨z, (mem_periods_iff Γ).2 (hγ' ▸ hγ), hγ'⟩

/-- An element whose trace is not `0` or `±2` is not conjugate in `Γ` to its inverse. -/
theorem conj_ne_inv (htf : ∀ γ ∈ Γ, IsOfFinOrder γ → γ = 1 ∨ γ = -1) (hu : negTrace a ≠ 0)
    (hu' : negTrace a ^ 2 ≠ 4) {γ : SL(2, ℂ)} (hγ : γ ∈ Γ) : γ * a * γ⁻¹ ≠ a⁻¹ := by
  intro h
  obtain ⟨g, hg⟩ := exists_conj_diag hu hu'
  set l := eigen (negTrace a)
  have hl : -l ≠ -l⁻¹ := fun e => eigen_sub_inv_ne_zero hu hu' (by linear_combination -e)
  set k := g⁻¹ * γ * g with hk
  have he : k * (g⁻¹ * a * g) = (g⁻¹ * a * g)⁻¹ * k := by
    calc k * (g⁻¹ * a * g) = g⁻¹ * (γ * a * γ⁻¹) * γ * g := by rw [hk]; group
      _ = g⁻¹ * a⁻¹ * γ * g := by rw [h]
      _ = _ := by rw [hk]; group
  have he' := congrArg Subtype.val he
  rw [SpecialLinearGroup.coe_mul k, SpecialLinearGroup.coe_mul (g⁻¹ * a * g)⁻¹,
    SpecialLinearGroup.coe_inv (g⁻¹ * a * g), hg, adjugate_fin_two_of] at he'
  have h00 := congrFun (congrFun he' 0) 0
  have h11 := congrFun (congrFun he' 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h11
  have e00 : k.1 0 0 = 0 := by
    have : k.1 0 0 * (l⁻¹ - l) = 0 := by linear_combination -h00
    exact (mul_eq_zero.1 this).resolve_right fun e => hl (by linear_combination e)
  have e11 : k.1 1 1 = 0 := by
    have : k.1 1 1 * (l - l⁻¹) = 0 := by linear_combination -h11
    exact (mul_eq_zero.1 this).resolve_right fun e => hl (by linear_combination -e)
  have hd : k.1 0 0 * k.1 1 1 - k.1 0 1 * k.1 1 0 = 1 := by rw [← det_fin_two, k.2]
  rw [e00, zero_mul, zero_sub] at hd
  have hk2 : k * k = -1 := Subtype.ext (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, e00, e11] <;>
      linear_combination -hd)
  have hγ2 : γ * γ = -1 := by
    have : γ * γ = g * (k * k) * g⁻¹ := by rw [hk]; group
    rw [this, hk2, mul_neg, mul_one, neg_mul, mul_inv_cancel]
  have hfin : IsOfFinOrder γ := isOfFinOrder_iff_pow_eq_one.2
    ⟨4, by norm_num, by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq, sq, hγ2, neg_mul_neg,
      mul_one]⟩
  rcases htf γ hγ hfin with rfl | rfl
  · have := congrArg (fun m : SL(2, ℂ) => m.1 0 0) hγ2
    simp at this
    norm_num at this
  · have := congrArg (fun m : SL(2, ℂ) => m.1 0 0) hγ2
    simp at this
    norm_num at this

/-- Bounded traces give finitely many conjugacy classes. -/
theorem exists_finite_conj_classes [DiscreteTopology Γ] [CompactSpace (SL(2, ℂ) ⧸ Γ)] (M : ℝ) :
    ∃ F : Set SL(2, ℂ), F.Finite ∧ F ⊆ Γ ∧ ∀ a ∈ Γ, negTrace a ≠ 0 → negTrace a ^ 2 ≠ 4 →
      ‖negTrace a‖ ≤ M → ∃ γ ∈ Γ, γ * a * γ⁻¹ ∈ F := by
  obtain ⟨K, hK, hKΓ⟩ := exists_isCompact_forall_mul_mem Γ
  set D := boundedMatrices (M + 1)
  have hfin := FrameFlow.finite_setOf_mem Γ (C := K * D * K⁻¹)
    ((hK.mul (isCompact_boundedMatrices _)).mul hK.inv)
  refine ⟨((↑) : Γ → SL(2, ℂ)) '' {γ : Γ | (γ : SL(2, ℂ)) ∈ K * D * K⁻¹}, hfin.image _, ?_, ?_⟩
  · rintro _ ⟨γ, -, rfl⟩
    exact γ.2
  · intro a ha h0 h4 hM
    obtain ⟨g, hg⟩ := exists_conj_diag h0 h4
    obtain ⟨γ, hγ, hk⟩ := hKΓ g
    refine ⟨γ, hγ, ⟨_, Γ.mul_mem (Γ.mul_mem hγ ha) (Γ.inv_mem hγ)⟩, ?_, rfl⟩
    have hD : g⁻¹ * a * g ∈ D := by
      intro i j
      rw [hg]
      have h := norm_eigen_le h0
      have hM0 : 0 ≤ M + 1 := by linarith [norm_nonneg (negTrace a)]
      fin_cases i <;> fin_cases j <;> simp [hM0, -norm_inv] <;> linarith [h.1, h.2]
    change γ * a * γ⁻¹ ∈ K * D * K⁻¹
    rw [show γ * a * γ⁻¹ = γ * g * (g⁻¹ * a * g) * (γ * g)⁻¹ by group]
    exact mul_mem_mul (mul_mem_mul hk hD) (inv_mem_inv.2 hk)

/-- For a fixed first cuff, finitely many second cuffs have bounded traces and off-diagonal
entries of bounded ratio. -/
theorem finite_setOf_bounded_pair [DiscreteTopology Γ] (hu : negTrace a ≠ 0)
    (hu' : negTrace a ^ 2 ≠ 4)
    (hg : (g⁻¹ * a * g).1 = !![-eigen (negTrace a), 0; 0, -(eigen (negTrace a))⁻¹]) (M : ℝ) :
    {b : SL(2, ℂ) | b ∈ Γ ∧ ‖negTrace b‖ ≤ M ∧ ‖negTrace (a * b)‖ ≤ M ∧
      ‖(g⁻¹ * b * g).1 0 1‖ ≤ M * ‖(g⁻¹ * b * g).1 1 0‖ ∧
      ‖(g⁻¹ * b * g).1 1 0‖ ≤ M * ‖(g⁻¹ * b * g).1 0 1‖}.Finite := by
  set l := eigen (negTrace a)
  have hd := norm_pos_iff.2 (eigen_sub_inv_ne_zero hu hu')
  set E := (1 + ‖l‖ + ‖l⁻¹‖) * (|M| + 1) / ‖l - l⁻¹‖ + 1
  set B := E + Real.sqrt (|M| * (E * E + 1))
  set D := boundedMatrices B
  have hC : IsCompact ((fun x => g * x * g⁻¹) '' D) :=
    (isCompact_boundedMatrices B).image (by fun_prop)
  refine ((FrameFlow.finite_setOf_mem Γ hC).image (↑·)).subset ?_
  rintro b ⟨hb, h1, h2, h3, h4⟩
  refine ⟨⟨b, hb⟩, ⟨g⁻¹ * b * g, ?_, by group⟩, rfl⟩
  set X := g⁻¹ * b * g with hX
  have t2 : -(X.1 0 0 + X.1 1 1) = negTrace b := negTrace_conj' g b
  have t3 : negTrace (g⁻¹ * a * g * X) = negTrace (a * b) := by
    rw [show g⁻¹ * a * g * X = g⁻¹ * (a * b) * g by rw [hX]; group, negTrace_conj']
  rw [negTrace, SpecialLinearGroup.coe_mul (g⁻¹ * a * g) X, hg] at t3
  simp [Matrix.mul_apply, Fin.sum_univ_two] at t3
  have d00 : X.1 0 0 * (l - l⁻¹) = negTrace (a * b) + l⁻¹ * negTrace b := by
    linear_combination t3 + l⁻¹ * t2
  have d11 : X.1 1 1 * (l - l⁻¹) = -(negTrace (a * b) + l * negTrace b) := by
    linear_combination -t3 - l * t2
  have hdiag : ∀ (x y : ℂ) (r : ℝ), ‖r‖ ≤ ‖l‖ + ‖l⁻¹‖ → x * (l - l⁻¹) = y →
      ‖y‖ ≤ |M| + r * |M| → ‖x‖ ≤ E - 1 := by
    intro x y r hr e hy
    rw [show E - 1 = (1 + ‖l‖ + ‖l⁻¹‖) * (|M| + 1) / ‖l - l⁻¹‖ by simp [E], le_div_iff₀ hd,
      ← norm_mul, e]
    have := le_abs_self r
    rw [Real.norm_eq_abs] at hr
    nlinarith [abs_nonneg M, norm_nonneg l, norm_nonneg l⁻¹]
  have hM1 : ‖negTrace b‖ ≤ |M| := h1.trans (le_abs_self M)
  have hM2 : ‖negTrace (a * b)‖ ≤ |M| := h2.trans (le_abs_self M)
  have b00 : ‖X.1 0 0‖ ≤ E - 1 := hdiag _ _ ‖l⁻¹‖ (by simp) d00 ((norm_add_le _ _).trans
    (by rw [norm_mul]; nlinarith [norm_nonneg l⁻¹]))
  have b11 : ‖X.1 1 1‖ ≤ E - 1 := hdiag _ _ ‖l‖ (by simp) d11 (by
    rw [norm_neg]
    exact (norm_add_le _ _).trans (by rw [norm_mul]; nlinarith [norm_nonneg l]))
  have hE : 0 ≤ E - 1 := (norm_nonneg _).trans b00
  have hdet : X.1 0 1 * X.1 1 0 = X.1 0 0 * X.1 1 1 - 1 := by
    have := X.2
    rw [det_fin_two] at this
    linear_combination -this
  have hprod : ‖X.1 0 1‖ * ‖X.1 1 0‖ ≤ E * E + 1 := by
    rw [← norm_mul, hdet]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_one]
    nlinarith [norm_nonneg (X.1 0 0), norm_nonneg (X.1 1 1)]
  have hoff : ∀ x y : ℂ, ‖x‖ ≤ M * ‖y‖ → ‖x‖ * ‖y‖ ≤ E * E + 1 → ‖x‖ ≤ B := by
    intro x y hx hxy
    have h5 : ‖x‖ ≤ |M| * ‖y‖ := hx.trans (by gcongr; exact le_abs_self M)
    have h6 : ‖x‖ ^ 2 ≤ |M| * (E * E + 1) := by
      nlinarith [norm_nonneg x, norm_nonneg y, abs_nonneg M]
    exact (Real.le_sqrt_of_sq_le h6).trans (le_add_of_nonneg_left (by linarith))
  have hB : E ≤ B := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  intro i j
  fin_cases i <;> fin_cases j
  · exact b00.trans (by linarith)
  · exact hoff _ _ h3 hprod
  · exact hoff _ _ h4 (by rw [mul_comm]; exact hprod)
  · exact b11.trans (by linarith)

/-- For a fixed first cuff, finitely many second cuffs have bounded traces and a foot in a bounded
window along the axis. -/
theorem finite_setOf_isFrame_foot [DiscreteTopology Γ] (hu : negTrace a ≠ 0)
    (hu' : negTrace a ^ 2 ≠ 4)
    (hg : (g⁻¹ * a * g).1 = !![-eigen (negTrace a), 0; 0, -(eigen (negTrace a))⁻¹]) (M W : ℝ) :
    {b : SL(2, ℂ) | b ∈ Γ ∧ ‖negTrace b‖ ≤ M ∧ ‖negTrace (a * b)‖ ≤ M ∧
      ∃ z : ℂ, |z.re| ≤ W ∧ IsFrame a b (g * axisShift z)}.Finite := by
  refine (finite_setOf_bounded_pair (Γ := Γ) hu hu' hg (max M (Real.exp (2 * W)))).subset ?_
  rintro b ⟨hb, h1, h2, z, hz, hh⟩
  have hconj : (g * axisShift z)⁻¹ * b * (g * axisShift z) =
      (axisShift z)⁻¹ * (g⁻¹ * b * g) * axisShift z := by group
  have hu1 := hh.upper
  have hl1 := hh.lower
  generalize hX : g⁻¹ * b * g = X at hconj ⊢
  rw [hconj, axisShift_conj] at hu1 hl1
  simp at hu1 hl1
  set q := offDiag (negTrace a) (negTrace b) (negTrace (a * b))
  have e01 : ‖X.1 0 1‖ = Real.exp z.re * ‖q‖ := by
    rw [← hu1, norm_mul, Complex.norm_exp, neg_re, Real.exp_neg,
      mul_inv_cancel_left₀ (Real.exp_pos _).ne']
  have e10 : ‖X.1 1 0‖ = Real.exp (-z.re) * ‖q‖ := by
    rw [← norm_neg q, ← hl1, norm_mul, Complex.norm_exp, Real.exp_neg,
      inv_mul_cancel_left₀ (Real.exp_pos _).ne']
  refine ⟨hb, h1.trans (le_max_left _ _), h2.trans (le_max_left _ _), ?_, ?_⟩ <;>
  · rw [hX, e01, e10]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    rw [← mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith [abs_le.1 hz]))
      (norm_nonneg _)

end Hyperbolic.GoodPants
