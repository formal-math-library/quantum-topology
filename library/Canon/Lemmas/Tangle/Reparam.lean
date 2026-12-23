/-
Changes of parametrisation of tangles: increasing diffeomorphisms of the line and their extension
from a closed interval, a constructor for tangles out of component maps that agree, on the
parameter intervals, with a reparametrisation of a given tangle, and the fact that
`TangleB.IsReparam` is an equivalence relation.
-/
import Canon.Tangle.Reparam
import Canon.Lemmas.Tangle.Ext
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

open Set Filter
open scoped ContDiff Topology

namespace TangleB

variable {a c : ℕ}

/-! ### Increasing diffeomorphisms of the line -/

/-- An increasing diffeomorphism of the line is smooth. -/
theorem IsIncrDiffeo.contDiff {φ : ℝ → ℝ} (h : IsIncrDiffeo φ) : ContDiff ℝ ∞ φ :=
  h.1

/-- An increasing diffeomorphism of the line has positive derivative. -/
theorem IsIncrDiffeo.deriv_pos {φ : ℝ → ℝ} (h : IsIncrDiffeo φ) (t : ℝ) : 0 < deriv φ t :=
  h.2.1 t

/-- An increasing diffeomorphism of the line is onto. -/
theorem IsIncrDiffeo.surjective {φ : ℝ → ℝ} (h : IsIncrDiffeo φ) : Function.Surjective φ :=
  h.2.2

/-- An increasing diffeomorphism of the line is strictly increasing. -/
theorem IsIncrDiffeo.strictMono {φ : ℝ → ℝ} (h : IsIncrDiffeo φ) : StrictMono φ :=
  strictMono_of_deriv_pos h.deriv_pos

/-- An increasing diffeomorphism of the line is differentiable at every point. -/
theorem IsIncrDiffeo.hasDerivAt {φ : ℝ → ℝ} (h : IsIncrDiffeo φ) (t : ℝ) :
    HasDerivAt φ (deriv φ t) t :=
  ((h.contDiff.differentiable (by simp)) t).hasDerivAt

/-- The identity is an increasing diffeomorphism of the line. -/
theorem isIncrDiffeo_id : IsIncrDiffeo fun t : ℝ => t :=
  ⟨contDiff_id, fun t => by simp, fun t => ⟨t, rfl⟩⟩

/-- Increasing diffeomorphisms of the line compose. -/
theorem IsIncrDiffeo.comp {φ ψ : ℝ → ℝ} (hφ : IsIncrDiffeo φ) (hψ : IsIncrDiffeo ψ) :
    IsIncrDiffeo fun t => φ (ψ t) := by
  refine ⟨hφ.contDiff.comp hψ.contDiff, fun t => ?_, fun y => ?_⟩
  · have hcomp : HasDerivAt (fun t => φ (ψ t)) (deriv φ (ψ t) * deriv ψ t) t :=
      (hφ.hasDerivAt (ψ t)).comp t (hψ.hasDerivAt t)
    rw [hcomp.deriv]
    exact mul_pos (hφ.deriv_pos _) (hψ.deriv_pos t)
  · obtain ⟨x, rfl⟩ := hφ.surjective y
    obtain ⟨t, rfl⟩ := hψ.surjective x
    exact ⟨t, rfl⟩

/-- The inverse of an increasing diffeomorphism of the line is a left inverse. -/
theorem IsIncrDiffeo.invFun_apply {φ : ℝ → ℝ} (h : IsIncrDiffeo φ) (t : ℝ) :
    Function.invFun φ (φ t) = t :=
  MonotoneInterpolation.invFun_apply h.deriv_pos t

/-- The inverse of an increasing diffeomorphism of the line is a right inverse. -/
theorem IsIncrDiffeo.apply_invFun {φ : ℝ → ℝ} (h : IsIncrDiffeo φ) (t : ℝ) :
    φ (Function.invFun φ t) = t :=
  MonotoneInterpolation.apply_invFun (h.surjective t)

/-- The inverse of an increasing diffeomorphism of the line is one. -/
theorem IsIncrDiffeo.invFun {φ : ℝ → ℝ} (h : IsIncrDiffeo φ) :
    IsIncrDiffeo (Function.invFun φ) :=
  ⟨contDiff_iff_contDiffAt.2 fun s =>
      MonotoneInterpolation.contDiffAt_invFun h.contDiff h.deriv_pos (h.surjective s),
    fun s => MonotoneInterpolation.deriv_invFun_pos h.contDiff h.deriv_pos (h.surjective s),
    fun t => ⟨φ t, h.invFun_apply t⟩⟩

/-- An increasing diffeomorphism of the line fixing `0` and `1` maps `[0, 1]` into itself. -/
theorem IsIncrDiffeo.mem_Icc {φ : ℝ → ℝ} (h : IsIncrDiffeo φ) (h0 : φ 0 = 0) (h1 : φ 1 = 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : φ t ∈ Icc (0 : ℝ) 1 := by
  constructor
  · rw [← h0]
    exact h.strictMono.monotone ht.1
  · rw [← h1]
    exact h.strictMono.monotone ht.2

/-- An increasing diffeomorphism of the line fixing `0` and `1` maps `(0, 1)` into itself. -/
theorem IsIncrDiffeo.mem_Ioo {φ : ℝ → ℝ} (h : IsIncrDiffeo φ) (h0 : φ 0 = 0) (h1 : φ 1 = 1)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : φ t ∈ Ioo (0 : ℝ) 1 := by
  constructor
  · rw [← h0]
    exact h.strictMono ht.1
  · rw [← h1]
    exact h.strictMono ht.2

/-- The inverse of an increasing diffeomorphism commuting with `t ↦ t + 1` commutes with it. -/
theorem IsIncrDiffeo.invFun_add_one {ψ : ℝ → ℝ} (h : IsIncrDiffeo ψ)
    (h1 : ∀ t, ψ (t + 1) = ψ t + 1) (t : ℝ) :
    Function.invFun ψ (t + 1) = Function.invFun ψ t + 1 := by
  have e : ψ (Function.invFun ψ t + 1) = t + 1 := by rw [h1, h.apply_invFun]
  rw [← e, h.invFun_apply]

/-- An increasing diffeomorphism of the line that commutes with `t ↦ t + 1` cannot move two
points of `[0, 1)` an integer apart unless they coincide. -/
theorem IsIncrDiffeo.eq_of_sub_eq_int {ψ : ℝ → ℝ} (h : IsIncrDiffeo ψ)
    (h1 : ∀ t, ψ (t + 1) = ψ t + 1) {t t' : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (ht' : t' ∈ Ico (0 : ℝ) 1) {n : ℤ} (hn : ψ t - ψ t' = n) : t = t' := by
  have hm : StrictMono ψ := h.strictMono
  rcases lt_trichotomy t t' with hlt | heq | hgt
  · exfalso
    have h2 : ψ t < ψ t' := hm hlt
    have h3 : ψ t' < ψ t + 1 := by
      rw [← h1]
      exact hm (by linarith [ht.1, ht'.2])
    have h4 : (n : ℝ) < 0 := by linarith
    have h5 : (-1 : ℝ) < n := by linarith
    have h6 : n < 0 := by exact_mod_cast h4
    have h7 : -1 < n := by exact_mod_cast h5
    omega
  · exact heq
  · exfalso
    have h2 : ψ t' < ψ t := hm hgt
    have h3 : ψ t < ψ t' + 1 := by
      rw [← h1]
      exact hm (by linarith [ht'.1, ht.2])
    have h4 : (0 : ℝ) < n := by linarith
    have h5 : (n : ℝ) < 1 := by linarith
    have h6 : 0 < n := by exact_mod_cast h4
    have h7 : n < 1 := by exact_mod_cast h5
    exact h6.not_ge (Int.le_of_lt_add_one (lt_add_of_nonneg_of_lt (by norm_num) h7))

/-- A function that is smooth with positive derivative on a neighbourhood of a closed interval
agrees on that interval with an increasing diffeomorphism of the line: a rescaling map given on a
box only is the restriction of one defined on the whole line. -/
theorem IsIncrDiffeo.exists_extension {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hIU : Icc a b ⊆ U) (hf : ContDiffOn ℝ ∞ f U)
    (hd : ∀ t ∈ Icc a b, 0 < deriv f t) :
    ∃ g : ℝ → ℝ, IsIncrDiffeo g ∧ EqOn g f (Icc a b) := by
  have hf' : ContDiffOn ℝ ∞ (deriv f) U := hf.deriv_of_isOpen hU le_rfl
  have hV : IsOpen (U ∩ deriv f ⁻¹' Ioi 0) := hf'.continuousOn.isOpen_inter_preimage hU isOpen_Ioi
  have haV : a ∈ U ∩ deriv f ⁻¹' Ioi 0 := ⟨hIU (left_mem_Icc.2 hab), hd a (left_mem_Icc.2 hab)⟩
  have hbV : b ∈ U ∩ deriv f ⁻¹' Ioi 0 := ⟨hIU (right_mem_Icc.2 hab), hd b (right_mem_Icc.2 hab)⟩
  obtain ⟨ε₁, hε₁, h1⟩ := Metric.isOpen_iff.1 hV a haV
  obtain ⟨ε₂, hε₂, h2⟩ := Metric.isOpen_iff.1 hV b hbV
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < ε₁ ∧ δ < ε₂ :=
    ⟨min ε₁ ε₂ / 2, by positivity, by linarith [min_le_left ε₁ ε₂, lt_min hε₁ hε₂],
      by linarith [min_le_right ε₁ ε₂, lt_min hε₁ hε₂]⟩
  have hK : Icc (a - δ) (b + δ) ⊆ U ∩ deriv f ⁻¹' Ioi 0 := by
    intro t ht
    rcases lt_or_ge t a with hta | hta
    · exact h1 (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1])
    rcases le_or_gt t b with htb | htb
    · exact ⟨hIU ⟨hta, htb⟩, hd t ⟨hta, htb⟩⟩
    · exact h2 (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.2])
  -- a smooth cut-off, equal to `1` on `[a, b]` and to `0` outside `[a - δ, b + δ]`
  set χ : ℝ → ℝ := fun t =>
    MonotoneInterpolation.switch (a - δ) a t * (1 - MonotoneInterpolation.switch b (b + δ) t)
    with hχ
  have hχs : ContDiff ℝ ∞ χ :=
    (MonotoneInterpolation.contDiff_switch _ _).mul
      (contDiff_const.sub (MonotoneInterpolation.contDiff_switch _ _))
  have hχ0 : ∀ t, 0 ≤ χ t := fun t =>
    mul_nonneg (MonotoneInterpolation.switch_nonneg _ _ _)
      (sub_nonneg.2 (MonotoneInterpolation.switch_le_one _ _ _))
  have hχ1 : ∀ t, χ t ≤ 1 := fun t =>
    mul_le_one₀ (MonotoneInterpolation.switch_le_one _ _ _)
      (sub_nonneg.2 (MonotoneInterpolation.switch_le_one _ _ _))
      (sub_le_self _ (MonotoneInterpolation.switch_nonneg _ _ _))
  have hχin : ∀ t ∈ Icc a b, χ t = 1 := by
    intro t ht
    simp only [hχ]
    rw [MonotoneInterpolation.switch_of_ge (by linarith) ht.1,
      MonotoneInterpolation.switch_of_le (by linarith) ht.2]
    ring
  have hχout : ∀ t, t ∉ Icc (a - δ) (b + δ) → χ t = 0 := by
    intro t ht
    simp only [hχ]
    rcases lt_or_ge t (a - δ) with h | h
    · rw [MonotoneInterpolation.switch_of_le (by linarith) h.le, zero_mul]
    · have h' : b + δ ≤ t := by
        by_contra hcon
        exact ht ⟨h, (not_le.1 hcon).le⟩
      rw [MonotoneInterpolation.switch_of_ge (by linarith) h', sub_self, mul_zero]
  -- the derivative of the extension
  set ψ : ℝ → ℝ := fun t => χ t * deriv f t + (1 - χ t) with hψ
  have hψs : ContDiff ℝ ∞ ψ := by
    refine ContDiff.add ?_ (contDiff_const.sub hχs)
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Icc (a - δ) (b + δ)
    · exact hχs.contDiffAt.mul (hf'.contDiffAt (hU.mem_nhds (hK hx).1))
    · have hev : (fun t => χ t * deriv f t) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with t ht
        rw [hχout t ht, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hψc : Continuous ψ := hψs.continuous
  have hψpos : ∀ t, 0 < ψ t := by
    intro t
    by_cases ht : t ∈ Icc (a - δ) (b + δ)
    · have hdt : 0 < deriv f t := (hK ht).2
      simp only [hψ]
      rcases le_or_gt (χ t) (1 / 2) with hle | hgt
      · have := mul_nonneg (hχ0 t) hdt.le
        linarith
      · have := mul_pos (by linarith : 0 < χ t) hdt
        linarith [hχ1 t]
    · simp only [hψ]
      rw [hχout t ht]
      norm_num
  -- the extension
  set g : ℝ → ℝ := fun t => f a + ∫ s in a..t, ψ s with hg
  have hgd : ∀ t, HasDerivAt g (ψ t) t := fun t =>
    (intervalIntegral.integral_hasDerivAt_right (hψc.intervalIntegrable a t)
      (hψc.stronglyMeasurableAtFilter _ _) hψc.continuousAt).const_add (f a)
  have hgderiv : deriv g = ψ := funext fun t => (hgd t).deriv
  have hgdiff : Differentiable ℝ g := fun t => (hgd t).differentiableAt
  have hgs : ContDiff ℝ ∞ g := contDiff_infty_iff_deriv.2 ⟨hgdiff, by rw [hgderiv]; exact hψs⟩
  -- a positive lower bound for the derivative
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.2 (by linarith : a - δ ≤ b + δ)) hψc.continuousOn
  obtain ⟨m, hm, hmle⟩ : ∃ m : ℝ, 0 < m ∧ ∀ t, m ≤ deriv g t := by
    refine ⟨min (ψ x₀) 1, lt_min (hψpos x₀) one_pos, fun t => ?_⟩
    rw [hgderiv]
    by_cases ht : t ∈ Icc (a - δ) (b + δ)
    · exact (min_le_left _ _).trans (hmin ht)
    · refine (min_le_right _ _).trans ?_
      simp only [hψ]
      rw [hχout t ht]
      norm_num
  have hmvt := mul_sub_le_image_sub_of_le_deriv hgdiff hmle
  have htop : Tendsto g atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (tendsto_atTop_add_const_left atTop (g 0) (tendsto_id.const_mul_atTop hm))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
    have := hmvt hy
    simp only [id]
    linarith
  have hbot : Tendsto g atBot atBot := by
    refine tendsto_atBot_mono' atBot ?_
      (tendsto_atBot_add_const_left atBot (g 0) (tendsto_id.const_mul_atBot hm))
    filter_upwards [eventually_le_atBot (0 : ℝ)] with y hy
    have := hmvt hy
    simp only [id]
    linarith
  refine ⟨g, ⟨hgs, fun t => by rw [hgderiv]; exact hψpos t, hgs.continuous.surjective htop hbot⟩,
    fun t ht => ?_⟩
  have hsub : uIcc a t ⊆ Icc a b := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  have e1 : ∫ s in a..t, ψ s = ∫ s in a..t, deriv f s := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    simp only [hψ]
    rw [hχin s (hsub hs)]
    ring
  have e2 : ∫ s in a..t, deriv f s = f t - f a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => ?_) ?_
    · exact ((hf.contDiffAt (hU.mem_nhds (hIU (hsub hx)))).differentiableAt (by simp)).hasDerivAt
    · exact (hf'.continuousOn.mono (hsub.trans hIU)).intervalIntegrable
  simp only [hg]
  rw [e1, e2]
  ring

/-! ### The data of a change of parametrisation -/

section Via

variable {T T' : TangleB a c} {σ : Equiv.Perm (Fin a)} {τ : Equiv.Perm (Fin c)}
  {φ : Fin a → ℝ → ℝ} {ψ : Fin c → ℝ → ℝ}

/-- A change of parametrisation keeps the width of the box. -/
theorem IsReparamVia.width_eq (h : T.IsReparamVia T' σ τ φ ψ) : T.width = T'.width :=
  h.1

/-- A change of parametrisation keeps the height of the box. -/
theorem IsReparamVia.height_eq (h : T.IsReparamVia T' σ τ φ ψ) : T.height = T'.height :=
  h.2.1

/-- The parameter changes of the arcs are increasing diffeomorphisms of the line. -/
theorem IsReparamVia.arc_diffeo (h : T.IsReparamVia T' σ τ φ ψ) (i : Fin a) :
    IsIncrDiffeo (φ i) :=
  (h.2.2.1 i).1

/-- The parameter changes of the arcs fix `0`. -/
theorem IsReparamVia.arc_zero (h : T.IsReparamVia T' σ τ φ ψ) (i : Fin a) : φ i 0 = 0 :=
  (h.2.2.1 i).2.1

/-- The parameter changes of the arcs fix `1`. -/
theorem IsReparamVia.arc_one (h : T.IsReparamVia T' σ τ φ ψ) (i : Fin a) : φ i 1 = 1 :=
  (h.2.2.1 i).2.2.1

/-- The arcs of the second tangle are the reparametrised arcs of the first. -/
theorem IsReparamVia.arc_eq (h : T.IsReparamVia T' σ τ φ ψ) (i : Fin a) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : T'.arc (σ i) t = T.arc i (φ i t) :=
  (h.2.2.1 i).2.2.2 t ht

/-- The parameter changes of the closed components are increasing diffeomorphisms of the
line. -/
theorem IsReparamVia.circle_diffeo (h : T.IsReparamVia T' σ τ φ ψ) (j : Fin c) :
    IsIncrDiffeo (ψ j) :=
  (h.2.2.2 j).1

/-- The parameter changes of the closed components commute with `t ↦ t + 1`. -/
theorem IsReparamVia.circle_add_one (h : T.IsReparamVia T' σ τ φ ψ) (j : Fin c) (t : ℝ) :
    ψ j (t + 1) = ψ j t + 1 :=
  (h.2.2.2 j).2.1 t

/-- The closed components of the second tangle are the reparametrised closed components of the
first. -/
theorem IsReparamVia.circle_eq (h : T.IsReparamVia T' σ τ φ ψ) (j : Fin c) (t : ℝ) :
    T'.circle (τ j) t = T.circle j (ψ j t) :=
  (h.2.2.2 j).2.2 t

/-- The data of a change of parametrisation, clause by clause. -/
theorem IsReparamVia.of_forall (hw : T.width = T'.width) (hh : T.height = T'.height)
    (hφ : ∀ i, IsIncrDiffeo (φ i) ∧ φ i 0 = 0 ∧ φ i 1 = 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, T'.arc (σ i) t = T.arc i (φ i t))
    (hψ : ∀ j, IsIncrDiffeo (ψ j) ∧ (∀ t, ψ j (t + 1) = ψ j t + 1) ∧
      ∀ t, T'.circle (τ j) t = T.circle j (ψ j t)) : T.IsReparamVia T' σ τ φ ψ :=
  ⟨hw, hh, hφ, hψ⟩

end Via

/-- `T.IsReparamOf w h arc' circle'` says that the component maps `arc'`, `circle'` are, on the
parameter intervals, those of the tangle `T` (in the box of width `w` and height `h`) after an
orientation-preserving change of parametrisation. This is `TangleB.IsReparam` with the second
tangle replaced by bare component maps. -/
def IsReparamOf (T : TangleB a c) (w h : ℝ) (arc' : Fin a → ℝ → ℝ × ℝ × ℝ)
    (circle' : Fin c → ℝ → ℝ × ℝ × ℝ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin c)) (φ : Fin a → ℝ → ℝ) (ψ : Fin c → ℝ → ℝ),
    T.width = w ∧ T.height = h ∧
    (∀ i, IsIncrDiffeo (φ i) ∧ φ i 0 = 0 ∧ φ i 1 = 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, arc' (σ i) t = T.arc i (φ i t)) ∧
    ∀ j, IsIncrDiffeo (ψ j) ∧ (∀ t, ψ j (t + 1) = ψ j t + 1) ∧
      ∀ t, circle' (τ j) t = T.circle j (ψ j t)

/-- `TangleB.IsReparam` in terms of `TangleB.IsReparamOf`. -/
theorem isReparam_iff_isReparamOf (T T' : TangleB a c) :
    T.IsReparam T' ↔ T.IsReparamOf T'.width T'.height T'.arc T'.circle := by
  constructor
  · rintro ⟨σ, τ, φ, ψ, h⟩
    exact ⟨σ, τ, φ, ψ, h.width_eq, h.height_eq,
      fun i => ⟨h.arc_diffeo i, h.arc_zero i, h.arc_one i, fun t ht => h.arc_eq i ht⟩,
      fun j => ⟨h.circle_diffeo j, h.circle_add_one j, h.circle_eq j⟩⟩
  · rintro ⟨σ, τ, φ, ψ, hw, hh, hφ, hψ⟩
    exact ⟨σ, τ, φ, ψ, IsReparamVia.of_forall hw hh hφ hψ⟩

/-- The tangle with prescribed component maps, given that these maps agree on the parameter
intervals with a reparametrisation of some tangle in the box of width `w` and height `h`. -/
noncomputable def mkOfReparam (w h : ℝ) (arc' : Fin a → ℝ → ℝ × ℝ × ℝ)
    (circle' : Fin c → ℝ → ℝ × ℝ × ℝ) (harc : ∀ i, ContDiff ℝ ∞ (arc' i))
    (H : ∃ T : TangleB a c, T.IsReparamOf w h arc' circle') : TangleB a c where
  width := w
  height := h
  width_pos := by
    obtain ⟨T, σ, τ, φ, ψ, hw, -⟩ := H
    rw [← hw]
    exact T.width_pos
  height_pos := by
    obtain ⟨T, σ, τ, φ, ψ, -, hh, -⟩ := H
    rw [← hh]
    exact T.height_pos
  arc := arc'
  circle := circle'
  arc_contDiff := harc
  circle_contDiff := by
    obtain ⟨T, σ, τ, φ, ψ, -, -, -, hψ⟩ := H
    intro j'
    obtain ⟨j, rfl⟩ := τ.surjective j'
    have : circle' (τ j) = fun t => T.circle j (ψ j t) := funext (hψ j).2.2
    rw [this]
    exact (T.circle_contDiff j).comp (hψ j).1.contDiff
  circle_periodic := by
    obtain ⟨T, σ, τ, φ, ψ, -, -, -, hψ⟩ := H
    intro j' t
    obtain ⟨j, rfl⟩ := τ.surjective j'
    rw [(hψ j).2.2, (hψ j).2.2, (hψ j).2.1]
    exact T.circle_periodic j _
  arc_deriv_ne_zero := by
    obtain ⟨T, σ, τ, φ, ψ, -, -, hφ, -⟩ := H
    intro i' t ht
    obtain ⟨i, rfl⟩ := σ.surjective i'
    obtain ⟨hd, h0, h1, heq⟩ := hφ i
    have hd2 : DifferentiableAt ℝ (T.arc i) (φ i t) :=
      ((T.arc_contDiff i).differentiable (by simp)) _
    have hcomp : HasDerivAt (fun t => T.arc i (φ i t)) (deriv (φ i) t • deriv (T.arc i) (φ i t)) t :=
      hd2.hasDerivAt.scomp t (hd.hasDerivAt t)
    rw [deriv_eq_of_eqOn_Icc ht ((harc (σ i)).differentiable (by simp) t)
      hcomp.differentiableAt heq, hcomp.deriv]
    exact smul_ne_zero (hd.deriv_pos t).ne' (T.arc_deriv_ne_zero i _ (hd.mem_Icc h0 h1 ht))
  circle_deriv_ne_zero := by
    obtain ⟨T, σ, τ, φ, ψ, -, -, -, hψ⟩ := H
    intro j' t
    obtain ⟨j, rfl⟩ := τ.surjective j'
    obtain ⟨hd, h1, heq⟩ := hψ j
    have hd2 : DifferentiableAt ℝ (T.circle j) (ψ j t) :=
      ((T.circle_contDiff j).differentiable (by simp)) _
    have hcomp : HasDerivAt (fun t => T.circle j (ψ j t))
        (deriv (ψ j) t • deriv (T.circle j) (ψ j t)) t :=
      hd2.hasDerivAt.scomp t (hd.hasDerivAt t)
    have : circle' (τ j) = fun t => T.circle j (ψ j t) := funext heq
    rw [this, hcomp.deriv]
    exact smul_ne_zero (hd.deriv_pos t).ne' (T.circle_deriv_ne_zero j _)
  arc_injective := by
    obtain ⟨T, σ, τ, φ, ψ, -, -, hφ, -⟩ := H
    intro i₁' i₂' t₁ ht₁ t₂ ht₂ he
    obtain ⟨i₁, rfl⟩ := σ.surjective i₁'
    obtain ⟨i₂, rfl⟩ := σ.surjective i₂'
    obtain ⟨hd₁, h0₁, h1₁, heq₁⟩ := hφ i₁
    obtain ⟨hd₂, h0₂, h1₂, heq₂⟩ := hφ i₂
    rw [heq₁ t₁ ht₁, heq₂ t₂ ht₂] at he
    obtain ⟨hi, hφt⟩ := T.arc_injective i₁ i₂ _ (hd₁.mem_Icc h0₁ h1₁ ht₁) _
      (hd₂.mem_Icc h0₂ h1₂ ht₂) he
    subst hi
    exact ⟨rfl, hd₁.strictMono.injective hφt⟩
  circle_injective := by
    obtain ⟨T, σ, τ, φ, ψ, -, -, -, hψ⟩ := H
    intro j₁' j₂' t₁ ht₁ t₂ ht₂ he
    obtain ⟨j₁, rfl⟩ := τ.surjective j₁'
    obtain ⟨j₂, rfl⟩ := τ.surjective j₂'
    rw [(hψ j₁).2.2, (hψ j₂).2.2] at he
    obtain ⟨hj, k, hk⟩ := T.circle_eq_imp he
    subst hj
    exact ⟨rfl, (hψ j₁).1.eq_of_sub_eq_int (hψ j₁).2.1 ht₁ ht₂ hk⟩
  arc_ne_circle := by
    obtain ⟨T, σ, τ, φ, ψ, -, -, hφ, hψ⟩ := H
    intro i' j' t ht t'
    obtain ⟨i, rfl⟩ := σ.surjective i'
    obtain ⟨j, rfl⟩ := τ.surjective j'
    obtain ⟨hd, h0, h1, heq⟩ := hφ i
    rw [heq t ht, (hψ j).2.2]
    exact T.arc_ne_circle i j _ (hd.mem_Icc h0 h1 ht) _
  arc_mem_openBox := by
    obtain ⟨T, σ, τ, φ, ψ, hw, hh, hφ, -⟩ := H
    intro i' t ht
    obtain ⟨i, rfl⟩ := σ.surjective i'
    obtain ⟨hd, h0, h1, heq⟩ := hφ i
    rw [heq t (Ioo_subset_Icc_self ht), ← hw, ← hh]
    exact T.arc_mem_openBox i _ (hd.mem_Ioo h0 h1 ht)
  circle_mem_openBox := by
    obtain ⟨T, σ, τ, φ, ψ, hw, hh, -, hψ⟩ := H
    intro j' t
    obtain ⟨j, rfl⟩ := τ.surjective j'
    rw [(hψ j).2.2, ← hw, ← hh]
    exact T.circle_mem_openBox j _
  arc_zero_mem := by
    obtain ⟨T, σ, τ, φ, ψ, hw, hh, hφ, -⟩ := H
    intro i'
    obtain ⟨i, rfl⟩ := σ.surjective i'
    obtain ⟨hd, h0, h1, heq⟩ := hφ i
    rw [heq 0 (left_mem_Icc.2 zero_le_one), h0, ← hw, ← hh]
    exact T.arc_zero_mem i
  arc_one_mem := by
    obtain ⟨T, σ, τ, φ, ψ, hw, hh, hφ, -⟩ := H
    intro i'
    obtain ⟨i, rfl⟩ := σ.surjective i'
    obtain ⟨hd, h0, h1, heq⟩ := hφ i
    rw [heq 1 (right_mem_Icc.2 zero_le_one), h1, ← hw, ← hh]
    exact T.arc_one_mem i

/-- The tangle `mkOfReparam …` is a reparametrisation of any tangle from which its component
maps were obtained. -/
theorem isReparam_mkOfReparam {w h : ℝ} {arc' : Fin a → ℝ → ℝ × ℝ × ℝ}
    {circle' : Fin c → ℝ → ℝ × ℝ × ℝ} (harc : ∀ i, ContDiff ℝ ∞ (arc' i))
    (H : ∃ T : TangleB a c, T.IsReparamOf w h arc' circle') {T : TangleB a c}
    (hT : T.IsReparamOf w h arc' circle') :
    T.IsReparam (mkOfReparam w h arc' circle' harc H) :=
  (isReparam_iff_isReparamOf _ _).2 hT

/-! ### Change of parametrisation is an equivalence relation -/

/-- A change of parametrisation keeps the width of the box. -/
theorem IsReparam.width_eq {T T' : TangleB a c} (h : T.IsReparam T') : T.width = T'.width := by
  obtain ⟨σ, τ, φ, ψ, h⟩ := h
  exact h.width_eq

/-- A change of parametrisation keeps the height of the box. -/
theorem IsReparam.height_eq {T T' : TangleB a c} (h : T.IsReparam T') : T.height = T'.height := by
  obtain ⟨σ, τ, φ, ψ, h⟩ := h
  exact h.height_eq

/-- Two tangles with the same box whose component maps agree on the parameter intervals are
reparametrisations of each other. -/
theorem isReparam_of_eqOn {T T' : TangleB a c} (hw : T.width = T'.width)
    (hh : T.height = T'.height) (harc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, T'.arc i t = T.arc i t)
    (hcirc : ∀ j t, T'.circle j t = T.circle j t) : T.IsReparam T' :=
  ⟨Equiv.refl _, Equiv.refl _, fun _ t => t, fun _ t => t, IsReparamVia.of_forall hw hh
    (fun i => ⟨isIncrDiffeo_id, rfl, rfl, fun t ht => harc i t ht⟩)
    (fun j => ⟨isIncrDiffeo_id, fun _ => rfl, fun t => hcirc j t⟩)⟩

/-- Every tangle is a reparametrisation of itself. -/
theorem IsReparam.refl (T : TangleB a c) : T.IsReparam T :=
  isReparam_of_eqOn rfl rfl (fun _ _ _ => rfl) (fun _ _ => rfl)

/-- Change of parametrisation is symmetric. -/
theorem IsReparam.symm {T T' : TangleB a c} (h : T.IsReparam T') : T'.IsReparam T := by
  obtain ⟨σ, τ, φ, ψ, h⟩ := h
  refine ⟨σ.symm, τ.symm, fun k => Function.invFun (φ (σ.symm k)),
    fun l => Function.invFun (ψ (τ.symm l)), IsReparamVia.of_forall h.width_eq.symm
      h.height_eq.symm (fun k => ?_) (fun l => ?_)⟩
  · have hd := h.arc_diffeo (σ.symm k)
    have e0 : Function.invFun (φ (σ.symm k)) 0 = 0 := by
      conv_lhs => rw [← h.arc_zero (σ.symm k)]
      exact hd.invFun_apply 0
    have e1 : Function.invFun (φ (σ.symm k)) 1 = 1 := by
      conv_lhs => rw [← h.arc_one (σ.symm k)]
      exact hd.invFun_apply 1
    refine ⟨hd.invFun, e0, e1, fun t ht => ?_⟩
    have hu := hd.invFun.mem_Icc e0 e1 ht
    have h2 := h.arc_eq (σ.symm k) hu
    rw [Equiv.apply_symm_apply, hd.apply_invFun] at h2
    exact h2.symm
  · have hd := h.circle_diffeo (τ.symm l)
    refine ⟨hd.invFun, hd.invFun_add_one (h.circle_add_one _), fun t => ?_⟩
    have h2 := h.circle_eq (τ.symm l) (Function.invFun (ψ (τ.symm l)) t)
    rw [Equiv.apply_symm_apply, hd.apply_invFun] at h2
    exact h2.symm

/-- A reparametrisation of a reparametrisation is a reparametrisation, for bare component maps
in the last place. -/
theorem IsReparam.trans_isReparamOf {T T' : TangleB a c} {w h : ℝ}
    {arc'' : Fin a → ℝ → ℝ × ℝ × ℝ} {circle'' : Fin c → ℝ → ℝ × ℝ × ℝ}
    (h₁ : T.IsReparam T') (h₂ : T'.IsReparamOf w h arc'' circle'') :
    T.IsReparamOf w h arc'' circle'' := by
  obtain ⟨σ₁, τ₁, φ₁, ψ₁, h₁⟩ := h₁
  obtain ⟨σ₂, τ₂, φ₂, ψ₂, hw₂, hh₂, hφ₂, hψ₂⟩ := h₂
  refine ⟨σ₁.trans σ₂, τ₁.trans τ₂, fun i t => φ₁ i (φ₂ (σ₁ i) t),
    fun j t => ψ₁ j (ψ₂ (τ₁ j) t), h₁.width_eq.trans hw₂, h₁.height_eq.trans hh₂,
    fun i => ?_, fun j => ?_⟩
  · obtain ⟨hd₂, h0₂, h1₂, heq₂⟩ := hφ₂ (σ₁ i)
    refine ⟨(h₁.arc_diffeo i).comp hd₂, ?_, ?_, fun t ht => ?_⟩
    · show φ₁ i (φ₂ (σ₁ i) 0) = 0
      rw [h0₂, h₁.arc_zero]
    · show φ₁ i (φ₂ (σ₁ i) 1) = 1
      rw [h1₂, h₁.arc_one]
    · rw [Equiv.trans_apply, heq₂ t ht, h₁.arc_eq i (hd₂.mem_Icc h0₂ h1₂ ht)]
  · obtain ⟨hd₂, h1₂, heq₂⟩ := hψ₂ (τ₁ j)
    refine ⟨(h₁.circle_diffeo j).comp hd₂, fun t => ?_, fun t => ?_⟩
    · show ψ₁ j (ψ₂ (τ₁ j) (t + 1)) = ψ₁ j (ψ₂ (τ₁ j) t) + 1
      rw [h1₂, h₁.circle_add_one]
    · rw [Equiv.trans_apply, heq₂ t, h₁.circle_eq]

/-- A reparametrisation of a reparametrisation is a reparametrisation. -/
theorem IsReparam.trans {T T' T'' : TangleB a c} (h₁ : T.IsReparam T') (h₂ : T'.IsReparam T'') :
    T.IsReparam T'' :=
  (isReparam_iff_isReparamOf _ _).2 (h₁.trans_isReparamOf ((isReparam_iff_isReparamOf _ _).1 h₂))

/-- Change of parametrisation is an equivalence relation on the tangles with given numbers of
components. -/
theorem isReparam_equivalence : Equivalence (IsReparam (a := a) (c := c)) :=
  ⟨IsReparam.refl, IsReparam.symm, IsReparam.trans⟩

end TangleB
