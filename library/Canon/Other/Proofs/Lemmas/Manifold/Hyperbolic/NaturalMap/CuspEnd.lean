import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.FiniteCovolumeGroup
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.HolonomyOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.IdealSphereAction
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NormalForm
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.OrientationSubgroup
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.CuspCover
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.CuspThickPart
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# An unfilled cusp in a hyperbolic filling

The lift of the inclusion of a cusped manifold in a filling carries a cusp that is not filled
properly into the quotient. If the target group fixes no ideal point, the lattice of such a cusp
goes injectively to translations by independent vectors in one frame, and high points go to high
points: for a trivial image, one along an axis or a parabolic one of rank one, and also for a lift
that turns the horoball over, the image of the horoball would contain every low point outside a
cone, so would meet all its translates, and the lattice would give the whole group.

## Main results

* `Canon.CuspCover.exists_height_forall_notMem`: an unfilled cusp goes properly.
* `Canon.CuspCover.exists_cuspFrame`: the frame of the image of an unfilled cusp.
-/

noncomputable section

open Set Topology Filter Metric
open scoped MatrixGroups

namespace Canon

open UpperHalfSpace3

namespace UpperHalfSpace3

/-- A compact set has positive lower and finite upper bounds for the heights and a bound for the
bases. -/
theorem exists_coordinate_bounds {K : Set UpperHalfSpace3} (hK : IsCompact K) :
    ∃ c R : ℝ, 0 < c ∧ 0 ≤ R ∧ ∀ q ∈ K, c ≤ q.height ∧ q.height ≤ R ∧ ‖q.base‖ ≤ R := by
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall default
  obtain ⟨B, hB⟩ := (hK.image (continuous_norm.comp continuous_base)).bddAbove
  refine ⟨(Real.exp r)⁻¹, max (Real.exp r) B, inv_pos.2 (Real.exp_pos r),
    le_max_of_le_left (Real.exp_pos r).le, fun q hq => ?_⟩
  have hd : Real.exp (dist q default) ≤ Real.exp r := Real.exp_le_exp.2 (hr hq)
  have h1 : (default : UpperHalfSpace3).height = 1 := rfl
  refine ⟨?_, le_max_of_le_left ?_, le_max_of_le_right (hB ⟨q, hq, rfl⟩)⟩
  · rw [inv_le_iff_one_le_mul₀' (Real.exp_pos r)]
    exact h1 ▸ (height_le_exp_dist q default).trans
      (mul_le_mul_of_nonneg_right hd q.height_pos.le)
  · have h := height_le_exp_dist default q
    rw [h1, mul_one, dist_comm] at h
    exact h.trans hd

/-- Points with bounded base and heights in a compact interval form a compact set. -/
theorem isCompact_setOf_coordinates (R : ℝ) {c : ℝ} (hc : 0 < c) (C : ℝ) :
    IsCompact {q : UpperHalfSpace3 | ‖q.base‖ ≤ R ∧ c ≤ q.height ∧ q.height ≤ C} := by
  have hcont : Continuous fun v : ℂ × ℝ =>
      (⟨v.1, max v.2 c, lt_max_of_lt_right hc⟩ : UpperHalfSpace3) :=
    continuous_mk continuous_fst (continuous_snd.max continuous_const) _
  convert ((isCompact_closedBall (0 : ℂ) R).prod (isCompact_Icc (a := c) (b := C))).image hcont
  ext q
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(q.base, q.height), ⟨mem_closedBall_zero_iff.2 h1, h2, h3⟩,
      UpperHalfSpace3.ext rfl (max_eq_left h2)⟩
  · rintro ⟨⟨z, t⟩, ⟨hz, h2, h3⟩, rfl⟩
    exact ⟨mem_closedBall_zero_iff.1 hz, le_max_right _ _, (max_eq_left h2).le.trans h3⟩

/-- The points with heights in an interval form a connected set. -/
theorem isPreconnected_setOf_height {s : Set ℝ} (hs : s.OrdConnected) :
    IsPreconnected {q : UpperHalfSpace3 | q.height ∈ s} := by
  have hcont : Continuous fun v : ℂ × ℝ =>
      (⟨v.1, Real.exp v.2, Real.exp_pos _⟩ : UpperHalfSpace3) :=
    continuous_mk continuous_fst (Real.continuous_exp.comp continuous_snd) _
  convert (isPreconnected_univ.prod
    (hs.preimage_mono Real.exp_monotone).isPreconnected).image _ hcont.continuousOn
  ext q
  constructor
  · intro hq
    exact ⟨(q.base, Real.log q.height),
      ⟨trivial, by rwa [mem_preimage, Real.exp_log q.height_pos]⟩,
      UpperHalfSpace3.ext rfl (Real.exp_log q.height_pos)⟩
  · rintro ⟨v, ⟨-, hv⟩, rfl⟩
    exact hv

/-- A vertical line is connected. -/
theorem isPreconnected_setOf_base (z : ℂ) :
    IsPreconnected {q : UpperHalfSpace3 | q.base = z} := by
  convert isPreconnected_range (f := fun u : ℝ =>
    (⟨z, Real.exp u, Real.exp_pos u⟩ : UpperHalfSpace3))
    (continuous_mk continuous_const Real.continuous_exp _)
  ext q
  constructor
  · rintro rfl
    exact ⟨Real.log q.height, UpperHalfSpace3.ext rfl (Real.exp_log q.height_pos)⟩
  · rintro ⟨u, rfl⟩
    rfl

/-- The points outside a cone about the vertical axis form a connected set. -/
theorem isPreconnected_setOf_cone {C : ℝ} (hC : 0 ≤ C) :
    IsPreconnected {q : UpperHalfSpace3 | C * q.height < ‖q.base‖} := by
  have hcont : Continuous fun v : ℝ × ℝ × ℝ =>
      (⟨((Real.exp v.2.2 * v.1 : ℝ) : ℂ) * Complex.exp ((v.2.1 : ℂ) * Complex.I),
        Real.exp v.2.2, Real.exp_pos _⟩ : UpperHalfSpace3) :=
    continuous_mk (by fun_prop) (by fun_prop) _
  convert ((isPreconnected_Ioi (a := C)).prod
    (isPreconnected_univ.prod isPreconnected_univ)).image _ hcont.continuousOn
  ext q
  constructor
  · intro hq
    refine ⟨(‖q.base‖ / q.height, Complex.arg q.base, Real.log q.height),
      ⟨(lt_div_iff₀ q.height_pos).2 hq, trivial, trivial⟩,
      UpperHalfSpace3.ext ?_ (Real.exp_log q.height_pos)⟩
    show ((Real.exp (Real.log q.height) * (‖q.base‖ / q.height) : ℝ) : ℂ) * _ = _
    rw [Real.exp_log q.height_pos, mul_div_cancel₀ _ q.height_pos.ne']
    exact Complex.norm_mul_exp_arg_mul_I q.base
  · rintro ⟨⟨ρ, θ, u⟩, ⟨hρ : C < ρ, -⟩, rfl⟩
    show C * Real.exp u < ‖_‖
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos (Real.exp_pos u) (hC.trans_lt hρ)), mul_comm C]
    exact mul_lt_mul_of_pos_left hρ (Real.exp_pos u)

/-- A Poincaré extension carries some low point outside a cone to another one. -/
theorem exists_low_pair (B : SL(2, ℂ)) {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    ∃ p : UpperHalfSpace3, (p.height < ε ∧ C * p.height < ‖p.base‖) ∧
      (B • p).height < ε ∧ C * (B • p).height < ‖(B • p).base‖ := by
  have hdet := B.det_coe
  rw [Matrix.det_fin_two] at hdet
  have hfin : ∀ u v : ℂ, ¬(u = 0 ∧ v = 0) → {z : ℂ | u * z + v = 0}.Finite := fun u v huv => by
    by_cases hu : u = 0
    · convert Set.finite_empty
      ext z
      simpa [hu] using fun hv => huv ⟨hu, hv⟩
    · exact (Set.finite_singleton (-v / u)).subset fun z (hz : u * z + v = 0) => by
        rw [mem_singleton_iff, eq_div_iff hu]
        linear_combination hz
  obtain ⟨z, hz⟩ := ((Set.finite_singleton (0 : ℂ)).union
    ((hfin (B 0 0) (B 0 1) fun h => by simp [h.1, h.2] at hdet).union
      (hfin (B 1 0) (B 1 1) fun h => by simp [h.1, h.2] at hdet))).exists_notMem
  simp only [mem_union, mem_singleton_iff, mem_ofPred_eq, not_or] at hz
  obtain ⟨hz0, hza, hzc⟩ := hz
  let N : ℝ → ℝ := fun t =>
    Complex.normSq (B 1 0 * z + B 1 1) + Complex.normSq (B 1 0) * t ^ 2
  let b : ℝ → ℂ := fun t => ((B 0 0 * z + B 0 1) * (starRingEnd ℂ) (B 1 0 * z + B 1 1) +
    B 0 0 * (starRingEnd ℂ) (B 1 0) * (t : ℂ) ^ 2) / (N t : ℂ)
  have hN0 : 0 < N 0 := by simpa [N] using Complex.normSq_pos.2 hzc
  have hNc : ContinuousAt N 0 := by fun_prop
  have hbc : ContinuousAt b 0 :=
    ContinuousAt.div (by fun_prop) (Complex.continuous_ofReal.continuousAt.comp hNc)
      (Complex.ofReal_ne_zero.2 hN0.ne')
  have hhc : ContinuousAt (fun t => t / N t) 0 := continuousAt_id.div hNc hN0.ne'
  have hb0 : b 0 ≠ 0 := by
    simp only [b, Complex.ofReal_zero, ne_eq, zero_pow two_ne_zero, mul_zero, add_zero]
    exact div_ne_zero (mul_ne_zero hza ((map_ne_zero _).2 hzc)) (Complex.ofReal_ne_zero.2 hN0.ne')
  have e1 : ∀ᶠ t in 𝓝 (0 : ℝ), t < ε ∧ C * t < ‖z‖ ∧ t / N t < ε ∧ C * (t / N t) < ‖b t‖ := by
    refine (eventually_lt_nhds hε).and (.and ?_ (.and ?_ ?_))
    · exact ((continuous_const.mul continuous_id).continuousAt (x := (0 : ℝ))).eventually_lt
        continuousAt_const (by simpa using hz0)
    · exact hhc.eventually_lt continuousAt_const (by simpa using hε)
    · exact (continuousAt_const.mul hhc).eventually_lt hbc.norm (by simpa using hb0)
  obtain ⟨t, ⟨ht1, ht2, ht3, ht4⟩, ht⟩ :=
    ((e1.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact ⟨⟨z, t, ht⟩, ⟨ht1, ht2⟩, ht3, ht4⟩

end UpperHalfSpace3

namespace CuspCover

variable {ι : Type*} {N : Type*} [TopologicalSpace N]
  {Γ Δ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}

/-- The lift of the inclusion in a filling carries a cusp that is not filled properly: high points
avoid all translates of a given compact set. -/
theorem exists_height_forall_notMem (C : CuspCover Γ ι)
    (φ : Γ →* Δ) (hφ : Function.Surjective φ) {F₀ : UpperHalfSpace3 → UpperHalfSpace3}
    (h₀ : IsLocalHomeomorph F₀) (he₀ : ∀ (γ : Γ) x, F₀ (γ.1 x) = (φ γ).1 (F₀ x))
    (hfib : ∀ x y, F₀ x = F₀ y → ∃ γ : Γ, γ.1 x = y) {i : ι}
    (hcore : ∀ z ∉ Set.range F₀, ∀ T : ℝ, ∃ (k : ι) (δ : Δ), k ≠ i ∧ ∃ V ∈ 𝓝 z,
      V ∩ Set.range F₀ ⊆ (fun x => δ.1 (F₀ x)) '' {x | T < ((C.frame k)⁻¹ • x).height})
    [Finite ι] {K : Set UpperHalfSpace3} (hK : IsCompact K) :
    ∃ T : ℝ, ∀ x, T < ((C.frame i)⁻¹ • x).height → ∀ δ : Δ, δ.1 (F₀ x) ∉ K := by
  obtain ⟨S, hS⟩ := (Set.finite_range C.height).bddAbove
  have hloc : ∀ z, ∃ (T : ℝ) (V : Set UpperHalfSpace3), V ∈ 𝓝 z ∧
      ∀ x, T < ((C.frame i)⁻¹ • x).height → ∀ δ : Δ, δ.1 (F₀ x) ∉ V := by
    intro z
    by_cases hz : z ∈ range F₀
    · obtain ⟨y, rfl⟩ := hz
      obtain ⟨B, hB⟩ := C.exists_height_le i (isCompact_singleton (x := y))
      refine ⟨Real.exp 1 * B, F₀ '' ball y 1,
        h₀.isOpenMap.image_mem_nhds (ball_mem_nhds y one_pos), fun x hx δ ⟨q, hq, hqe⟩ => ?_⟩
      obtain ⟨γ, rfl⟩ := hφ δ
      rw [← he₀] at hqe
      obtain ⟨γ', hγ'⟩ := hfib _ _ hqe
      have hxq : (γ⁻¹ * γ') • q = x := by
        rw [mul_smul]
        exact (congrArg (γ⁻¹ • ·) hγ').trans (inv_smul_smul γ x)
      refine hx.not_ge ?_
      rw [← hxq]
      refine (height_le_exp_dist ((C.frame i)⁻¹ • (γ⁻¹ * γ') • y) _).trans ?_
      rw [dist_smul, dist_isometry_smul, dist_comm]
      exact mul_le_mul (Real.exp_le_exp.2 (le_of_lt hq)) (hB _ y rfl)
        (UpperHalfSpace3.height_pos _).le
        (Real.exp_pos 1).le
    · obtain ⟨k, δ₀, hk, V, hV, hsub⟩ := hcore z hz S
      refine ⟨C.height i, V, hV, fun x hx δ hδ => ?_⟩
      obtain ⟨γ, rfl⟩ := hφ δ
      rw [← he₀] at hδ
      obtain ⟨x', hx', hxe⟩ := hsub ⟨hδ, mem_range_self _⟩
      obtain ⟨γ₀, rfl⟩ := hφ δ₀
      change (φ γ₀).1 (F₀ x') = _ at hxe
      rw [← he₀] at hxe
      obtain ⟨γ', hγ'⟩ := hfib _ _ hxe.symm
      refine hk (C.eq_of_mem i k (γ₀⁻¹ * γ' * γ) x hx ?_).1.symm
      have he : (γ₀⁻¹ * γ' * γ) • x = x' := by
        rw [mul_smul, mul_smul]
        exact (congrArg (γ₀⁻¹ • ·) hγ').trans (inv_smul_smul γ₀ x')
      rw [he]
      exact (hS (mem_range_self k)).trans_lt hx'
  choose T V hV hT using hloc
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover V fun z _ => hV z
  obtain ⟨T₁, hT₁⟩ := (t.finite_toSet.image T).bddAbove
  refine ⟨T₁, fun x hx δ hmem => ?_⟩
  obtain ⟨z, hz, hzV⟩ := mem_iUnion₂.1 (ht hmem)
  exact hT z x ((hT₁ ⟨z, hz, rfl⟩).trans_lt hx) δ hzV

/-- A cusp that goes properly into the quotient of a group goes to a cusp of rank two if the
orientation-preserving elements of the group fix no ideal point: its translations go to
translations by independent vectors in one frame, and high points go to high points. -/
theorem exists_cuspFrame (C : CuspCover Γ ι)
    (hΔ : IsUniformizingGroup Δ N)
    (hno : ∀ η : IdealSphere, ∃ δ : Δ, δ.1 ∈ toIsometryEquiv.range ∧ δ.1 • η ≠ η)
    (φ : Γ →* Δ) (hφ : Function.Surjective φ) {F₀ : UpperHalfSpace3 → UpperHalfSpace3}
    (h₀ : IsLocalHomeomorph F₀) (he₀ : ∀ (γ : Γ) x, F₀ (γ.1 x) = (φ γ).1 (F₀ x))
    (hfib : ∀ x y, F₀ x = F₀ y → ∃ γ : Γ, γ.1 x = y) {i : ι}
    (hproper : ∀ K : Set UpperHalfSpace3, IsCompact K →
      ∃ T : ℝ, ∀ x, T < ((C.frame i)⁻¹ • x).height → ∀ δ : Δ, δ.1 (F₀ x) ∉ K) :
    ∃ (g' : SL(2, ℂ)) (w₁ w₂ : ℂ), LinearIndependent ℝ ![w₁, w₂] ∧
      (∀ m n : ℤ, (φ (C.translation i m n)).1 = frameTranslation g' (m * w₁ + n * w₂)) ∧
      ∀ L : ℝ, ∃ T : ℝ, ∀ x, T < ((C.frame i)⁻¹ • x).height → L < (g'⁻¹ • F₀ x).height := by
  have := hΔ.properlyDiscontinuous
  have he : ∀ (γ : Γ) x, F₀ (γ • x) = φ γ • F₀ x := he₀
  let ht : UpperHalfSpace3 → ℝ := fun x => ((C.frame i)⁻¹ • x).height
  set h' := C.height i + 1 with hh'
  let U := F₀ '' {x | h' < ht x}
  have hUo : IsOpen U := h₀.isOpenMap _
    (isOpen_lt continuous_const (continuous_height.comp (continuous_const_smul _)))
  let τ : ℤ → ℤ → Δ := fun m n => φ (C.translation i m n)
  have hτF : ∀ m n x, τ m n • F₀ x = F₀ (C.translation i m n • x) := fun m n x => (he _ x).symm
  have hτ : ∀ m n, τ m n = τ 1 0 ^ m * τ 0 1 ^ n := fun m n => by
    show φ _ = φ _ ^ m * φ _ ^ n
    rw [← map_zpow, ← map_zpow, ← map_mul]
    exact congrArg φ (C.translation_eq i m n)
  have hcomm : Commute (τ 1 0) (τ 0 1) := by
    exact (C.commute_translation i).map φ
  -- the horoball meets its translates only by the lattice
  have hinv : ∀ δ : Δ, ∀ y ∈ U, δ • y ∈ U → ∃ m n, δ = τ m n := by
    rintro δ _ ⟨x, hx, rfl⟩ ⟨x', hx', hxe⟩
    obtain ⟨γ, rfl⟩ := hφ δ
    rw [← he] at hxe
    obtain ⟨γ', hγ'⟩ := hfib _ _ hxe.symm
    change γ' • γ • x = x' at hγ'
    have h1 : φ γ' = 1 := hΔ.eq_one_of_smul_eq _ (F₀ (γ • x)) (by rw [← he, hγ', hxe])
    obtain ⟨-, m, n, hmn⟩ := C.eq_of_mem i i (γ' * γ) x ((lt_add_one _).trans hx)
      (by rw [mul_smul, hγ']; exact (lt_add_one _).trans hx')
    refine ⟨m, n, ?_⟩
    show φ γ = φ _
    rw [← show γ' * γ = C.translation i m n from Subtype.ext hmn, map_mul, h1, one_mul]
  -- no translates of a compact set contain the image
  have hesc : ∀ K, IsCompact K → ∃ y ∈ U, ∀ m n, ∀ q ∈ K, τ m n • q ≠ y := by
    intro K hK
    obtain ⟨T, hT⟩ := hproper K hK
    obtain ⟨x, hx⟩ : ∃ x, ht x = max T h' + 1 :=
      ⟨C.frame i • ⟨0, max T h' + 1, by linarith [le_max_right T h', C.height_pos i, hh']⟩,
        congrArg UpperHalfSpace3.height (inv_smul_smul (C.frame i) _)⟩
    refine ⟨_, ⟨x, show h' < ht x by linarith [le_max_right T h'], rfl⟩,
      fun m n q hq hqe => ?_⟩
    refine hT x (show T < ht x by linarith [le_max_left T h']) (τ m n)⁻¹ ?_
    show (τ m n)⁻¹ • F₀ x ∈ K
    rwa [← hqe, inv_smul_smul]
  -- slabs are covered by translates of compact sets
  have hperiod : ∀ T : ℝ, ∃ B : Set UpperHalfSpace3, IsCompact B ∧
      ∀ x, h' ≤ ht x → ht x ≤ T → ∃ m n, ∃ y ∈ B, h' ≤ ht y ∧ F₀ x = τ m n • F₀ y := by
    intro T
    let f : ℝ × ℝ × ℝ → UpperHalfSpace3 := fun v =>
      C.frame i • ⟨v.1 * C.first i + v.2.1 * C.second i, max v.2.2 (C.height i),
        lt_max_of_lt_right (C.height_pos i)⟩
    have hf : Continuous f :=
      (continuous_const_smul _).comp (continuous_mk (by fun_prop) (by fun_prop) _)
    refine ⟨f '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc h' T),
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image hf, fun x hx hxT => ?_⟩
    obtain ⟨c, hc⟩ := C.exists_coordinates i ((C.frame i)⁻¹ • x).base
    have hfe : C.translation i ⌊c.1⌋ ⌊c.2⌋ • f (Int.fract c.1, Int.fract c.2, ht x) = x := by
      refine MulAction.injective (C.frame i)⁻¹ ?_
      simp only [f, C.inv_smul_translation_smul, inv_smul_smul]
      ext1
      · rw [translationMatrix_smul_base, hc, ← Int.self_sub_floor, ← Int.self_sub_floor]
        push_cast
        ring
      · rw [translationMatrix_smul_height]
        exact max_eq_left ((le_add_of_nonneg_right zero_le_one).trans hx)
    refine ⟨⌊c.1⌋, ⌊c.2⌋, _, ⟨_, ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hx, hxT⟩, rfl⟩, ?_, by rw [hτF, hfe]⟩
    show h' ≤ ((C.frame i)⁻¹ • f _).height
    rw [← C.height_translation_smul i ⌊c.1⌋ ⌊c.2⌋, hfe]
    exact hx
  -- the closure of the image adds only the image of the horosphere
  have hclos : ∀ z ∈ closure U, z ∈ U ∨ ∃ x, ht x = h' ∧ F₀ x = z := by
    intro z hz
    obtain ⟨T, hT⟩ := hproper _ (isCompact_closedBall z 1)
    obtain ⟨B, hB, hBp⟩ := hperiod T
    let B' := B ∩ {y | h' ≤ ht y}
    have hB' : IsCompact (F₀ '' B') :=
      (hB.inter_right (isClosed_le continuous_const
        (continuous_height.comp (continuous_const_smul _)))).image h₀.continuous
    have hfin :=
      ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Δ) hB' (isCompact_closedBall z 1)
    let P := {δ : Δ | (∃ m n, δ = τ m n) ∧ ((δ • ·) '' (F₀ '' B') ∩ closedBall z 1).Nonempty}
    have hP : IsClosed (⋃ δ ∈ P, (δ • ·) '' (F₀ '' B')) :=
      (hfin.subset fun δ hδ => hδ.2).isClosed_biUnion fun δ _ =>
        (hB'.image (continuous_const_smul δ)).isClosed
    have hzP : z ∈ ⋃ δ ∈ P, (δ • ·) '' (F₀ '' B') := by
      refine hP.closure_subset_iff.2 ?_
        ((isOpen_ball (x := z)).inter_closure ⟨mem_ball_self one_pos, hz⟩)
      rintro _ ⟨hball', x, hx, rfl⟩
      have hball := ball_subset_closedBall hball' 
      have hxT : ht x ≤ T := not_lt.1 fun hlt => hT x hlt 1 hball
      obtain ⟨m, n, y, hy, hy', hxy⟩ := hBp x (le_of_lt hx) hxT
      refine mem_iUnion₂.2 ⟨τ m n, ⟨⟨m, n, rfl⟩, F₀ x, ⟨F₀ y, ⟨y, ⟨hy, hy'⟩, rfl⟩, hxy.symm⟩,
        hball⟩, F₀ y, ⟨y, ⟨hy, hy'⟩, rfl⟩, hxy.symm⟩
    obtain ⟨δ, ⟨⟨m, n, rfl⟩, -⟩, _, ⟨y, ⟨-, hy⟩, rfl⟩, rfl⟩ := mem_iUnion₂.1 hzP
    have hyt : ht (C.translation i m n • y) = ht y := C.height_translation_smul i m n y
    rcases (show h' ≤ ht y from hy).lt_or_eq with hlt | heq
    · exact .inl ⟨_, hlt.trans_eq hyt.symm, (hτF m n y).symm⟩
    · exact .inr ⟨_, hyt.trans heq.symm, (hτF m n y).symm⟩
  -- a connected set missing the image of the horosphere and meeting the image lies in it
  have hW : ∀ W : Set UpperHalfSpace3, IsPreconnected W →
      (∀ x, ht x = h' → F₀ x ∉ W) → (W ∩ U).Nonempty → W ⊆ U := by
    intro W hWc hWS hWU
    refine hWc.subset_left_of_subset_union hUo isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) (fun w hw => ?_) hWU
    by_cases hwU : w ∈ closure U
    · rcases hclos w hwU with h1 | ⟨x, hx, rfl⟩
      exacts [.inl h1, absurd hw (hWS x hx)]
    · exact .inr hwU
  obtain ⟨B, hB, hBp⟩ := hperiod h'
  have hS : ∀ x, ht x = h' → ∃ m n, ∃ y ∈ F₀ '' B, F₀ x = τ m n • y := fun x hx => by
    obtain ⟨m, n, y, hy, -, hxy⟩ := hBp x hx.ge hx.le
    exact ⟨m, n, _, ⟨y, hy, rfl⟩, hxy⟩
  have hτl : ∀ m n, (τ m n).1 ∈ Δ ⊓ toIsometryEquiv.range := fun m n => by
    refine ⟨(τ m n).2, ?_⟩
    obtain ⟨A, hA⟩ := exists_toIsometryEquiv_of_semiconj h₀
      (C.frame i * translationMatrix (m * C.first i + n * C.second i) * (C.frame i)⁻¹) (τ m n).1
      fun x => by
        rw [mul_smul, mul_smul, ← C.inv_smul_translation_smul, smul_inv_smul]
        exact he _ x
    exact ⟨A, hA⟩
  obtain ⟨g', hcases⟩ := (hΔ.of_le inf_le_left).exists_commonFrame
    (Δ := Δ ⊓ toIsometryEquiv.range) (fun δ => δ.2.2)
    (u := ⟨_, hτl 1 0⟩) (v := ⟨_, hτl 0 1⟩) (Subtype.ext (congrArg Subtype.val hcomm :))
  obtain ⟨c, R, hc, hR, hcR⟩ :=
    exists_coordinate_bounds ((hB.image h₀.continuous).image (continuous_const_smul g'⁻¹))
  replace hcR : ∀ y ∈ F₀ '' B, c ≤ (g'⁻¹ • y).height ∧ (g'⁻¹ • y).height ≤ R ∧
      ‖(g'⁻¹ • y).base‖ ≤ R := fun y hy => hcR _ ⟨y, hy, rfl⟩
  -- the image does not contain the low points outside a cone
  have hbig : ∀ ε > (0 : ℝ), ∀ D : ℝ,
      (∀ m n, (τ m n).1 • toIsometryEquiv g' • IdealSphere.top =
        toIsometryEquiv g' • IdealSphere.top) →
      ¬ ∀ y, (g'⁻¹ • y).height < ε → D * (g'⁻¹ • y).height < ‖(g'⁻¹ • y).base‖ → y ∈ U := by
    intro ε hε D hfix hlow
    obtain ⟨δ, ⟨A, hA⟩, hδ⟩ := hno (toIsometryEquiv g' • IdealSphere.top)
    obtain ⟨p, ⟨hp1, hp2⟩, hp3, hp4⟩ := exists_low_pair (g'⁻¹ * A * g') hε D
    have hp : g' • p ∈ U := hlow _ (by rwa [inv_smul_smul]) (by rwa [inv_smul_smul])
    have hAp : δ • g' • p = A • g' • p := by
      show δ.1 (g' • p) = _
      rw [← hA]
      rfl
    have hp' : δ • g' • p ∈ U := by
      have hB : g'⁻¹ • δ • g' • p = (g'⁻¹ * A * g') • p := by rw [hAp, mul_smul, mul_smul]
      exact hlow _ (by rwa [hB]) (by rwa [hB])
    obtain ⟨m, n, rfl⟩ := hinv δ _ hp hp'
    exact hδ (hfix m n)
  rcases hcases with ⟨s, t, hs, ht'⟩ | ⟨α, β, hαβ, hα, hβ⟩ <;> dsimp only at *
  · have hT : ∀ m n : ℤ, (τ m n).1 = frameTranslation g' (m * s + n * t) := fun m n => by
      rw [hτ, frameTranslation_add]
      simp [hs, ht']
    have hco : ∀ m n : ℤ, ∀ y : UpperHalfSpace3, (g'⁻¹ • τ m n • y).height = (g'⁻¹ • y).height ∧
        (g'⁻¹ • τ m n • y).base = (g'⁻¹ • y).base + (m * s + n * t) := fun m n y => by
      have h1 : g'⁻¹ • τ m n • y = translationMatrix (m * s + n * t) • g'⁻¹ • y := by
        show g'⁻¹ • (τ m n).1 y = _
        rw [hT, inv_smul_frameTranslation]
      rw [h1, translationMatrix_smul_height, translationMatrix_smul_base]
      exact ⟨rfl, rfl⟩
    have hfix : ∀ m n, (τ m n).1 • toIsometryEquiv g' • IdealSphere.top =
        toIsometryEquiv g' • IdealSphere.top := fun m n => by
      rw [hT, frameTranslation, map_mul, map_mul, map_inv, mul_smul, mul_smul, inv_smul_smul,
        toIsometryEquiv_smul_top (by simp [translationMatrix_coe])]
    have hSc : ∀ x, ht x = h' → c ≤ (g'⁻¹ • F₀ x).height ∧ (g'⁻¹ • F₀ x).height ≤ R ∧
        ∃ m n : ℤ, ‖(g'⁻¹ • F₀ x).base - (m * s + n * t)‖ ≤ R := fun x hx => by
      obtain ⟨m, n, y, hy, hxy⟩ := hS x hx
      obtain ⟨h1, h2⟩ := hco m n y
      obtain ⟨h3, h4, h5⟩ := hcR y hy
      rw [hxy, h1, h2]
      exact ⟨h3, h4, m, n, by rwa [add_sub_cancel_right]⟩
    have hpre : ∀ S : Set UpperHalfSpace3, IsPreconnected S →
        IsPreconnected ((g'⁻¹ • ·) ⁻¹' S) := fun S hS => by
      rw [preimage_smul_inv, ← image_smul]
      exact hS.image _ (continuous_const_smul g').continuousOn
    -- the image keeps off the low points
    have hnolow : ∀ y ∈ U, c ≤ (g'⁻¹ • y).height := fun y hy => not_lt.1 fun hlt =>
      hbig c hc 0 hfix fun y' hy' _ => hW _ (hpre _ (isPreconnected_setOf_height ordConnected_Iio))
        (fun x hx (hmem : (g'⁻¹ • F₀ x).height < c) => hmem.not_ge (hSc x hx).1) ⟨y, hlt, hy⟩ hy'
    -- and off the vertical lines that miss the image of the horosphere
    have hnovert : ∀ y ∈ U, ∃ m n : ℤ, ‖(g'⁻¹ • y).base - (m * s + n * t)‖ ≤ R := by
      intro y hy
      by_contra! hfar
      have hsub := hW _ (hpre _ (isPreconnected_setOf_base (g'⁻¹ • y).base))
        (fun x hx (hmem : (g'⁻¹ • F₀ x).base = _) => by
          obtain ⟨-, -, m, n, hmn⟩ := hSc x hx
          rw [hmem] at hmn
          exact (hfar m n).not_ge hmn) ⟨y, rfl, hy⟩
      have := hnolow (g' • (⟨(g'⁻¹ • y).base, c / 2, half_pos hc⟩ : UpperHalfSpace3))
        (hsub (by show (g'⁻¹ • g' • (_ : UpperHalfSpace3)).base = _; rw [inv_smul_smul]))
      rw [inv_smul_smul] at this
      linarith [show c ≤ c / 2 from this]
    have hli : LinearIndependent ℝ ![s, t] := by
      by_contra hdep
      -- a functional that vanishes on the translations
      obtain ⟨l, hl0, hls⟩ : ∃ l : ℂ →ₗ[ℝ] ℝ, l ≠ 0 ∧ Submodule.span ℝ {s, t} ≤ LinearMap.ker l :=
        Submodule.exists_le_ker_of_lt_top _ (lt_of_le_of_ne le_top fun htop =>
          hdep (linearIndependent_of_top_le_span_of_card_eq_finrank
            (by rw [Matrix.range_cons_cons_empty, htop])
            (by simp [Complex.finrank_real_complex])))
      obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : ℂ) R).image
        l.continuous_of_finiteDimensional).bddAbove
      obtain ⟨e₁, he₁⟩ : ∃ e₁, l e₁ ≠ 0 := by
        by_contra! h1
        exact hl0 (LinearMap.ext h1)
      -- a point above the slab
      obtain ⟨y, hy, hyK⟩ := hesc _
        ((isCompact_setOf_coordinates R hc R).image (continuous_const_smul g'))
      have hbase : ∀ y ∈ U, l (g'⁻¹ • y).base ≤ B := fun y hy => by
        obtain ⟨m, n, hmn⟩ := hnovert y hy
        have h1 := hB ⟨_, mem_closedBall_zero_iff.2 hmn, rfl⟩
        have h2 : ∀ v ∈ ({s, t} : Set ℂ), l v = 0 := fun v hv => hls (Submodule.subset_span hv)
        rwa [show (m : ℂ) * s + n * t = (m : ℝ) • s + (n : ℝ) • t by simp, map_sub, map_add,
          map_smul, map_smul, h2 s (mem_insert _ _), h2 t (mem_insert_of_mem _ rfl), smul_zero,
          smul_zero, add_zero, sub_zero] at h1
      by_cases hhigh : R < (g'⁻¹ • y).height
      · let z : ℂ := ((B + 1) / l e₁) • e₁
        have hz := hbase (g' • (⟨z, R + 1, by linarith⟩ : UpperHalfSpace3))
          (hW _ (hpre _ (isPreconnected_setOf_height (s := Ioi R) ordConnected_Ioi))
            (fun x hx (hmem : R < (g'⁻¹ • F₀ x).height) => hmem.not_ge (hSc x hx).2.1)
            ⟨y, hhigh, hy⟩
            (by show R < (g'⁻¹ • g' • (_ : UpperHalfSpace3)).height
                rw [inv_smul_smul]; exact lt_add_one R))
        rw [inv_smul_smul, show l z = B + 1 by
          rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ he₁]] at hz
        linarith
      · obtain ⟨m, n, hmn⟩ := hnovert y hy
        let p : UpperHalfSpace3 :=
          ⟨(g'⁻¹ • y).base - (m * s + n * t), (g'⁻¹ • y).height, UpperHalfSpace3.height_pos _⟩
        refine hyK m n (g' • p) ⟨p, ⟨hmn, hnolow y hy, not_lt.1 hhigh⟩, rfl⟩ ?_
        refine MulAction.injective g'⁻¹ (UpperHalfSpace3.ext ?_ ?_)
        · rw [(hco m n _).2, inv_smul_smul]
          simp [p]
        · rw [(hco m n _).1, inv_smul_smul]
    refine ⟨g', s, t, hli, hT, fun L => ?_⟩
    -- a period of the strip of heights between `c` and `L`
    obtain ⟨T, hT'⟩ := hproper _
      ((isCompact_setOf_coordinates (‖s‖ + ‖t‖) hc L).image (continuous_const_smul g'))
    refine ⟨max T h', fun x hx => not_le.1 fun hle => ?_⟩
    have hxU : F₀ x ∈ U := ⟨x, (le_max_right _ _).trans_lt hx, rfl⟩
    obtain ⟨u, v, huv⟩ : ∃ u v : ℝ, u • s + v • t = (g'⁻¹ • F₀ x).base :=
      Submodule.mem_span_pair.1 (by
        rw [← Matrix.range_cons_cons_empty s t ![], hli.span_eq_top_of_card_eq_finrank
          (by simp [Complex.finrank_real_complex])]
        trivial)
    let p : UpperHalfSpace3 :=
      ⟨(g'⁻¹ • F₀ x).base - (⌊u⌋ * s + ⌊v⌋ * t), (g'⁻¹ • F₀ x).height, UpperHalfSpace3.height_pos _⟩
    have hp : ‖p.base‖ ≤ ‖s‖ + ‖t‖ := by
      have h1 : p.base = Int.fract u • s + Int.fract v • t := by
        simp only [p, ← huv, Int.fract, sub_smul, Complex.real_smul]
        push_cast
        ring
      rw [h1]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
      · rw [norm_smul, Real.norm_of_nonneg (Int.fract_nonneg _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le
    have hxp : τ ⌊u⌋ ⌊v⌋ • g' • p = F₀ x := by
      refine MulAction.injective g'⁻¹ (UpperHalfSpace3.ext ?_ ?_)
      · rw [(hco _ _ _).2, inv_smul_smul]
        simp [p]
      · rw [(hco _ _ _).1, inv_smul_smul]
    refine hT' x ((le_max_left _ _).trans_lt hx) (τ ⌊u⌋ ⌊v⌋)⁻¹
      ⟨p, ⟨hp, hnolow _ hxU, hle⟩, ?_⟩
    show g' • p = (τ ⌊u⌋ ⌊v⌋)⁻¹ • F₀ x
    rw [← hxp, inv_smul_smul]
  · exfalso
    let cj : ℂˣ →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) :=
      MonoidHom.mk' (fun κ => toIsometryEquiv (g' * dilationMatrix κ * g'⁻¹)) fun κ κ' => by
        rw [← map_mul, dilationMatrix_mul]
        congr 1
        group
    have hT : ∀ m n : ℤ, (τ m n).1 = cj (α ^ m * β ^ n) := fun m n => by
      rw [hτ, map_mul, map_zpow, map_zpow]
      simp [cj, hα, hβ]
    have hco : ∀ m n : ℤ, ∀ y : UpperHalfSpace3,
        (g'⁻¹ • τ m n • y).height = Complex.normSq ↑(α ^ m * β ^ n) * (g'⁻¹ • y).height ∧
        ‖(g'⁻¹ • τ m n • y).base‖ = Complex.normSq ↑(α ^ m * β ^ n) * ‖(g'⁻¹ • y).base‖ := by
      intro m n y
      have h1 : g'⁻¹ • τ m n • y = dilationMatrix (α ^ m * β ^ n) • g'⁻¹ • y := by
        show g'⁻¹ • (τ m n).1 y = _
        rw [hT]
        show g'⁻¹ • (g' * dilationMatrix _ * g'⁻¹) • y = _
        rw [mul_smul, mul_smul, inv_smul_smul]
      rw [h1, dilationMatrix_smul_height, dilationMatrix_smul_base, norm_mul, norm_pow,
        ← Complex.normSq_eq_norm_sq]
      exact ⟨rfl, rfl⟩
    have hfix : ∀ m n, (τ m n).1 • toIsometryEquiv g' • IdealSphere.top =
        toIsometryEquiv g' • IdealSphere.top := fun m n => by
      rw [hT]
      show toIsometryEquiv (g' * dilationMatrix (α ^ m * β ^ n) * g'⁻¹) •
        toIsometryEquiv g' • IdealSphere.top = _
      rw [map_mul, map_mul, map_inv, mul_smul, mul_smul, inv_smul_smul,
        toIsometryEquiv_smul_top (by simp [dilationMatrix_coe])]
    have hD : 0 ≤ R / c := div_nonneg hR hc.le
    have hsub : ¬ (({y | R / c * (g'⁻¹ • y).height < ‖(g'⁻¹ • y).base‖} : Set _) ∩ U).Nonempty := by
      intro hne
      refine hbig 1 one_pos (R / c) hfix fun y _ hy => hW _ ?_ ?_ hne hy
      · convert (isPreconnected_setOf_cone hD).image _ (continuous_const_smul g').continuousOn
        ext y
        refine ⟨fun hy => ⟨_, hy, smul_inv_smul g' y⟩, ?_⟩
        rintro ⟨q, hq, rfl⟩
        show R / c * (g'⁻¹ • g' • q).height < ‖(g'⁻¹ • g' • q).base‖
        rwa [inv_smul_smul]
      · intro x hx hmem
        obtain ⟨m, n, y, hy, hxy⟩ := hS x hx
        obtain ⟨h1, h2⟩ := hco m n y
        obtain ⟨h3, -, h5⟩ := hcR y hy
        simp only [mem_ofPred_eq] at hmem
        refine hmem.not_ge ?_
        rw [hxy, h1, h2, mul_left_comm]
        refine mul_le_mul_of_nonneg_left ?_ (Complex.normSq_nonneg _)
        rw [div_mul_eq_mul_div, le_div_iff₀ hc]
        exact mul_le_mul h5 h3 hc.le hR
    obtain ⟨m₀, n₀, hκ⟩ : ∃ m n : ℤ, Complex.normSq ↑(α ^ m * β ^ n) ≠ 1 := by
      rcases hαβ with h1 | h1
      exacts [⟨1, 0, by simpa using h1⟩, ⟨0, 1, by simpa using h1⟩]
    set κ := α ^ m₀ * β ^ n₀ with hκdef
    set r := Real.log (Complex.normSq κ) with hr
    have hr0 : r ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (Complex.normSq_pos.2 κ.ne_zero) hκ
    obtain ⟨y, hy, hyK⟩ := hesc _ ((isCompact_setOf_coordinates
      (R / c * Real.exp |r|) (Real.exp_pos (-|r|)) (Real.exp |r|)).image
      (continuous_const_smul g'))
    set q := g'⁻¹ • y with hq
    set j := ⌊Real.log q.height / r⌋
    obtain ⟨h1, h2⟩ := hco (j * m₀) (j * n₀) ((τ (j * m₀) (j * n₀))⁻¹ • y)
    rw [smul_inv_smul] at h1 h2
    rw [show α ^ (j * m₀) * β ^ (j * n₀) = κ ^ j by
      rw [hκdef, mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm j m₀, mul_comm j n₀],
      show Complex.normSq ↑(κ ^ j) = Real.exp (j * r) by
        rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hr, ← Real.rpow_intCast,
          Real.rpow_def_of_pos (Complex.normSq_pos.2 κ.ne_zero), mul_comm]] at h1 h2
    set q' := g'⁻¹ • (τ (j * m₀) (j * n₀))⁻¹ • y with hq'
    have hlog : |Real.log q'.height| ≤ |r| := by
      have h5 : Real.log q.height = j * r + Real.log q'.height := by
        rw [h1, Real.log_mul (Real.exp_pos _).ne' q'.height_pos.ne', Real.log_exp]
      have h3 : Real.log q'.height = Int.fract (Real.log q.height / r) * r := by
        rw [Int.fract]
        linear_combination -div_mul_cancel₀ (Real.log q.height) hr0 - h5
      rw [h3, abs_mul, abs_of_nonneg (Int.fract_nonneg _)]
      exact mul_le_of_le_one_left (abs_nonneg r) (Int.fract_lt_one _).le
    have hle : q.height * (R / c) ≥ ‖q.base‖ := by
      rw [mul_comm]
      exact not_lt.1 fun hlt => hsub ⟨y, hlt, hy⟩
    rw [h1, h2, mul_assoc] at hle
    have hb : ‖q'.base‖ ≤ R / c * Real.exp |r| := by
      refine (le_of_mul_le_mul_left hle (Real.exp_pos _)).trans ?_
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ hD
      rw [← Real.exp_log q'.height_pos]
      exact Real.exp_le_exp.2 (le_of_abs_le hlog)
    refine hyK (j * m₀) (j * n₀) _ ⟨q', ⟨hb, ?_, ?_⟩, rfl⟩ ?_
    · rw [← Real.exp_log q'.height_pos]
      exact Real.exp_le_exp.2 (neg_le_of_abs_le hlog)
    · rw [← Real.exp_log q'.height_pos]
      exact Real.exp_le_exp.2 (le_of_abs_le hlog)
    · simp only [hq', smul_inv_smul]

end CuspCover

end Canon

end
