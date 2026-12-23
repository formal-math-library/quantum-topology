/-
Families of functions with moving simple critical points and interpolating families at them.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Motions.Critical
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Motions.MovingCritical
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Critical frames

When the functions with poles at the points of one curve of a smooth family extend to families
with sharp pole orders, near its parameter some family `g` has poles at all points and simple
critical points moving smoothly, and families interpolate at them.  So every smooth choice of
values at the critical points is taken by a combination of these with smooth coefficients.

## Main definitions

* `FarTopology.ConformalBlocks.PointedCurve.IsCriticalFrame`: such a family with interpolation.

## Main results

* `FarTopology.ConformalBlocks.exists_smooth_solution`: smooth solutions of linear systems.
* `FarTopology.ConformalBlocks.PointedCurve.IsCriticalFrame.exists_coefficients`: interpolation.
* `FarTopology.ConformalBlocks.PointedCurve.IsSmoothFamily.exists_isCriticalFrame`: existence.
-/

noncomputable section

open BordismB Filter Set Metric Asymptotics StableMappingClass.Moduli
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks

/-- A natural bound on the pole order of a function. -/
theorem exists_neg_le_meromorphicOrderAt (f : ℂ → ℂ) (z : ℂ) :
    ∃ n : ℕ, ((-(n : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f z := by
  rcases eq_or_ne (meromorphicOrderAt f z) ⊤ with h | h
  · exact ⟨0, h ▸ le_top⟩
  · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 h
    exact ⟨(-k).toNat, hk ▸ WithTop.coe_le_coe.2 (by omega)⟩

/-- A meromorphic function with poles of order at most `n` is an analytic one over the power. -/
theorem exists_analyticAt_div_pow {f : ℂ → ℂ} (hf : MeromorphicAt f 0) {n : ℕ}
    (h : ((-(n : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f 0) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), f s = G s / s ^ n := by
  rcases eq_or_ne (meromorphicOrderAt f 0) ⊤ with h0 | h0
  · refine ⟨0, analyticAt_const, ?_⟩
    filter_upwards [meromorphicOrderAt_eq_top_iff.1 h0] with s hs
    simp [hs]
  · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 h0
    obtain ⟨G, hG, -, hev⟩ := (meromorphicOrderAt_eq_int_iff hf).1 hk.symm
    have hkn : -(n : ℤ) ≤ k := WithTop.coe_le_coe.1 (hk ▸ h)
    refine ⟨fun s => s ^ (k + n).toNat * G s, (analyticAt_id.pow _).mul hG, ?_⟩
    filter_upwards [hev, self_mem_nhdsWithin] with s hs (hs0 : s ≠ 0)
    rw [hs, sub_zero, smul_eq_mul, eq_div_iff (pow_ne_zero _ hs0), mul_right_comm]
    congr 1
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hs0, Int.toNat_of_nonneg (by omega)]

/-- A system of linear equations with smooth invertible coefficients has solutions depending
linearly on the right side and smoothly on the parameter. -/
theorem exists_smooth_solution {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {κ : Type*}
    [Fintype κ] {J : Set P} {A : P → Matrix κ κ ℂ}
    (hA : ∀ y z, ContDiffOn ℝ ∞ (fun p => A p y z) J)
    (hdet : ∀ p ∈ J, Function.Injective (A p).mulVec) :
    ∃ sol : P → (κ → ℂ) →ₗ[ℂ] κ → ℂ,
      (∀ b : P → κ → ℂ, (∀ y, ContDiffOn ℝ ∞ (fun p => b p y) J) →
        ∀ z, ContDiffOn ℝ ∞ (fun p => sol p (b p) z) J) ∧
      ∀ p ∈ J, ∀ b y, ∑ z, sol p b z * A p y z = b y := by
  classical
  have hne : ∀ p ∈ J, (A p).det ≠ 0 := fun p hp =>
    ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 (hdet p hp))).ne_zero
  have hdet' : ∀ {B : P → Matrix κ κ ℂ}, (∀ y z, ContDiffOn ℝ ∞ (fun p => B p y z) J) →
      ContDiffOn ℝ ∞ (fun p => (B p).det) J := fun hB => by
    simp only [Matrix.det_apply']
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun k _ => hB _ _)
  refine ⟨fun p => (A p).det⁻¹ • Matrix.cramer (A p), fun b hb z => ?_, fun p hp b y => ?_⟩
  · refine (((hdet' hA).inv hne).mul (hdet' (B := fun p => (A p).updateCol z (b p))
      fun y w => ?_)).congr fun p _ => by
        simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply,
          Pi.inv_apply]
    simp only [Matrix.updateCol_apply]
    split_ifs
    exacts [hb y, hA y w]
  · have h := congrFun (Matrix.mulVec_cramer (A p) b) y
    rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [← Finset.mul_sum, inv_mul_eq_iff_eq_mul₀ (hne p hp), ← h]
    exact Finset.sum_congr rfl fun z _ => mul_comm _ _

namespace ComplexStructure

variable {S : BordismB.ClosedOrientedManifold 2} (C : ComplexStructure S)

/-- The differential of a holomorphic function is bijective exactly where its derivative in the
chart of the point does not vanish. -/
theorem bijective_iff_chartDeriv {f : S.carrier → ℂ} {y : S.carrier}
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := C.Curve) f y) :
    Function.Bijective (coordinateDifferential f y) ↔ chartDeriv (X := C.Curve) f y ≠ 0 := by
  let := C.chartedSpace
  have : RiemannSurface S.carrier := C.isRiemannSurface
  set χ := chartAt ℂ y
  have hy : y ∈ χ.source := mem_chart_source ℂ y
  have hχa : χ ∈ atlas ℂ S.carrier := chart_mem_atlas ℂ y
  have hd : DifferentiableAt ℂ (f ∘ χ.symm) (χ y) := by
    refine mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp (I' := 𝓘(ℂ)) _ ?_
      (((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (n := ω) y)
        ).contMDiffAt (χ.open_target.mem_nhds (χ.map_source hy))).mdifferentiableAt (by simp)))
    rwa [χ.left_inv hy]
  have hread : ∀ v, coordinateDifferential f y v =
      deriv (f ∘ χ.symm) (χ y) * coordinateDifferential χ y v := fun v => by
    have hev : f =ᶠ[𝓝 (y : S.carrier)] (f ∘ χ.symm) ∘ χ := by
      filter_upwards [χ.open_source.mem_nhds hy] with y' hy'
      exact congrArg f (χ.left_inv hy').symm
    rw [coordinateDifferential, hev.mfderiv_eq]
    exact DFunLike.congr_fun ((hd.hasDerivAt.complexToReal_fderiv.hasMFDerivAt).comp y
      (((C.contMDiffOn_chart χ hχa).contMDiffAt (χ.open_source.mem_nhds hy)).mdifferentiableAt
        (by simp)).hasMFDerivAt).mfderiv v
  obtain ⟨v, hv⟩ := (bijective_coordinateDifferential_of_preservesAt
    (C.preservesAt_chart χ hχa y hy)).2 1
  have hval : coordinateDifferential f y v = deriv (f ∘ χ.symm) (χ y) := by
    rw [hread v, show coordinateDifferential χ y v = 1 from hv, mul_one]
  refine ⟨fun hb h0 => ?_, fun h => (C.eq_zero_or_bijective hf).resolve_left fun h0 => h ?_⟩
  · obtain ⟨w, hw⟩ := hb.2 1
    rw [hread w, show deriv (f ∘ χ.symm) (χ y) = 0 from h0, zero_mul] at hw
    exact zero_ne_one hw
  · show deriv (f ∘ χ.symm) (χ y) = 0
    rw [← hval, h0]
    rfl

end ComplexStructure

namespace PointedCurve

variable {S : MarkedSurface} {m : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A family over a set is one over each smaller set. -/
theorem IsFunctionFamily.mono {c : P → PointedCurve S m} {U V : Set P} {N : PointIndex S m → ℕ}
    {f : P → S.surface.carrier → ℂ} (hf : IsFunctionFamily c U N f) (hV : V ⊆ U) :
    IsFunctionFamily c V N f :=
  ⟨hf.contMDiffOn.mono fun _ hq => ⟨hV hq.1, hq.2⟩, fun p hp => hf.isHolomorphicOn p (hV hp),
    fun i =>
      let ⟨r, hr, H, hH, hd, he⟩ := hf.expansion i
      ⟨r, hr, H, hH.mono (prod_mono hV subset_rfl), fun p hp => hd p (hV hp),
        fun p hp => he p (hV hp)⟩⟩

/-- A family `g` over `J` with poles at all points and nondegenerate critical points `x y`, one
in each chart `e y`, and families `F z` whose values at the critical points form invertible
matrices. -/
structure IsCriticalFrame {κ : Type*} [Fintype κ] (c : P → PointedCurve S m) (J : Set P)
    (N M : PointIndex S m → ℕ) (g : P → S.surface.carrier → ℂ) (x : κ → P → S.surface.carrier)
    (e : κ → OpenPartialHomeomorph S.surface.carrier ℂ) (F : κ → P → S.surface.carrier → ℂ) :
    Prop where
  /-- The parameters form an open set. -/
  isOpen : IsOpen J
  /-- The family. -/
  isFunctionFamily : IsFunctionFamily c J N g
  /-- The interpolating families. -/
  isFunctionFamily_interpolation : ∀ z, IsFunctionFamily c J M (F z)
  /-- Next to the points the family is read with poles of exact order and no critical point. -/
  exists_reading : ∀ i, ∃ (r : ℝ) (H K : P × ℂ → ℂ), 0 < r ∧
    ContDiffOn ℝ ∞ H (J ×ˢ ball 0 r) ∧
    (∀ p ∈ J, DifferentiableOn ℂ (fun s => H (p, s)) (ball 0 r)) ∧
    ContDiffOn ℝ ∞ K (J ×ˢ ball 0 r) ∧
    (∀ p ∈ J, DifferentiableOn ℂ (fun s => K (p, s)) (ball 0 r)) ∧
    (∀ a ∈ J ×ˢ ball (0 : ℂ) r, K a ≠ 0) ∧
    ∀ p ∈ J, ∀ s ∈ ball (0 : ℂ) r, s ≠ 0 →
      g p ((c p).coordInv i s) = H (p, s) / s ^ N i ∧
      deriv (fun u => H (p, u) / u ^ N i) s = K (p, s) / s ^ (N i + 1) ∧
      (c p).coordInv i s ∉ range (c p).point ∧
      Function.Bijective (coordinateDifferential (g p) ((c p).coordInv i s))
  /-- The charts are smooth. -/
  contMDiffOn_chart : ∀ y, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ (e y) (e y).source ∧
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ (e y).symm (e y).target
  /-- The critical points move smoothly. -/
  contMDiffOn_critical : ∀ y, ContMDiffOn 𝓘(ℝ, P) (𝓡 2) ∞ (x y) J
  /-- They lie off the points in their charts. -/
  critical_mem : ∀ y, ∀ p ∈ J, x y p ∉ range (c p).point ∧ x y p ∈ (e y).source
  /-- They are critical. -/
  not_bijective : ∀ y, ∀ p ∈ J, ¬ Function.Bijective (coordinateDifferential (g p) (x y p))
  /-- They are nondegenerate. -/
  isBigO : ∀ y, ∀ p ∈ J, (fun v => v - e y (x y p)) =O[𝓝 (e y (x y p))]
    fun v => fderiv ℝ (fun v => g p ((e y).symm v)) v 1
  /-- There are no others. -/
  exists_eq : ∀ p ∈ J, ∀ y' ∉ range (c p).point,
    ¬ Function.Bijective (coordinateDifferential (g p) y') → ∃ y, y' = x y p
  /-- The values of the interpolating families determine their coefficients. -/
  injective : ∀ p ∈ J, Function.Injective (Matrix.of fun y z => F z p (x y p)).mulVec

/-- **Interpolation along a frame**: smooth values at the critical points are taken by the
combinations with smooth coefficients, linear in the values. -/
theorem IsCriticalFrame.exists_coefficients {κ : Type*} [Fintype κ] {c : P → PointedCurve S m}
    {J : Set P} {N M : PointIndex S m → ℕ} {g : P → S.surface.carrier → ℂ}
    {x : κ → P → S.surface.carrier} {e : κ → OpenPartialHomeomorph S.surface.carrier ℂ}
    {F : κ → P → S.surface.carrier → ℂ} (h : IsCriticalFrame c J N M g x e F) :
    ∃ sol : P → (κ → ℂ) →ₗ[ℂ] κ → ℂ,
      (∀ b : P → κ → ℂ, (∀ y, ContDiffOn ℝ ∞ (fun p => b p y) J) →
        ∀ z, ContDiffOn ℝ ∞ (fun p => sol p (b p) z) J) ∧
      ∀ p ∈ J, ∀ b y, ∑ z, sol p b z * F z p (x y p) = b y :=
  exists_smooth_solution (A := fun p => Matrix.of fun y z => F z p (x y p))
    (fun y z => contMDiffOn_iff_contDiffOn.1 ((h.isFunctionFamily_interpolation z).contMDiffOn.comp
      (contMDiffOn_id.prodMk (h.contMDiffOn_critical y))
      fun p hp => ⟨hp, (h.critical_mem y p hp).1⟩)) h.injective

variable [FiniteDimensional ℝ P] {c : P → PointedCurve S m}

/-- **Frames exist**, with poles of any order or higher, made of families with any property which
the extensions of functions have.  The extension of functions to families is a hypothesis. -/
theorem IsSmoothFamily.exists_isCriticalFrame_of (hc : IsSmoothFamily c) (p₀ : P)
    (Q : (P → S.surface.carrier → ℂ) → Prop) (hext : ∃ (d : ℕ) (U : Set P), IsOpen U ∧ p₀ ∈ U ∧
      ∀ (N : PointIndex S m → ℕ), (∀ i, d ≤ N i) → ∀ f : S.surface.carrier → ℂ,
        (c p₀).complexStructure.IsHolomorphicOn f (range (c p₀).point)ᶜ →
        (∀ i, ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧
          ∀ᶠ s in 𝓝[≠] (0 : ℂ), f ((c p₀).coordInv i s) = G s / s ^ N i) →
        ∃ F, IsFunctionFamily c U N F ∧ Q F ∧ EqOn (F p₀) f (range (c p₀).point)ᶜ) (d₁ : ℕ) :
    ∃ (κ : Type) (_ : Fintype κ) (J : Set P) (N M : PointIndex S m → ℕ)
      (g : P → S.surface.carrier → ℂ) (x : κ → P → S.surface.carrier)
      (e : κ → OpenPartialHomeomorph S.surface.carrier ℂ) (F : κ → P → S.surface.carrier → ℂ),
      p₀ ∈ J ∧ (∀ i, d₁ ≤ N i) ∧ IsCriticalFrame c J N M g x e F ∧ Q g ∧
        ∀ z, Q (F z) := by
  classical
  obtain ⟨d, U, hU, hpU, hd⟩ := hext
  set C := (c p₀).complexStructure
  set P₀ : CFT.InsertionData C.Curve (PointIndex S m) := (c p₀).insertion
  have hΩ₀ : IsOpen (range (c p₀).point)ᶜ := (finite_range _).isClosed.isOpen_compl
  -- a function with simple critical points, extended to a family
  obtain ⟨g₀, hg₀, hg₀p, hg₀Z, hg₀s⟩ :=
    exists_function_simpleCritical P₀ (c p₀).exists_point_mem (max d d₁)
  choose k hk using fun i => WithTop.ne_top_iff_exists.1 (ne_top_of_lt (hg₀p i))
  have hkd' : ∀ i, k i < -((max d d₁ : ℕ) : ℤ) := fun i => WithTop.coe_lt_coe.1 (hk i ▸ hg₀p i)
  have hkd : ∀ i, k i < -(d : ℤ) := fun i => by have := hkd' i; omega
  set N : PointIndex S m → ℕ := fun i => (-k i).toNat
  have hNk : ∀ i, (-(N i : ℤ) : ℤ) = k i := fun i => by
    have := hkd i
    simp only [N]
    omega
  have hN : ∀ i, N i ≠ 0 := fun i h => by have := hkd i; have := hNk i; rw [h] at this; omega
  obtain ⟨g, hg, hgQ, hgeq⟩ := hd N (fun i => by have := hkd i; have := hNk i; omega) g₀ hg₀ fun i =>
    exists_analyticAt_div_pow (meromorphicAt_of_meromorphicOrderAt_ne_zero
      (ne_of_lt ((hg₀p i).trans_le
        (WithTop.coe_le_coe.2 (by omega : -((max d d₁ : ℕ) : ℤ) ≤ 0)))))
      (by rw [hNk]; exact (hk i).le)
  obtain ⟨D, hD, hpD, rD, hrD, hdisc⟩ := hc.exists_punctured_discs p₀
  have hoff : ∀ (f f' : S.surface.carrier → ℂ), EqOn f f' (range (c p₀).point)ᶜ → ∀ i,
      f ∘ (c p₀).coordInv i =ᶠ[𝓝[≠] 0] f' ∘ (c p₀).coordInv i := fun f f' h i => by
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hrD), self_mem_nhdsWithin]
      with s hs (hs0 : s ≠ 0)
    exact h ((hdisc p₀ hpD i s hs).2.2 hs0)
  have hord : ∀ i, meromorphicOrderAt (g p₀ ∘ (c p₀).coordInv i) 0 =
      ((-(N i : ℤ) : ℤ) : WithTop ℤ) := fun i => by
    rw [meromorphicOrderAt_congr (hoff _ _ hgeq i), hNk]
    exact (hk i).symm
  choose W r H K hW hpW hWU hr hH hHd hK hKd hK0 hread using fun i =>
    hg.exists_polar_reading hc hU hpU i (hN i) (hord i)
  -- the critical points move
  have hgg : ∀ y ∈ (range (c p₀).point)ᶜ, g p₀ =ᶠ[𝓝 y] g₀ := fun y hy =>
    eventually_of_mem (hΩ₀.mem_nhds hy) fun y' hy' => hgeq hy'
  set Z : Finset S.surface.carrier := hg₀Z.toFinset
  have hcd : ∀ y : S.surface.carrier, y ∉ range (c p₀).point →
      (Function.Bijective (coordinateDifferential (g p₀) y) ↔
        chartDeriv (X := C.Curve) g₀ y ≠ 0) := fun y hy => by
    rw [← C.bijective_iff_chartDeriv (hg₀ y hy)]
    unfold coordinateDifferential
    rw [(hgg y hy).mfderiv_eq]
  have hZ : ∀ y : S.surface.carrier, y ∈ Z ↔ y ∉ range (c p₀).point ∧
      ¬ Function.Bijective (coordinateDifferential (g p₀) y) := fun y => by
    refine hg₀Z.mem_toFinset.trans ⟨fun h => ⟨h.1, fun hb => (hcd y h.1).1 hb h.2⟩, fun h =>
      ⟨h.1, by_contra fun h' => h.2 ((hcd y h.1).2 h')⟩⟩
  have hsimple : ∀ y ∈ Z, deriv (deriv (g p₀ ∘ (chartAt ℂ (M := C.Curve) y).symm))
      (chartAt ℂ (M := C.Curve) y y) ≠ 0 := fun y hy => by
    obtain ⟨hyn, hy0⟩ := hg₀Z.mem_toFinset.1 hy
    set χ := chartAt ℂ (M := C.Curve) y
    have hy' : y ∈ χ.source := mem_chart_source ℂ (M := C.Curve) y
    have hev : g p₀ ∘ χ.symm =ᶠ[𝓝 (χ y)] g₀ ∘ χ.symm := by
      have ht := (χ.continuousAt_symm (χ.map_source hy')).tendsto
      rw [χ.left_inv hy'] at ht
      exact ht.eventually (hgg y hyn)
    rw [hev.deriv.deriv_eq]
    exact hg₀s y hyn hy0
  obtain ⟨V, x, e, hV, hpV, hVU, hxe, hx⟩ := hg.exists_critical_points hc hU hpU
    (fun i => ⟨r i, hr i, eventually_of_mem ((hW i).mem_nhds (hpW i))
      fun p hp s hs hs0 => (hread i p hp s hs hs0).2.2.2⟩) hZ hsimple
  -- the interpolating families
  have hinterp : ∀ z : Z, ∃ f : C.Curve → ℂ,
      (∀ y ∉ range P₀.point, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y) ∧
      (∀ i, MeromorphicAt (f ∘ (P₀.coord i).symm) 0) ∧ f z.1 = 1 ∧
      ∀ w ∈ Z, w ≠ z.1 → f w = 0 := fun z =>
    exists_function_values P₀ (c p₀).exists_point_mem (fun w hw => (hg₀Z.mem_toFinset.1 hw).1) z.2
  choose f₀ hf₀ hf₀m hf₀1 hf₀0 using hinterp
  choose n hn using fun (z : Z) i =>
    exists_neg_le_meromorphicOrderAt (f₀ z ∘ (P₀.coord i).symm) 0
  set M : PointIndex S m → ℕ := fun i => d + ∑ z : Z, n z i
  have hM : ∀ z i, n z i ≤ M i := fun z i =>
    le_add_left (Finset.single_le_sum (f := fun z => n z i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ z))
  choose F hF hFQ hFeq using fun z : Z => hd M (fun i => Nat.le_add_right _ _) (f₀ z) (hf₀ z)
    fun i => exists_analyticAt_div_pow (hf₀m z i)
      (le_trans (WithTop.coe_le_coe.2 (by have := hM z i; omega)) (hn z i))
  -- one set of parameters
  set J₁ : Set P := V ∩ D ∩ ⋂ i, W i
  have hJ₁ : IsOpen J₁ := (hV.inter hD).inter (isOpen_iInter_of_finite hW)
  have hpJ₁ : p₀ ∈ J₁ := ⟨⟨hpV, hpD⟩, mem_iInter.2 hpW⟩
  have hJU : J₁ ⊆ U := fun p hp => hVU hp.1.1
  have hcm : ∀ y : Z, ∀ p ∈ J₁, x y p ∉ range (c p).point ∧ x y p ∈ (e y).source := fun y p hp =>
    ⟨((hx p hp.1.1).2.1 y y.2).1, ((hx p hp.1.1).2.1 y y.2).2.1⟩
  let A : P → Matrix Z Z ℂ := fun p => Matrix.of fun y z => F z p (x y p)
  have hA : ∀ y z, ContDiffOn ℝ ∞ (fun p => A p y z) J₁ := fun y z =>
    contMDiffOn_iff_contDiffOn.1 ((hF z).contMDiffOn.comp
      (contMDiffOn_id.prodMk ((hxe y y.2).2.2.1.mono fun p hp => hp.1.1))
      fun p hp => ⟨hJU hp, (hcm y p hp).1⟩)
  have hA₀ : A p₀ = 1 := by
    ext y z
    show F z p₀ (x y p₀) = _
    rw [(hxe y y.2).2.2.2, hFeq z (hg₀Z.mem_toFinset.1 y.2).1]
    by_cases h : y = z
    · subst h
      rw [Matrix.one_apply_eq]
      exact hf₀1 y
    · rw [Matrix.one_apply_ne h]
      exact hf₀0 z y y.2 fun h' => h (Subtype.ext h')
  have hdd : ContDiffOn ℝ ∞ (fun p => (A p).det) J₁ := by
    simp only [Matrix.det_apply']
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun k _ => hA _ _)
  have hdet : ContinuousAt (fun p => (A p).det) p₀ :=
    hdd.continuousOn.continuousAt (hJ₁.mem_nhds hpJ₁)
  obtain ⟨J, hJs, hJ, hpJ⟩ := _root_.mem_nhds_iff.1 (inter_mem (hJ₁.mem_nhds hpJ₁)
    (hdet.eventually_ne (by rw [hA₀, Matrix.det_one]; exact one_ne_zero)))
  have hJ₁' : J ⊆ J₁ := fun p hp => (hJs hp).1
  refine ⟨Z, inferInstance, J, N, M, g, fun y => x y, fun y => e y, F, hpJ,
    fun i => by have := hkd' i; have := hNk i; omega,
    { isOpen := hJ
      isFunctionFamily := hg.mono fun p hp => hJU (hJ₁' hp)
      isFunctionFamily_interpolation := fun z => (hF z).mono fun p hp => hJU (hJ₁' hp)
      exists_reading := fun i => ?_
      contMDiffOn_chart := fun y => ⟨(hxe y y.2).1, (hxe y y.2).2.1⟩
      contMDiffOn_critical := fun y => (hxe y y.2).2.2.1.mono fun p hp => (hJ₁' hp).1.1
      critical_mem := fun y p hp => hcm y p (hJ₁' hp)
      not_bijective := fun y p hp => ((hx p (hJ₁' hp).1.1).2.1 y y.2).2.2.1
      isBigO := fun y p hp => ((hx p (hJ₁' hp).1.1).2.1 y y.2).2.2.2
      exists_eq := fun p hp y' hy' hb => ?_
      injective := fun p hp => Matrix.mulVec_injective_iff_isUnit.2
        ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (hJs hp).2)) }, hgQ, hFQ⟩
  · have hsub : J ×ˢ ball (0 : ℂ) (r i) ⊆ W i ×ˢ ball (0 : ℂ) (r i) :=
      prod_mono (fun p hp => mem_iInter.1 (hJ₁' hp).2 i) subset_rfl
    exact ⟨r i, H i, K i, hr i, (hH i).mono hsub, fun p hp => hHd i p (mem_iInter.1 (hJ₁' hp).2 i),
      (hK i).mono hsub, fun p hp => hKd i p (mem_iInter.1 (hJ₁' hp).2 i),
      fun a ha => hK0 i a (hsub ha), fun p hp => hread i p (mem_iInter.1 (hJ₁' hp).2 i)⟩
  · obtain ⟨y, hy, h⟩ := (hx p (hJ₁' hp).1.1).2.2 y' hy' hb
    exact ⟨⟨y, hy⟩, h⟩

/-- **Frames exist**, with poles of any order or higher.  The extension of functions to families
is a hypothesis. -/
theorem IsSmoothFamily.exists_isCriticalFrame (hc : IsSmoothFamily c) (p₀ : P)
    (hext : ∃ (d : ℕ) (U : Set P), IsOpen U ∧ p₀ ∈ U ∧
      ∀ (N : PointIndex S m → ℕ), (∀ i, d ≤ N i) → ∀ f : S.surface.carrier → ℂ,
        (c p₀).complexStructure.IsHolomorphicOn f (range (c p₀).point)ᶜ →
        (∀ i, ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧
          ∀ᶠ s in 𝓝[≠] (0 : ℂ), f ((c p₀).coordInv i s) = G s / s ^ N i) →
        ∃ F, IsFunctionFamily c U N F ∧ EqOn (F p₀) f (range (c p₀).point)ᶜ) (d₁ : ℕ) :
    ∃ (κ : Type) (_ : Fintype κ) (J : Set P) (N M : PointIndex S m → ℕ)
      (g : P → S.surface.carrier → ℂ) (x : κ → P → S.surface.carrier)
      (e : κ → OpenPartialHomeomorph S.surface.carrier ℂ) (F : κ → P → S.surface.carrier → ℂ),
      p₀ ∈ J ∧ (∀ i, d₁ ≤ N i) ∧ IsCriticalFrame c J N M g x e F := by
  obtain ⟨d, U, hU, hpU, hd⟩ := hext
  obtain ⟨κ, _, J, N, M, g, x, e, F, hpJ, hN, h, -⟩ := hc.exists_isCriticalFrame_of p₀
    (fun _ => True) ⟨d, U, hU, hpU, fun N hN f hf hpol =>
      (hd N hN f hf hpol).imp fun _ hF => ⟨hF.1, trivial, hF.2⟩⟩ d₁
  exact ⟨κ, inferInstance, J, N, M, g, x, e, F, hpJ, hN, h⟩

end PointedCurve

end FarTopology.ConformalBlocks

end
