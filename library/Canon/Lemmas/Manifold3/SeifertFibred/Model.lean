import Canon.Manifold3.SeifertFibred
import Canon.Lemmas.Manifold3.ComplexSphere
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# The fibred solid torus: lemmas

Lemmas on `Manifold3.fibredSolidTorus p q`, the partition of the solid torus `D² × S¹` into the
orbits of the circle action `θ • (z, w) = (θ ^ p * z, θ ^ q * w)`.
-/

open scoped Topology

namespace Manifold3

/-- The action of the unit circle on the solid torus `D² × S¹` whose orbits are the fibres of the
fibred solid torus of type `(p, q)`: `θ • (z, w) = (θ ^ p * z, θ ^ q * w)`. -/
noncomputable def solidTorusAct (p q : ℤ) (θ : Circle)
    (x : Metric.closedBall (0 : ℂ) 1 × Circle) : Metric.closedBall (0 : ℂ) 1 × Circle :=
  (⟨(θ ^ p : Circle) * (x.1 : ℂ), by
      rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
      exact mem_closedBall_zero_iff.mp x.1.2⟩, θ ^ q * x.2)

/-- First coordinate of the circle action on the solid torus. -/
theorem solidTorusAct_fst (p q : ℤ) (θ : Circle) (x : Metric.closedBall (0 : ℂ) 1 × Circle) :
    ((solidTorusAct p q θ x).1 : ℂ) = (θ ^ p : Circle) * (x.1 : ℂ) := rfl

/-- Second coordinate of the circle action on the solid torus. -/
theorem solidTorusAct_snd (p q : ℤ) (θ : Circle) (x : Metric.closedBall (0 : ℂ) 1 × Circle) :
    (solidTorusAct p q θ x).2 = θ ^ q * x.2 := rfl

/-- Two points of the solid torus lie on one fibre of type `(p, q)` exactly when the circle
action carries the first to the second. -/
theorem fibredSolidTorus_rel_iff {p q : ℤ} {x y : Metric.closedBall (0 : ℂ) 1 × Circle} :
    (fibredSolidTorus p q).r x y ↔ ∃ θ : Circle, y = solidTorusAct p q θ x := by
  constructor
  · rintro ⟨θ, h₁, h₂⟩
    exact ⟨θ, Prod.ext (Subtype.ext h₁) h₂⟩
  · rintro ⟨θ, rfl⟩
    exact ⟨θ, rfl, rfl⟩

/-- The unit of the circle acts trivially. -/
theorem solidTorusAct_one (p q : ℤ) (x : Metric.closedBall (0 : ℂ) 1 × Circle) :
    solidTorusAct p q 1 x = x := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · simp [solidTorusAct_fst]
  · simp [solidTorusAct_snd]

/-- The circle action on the solid torus is multiplicative. -/
theorem solidTorusAct_mul (p q : ℤ) (θ η : Circle) (x : Metric.closedBall (0 : ℂ) 1 × Circle) :
    solidTorusAct p q (θ * η) x = solidTorusAct p q θ (solidTorusAct p q η x) := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · simp only [solidTorusAct_fst, mul_zpow, Circle.coe_mul, mul_assoc]
  · simp only [solidTorusAct_snd, mul_zpow, mul_assoc]

/-- Acting by `θ` undoes acting by `θ⁻¹`. -/
theorem solidTorusAct_act_inv (p q : ℤ) (θ : Circle) (x : Metric.closedBall (0 : ℂ) 1 × Circle) :
    solidTorusAct p q θ (solidTorusAct p q θ⁻¹ x) = x := by
  rw [← solidTorusAct_mul, mul_inv_cancel, solidTorusAct_one]

/-- The inclusion of the unit circle in `ℂ` is continuous. -/
theorem continuous_circleCoe : Continuous fun θ : Circle => (θ : ℂ) :=
  continuous_subtype_val

/-- The circle action on the solid torus is jointly continuous. -/
theorem continuous_solidTorusAct (p q : ℤ) :
    Continuous fun a : Circle × (Metric.closedBall (0 : ℂ) 1 × Circle) =>
      solidTorusAct p q a.1 a.2 := by
  refine Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_
  · exact (continuous_circleCoe.comp ((continuous_zpow p).comp continuous_fst)).mul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
  · exact ((continuous_zpow q).comp continuous_fst).mul (continuous_snd.comp continuous_snd)

/-- The norm of the disc coordinate is constant along the fibres. -/
theorem norm_fst_eq_of_rel {p q : ℤ} {x y : Metric.closedBall (0 : ℂ) 1 × Circle}
    (h : (fibredSolidTorus p q).r x y) : ‖(y.1 : ℂ)‖ = ‖(x.1 : ℂ)‖ := by
  obtain ⟨θ, h₁, -⟩ := h
  rw [h₁, norm_mul, Circle.norm_coe, one_mul]

/-- Every element of the circle has a `q`-th root, for `q ≠ 0`. -/
theorem exists_zpow_eq {q : ℤ} (hq : q ≠ 0) (w : Circle) : ∃ θ : Circle, θ ^ q = w := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective w
  refine ⟨Circle.exp (t / q), ?_⟩
  rw [← Circle.exp_zsmul, zsmul_eq_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hq)]

/-- For `q ≠ 0` the core `{0} × S¹` of the solid torus is a single fibre. -/
theorem fibredSolidTorus_rel_core {p q : ℤ} (hq : q ≠ 0) (w : Circle)
    (y : Metric.closedBall (0 : ℂ) 1 × Circle) :
    (fibredSolidTorus p q).r (⟨0, by simp⟩, w) y ↔ (y.1 : ℂ) = 0 := by
  constructor
  · rintro ⟨θ, h₁, -⟩
    simpa using h₁
  · intro h
    obtain ⟨θ, hθ⟩ := exists_zpow_eq hq (y.2 / w)
    exact ⟨θ, by simpa using h, by rw [hθ, div_mul_cancel]⟩

/-- An element of a group killed by two coprime powers is trivial. -/
theorem eq_one_of_zpow_eq_one {G : Type*} [Group G] {p q : ℤ} (h : IsCoprime p q) {θ : G}
    (hp : θ ^ p = 1) (hq : θ ^ q = 1) : θ = 1 := by
  obtain ⟨a, b, hab⟩ := h
  calc θ = θ ^ (a * p + b * q) := by rw [hab, zpow_one]
    _ = 1 := by rw [zpow_add, zpow_mul', zpow_mul', hp, hq, one_zpow, one_zpow, one_mul]

/-- For coprime `p`, `q` the circle acts freely away from the core of the solid torus. -/
theorem solidTorusAct_injective {p q : ℤ} (hpq : IsCoprime p q)
    {x : Metric.closedBall (0 : ℂ) 1 × Circle} (hx : (x.1 : ℂ) ≠ 0) :
    Function.Injective fun θ : Circle => solidTorusAct p q θ x := by
  intro θ η h
  have h₁ : ((θ ^ p : Circle) : ℂ) * (x.1 : ℂ) = ((η ^ p : Circle) : ℂ) * (x.1 : ℂ) :=
    congrArg (fun y : Metric.closedBall (0 : ℂ) 1 × Circle => (y.1 : ℂ)) h
  have h₂ : θ ^ q * x.2 = η ^ q * x.2 :=
    congrArg (fun y : Metric.closedBall (0 : ℂ) 1 × Circle => y.2) h
  have h₃ : θ ^ p = η ^ p := Circle.coe_injective (mul_right_cancel₀ hx h₁)
  have h₄ : θ ^ q = η ^ q := mul_right_cancel h₂
  have h₅ : θ / η = 1 := by
    refine eq_one_of_zpow_eq_one hpq ?_ ?_
    · rw [div_zpow, h₃, div_self']
    · rw [div_zpow, h₄, div_self']
  exact div_eq_one.mp h₅

/-- For coprime `p`, `q` with `q ≠ 0`, every fibre of the fibred solid torus of type `(p, q)` is
homeomorphic to the circle. -/
theorem fibredSolidTorus_isCircle {p q : ℤ} (hpq : IsCoprime p q) (hq : q ≠ 0) :
    ∀ c ∈ (fibredSolidTorus p q).classes, Nonempty (c ≃ₜ Circle) := by
  rintro c ⟨x, rfl⟩
  by_cases hx : (x.1 : ℂ) = 0
  · have hx' : x = (⟨0, by simp⟩, x.2) := Prod.ext (Subtype.ext hx) rfl
    have hmem : ∀ y : Metric.closedBall (0 : ℂ) 1 × Circle,
        (fibredSolidTorus p q).r y x ↔ (y.1 : ℂ) = 0 := by
      intro y
      rw [hx']
      exact ⟨fun h => (fibredSolidTorus_rel_core hq _ _).mp ((fibredSolidTorus p q).symm h),
        fun h => (fibredSolidTorus p q).symm ((fibredSolidTorus_rel_core hq _ _).mpr h)⟩
    refine ⟨{ toFun := fun y => y.1.2
              invFun := fun w => ⟨(⟨0, by simp⟩, w), (hmem _).mpr rfl⟩
              left_inv := ?_
              right_inv := fun w => rfl
              continuous_toFun := continuous_snd.comp continuous_subtype_val
              continuous_invFun := Continuous.subtype_mk (by fun_prop) _ }⟩
    rintro ⟨y, hy⟩
    exact Subtype.ext (Prod.ext (Subtype.ext ((hmem y).mp hy).symm) rfl)
  · let f : Circle → {y | (fibredSolidTorus p q).r y x} := fun θ =>
      ⟨solidTorusAct p q θ x, (fibredSolidTorus p q).symm (fibredSolidTorus_rel_iff.mpr ⟨θ, rfl⟩)⟩
    have hf : Continuous f :=
      Continuous.subtype_mk ((continuous_solidTorusAct p q).comp (Continuous.prodMk_left x)) _
    have hinj : Function.Injective f := fun θ η h =>
      solidTorusAct_injective hpq hx (congrArg Subtype.val h)
    have hsurj : Function.Surjective f := by
      rintro ⟨y, hy⟩
      obtain ⟨θ, rfl⟩ := fibredSolidTorus_rel_iff.mp ((fibredSolidTorus p q).symm hy)
      exact ⟨θ, rfl⟩
    exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩) hf).symm⟩

/-- The `q`-th power map of the circle is open, for `q ≠ 0`. -/
theorem isOpenMap_circle_zpow {q : ℤ} (hq : q ≠ 0) : IsOpenMap fun θ : Circle => θ ^ q := by
  have : NeZero q := ⟨hq⟩
  exact (IsQuotientCoveringMap.isCoveringMap _ _
    (Circle.isQuotientCoveringMap_zpow q)).isLocalHomeomorph.isOpenMap

/-- Near `1` the only `q`-th root of unity of the circle is `1` itself, for `q ≠ 0`. -/
theorem exists_dist_lt_zpow_eq_one {q : ℤ} (hq : q ≠ 0) :
    ∃ δ > 0, ∀ ξ : Circle, dist ξ 1 < δ → ξ ^ q = 1 → ξ = 1 := by
  have : NeZero q := ⟨hq⟩
  obtain ⟨e, h1, he⟩ := (IsQuotientCoveringMap.isCoveringMap _ _
    (Circle.isQuotientCoveringMap_zpow q)).isLocalHomeomorph 1
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp e.open_source 1 h1
  refine ⟨δ, hδ, fun ξ hξ hξq => ?_⟩
  refine e.injOn (hball (Metric.mem_ball.mpr hξ)) h1 ?_
  have h2 := congrFun he ξ
  have h3 := congrFun he 1
  rw [← h2, ← h3, hξq, one_zpow]

/-- In the fibred solid torus of type `(p, q)`, `q ≠ 0`, every neighbourhood of a point of the
core that is a union of fibres contains a smaller solid torus around the core, which is a
neighbourhood of the core and again a fibred solid torus of type `(p, q)`. -/
theorem exists_fibredSolidTorus_subset_of_core {p q : ℤ} (hpq : IsCoprime p q) (hq : q ≠ 0)
    (x₀ : Metric.closedBall (0 : ℂ) 1 × Circle) (hx₀ : (x₀.1 : ℂ) = 0)
    {W : Set (Metric.closedBall (0 : ℂ) 1 × Circle)} (hW : W ∈ 𝓝 x₀)
    (hsat : ∀ a ∈ W, ∀ b, (fibredSolidTorus p q).r a b → b ∈ W) :
    ∃ (N : Set (Metric.closedBall (0 : ℂ) 1 × Circle)) (p' q' : ℤ)
      (e : N ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle),
      N ⊆ W ∧ N ∈ 𝓝ˢ {y | (fibredSolidTorus p q).r y x₀} ∧
      (∀ a ∈ N, ∀ b, (fibredSolidTorus p q).r a b → b ∈ N) ∧ IsCoprime p' q' ∧ q' ≠ 0 ∧
      Setoid.comap Subtype.val (fibredSolidTorus p q) =
        Setoid.comap e (fibredSolidTorus p' q') := by
  have hcont : Continuous fun z : Metric.closedBall (0 : ℂ) 1 => (z, x₀.2) := by fun_prop
  have h1 : (fun z : Metric.closedBall (0 : ℂ) 1 => (z, x₀.2)) ⁻¹' W ∈ 𝓝 x₀.1 :=
    hcont.continuousAt.preimage_mem_nhds hW
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.mem_nhds_iff.mp h1
  obtain ⟨ε, hε, hε1, hεε⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε < ε₁ :=
    ⟨min (ε₁ / 2) 1, by positivity, min_le_right _ _, (min_le_left _ _).trans_lt (by linarith)⟩
  have hslice : ∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ ≤ ε → (z, x₀.2) ∈ W := by
    intro z hz
    refine hball (Metric.mem_ball.mpr ?_)
    rw [Subtype.dist_eq, hx₀, dist_zero_right]
    exact hz.trans_lt hεε
  let N : Set (Metric.closedBall (0 : ℂ) 1 × Circle) := {x | ‖(x.1 : ℂ)‖ ≤ ε}
  have hNsat : ∀ a ∈ N, ∀ b, (fibredSolidTorus p q).r a b → b ∈ N := by
    intro a ha b hab
    change ‖(b.1 : ℂ)‖ ≤ ε
    rw [norm_fst_eq_of_rel hab]
    exact ha
  have hNW : N ⊆ W := by
    intro x hx
    obtain ⟨θ, hθ⟩ := exists_zpow_eq hq (x.2 / x₀.2)
    have hrel : (fibredSolidTorus p q).r (solidTorusAct p q θ⁻¹ x) x :=
      (fibredSolidTorus p q).symm (fibredSolidTorus_rel_iff.mpr ⟨θ⁻¹, rfl⟩)
    refine hsat _ ?_ x hrel
    have h2 : (solidTorusAct p q θ⁻¹ x).2 = x₀.2 := by
      rw [solidTorusAct_snd, inv_zpow, hθ, inv_div, div_mul_cancel]
    have h3 : solidTorusAct p q θ⁻¹ x = ((solidTorusAct p q θ⁻¹ x).1, x₀.2) := Prod.ext rfl h2
    rw [h3]
    refine hslice _ ?_
    rw [solidTorusAct_fst, norm_mul, Circle.norm_coe, one_mul]
    exact hx
  have hNnhds : N ∈ 𝓝ˢ {y | (fibredSolidTorus p q).r y x₀} := by
    have hopen : IsOpen {x : Metric.closedBall (0 : ℂ) 1 × Circle | ‖(x.1 : ℂ)‖ < ε} :=
      isOpen_lt (by fun_prop) continuous_const
    refine Filter.mem_of_superset (hopen.mem_nhdsSet.mpr ?_) fun x hx => le_of_lt (α := ℝ) hx
    intro y hy
    change ‖(y.1 : ℂ)‖ < ε
    rw [← norm_fst_eq_of_rel hy, hx₀, norm_zero]
    exact hε
  have hεne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  let e : N ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle :=
    { toFun := fun x => (⟨(x.1.1 : ℂ) / ε, by
          rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hε.le,
            div_le_one hε]
          exact x.2⟩, x.1.2)
      invFun := fun y => ⟨(⟨ε * (y.1 : ℂ), by
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
          exact mul_le_one₀ hε1 (norm_nonneg _) (mem_closedBall_zero_iff.mp y.1.2)⟩, y.2), by
          change ‖(ε : ℂ) * (y.1 : ℂ)‖ ≤ ε
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
          exact mul_le_of_le_one_right hε.le (mem_closedBall_zero_iff.mp y.1.2)⟩
      left_inv := by
        rintro ⟨x, hx⟩
        refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
        change (ε : ℂ) * ((x.1 : ℂ) / ε) = x.1
        field_simp
      right_inv := by
        intro y
        refine Prod.ext (Subtype.ext ?_) rfl
        change (ε : ℂ) * (y.1 : ℂ) / ε = y.1
        field_simp
      continuous_toFun := by
        refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (by fun_prop)
        exact (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).div_const _
      continuous_invFun := by
        refine Continuous.subtype_mk
          (Continuous.prodMk (Continuous.subtype_mk ?_ _) (by fun_prop)) _
        exact continuous_const.mul (continuous_subtype_val.comp continuous_fst) }
  refine ⟨N, p, q, e, hNW, hNnhds, hNsat, hpq, hq, ?_⟩
  ext a b
  simp only [Setoid.comap_rel]
  constructor
  · rintro ⟨θ, h₁, h₂⟩
    refine ⟨θ, ?_, h₂⟩
    change (b.1.1 : ℂ) / ε = (θ ^ p : Circle) * ((a.1.1 : ℂ) / ε)
    rw [h₁, mul_div_assoc]
  · rintro ⟨θ, h₁, h₂⟩
    refine ⟨θ, ?_, h₂⟩
    have h₃ : (b.1.1 : ℂ) / ε = (θ ^ p : Circle) * ((a.1.1 : ℂ) / ε) := h₁
    field_simp at h₃
    exact h₃

/-- The map `(z, η) ↦ η • (z, w₀)` from `D² × S¹` to the solid torus is open, for `q ≠ 0`. -/
theorem isOpenMap_solidTorusAct_slice (p : ℤ) {q : ℤ} (hq : q ≠ 0) (w₀ : Circle) :
    IsOpenMap fun a : Metric.closedBall (0 : ℂ) 1 × Circle => solidTorusAct p q a.2 (a.1, w₀) := by
  let Φ₁ : Metric.closedBall (0 : ℂ) 1 × Circle ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle :=
    { toFun := fun a => ((solidTorusAct p q a.2 (a.1, w₀)).1, a.2)
      invFun := fun a => ((solidTorusAct p q a.2⁻¹ (a.1, w₀)).1, a.2)
      left_inv := by
        intro a
        refine Prod.ext (Subtype.ext ?_) rfl
        change ((a.2⁻¹ ^ p : Circle) : ℂ) * (((a.2 ^ p : Circle) : ℂ) * (a.1 : ℂ)) = a.1
        rw [← mul_assoc, ← Circle.coe_mul, inv_zpow, inv_mul_cancel, Circle.coe_one, one_mul]
      right_inv := by
        intro a
        refine Prod.ext (Subtype.ext ?_) rfl
        change ((a.2 ^ p : Circle) : ℂ) * (((a.2⁻¹ ^ p : Circle) : ℂ) * (a.1 : ℂ)) = a.1
        rw [← mul_assoc, ← Circle.coe_mul, inv_zpow, mul_inv_cancel, Circle.coe_one, one_mul]
      continuous_toFun := by
        refine Continuous.prodMk (continuous_fst.comp ?_) continuous_snd
        exact (continuous_solidTorusAct p q).comp
          (continuous_snd.prodMk (continuous_fst.prodMk continuous_const))
      continuous_invFun := by
        refine Continuous.prodMk (continuous_fst.comp ?_) continuous_snd
        exact (continuous_solidTorusAct p q).comp
          ((continuous_inv.comp continuous_snd).prodMk (continuous_fst.prodMk continuous_const)) }
  have h2 : IsOpenMap (Prod.map (id : Metric.closedBall (0 : ℂ) 1 → Metric.closedBall (0 : ℂ) 1)
      fun η : Circle => η ^ q * w₀) :=
    IsOpenMap.prodMap IsOpenMap.id
      ((Homeomorph.mulRight w₀).isOpenMap.comp (isOpenMap_circle_zpow hq))
  exact h2.comp Φ₁.isOpenMap

/-- In the fibred solid torus of type `(p, q)`, with `p`, `q` coprime and `q ≠ 0`, every
neighbourhood of a point off the core that is a union of fibres contains a neighbourhood of the
fibre through that point which is a union of fibres and a fibred solid torus of type `(0, 1)`:
the fibres off the core are regular. -/
theorem exists_fibredSolidTorus_subset_of_regular {p q : ℤ} (hpq : IsCoprime p q) (hq : q ≠ 0)
    (x₀ : Metric.closedBall (0 : ℂ) 1 × Circle) (hx₀ : (x₀.1 : ℂ) ≠ 0)
    {W : Set (Metric.closedBall (0 : ℂ) 1 × Circle)} (hW : W ∈ 𝓝 x₀)
    (hsat : ∀ a ∈ W, ∀ b, (fibredSolidTorus p q).r a b → b ∈ W) :
    ∃ (N : Set (Metric.closedBall (0 : ℂ) 1 × Circle)) (p' q' : ℤ)
      (e : N ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle),
      N ⊆ W ∧ N ∈ 𝓝ˢ {y | (fibredSolidTorus p q).r y x₀} ∧
      (∀ a ∈ N, ∀ b, (fibredSolidTorus p q).r a b → b ∈ N) ∧ IsCoprime p' q' ∧ q' ≠ 0 ∧
      Setoid.comap Subtype.val (fibredSolidTorus p q) =
        Setoid.comap e (fibredSolidTorus p' q') := by
  obtain ⟨δ, hδ, hδinj⟩ := exists_dist_lt_zpow_eq_one hq
  have hcont : Continuous fun z : Metric.closedBall (0 : ℂ) 1 => (z, x₀.2) := by fun_prop
  have h1 : (fun z : Metric.closedBall (0 : ℂ) 1 => (z, x₀.2)) ⁻¹' W ∈ 𝓝 x₀.1 :=
    hcont.continuousAt.preimage_mem_nhds hW
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.mem_nhds_iff.mp h1
  have hr₀ : 0 < ‖(x₀.1 : ℂ)‖ := norm_pos_iff.mpr hx₀
  have hr₁ : ‖(x₀.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp x₀.1.2
  obtain ⟨ε, hε, hεr, hεδ, hεε⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ‖(x₀.1 : ℂ)‖ / 2 ∧
      4 * ε < δ * ‖(x₀.1 : ℂ)‖ ∧ ε < ε₁ := by
    refine ⟨min (min (ε₁ / 2) (‖(x₀.1 : ℂ)‖ / 2)) (δ * ‖(x₀.1 : ℂ)‖ / 8), ?_, ?_, ?_, ?_⟩
    · positivity
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · have h := min_le_right (min (ε₁ / 2) (‖(x₀.1 : ℂ)‖ / 2)) (δ * ‖(x₀.1 : ℂ)‖ / 8)
      have h' : 0 < δ * ‖(x₀.1 : ℂ)‖ := by positivity
      linarith
    · have h := (min_le_left (min (ε₁ / 2) (‖(x₀.1 : ℂ)‖ / 2)) (δ * ‖(x₀.1 : ℂ)‖ / 8)).trans
        (min_le_left _ _)
      linarith
  -- the key injectivity statement
  have hinj : ∀ z z' : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ) - x₀.1‖ ≤ ε → ‖(z' : ℂ) - x₀.1‖ ≤ ε →
      ∀ η η' : Circle, solidTorusAct p q η (z, x₀.2) = solidTorusAct p q η' (z', x₀.2) →
        z = z' ∧ η = η' := by
    intro z z' hz hz' η η' h
    have h₁ : ((η ^ p : Circle) : ℂ) * (z : ℂ) = ((η' ^ p : Circle) : ℂ) * (z' : ℂ) :=
      congrArg (fun y : Metric.closedBall (0 : ℂ) 1 × Circle => (y.1 : ℂ)) h
    have h₂ : η ^ q * x₀.2 = η' ^ q * x₀.2 :=
      congrArg (fun y : Metric.closedBall (0 : ℂ) 1 × Circle => y.2) h
    have h₃ : η ^ q = η' ^ q := mul_right_cancel h₂
    have h₄ : (η' / η) ^ q = 1 := by rw [div_zpow, h₃, div_self']
    have h₅ : (z : ℂ) = (((η' / η) ^ p : Circle) : ℂ) * (z' : ℂ) := by
      have hne : ((η ^ p : Circle) : ℂ) ≠ 0 := Circle.coe_ne_zero _
      rw [div_zpow, Circle.coe_div, div_mul_eq_mul_div, ← h₁, mul_div_cancel_left₀ _ hne]
    have h₆ : ((η' / η) ^ p) ^ q = 1 := by rw [← zpow_mul, mul_comm, zpow_mul, h₄, one_zpow]
    have h₇ : (η' / η) ^ p = 1 := by
      by_contra hne
      have hdist : δ ≤ dist ((η' / η) ^ p) 1 := by
        by_contra hlt
        exact hne (hδinj _ (not_le.mp hlt) h₆)
      have hd : dist ((η' / η) ^ p) (1 : Circle) = ‖(((η' / η) ^ p : Circle) : ℂ) - 1‖ := by
        rw [← dist_eq_norm]
        rfl
      rw [hd] at hdist
      have hz'norm : ‖(x₀.1 : ℂ)‖ / 2 ≤ ‖(z' : ℂ)‖ := by
        have := norm_sub_norm_le (x₀.1 : ℂ) (z' : ℂ)
        rw [norm_sub_rev] at this
        linarith
      have hzz' : ‖(z : ℂ) - z'‖ ≤ 2 * ε := by
        calc ‖(z : ℂ) - z'‖ = ‖((z : ℂ) - x₀.1) - ((z' : ℂ) - x₀.1)‖ := by ring_nf
          _ ≤ ‖(z : ℂ) - x₀.1‖ + ‖(z' : ℂ) - x₀.1‖ := norm_sub_le _ _
          _ ≤ 2 * ε := by linarith
      have hzz'' : ‖(z : ℂ) - z'‖ = ‖(((η' / η) ^ p : Circle) : ℂ) - 1‖ * ‖(z' : ℂ)‖ := by
        rw [← norm_mul, sub_mul, one_mul, ← h₅]
      have hge : δ * (‖(x₀.1 : ℂ)‖ / 2) ≤ ‖(z : ℂ) - z'‖ := by
        rw [hzz'']
        exact mul_le_mul hdist hz'norm (by positivity) (norm_nonneg _)
      linarith
    have h₈ : η' / η = 1 := eq_one_of_zpow_eq_one hpq h₇ h₄
    have h₉ : η = η' := (div_eq_one.mp h₈).symm
    refine ⟨Subtype.ext ?_, h₉⟩
    rw [h₅, h₇, Circle.coe_one, one_mul]
  -- the slice and the parametrisation of its saturation
  let Dc : Set ℂ := Metric.closedBall (x₀.1 : ℂ) ε ∩ Metric.closedBall 0 1
  let m : Dc × Circle → Metric.closedBall (0 : ℂ) 1 × Circle := fun a =>
    solidTorusAct p q a.2 (⟨a.1, a.1.2.2⟩, x₀.2)
  have hm_cont : Continuous m := by
    refine (continuous_solidTorusAct p q).comp (continuous_snd.prodMk (Continuous.prodMk ?_ ?_))
    · exact Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) _
    · exact continuous_const
  have hm_inj : Function.Injective m := by
    rintro ⟨⟨z, hz⟩, η⟩ ⟨⟨z', hz'⟩, η'⟩ h
    have hz1 : ‖z - (x₀.1 : ℂ)‖ ≤ ε := by simpa [dist_eq_norm] using hz.1
    have hz2 : ‖z' - (x₀.1 : ℂ)‖ ≤ ε := by simpa [dist_eq_norm] using hz'.1
    obtain ⟨h1, h2⟩ := hinj ⟨z, hz.2⟩ ⟨z', hz'.2⟩ hz1 hz2 η η' h
    have h3 : z = z' := congrArg Subtype.val h1
    subst h3
    subst h2
    rfl
  let N : Set (Metric.closedBall (0 : ℂ) 1 × Circle) := Set.range m
  have hNW : N ⊆ W := by
    rintro _ ⟨⟨⟨z, hz⟩, η⟩, rfl⟩
    refine hsat _ ?_ _ (fibredSolidTorus_rel_iff.mpr ⟨η, rfl⟩)
    refine hball (Metric.mem_ball.mpr ?_)
    rw [Subtype.dist_eq]
    exact (Metric.mem_closedBall.mp hz.1).trans_lt hεε
  have hNsat : ∀ a ∈ N, ∀ b, (fibredSolidTorus p q).r a b → b ∈ N := by
    rintro _ ⟨⟨z, η⟩, rfl⟩ b hab
    obtain ⟨θ, rfl⟩ := fibredSolidTorus_rel_iff.mp hab
    exact ⟨(z, θ * η), solidTorusAct_mul p q θ η _⟩
  have hNnhds : N ∈ 𝓝ˢ {y | (fibredSolidTorus p q).r y x₀} := by
    rw [mem_nhdsSet_iff_forall]
    intro y hy
    obtain ⟨θ, rfl⟩ := fibredSolidTorus_rel_iff.mp ((fibredSolidTorus p q).symm hy)
    have hopen : IsOpen {a : Metric.closedBall (0 : ℂ) 1 × Circle | dist a.1 x₀.1 < ε} :=
      isOpen_lt (by fun_prop) continuous_const
    have hmem : {a : Metric.closedBall (0 : ℂ) 1 × Circle | dist a.1 x₀.1 < ε} ∈
        𝓝 ((x₀.1, θ) : Metric.closedBall (0 : ℂ) 1 × Circle) :=
      hopen.mem_nhds (by simpa using hε)
    have himg := (isOpenMap_solidTorusAct_slice p hq x₀.2).image_mem_nhds hmem
    refine Filter.mem_of_superset himg ?_
    rintro _ ⟨a, ha, rfl⟩
    have ha' : (a.1 : ℂ) ∈ Dc := by
      refine ⟨?_, a.1.2⟩
      rw [Metric.mem_closedBall, ← Subtype.dist_eq]
      exact le_of_lt ha
    exact ⟨(⟨a.1, ha'⟩, a.2), rfl⟩
  -- the slice is a disc
  have hDc_compact : IsCompact Dc :=
    (isCompact_closedBall _ _).inter_right Metric.isClosed_closedBall
  have : CompactSpace Dc := isCompact_iff_compactSpace.mp hDc_compact
  have hDc_closed : IsClosed Dc := Metric.isClosed_closedBall.inter Metric.isClosed_closedBall
  obtain ⟨e₀, -, he₀, -⟩ := exists_homeomorph_image_eq (s := Dc)
    (t := Metric.closedBall (0 : ℂ) 1)
    ((convex_closedBall _ _).inter (convex_closedBall _ _))
    (by
      refine ⟨((1 - ε / 2 : ℝ) : ℂ) * (x₀.1 : ℂ), ?_⟩
      rw [interior_inter, interior_closedBall _ hε.ne', interior_closedBall _ one_ne_zero]
      have h2 : |1 - ε / 2| = 1 - ε / 2 := abs_of_pos (by linarith)
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        have : ((1 - ε / 2 : ℝ) : ℂ) * (x₀.1 : ℂ) - x₀.1 = ((-(ε / 2) : ℝ) : ℂ) * x₀.1 := by
          push_cast
          ring
        rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
        nlinarith
      · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, h2]
        nlinarith)
    ((NormedSpace.isVonNBounded_iff ℝ).mpr
      (Metric.isBounded_closedBall.subset Set.inter_subset_left))
    (convex_closedBall _ _)
    (by rw [interior_closedBall _ one_ne_zero]; exact ⟨0, by simp⟩)
    ((NormedSpace.isVonNBounded_iff ℝ).mpr Metric.isBounded_closedBall)
  rw [hDc_closed.closure_eq, Metric.isClosed_closedBall.closure_eq] at he₀
  let g : Dc ≃ₜ Metric.closedBall (0 : ℂ) 1 := (e₀.image Dc).trans (Homeomorph.setCongr he₀)
  let hm : Dc × Circle ≃ₜ N :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective m hm_inj)
      (Continuous.subtype_mk hm_cont _)
  let e : N ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle :=
    hm.symm.trans (g.prodCongr (Homeomorph.refl Circle))
  refine ⟨N, 0, 1, e, hNW, hNnhds, hNsat, isCoprime_zero_left.mpr isUnit_one, one_ne_zero, ?_⟩
  ext a b
  simp only [Setoid.comap_rel]
  obtain ⟨u, rfl⟩ := hm.surjective a
  obtain ⟨v, rfl⟩ := hm.surjective b
  have hu : ((hm u : N) : Metric.closedBall (0 : ℂ) 1 × Circle) = m u := rfl
  have hv : ((hm v : N) : Metric.closedBall (0 : ℂ) 1 × Circle) = m v := rfl
  have heu : e (hm u) = (g u.1, u.2) := by
    change (g.prodCongr (Homeomorph.refl Circle)) (hm.symm (hm u)) = (g u.1, u.2)
    rw [Homeomorph.symm_apply_apply]
    rfl
  have hev : e (hm v) = (g v.1, v.2) := by
    change (g.prodCongr (Homeomorph.refl Circle)) (hm.symm (hm v)) = (g v.1, v.2)
    rw [Homeomorph.symm_apply_apply]
    rfl
  rw [hu, hv, heu, hev]
  constructor
  · intro h
    obtain ⟨θ, hθ⟩ := fibredSolidTorus_rel_iff.mp h
    have h3 : m v = m (u.1, θ * u.2) := by
      rw [hθ]
      exact (solidTorusAct_mul p q θ u.2 _).symm
    have h4 := hm_inj h3
    refine ⟨θ, ?_, ?_⟩
    · rw [h4]
      simp
    · rw [h4]
      simp
  · rintro ⟨θ, h₁, h₂⟩
    have h3 : g v.1 = g u.1 := by
      refine Subtype.ext ?_
      rw [h₁]
      simp
    have h4 : v.1 = u.1 := g.injective h3
    have h5 : v = (u.1, θ * u.2) := by
      refine Prod.ext h4 ?_
      rw [h₂]
      simp
    refine fibredSolidTorus_rel_iff.mpr ⟨θ, ?_⟩
    rw [h5]
    exact solidTorusAct_mul p q θ u.2 _

/-- In the fibred solid torus of type `(p, q)`, with `p`, `q` coprime and `q ≠ 0`, every
neighbourhood of a point that is a union of fibres contains a neighbourhood of the fibre through
that point which is a union of fibres and a fibred solid torus. -/
theorem exists_fibredSolidTorus_subset {p q : ℤ} (hpq : IsCoprime p q) (hq : q ≠ 0)
    (x₀ : Metric.closedBall (0 : ℂ) 1 × Circle)
    {W : Set (Metric.closedBall (0 : ℂ) 1 × Circle)} (hW : W ∈ 𝓝 x₀)
    (hsat : ∀ a ∈ W, ∀ b, (fibredSolidTorus p q).r a b → b ∈ W) :
    ∃ (N : Set (Metric.closedBall (0 : ℂ) 1 × Circle)) (p' q' : ℤ)
      (e : N ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle),
      N ⊆ W ∧ N ∈ 𝓝ˢ {y | (fibredSolidTorus p q).r y x₀} ∧
      (∀ a ∈ N, ∀ b, (fibredSolidTorus p q).r a b → b ∈ N) ∧ IsCoprime p' q' ∧ q' ≠ 0 ∧
      Setoid.comap Subtype.val (fibredSolidTorus p q) =
        Setoid.comap e (fibredSolidTorus p' q') := by
  by_cases hx₀ : (x₀.1 : ℂ) = 0
  · exact exists_fibredSolidTorus_subset_of_core hpq hq x₀ hx₀ hW hsat
  · exact exists_fibredSolidTorus_subset_of_regular hpq hq x₀ hx₀ hW hsat

/-! ### The meridian discs -/

/-- A point of the circle whose `q`-th power is `1`, `q ≠ 0`, is `exp (2πi k / q)` for an
integer `k`. -/
theorem exists_exp_of_zpow_eq_one {q : ℤ} (hq : q ≠ 0) {θ : Circle} (h : θ ^ q = 1) :
    ∃ k : ℤ, θ = Circle.exp (2 * Real.pi * k / q) := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective θ
  rw [← Circle.exp_zsmul, zsmul_eq_mul, Circle.exp_eq_one] at h
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  have hq' : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
  congr 1
  field_simp
  linarith

/-- Two points of one disc `D² × {w}` lie on one fibre of type `(p, q)`, `q ≠ 0`, exactly when
they differ by a rotation of the disc through a multiple of `2πp/q`. -/
theorem fibredSolidTorus_rel_iff_of_snd_eq {p q : ℤ} (hq : q ≠ 0)
    {x y : Metric.closedBall (0 : ℂ) 1 × Circle} (h : x.2 = y.2) :
    (fibredSolidTorus p q).r x y ↔
      ∃ k : ℤ, (y.1 : ℂ) = Circle.exp (2 * Real.pi * p / q * k) * (x.1 : ℂ) := by
  have hq' : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
  constructor
  · rintro ⟨θ, h₁, h₂⟩
    have hθ : θ ^ q = 1 := by
      rw [← h] at h₂
      exact (mul_eq_right.mp h₂.symm)
    obtain ⟨k, rfl⟩ := exists_exp_of_zpow_eq_one hq hθ
    refine ⟨k, ?_⟩
    rw [h₁, ← Circle.exp_zsmul, zsmul_eq_mul]
    congr 3
    field_simp
  · rintro ⟨k, hk⟩
    refine ⟨Circle.exp (2 * Real.pi * k / q), ?_, ?_⟩
    · rw [hk, ← Circle.exp_zsmul, zsmul_eq_mul]
      congr 3
      field_simp
    · rw [← Circle.exp_zsmul, zsmul_eq_mul, ← h]
      have : (q : ℝ) * (2 * Real.pi * k / q) = k * (2 * Real.pi) := by
        field_simp
      rw [this, Circle.exp_int_mul_two_pi, one_mul]

/-- The `q`-th roots of unity on the circle, `q ≠ 0`, are `|q|` in number. -/
theorem ncard_zpow_eq_one {q : ℤ} (hq : q ≠ 0) :
    {θ : Circle | θ ^ q = 1}.ncard = q.natAbs := by
  have hn : q.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hq
  have hζ := Circle.isPrimitiveRoot_exp_two_pi_div q.natAbs hn
  have hset : {θ : Circle | θ ^ q = 1} =
      (Subgroup.zpowers (Circle.exp (2 * Real.pi / q.natAbs)) : Set Circle) := by
    ext θ
    have h1 : θ ^ q = 1 ↔ θ ^ q.natAbs = 1 := by
      rcases Int.natAbs_eq q with h | h
      · rw [h, zpow_natCast, Int.natAbs_natCast]
      · rw [h, zpow_neg, zpow_natCast, inv_eq_one, Int.natAbs_neg, Int.natAbs_natCast]
    change θ ^ q = 1 ↔ _
    rw [h1]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := Circle.exists_zpow_exp_two_pi_div_eq hn h
      exact ⟨k, hk⟩
    · rintro ⟨k, rfl⟩
      rw [← zpow_natCast, ← zpow_mul, mul_comm k, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
  rw [hset, ← Nat.card_coe_set_eq]
  exact (Nat.card_zpowers _).trans hζ.eq_orderOf.symm

/-- For coprime `p`, `q` with `q ≠ 0`, the fibre of type `(p, q)` through a point `x` off the
core meets the disc through `x` in exactly `|q|` points. -/
theorem ncard_fibredSolidTorus_rel_disc {p q : ℤ} (hpq : IsCoprime p q) (hq : q ≠ 0)
    {x : Metric.closedBall (0 : ℂ) 1 × Circle} (hx : (x.1 : ℂ) ≠ 0) :
    {z : Metric.closedBall (0 : ℂ) 1 | (fibredSolidTorus p q).r x (z, x.2)}.ncard = q.natAbs := by
  have hset : {z : Metric.closedBall (0 : ℂ) 1 | (fibredSolidTorus p q).r x (z, x.2)} =
      (fun θ : Circle => (solidTorusAct p q θ x).1) '' {θ : Circle | θ ^ q = 1} := by
    ext z
    constructor
    · rintro ⟨θ, h₁, h₂⟩
      refine ⟨θ, ?_, Subtype.ext h₁.symm⟩
      exact mul_eq_right.mp h₂.symm
    · rintro ⟨θ, hθ, rfl⟩
      refine ⟨θ, rfl, ?_⟩
      have hθ' : θ ^ q = 1 := hθ
      rw [hθ', one_mul]
  have hinj : Set.InjOn (fun θ : Circle => (solidTorusAct p q θ x).1)
      {θ : Circle | θ ^ q = 1} := by
    intro θ hθ η hη h
    have hθ' : θ ^ q = 1 := hθ
    have hη' : η ^ q = 1 := hη
    apply solidTorusAct_injective hpq hx
    refine Prod.ext h ?_
    change θ ^ q * x.2 = η ^ q * x.2
    rw [hθ', hη']
  rw [hset, hinj.ncard_image, ncard_zpow_eq_one hq]

/-- For coprime `p`, `q` with `q ≠ 0`, every fibre of type `(p, q)` other than the core meets
every disc `D² × {w}` in exactly `|q|` points. -/
theorem ncard_fibredSolidTorus_disc {p q : ℤ} (hpq : IsCoprime p q) (hq : q ≠ 0)
    {c : Set (Metric.closedBall (0 : ℂ) 1 × Circle)} (hc : c ∈ (fibredSolidTorus p q).classes)
    (hc₀ : c ≠ {x | (x.1 : ℂ) = 0}) (w : Circle) :
    {z : Metric.closedBall (0 : ℂ) 1 | (z, w) ∈ c}.ncard = q.natAbs := by
  obtain ⟨x, rfl⟩ := hc
  have hx : (x.1 : ℂ) ≠ 0 := by
    intro hx
    apply hc₀
    have hx' : x = (⟨0, by simp⟩, x.2) := Prod.ext (Subtype.ext hx) rfl
    ext y
    change (fibredSolidTorus p q).r y x ↔ (y.1 : ℂ) = 0
    rw [← fibredSolidTorus_rel_core (p := p) hq x.2 y, ← hx']
    exact ⟨(fibredSolidTorus p q).symm, (fibredSolidTorus p q).symm⟩
  obtain ⟨θ, hθ⟩ := exists_zpow_eq hq (w / x.2)
  have hx' : (fibredSolidTorus p q).r x (solidTorusAct p q θ x) :=
    fibredSolidTorus_rel_iff.mpr ⟨θ, rfl⟩
  have hw : (solidTorusAct p q θ x).2 = w := by
    rw [solidTorusAct_snd, hθ, div_mul_cancel]
  have hne : ((solidTorusAct p q θ x).1 : ℂ) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_fst_eq_of_rel hx', norm_ne_zero_iff]
    exact hx
  rw [← ncard_fibredSolidTorus_rel_disc hpq hq hne, hw]
  congr 1
  ext z
  exact ⟨fun h => (fibredSolidTorus p q).trans ((fibredSolidTorus p q).symm hx')
      ((fibredSolidTorus p q).symm h),
    fun h => (fibredSolidTorus p q).symm ((fibredSolidTorus p q).trans hx' h)⟩

/-! ### Homeomorphisms of the solid torus -/

/-- The twist `(z, w) ↦ (w ^ k * z, w)` of the solid torus. -/
noncomputable def solidTorusTwist (k : ℤ) :
    Metric.closedBall (0 : ℂ) 1 × Circle ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle where
  toFun x := ((solidTorusAct k 0 x.2 x).1, x.2)
  invFun x := ((solidTorusAct (-k) 0 x.2 x).1, x.2)
  left_inv x := by
    refine Prod.ext (Subtype.ext ?_) rfl
    change ((x.2 ^ (-k) : Circle) : ℂ) * (((x.2 ^ k : Circle) : ℂ) * (x.1 : ℂ)) = (x.1 : ℂ)
    rw [← mul_assoc, ← Circle.coe_mul, ← zpow_add, neg_add_cancel, zpow_zero, Circle.coe_one,
      one_mul]
  right_inv x := by
    refine Prod.ext (Subtype.ext ?_) rfl
    change ((x.2 ^ k : Circle) : ℂ) * (((x.2 ^ (-k) : Circle) : ℂ) * (x.1 : ℂ)) = (x.1 : ℂ)
    rw [← mul_assoc, ← Circle.coe_mul, ← zpow_add, add_neg_cancel, zpow_zero, Circle.coe_one,
      one_mul]
  continuous_toFun :=
    (continuous_fst.comp ((continuous_solidTorusAct k 0).comp
      (continuous_snd.prodMk continuous_id))).prodMk continuous_snd
  continuous_invFun :=
    (continuous_fst.comp ((continuous_solidTorusAct (-k) 0).comp
      (continuous_snd.prodMk continuous_id))).prodMk continuous_snd

/-- The disc coordinate of the twist. -/
theorem solidTorusTwist_fst (k : ℤ) (x : Metric.closedBall (0 : ℂ) 1 × Circle) :
    ((solidTorusTwist k x).1 : ℂ) = (x.2 ^ k : Circle) * (x.1 : ℂ) := rfl

/-- The circle coordinate of the twist. -/
theorem solidTorusTwist_snd (k : ℤ) (x : Metric.closedBall (0 : ℂ) 1 × Circle) :
    (solidTorusTwist k x).2 = x.2 := rfl

/-- The twist `(z, w) ↦ (w ^ k * z, w)` carries the fibres of type `(p, q)` to the fibres of type
`(p + k * q, q)`: the fibred solid torus depends on `p` modulo `q` only. -/
theorem comap_solidTorusTwist (p q k : ℤ) :
    Setoid.comap (solidTorusTwist k) (fibredSolidTorus (p + k * q) q) = fibredSolidTorus p q := by
  have key : ∀ (θ w : Circle), (θ ^ q * w) ^ k * θ ^ p = θ ^ (p + k * q) * w ^ k := by
    intro θ w
    rw [mul_zpow, ← zpow_mul, zpow_add, mul_comm q k]
    rw [mul_assoc (θ ^ p), mul_comm (θ ^ p)]
  ext x y
  rw [Setoid.comap_rel]
  constructor
  · rintro ⟨θ, h₁, h₂⟩
    rw [solidTorusTwist_snd, solidTorusTwist_snd] at h₂
    refine ⟨θ, ?_, h₂⟩
    rw [solidTorusTwist_fst, solidTorusTwist_fst, h₂, ← mul_assoc, ← Circle.coe_mul, ← key,
      Circle.coe_mul, mul_assoc] at h₁
    exact mul_left_cancel₀ (Circle.coe_ne_zero _) h₁
  · rintro ⟨θ, h₁, h₂⟩
    refine ⟨θ, ?_, h₂⟩
    rw [solidTorusTwist_fst, solidTorusTwist_fst, h₂, h₁, ← mul_assoc, ← mul_assoc,
      ← Circle.coe_mul, ← Circle.coe_mul, key]

/-- The reflection `(z, w) ↦ (conj z, w)` of the solid torus, as a map. -/
noncomputable def solidTorusConjMap (x : Metric.closedBall (0 : ℂ) 1 × Circle) :
    Metric.closedBall (0 : ℂ) 1 × Circle :=
  (⟨(starRingEnd ℂ) (x.1 : ℂ), by
    rw [mem_closedBall_zero_iff, Complex.norm_conj]
    exact mem_closedBall_zero_iff.mp x.1.2⟩, x.2)

/-- The reflection of the solid torus is continuous. -/
theorem continuous_solidTorusConjMap : Continuous solidTorusConjMap :=
  ((Complex.continuous_conj.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk
    _).prodMk continuous_snd

/-- The reflection of the solid torus is an involution. -/
theorem solidTorusConjMap_involutive : Function.Involutive solidTorusConjMap := fun _ =>
  Prod.ext (Subtype.ext (Complex.conj_conj _)) rfl

/-- The reflection `(z, w) ↦ (conj z, w)` of the solid torus. -/
noncomputable def solidTorusConj :
    Metric.closedBall (0 : ℂ) 1 × Circle ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle where
  toFun := solidTorusConjMap
  invFun := solidTorusConjMap
  left_inv := solidTorusConjMap_involutive
  right_inv := solidTorusConjMap_involutive
  continuous_toFun := continuous_solidTorusConjMap
  continuous_invFun := continuous_solidTorusConjMap

/-- The disc coordinate of the reflection. -/
theorem solidTorusConj_fst (x : Metric.closedBall (0 : ℂ) 1 × Circle) :
    ((solidTorusConj x).1 : ℂ) = (starRingEnd ℂ) (x.1 : ℂ) := rfl

/-- The reflection `(z, w) ↦ (conj z, w)` carries the fibres of type `(p, q)` to the fibres of
type `(-p, q)`: the two fibred solid tori are mirror images. -/
theorem comap_solidTorusConj (p q : ℤ) :
    Setoid.comap solidTorusConj (fibredSolidTorus (-p) q) = fibredSolidTorus p q := by
  have hc : ∀ θ : Circle, (starRingEnd ℂ) ((θ ^ p : Circle) : ℂ) = ((θ ^ (-p) : Circle) : ℂ) := by
    intro θ
    rw [zpow_neg, Circle.coe_inv_eq_conj]
  ext x y
  rw [Setoid.comap_rel]
  constructor
  · rintro ⟨θ, h₁, h₂⟩
    refine ⟨θ, ?_, h₂⟩
    apply (starRingEnd ℂ).injective
    rw [map_mul, hc]
    exact h₁
  · rintro ⟨θ, h₁, h₂⟩
    refine ⟨θ, ?_, h₂⟩
    rw [solidTorusConj_fst, solidTorusConj_fst, h₁, map_mul, hc]

end Manifold3
