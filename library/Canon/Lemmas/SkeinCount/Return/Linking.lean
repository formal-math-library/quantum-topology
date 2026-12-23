/-
The change of a linking form when the boundary of a curve passes the returning chain.
-/
import Canon.Lemmas.Knot.PeriodicLoop
import Canon.Lemmas.SkeinCount.Return.Loops
import Canon.Lemmas.SkeinCount.Return.Strip
import Canon.Lemmas.SkeinCount.Stability.Transfer

/-!
# Passing the returning chain

The value of a linking form on the boundary of a nearby curve depends only on whether the chain
comes back to the strip swept out by pushing the boundary off.

## Main results

* `SkeinsOnBranes.NodalMap.PassesAt.exists_linkingSum`.
-/

open Set Filter Function Manifold Module Skein AlgebraicTopology
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN 1 N]

omit [FiniteDimensional ℝ EN] in
/-- An affine map of the plane with positive determinant keeps the signs. -/
theorem intersectionSign_comp_affine (A : ℂ ≃ₗ[ℝ] ℂ) (hA : 0 < LinearMap.det (A : ℂ →ₗ[ℝ] ℂ))
    (c : ℂ) {f : ℂ → N} {g : B → N} {z : ℂ} {b : B} (hf : MDifferentiableAt 𝓘(ℝ, ℂ) IN f (A z + c))
    (oB : Orientation IB B) (oN : Orientation IN N) :
    intersectionSign SkeinsOnBranes.planeOrientation oB oN (fun w => f (A w + c)) g z b =
      intersectionSign SkeinsOnBranes.planeOrientation oB oN f g (A z + c) b := by
  have hd : HasFDerivAt (fun w => A w + c) (LinearMap.toContinuousLinearMap (A : ℂ →ₗ[ℝ] ℂ)) z :=
    (LinearMap.toContinuousLinearMap (A : ℂ →ₗ[ℝ] ℂ)).hasFDerivAt.add_const c
  refine intersectionSign_comp_of_preservesAt (ψ := fun w => A w + c)
    hd.hasMFDerivAt.mdifferentiableAt
    hf ⟨A, fun w => (DFunLike.congr_fun hd.hasMFDerivAt.mfderiv w).symm, ?_⟩
  exact congr_eq_of_det_pos A hA (show _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ)) from
    SkeinsOnBranes.planeOrientation.toFun z)

/-- The plane, scaled by `t` along the real axis. -/
def scaleLm (t : ℝ) : ℂ →ₗ[ℝ] ℂ where
  toFun z := ⟨t * z.re, z.im⟩
  map_add' z w := Complex.ext (by simp [mul_add]) (by simp)
  map_smul' r z := Complex.ext (by simp; ring) (by simp)

theorem scaleLm_comp (s t : ℝ) : scaleLm s ∘ₗ scaleLm t = scaleLm (s * t) :=
  LinearMap.ext fun z => Complex.ext (by simp [scaleLm, mul_assoc]) rfl

theorem scaleLm_one : scaleLm 1 = LinearMap.id :=
  LinearMap.ext fun z => Complex.ext (by simp [scaleLm]) rfl

/-- The scaling as a linear equivalence. -/
def scaleEquiv {t : ℝ} (ht : 0 < t) : ℂ ≃ₗ[ℝ] ℂ :=
  LinearEquiv.ofLinearMap (scaleLm t) (scaleLm t⁻¹)
    (by rw [scaleLm_comp, mul_inv_cancel₀ ht.ne', scaleLm_one])
    (by rw [scaleLm_comp, inv_mul_cancel₀ ht.ne', scaleLm_one])

theorem det_scaleEquiv_pos {t : ℝ} (ht : 0 < t) :
    0 < LinearMap.det (scaleEquiv ht : ℂ →ₗ[ℝ] ℂ) := by
  have h1 : (scaleEquiv ht : ℂ →ₗ[ℝ] ℂ) = (scaleEquiv (Real.sqrt_pos.2 ht) : ℂ →ₗ[ℝ] ℂ) ∘ₗ
      (scaleEquiv (Real.sqrt_pos.2 ht) : ℂ →ₗ[ℝ] ℂ) := by
    show scaleLm t = scaleLm (√t) ∘ₗ scaleLm (√t)
    rw [scaleLm_comp, Real.mul_self_sqrt ht.le]
  rw [h1, LinearMap.det_comp]
  exact mul_self_pos.2 (LinearEquiv.isUnit_det' _).ne_zero

end Manifold

namespace SkeinsOnBranes

/-- A continuous curve of period one is a map of the circle. -/
theorem exists_circleLoop {Y : Type*} [TopologicalSpace Y] {g : ℝ → Y} (hg : Continuous g)
    (hp : Periodic g 1) : ∃ c : C(Circle, Y), ∀ θ, c (Circle.exp (2 * Real.pi * θ)) = g θ := by
  have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  have hp' : Periodic (fun t => g ((2 * Real.pi)⁻¹ * t)) (2 * Real.pi) := fun t => by
    show g ((2 * Real.pi)⁻¹ * (t + 2 * Real.pi)) = g ((2 * Real.pi)⁻¹ * t)
    rw [mul_add, inv_mul_cancel₀ hpi]
    exact hp _
  exact ⟨Knot.curveLoop _ (hg.comp (continuous_const.mul continuous_id)) hp', fun θ =>
    (Knot.curveLoop_exp _ _ _ _).trans (congrArg g (inv_mul_cancel_left₀ hpi θ))⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}

namespace BraneFamily

variable {B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)}

/-- Points to which the chain does not come back. -/
theorem trackPoint_mem_offReturn {s : ℝ} {x : ℝ × ℂ}
    (hξ : B.vectorField s (SolidTorus.cover x) ≠ 0)
    (hw : ∀ w, B.map s (SolidTorus.cover x) = B.chainMap s w → w ∈ range B.boundaryParam) :
    B.trackPoint (s, x) ∈ B.offReturn :=
  ⟨SolidTorus.cover x, rfl, hξ, fun w h => hw w h.symm⟩

/-- The strips are periodic. -/
theorem cover_strip_add {a : ℝ → ℝ × ℂ} (ha : ∀ θ, a (θ + 1) - a θ ∈ SolidTorus.deck) (v : ℝ × ℂ)
    (z : ℂ) : SolidTorus.cover (strip a v (z + Complex.I)) = SolidTorus.cover (strip a v z) := by
  refine (SolidTorus.isLatticeCover_cover.2.2.2 _ _).2 ?_
  have : strip a v (z + Complex.I) - strip a v z = a (z.im + 1) - a z.im := by simp [strip]
  rw [this]
  exact ha _

/-- One period of the strip is enough. -/
theorem exists_int_strip {a : ℝ → ℝ × ℂ} (ha : ∀ θ, a (θ + 1) - a θ ∈ SolidTorus.deck)
    (v : ℝ × ℂ) (z : ℂ) : (z - ⌊z.im⌋ * Complex.I).re = z.re ∧
      (z - ⌊z.im⌋ * Complex.I).im ∈ Ico (0 : ℝ) 1 ∧
      ∀ w, SolidTorus.cover (strip a v (w - ⌊z.im⌋ * Complex.I)) =
        SolidTorus.cover (strip a v w) := by
  refine ⟨by simp, ?_, fun w => ?_⟩
  · have : (z - ⌊z.im⌋ * Complex.I).im = Int.fract z.im := by simp
    rw [this]
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  · exact Periodic.sub_int_mul_eq (f := fun w => SolidTorus.cover (strip a v w)) (c := Complex.I)
      (cover_strip_add ha v) ⌊z.im⌋

end BraneFamily

namespace NodalMap.PassesAt

open BraneFamily

variable {u : NodalMap E X} {B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)} {s₀ : ℝ}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {p₀ : u.carrier} {w₀ : B.Chain} (H : u.PassesAt B s₀ J p₀ w₀)
  {n : ℕ} {γ : Fin n → ℝ → u.carrier} {k₀ : Fin n} {θ₀ : ℝ} {a₀ : Fin n → ℝ → ℝ × ℂ}
  {Λ : Type*} {l : Filter Λ} {s : Λ → ℝ} {a : Λ → Fin n → ℝ → ℝ × ℂ}
include H

/-- **The passing of the boundary.**  The value of the linking form on the boundary of a late curve
is constant if the chain does not come back to the strip, and changes by the sign of the passing
point if it comes back once. -/
theorem exists_linkingSum [T2Space X] (κ : B.LinkingForm) (hγ : IsBoundaryLoops γ)
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (hγ₀ : γ k₀ θ₀ = p₀) (ha₀ : ∀ k, ContDiff ℝ ∞ (a₀ k))
    (hper : ∀ k θ, a₀ k (θ + 1) - a₀ k θ ∈ SolidTorus.deck)
    (hcore : ∀ k θ, B.map s₀ (SolidTorus.cover (a₀ k θ)) = u.toFun (γ k θ)) {v : ℝ × ℂ}
    {N₂ : Set (ℂ × B.Chain)} (hN₂ : N₂ ∈ 𝓝 ((θ₀ * Complex.I : ℂ), w₀))
    (hbase : ∀ y ∈ N₂, 0 ≤ y.1.re → B.sweep s₀ (a₀ k₀) v y.1 = B.chainMap s₀ y.2 →
      y = (θ₀ * Complex.I, w₀))
    (hbij : Bijective (sumDeriv 𝓘(ℝ, ℂ) (𝓡∂ 4) 𝓘(ℝ, E) (B.sweep s₀ (a₀ k₀) v) (B.chainMap s₀)
      (θ₀ * Complex.I) w₀))
    (hs : Tendsto s l (𝓝 s₀)) (ha : ∀ k, Tendsto (fun x => a x k) l (nearLifts (a₀ k))) :
    ∃ K : ℤ, ∃ N ∈ 𝓝 ((θ₀ * Complex.I : ℂ), w₀), ∀ᶠ x in l, ∀ c : Fin n → C(Circle, B.offReturn),
      (∀ k θ, (c k (Circle.exp (2 * Real.pi * θ)) : X × ℝ) = B.trackPoint (s x, a x k θ)) →
      ((∀ y ∈ N₂, 0 ≤ y.1.re → B.sweep (s x) (a x k₀) v y.1 ≠ B.chainMap (s x) y.2) →
        (∑ k, κ.toFun (loopClass (c k))).degree = K) ∧
      ∀ y ∈ N, 0 ≤ y.1.re → B.sweep (s x) (a x k₀) v y.1 = B.chainMap (s x) y.2 →
        (∀ z ∈ N₂, 0 ≤ z.1.re → B.sweep (s x) (a x k₀) v z.1 = B.chainMap (s x) z.2 → z = y) →
          (∑ k, κ.toFun (loopClass (c k))).degree = K + B.chainWeight w₀ *
            intersectionSign planeOrientation B.chainOrientation B.ambientOrientation
              (B.sweep s₀ (a₀ k₀) v) (B.chainMap s₀) (θ₀ * Complex.I) w₀ := by
  have hbd : ∀ k θ, γ k θ ∈ (𝓡∂ 2).boundary u.carrier := fun k θ => ((hγ.1 k).2 θ).2.1
  have hθ : ∀ θ ∈ Icc (0 : ℝ) 1, γ k₀ θ = p₀ → θ = θ₀ := fun θ hθI h => by
    obtain ⟨-, m, hm⟩ := hγ.eq_iff (h.trans hγ₀.symm)
    have h1 : (m : ℝ) < 1 := by linarith [hθI.2, hθ₀.1]
    have h2 : (-1 : ℝ) < m := by linarith [hθI.1, hθ₀.2]
    have h3 : m = 0 := by
      have h1' : m < 1 := by exact_mod_cast h1
      have h2' : -1 < m := by exact_mod_cast h2
      omega
    rw [hm, h3, Int.cast_zero, add_zero]
  obtain ⟨δ₁, hδ₁, hr₁⟩ := H.exists_eventually_return (hbd k₀) hθ (ha₀ k₀) (hcore k₀) hs
    (ha k₀) v hN₂
  obtain ⟨δ₂, hδ₂, hr₂⟩ := H.exists_eventually_return (l := 𝓝 (0 : ℝ)) (s := fun _ => s₀)
    (a := fun _ => a₀ k₀) (hbd k₀) hθ (ha₀ k₀) (hcore k₀) tendsto_const_nhds
    (tendsto_const_pure.mono_right (pure_le_nearLifts (ha₀ k₀))) v hN₂
  replace hr₂ := hr₂.self_of_nhds
  set δ := min δ₁ δ₂ with hδdef
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  -- the loops with the passing one pushed off
  let d : Fin n → ℝ × ℂ := fun k => if k = k₀ then δ • v else 0
  have hd₀ : d k₀ = δ • v := if_pos rfl
  have hd : ∀ k ≠ k₀, d k = 0 := fun k hk => if_neg hk
  have hperd : ∀ k θ, (a₀ k (θ + 1) + d k) - (a₀ k θ + d k) ∈ SolidTorus.deck := fun k θ => by
    rw [add_sub_add_right_eq_sub]
    exact hper k θ
  have hoff : ∀ k θ, B.trackPoint (s₀, a₀ k θ + d k) ∈ B.offReturn := fun k θ => by
    have hper1 : Periodic (fun θ => B.trackPoint (s₀, a₀ k θ + d k)) 1 := fun θ => by
      have := B.trackPoint_add (s := s₀) (x := a₀ k θ + d k) (hperd k θ)
      rwa [add_sub_cancel] at this
    obtain ⟨θ', hθ', he⟩ := hper1.exists_mem_Ico₀ one_pos θ
    have he' : B.trackPoint (s₀, a₀ k θ + d k) = B.trackPoint (s₀, a₀ k θ' + d k) := he
    rw [he']
    by_cases hk : k = k₀
    · subst hk
      rw [hd₀]
      set z : ℂ := ⟨δ, θ'⟩
      obtain ⟨h1, h2⟩ := hr₂ z ⟨hδ.le, min_le_right _ _⟩ (Ico_subset_Icc_self hθ')
      refine trackPoint_mem_offReturn h1 fun w hw => by_contra fun hwb => ?_
      have h3 := hbase _ (h2 w hwb hw) hδ.le hw
      have h4 : δ = (θ₀ * Complex.I : ℂ).re := congrArg (fun y : ℂ × B.Chain => y.1.re) h3
      rw [show (θ₀ * Complex.I : ℂ).re = 0 by simp] at h4
      exact hδ.ne' h4
    · rw [hd k hk, add_zero]
      refine trackPoint_mem_offReturn (H.vectorField_ne_zero (hbd k θ') (hcore k θ'))
        fun w hw => by_contra fun hwb => ?_
      have h3 := H.eq_of_hit _ (hbd k θ') w hwb ((hcore k θ').symm.trans hw)
      exact hk (hγ.eq_iff ((congrArg Prod.fst h3).trans hγ₀.symm)).1
  have hloop : ∀ k, ∃ c : C(Circle, B.offReturn), ∀ θ,
      (c (Circle.exp (2 * Real.pi * θ)) : X × ℝ) = B.trackPoint (s₀, a₀ k θ + d k) := fun k => by
    obtain ⟨c, hc⟩ := exists_circleLoop
      (g := fun θ => (⟨B.trackPoint (s₀, a₀ k θ + d k), hoff k θ⟩ : B.offReturn))
      ((B.continuous_trackPoint.comp (continuous_const.prodMk
        ((ha₀ k).continuous.add continuous_const))).subtype_mk _) fun θ => Subtype.ext (by
        have := B.trackPoint_add (s := s₀) (x := a₀ k θ + d k) (hperd k θ)
        rwa [add_sub_cancel] at this)
    exact ⟨c, fun θ => congrArg Subtype.val (hc θ)⟩
  choose c₀ hc₀ using hloop
  have hnear : ∀ k, ∀ᶠ x in l, ContDiff ℝ ∞ (a x k) ∧
      (∀ θ, a x k (θ + 1) - a x k θ ∈ SolidTorus.deck) ∧
      (∀ θ, B.trackPoint (s x, a x k θ + d k) ∈ B.offReturn) ∧ ∀ c : C(Circle, B.offReturn),
        (∀ θ, (c (Circle.exp (2 * Real.pi * θ)) : X × ℝ) = B.trackPoint (s x, a x k θ + d k)) →
          loopClass c = loopClass (c₀ k) := fun k => by
    obtain ⟨ε, hε, hεl⟩ := B.exists_loopClass_eq (s₀ := s₀) (a₀ := fun θ => a₀ k θ + d k)
      ((ha₀ k).continuous.add continuous_const) (hperd k) (hoff k)
    filter_upwards [(ha k).eventually ((hasBasis_nearLifts (a₀ k)).mem_of_mem hε),
      Metric.tendsto_nhds.1 hs ε hε] with x hx hxs
    have hxc : ContDiff ℝ ∞ (a x k) := hx.1
    obtain ⟨h1, h2⟩ := hεl (s x) (fun θ => a x k θ + d k) hxs (hxc.continuous.add continuous_const)
      (fun θ => by rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]; exact hx.2.1 θ)
      fun θ => by rw [add_sub_add_right_eq_sub]; exact (hx.2.2 θ).1
    exact ⟨hxc, fun θ => (hx.2.1 θ).symm ▸ hper k θ, h1, fun c hc => h2 c (c₀ k) hc (hc₀ k)⟩
  -- the sign at the passing point
  obtain ⟨pa, hpa, pz, hpz, hp⟩ := eventually_prod_iff.1 <|
    (B.tendstoC1At_sweep hs (ha₀ k₀) (ha k₀) v (θ₀ * Complex.I)).eventually_sign
      (B.tendstoC1At_chainMap hs w₀) (((congrArg (B.map s₀) (congrArg SolidTorus.cover
        (strip_ofReal_mul_I _ _ _))).trans ((hcore k₀ θ₀).trans (congrArg u.toFun hγ₀))).trans
          H.hit) hbij planeOrientation B.chainOrientation B.ambientOrientation
  set ε₀ := intersectionSign planeOrientation B.chainOrientation B.ambientOrientation
    (B.sweep s₀ (a₀ k₀) v) (B.chainMap s₀) (θ₀ * Complex.I) w₀ with hε₀
  have hε₀' : ε₀ ≠ 0 := intersectionSign_ne_zero_iff.2 ⟨((congrArg (B.map s₀)
    (congrArg SolidTorus.cover (strip_ofReal_mul_I _ _ _))).trans ((hcore k₀ θ₀).trans
      (congrArg u.toFun hγ₀))).trans H.hit, hbij⟩
  let N : Set (ℂ × B.Chain) := {y | pz y ∧ (y.1.re < δ ∧ y.1.im ∈ Ioo (0 : ℝ) 1) ∧
    y.2 ∉ range B.boundaryParam ∧ B.chainWeight y.2 = B.chainWeight w₀}
  have hN : N ∈ 𝓝 ((θ₀ * Complex.I : ℂ), w₀) := by
    have h1 : ∀ᶠ z : ℂ in 𝓝 (θ₀ * Complex.I : ℂ), z.re < δ ∧ z.im ∈ Ioo (0 : ℝ) 1 :=
      (Complex.continuous_re.continuousAt.eventually (gt_mem_nhds (by simpa using hδ))).and
        (Complex.continuous_im.continuousAt.eventually (Ioo_mem_nhds (by simpa using hθ₀.1)
          (by simpa using hθ₀.2)))
    have h2 : ∀ᶠ w in 𝓝 w₀, w ∉ range B.boundaryParam ∧ B.chainWeight w = B.chainWeight w₀ := by
      refine Eventually.and ?_ ((B.chainWeight.isLocallyConstant.isOpen_fiber _).mem_nhds rfl)
      have hcl : IsClosed (range B.boundaryParam) := by
        rw [B.isBoundary.2.2.1]
        exact ModelWithCorners.isClosed_boundary (n := ∞) (by simp)
      exact hcl.isOpen_compl.mem_nhds H.notMem_range
    exact hpz.and (((continuous_fst.tendsto ((θ₀ * Complex.I : ℂ), w₀)).eventually h1).and
      ((continuous_snd.tendsto ((θ₀ * Complex.I : ℂ), w₀)).eventually h2))
  refine ⟨(∑ k, κ.toFun (loopClass (c₀ k))).degree, N, hN, ?_⟩
  filter_upwards [hr₁, eventually_all.2 hnear, hpa] with x hx₁ hx₂ hx₃ c hc
  obtain ⟨hax, hpx, hox, hcx⟩ := hx₂ k₀
  rw [hd₀] at hox hcx
  -- the late loop pushed off
  have hperx : ∀ θ, a x k₀ (θ + 1) + δ • v - (a x k₀ θ + δ • v) ∈ SolidTorus.deck := fun θ => by
    rw [add_sub_add_right_eq_sub]
    exact hpx θ
  obtain ⟨e, he⟩ := exists_circleLoop
    (g := fun θ => (⟨B.trackPoint (s x, a x k₀ θ + δ • v), hox θ⟩ : B.offReturn))
    ((B.continuous_trackPoint.comp (continuous_const.prodMk
      (hax.continuous.add continuous_const))).subtype_mk _) fun θ => Subtype.ext (by
      have := B.trackPoint_add (s := s x) (x := a x k₀ θ + δ • v) (hperx θ)
      rwa [add_sub_cancel] at this)
  have he' : ∀ θ, (e (Circle.exp (2 * Real.pi * θ)) : X × ℝ) =
    B.trackPoint (s x, a x k₀ θ + δ • v) := fun θ => congrArg Subtype.val (he θ)
  have hsum : (∑ k, κ.toFun (loopClass (c k))).degree =
      (∑ k, κ.toFun (loopClass (c₀ k))).degree +
        (κ.toFun (loopClass (c k₀)) - κ.toFun (loopClass e)).degree := by
    rw [← map_add]
    refine congrArg _ (eq_add_of_sub_eq' ?_)
    rw [← Finset.sum_sub_distrib, hcx e he']
    refine Finset.sum_eq_single k₀ (fun k _ hk => ?_) fun h => absurd (Finset.mem_univ _) h
    rw [(hx₂ k).2.2.2 (c k) fun θ => by rw [hc, hd k hk, add_zero], sub_self]
  -- the strip
  let A := scaleEquiv hδ
  have hA : ∀ z, (A z).re = δ * z.re ∧ (A z).im = z.im := fun z => ⟨rfl, rfl⟩
  let S : ℂ → Circle × ℂ := fun z => SolidTorus.cover (strip (a x k₀) (δ • v) z)
  have hSA : ∀ z, B.map (s x) (S z) = B.sweep (s x) (a x k₀) v (A z + 0) := fun z => by
    rw [add_zero]
    refine congrArg (fun y => B.map (s x) (SolidTorus.cover y)) ?_
    show a x k₀ z.im + z.re • δ • v = a x k₀ (A z).im + (A z).re • v
    rw [(hA z).1, (hA z).2, smul_smul, mul_comm]
  have hSA' : ∀ z, S z = SolidTorus.cover (strip (a x k₀) v (A z)) := fun z =>
    (B.isLagrangian (s x)).1.isEmbedding.injective ((hSA z).trans (by rw [add_zero]; rfl))
  have hstrip : ∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 → z.im ∈ Icc (0 : ℝ) 1 →
      B.vectorField (s x) (S z) ≠ 0 ∧ ∀ w ∉ range B.boundaryParam,
        B.map (s x) (S z) = B.chainMap (s x) w → (A z, w) ∈ N₂ := fun z hz hzi => by
    have h1 := hx₁ (A z) ⟨by rw [(hA z).1]; exact mul_nonneg hδ.le hz.1,
      by rw [(hA z).1]; exact (mul_le_of_le_one_right hδ.le hz.2).trans (min_le_left _ _)⟩
      (by rw [(hA z).2]; exact hzi)
    exact ⟨by rw [hSA']; exact h1.1, fun w hw h => h1.2 w hw (by rw [← add_zero (A z), ← hSA, h])⟩
  have hSs : ContMDiff 𝓘(ℝ, ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ S :=
    SolidTorus.contMDiff_cover.comp (contDiff_strip hax _).contMDiff
  have hsw : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (B.sweep (s x) (a x k₀) v) :=
    (B.isLagrangian (s x)).1.contMDiff.comp
      (SolidTorus.contMDiff_cover.comp (contDiff_strip hax _).contMDiff)
  have hsign : ∀ z w, intersectionSign planeOrientation B.chainOrientation B.ambientOrientation
      (fun z => B.map (s x) (S z)) (B.chainMap (s x)) z w =
      intersectionSign planeOrientation B.chainOrientation B.ambientOrientation
        (B.sweep (s x) (a x k₀) v) (B.chainMap (s x)) (A z) w := fun z w => by
    have := intersectionSign_comp_affine A (det_scaleEquiv_pos hδ) 0 (z := z) (b := w)
      (g := B.chainMap (s x)) (hsw.mdifferentiableAt (by simp)) B.chainOrientation
      B.ambientOrientation
    rw [add_zero] at this
    rw [← this]
    exact congrArg (fun f => intersectionSign planeOrientation B.chainOrientation
      B.ambientOrientation f (B.chainMap (s x)) z w) (funext hSA)
  have hpass := fun htr => κ.passing (s x) S ![c k₀, e] hSs
    (cover_strip_add hpx _) (fun i θ => by
      fin_cases i
      · refine (hc k₀ θ).trans (congrArg (fun y => (B.map (s x) (SolidTorus.cover y), s x)) ?_)
        simp [strip]
      · refine (he' θ).trans (congrArg (fun y => (B.map (s x) (SolidTorus.cover y), s x)) ?_)
        simp [strip]) (fun z hz => by
      obtain ⟨h1, h2, h3⟩ := exists_int_strip hpx (δ • v) z
      have := (hstrip _ (by rw [h1]; exact hz) (Ico_subset_Icc_self h2)).1
      rwa [show S (z - ⌊z.im⌋ * Complex.I) = S z from h3 z] at this) htr
  -- hits in the strip
  have hhit : ∀ z w, z.re ∈ Icc (0 : ℝ) 1 → z.im ∈ Icc (0 : ℝ) 1 → w ∉ range B.boundaryParam →
      B.map (s x) (S z) = B.chainMap (s x) w → (A z, w) ∈ N₂ ∧ 0 ≤ (A z).re ∧
        B.sweep (s x) (a x k₀) v (A z) = B.chainMap (s x) w := fun z w hz hzi hw h =>
    ⟨(hstrip z hz hzi).2 w hw h, by rw [(hA z).1]; exact mul_nonneg hδ.le hz.1,
      by rw [← add_zero (A z), ← hSA, h]⟩
  refine ⟨fun hnone => ?_, fun y hy hyr hyh hyu => ?_⟩
  · rw [hsum]
    have h1 := hpass fun z hz w hw h => by
      obtain ⟨e1, e2, e3⟩ := exists_int_strip hpx (δ • v) z
      obtain ⟨g1, g2, g3⟩ := hhit _ w (by rw [e1]; exact hz) (Ico_subset_Icc_self e2) hw
        ((congrArg (B.map (s x)) (e3 z)).trans h)
      exact absurd g3 (hnone _ g1 g2)
    rw [show κ.toFun (loopClass (c k₀)) - κ.toFun (loopClass e) = _ from h1,
      finsum_mem_eq_zero_of_forall_eq_zero, map_zero, add_zero]
    rintro ⟨z, w⟩ ⟨hz, hzi, hw⟩
    rw [intersectionSign_of_ne fun h => ?_, mul_zero, Finsupp.single_zero]
    obtain ⟨g1, g2, g3⟩ := hhit z w hz (Ico_subset_Icc_self hzi) hw h
    exact hnone _ g1 g2 g3
  · obtain ⟨hypz, ⟨hyδ, hyi⟩, hyw, hyc⟩ := hy
    have hys : intersectionSign planeOrientation B.chainOrientation B.ambientOrientation
        (B.sweep (s x) (a x k₀) v) (B.chainMap (s x)) y.1 y.2 = ε₀ := hp hx₃ hypz hyh
    rw [hsum]
    have h1 := hpass fun z hz w hw h => by
      obtain ⟨e1, e2, e3⟩ := exists_int_strip hpx (δ • v) z
      obtain ⟨g1, g2, g3⟩ := hhit _ w (by rw [e1]; exact hz) (Ico_subset_Icc_self e2) hw
        ((congrArg (B.map (s x)) (e3 z)).trans h)
      have g4 := hyu _ g1 g2 g3
      have g5 : intersectionSign planeOrientation B.chainOrientation B.ambientOrientation
          (fun z => B.map (s x) (S z)) (B.chainMap (s x)) (z - ⌊z.im⌋ * Complex.I) w = ε₀ := by
        rw [hsign, ← hys, ← g4]
      have g6 := intersectionSign_comp_affine (LinearEquiv.refl ℝ ℂ) (by simp)
        (-(⌊z.im⌋ * Complex.I)) (z := z) (b := w) (g := B.chainMap (s x))
        (f := fun z => B.map (s x) (S z))
        (((B.isLagrangian (s x)).1.contMDiff.comp hSs).mdifferentiableAt (by simp))
        B.chainOrientation B.ambientOrientation
      simp only [LinearEquiv.refl_apply, ← sub_eq_add_neg] at g6
      rw [g5, show (fun w => B.map (s x) (S (w - ⌊z.im⌋ * Complex.I))) =
        fun w => B.map (s x) (S w) from funext fun w => congrArg (B.map (s x)) (e3 w)] at g6
      exact (intersectionSign_ne_zero_iff.1 (g6.trans_ne hε₀')).2.2
    rw [show κ.toFun (loopClass (c k₀)) - κ.toFun (loopClass e) = _ from h1]
    have hAy : A (A.symm y.1) = y.1 := A.apply_symm_apply _
    have hre : δ * (A.symm y.1).re = y.1.re := by rw [← (hA _).1, hAy]
    have him : (A.symm y.1).im = y.1.im := by rw [← (hA _).2, hAy]
    rw [finsum_mem_inter_support_eq _ _ {(A.symm y.1, y.2)} ?_, finsum_mem_singleton,
      Finsupp.degree_single, hsign, hAy, hys, hyc]
    refine Set.ext fun q => ⟨fun hq => ⟨?_, hq.2⟩, fun hq => ⟨?_, hq.2⟩⟩
    · have hne : intersectionSign planeOrientation B.chainOrientation B.ambientOrientation
          (fun z => B.map (s x) (S z)) (B.chainMap (s x)) q.1 q.2 ≠ 0 := fun h0 =>
        hq.2 (by simp only [h0, mul_zero, Finsupp.single_zero])
      obtain ⟨g1, g2, g3⟩ := hhit q.1 q.2 hq.1.1 (Ico_subset_Icc_self hq.1.2.1) hq.1.2.2
        (intersectionSign_ne_zero_iff.1 hne).1
      have g4 := hyu _ g1 g2 g3
      exact Prod.ext ((A.symm_apply_apply q.1).symm.trans
        (congrArg (fun y : ℂ × B.Chain => A.symm y.1) g4)) (by
          have := congrArg (fun y : ℂ × B.Chain => y.2) g4
          exact this)
    · rw [show q = (A.symm y.1, y.2) from hq.1]
      refine ⟨⟨?_, ?_⟩, by rw [him]; exact ⟨hyi.1.le, hyi.2⟩, hyw⟩
      · exact nonneg_of_mul_nonneg_right (hre.symm ▸ hyr) hδ
      · have : δ * (A.symm y.1).re < δ * 1 := by rw [hre, mul_one]; exact hyδ
        exact (lt_of_mul_lt_mul_left this hδ.le).le

end NodalMap.PassesAt

end SkeinsOnBranes
