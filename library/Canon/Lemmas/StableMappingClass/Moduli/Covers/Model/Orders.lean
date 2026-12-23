/-
The critical points of the function of a model curve.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Function
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Points
import Canon.Lemmas.StableMappingClass.Moduli.Covers.ChartOrder
import Canon.Lemmas.Manifold.GluedManifold

/-!
# Ramification of the cover by a model curve

The function of a model curve has the poles of `f`, one simple critical point in each model at a
critical point and two in each neck, and no other critical points.

## Main definitions

* `ramification f x`: the order of `df` at `x`.

## Main results

* `order_comp_isLocalDiffeomorphAt`: orders are invariant under biholomorphic changes.
* `CoverDiscs.Normalises.ramification_ofCore`, `ramification_ofPiece`,
  `ramification_center`.
-/

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

section General

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]

/-- The order of `df` at a point, poles included. -/
def ramification (f : X → ℂ) (x : X) : ℤ :=
  (RiemannSurface.order (fun y => f y - f x) x).untop₀ - 1

/-- Orders do not change under a local biholomorphism. -/
theorem order_comp_isLocalDiffeomorphAt {φ : X → Y} {x : X}
    (hφ : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω φ x) (f : Y → ℂ) :
    RiemannSurface.order (f ∘ φ) x = RiemannSurface.order f (φ x) := by
  set χ := chartAt ℂ x with hχ
  set χ' := chartAt ℂ (φ x) with hχ'
  have hx : x ∈ χ.source := mem_chart_source ℂ x
  have hy : φ x ∈ χ'.source := mem_chart_source ℂ (φ x)
  have hax : ∀ (z : X) {y : X} {h : X → ℂ}, y ∈ (chartAt ℂ z).source →
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω h y →
        AnalyticAt ℂ (h ∘ (chartAt ℂ z).symm) (chartAt ℂ z y) := fun z y h hy hh =>
    analyticAt_chart hy (((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hh).mono
      fun _ hw => hw.mdifferentiableAt (by simp))
  have hay : ∀ (z : Y) {y : Y} {h : Y → ℂ}, y ∈ (chartAt ℂ z).source →
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω h y →
        AnalyticAt ℂ (h ∘ (chartAt ℂ z).symm) (chartAt ℂ z y) := fun z y h hy hh =>
    analyticAt_chart hy (((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hh).mono
      fun _ hw => hw.mdifferentiableAt (by simp))
  have hinv : hφ.localInverse (φ x) = x := hφ.localInverse_left_inv hφ.localInverse_mem_target
  have hτ : AnalyticAt ℂ ((χ' ∘ φ) ∘ χ.symm) (χ x) := hax x hx
    ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (φ x)) hy).comp x
      hφ.contMDiffAt)
  have hτ' : AnalyticAt ℂ ((χ ∘ hφ.localInverse) ∘ χ'.symm) (χ' (φ x)) := hay (φ x) hy
    (ContMDiffAt.comp (φ x) (g := χ)
      (by rw [hinv]; exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) hx)
      hφ.localInverse_contMDiffAt)
  set τ := (χ' ∘ φ) ∘ χ.symm with hτdef
  have hpt : τ (χ x) = χ' (φ x) := by simp [τ, χ.left_inv hx]
  have hsymm : Tendsto χ.symm (𝓝 (χ x)) (𝓝 x) := by
    have := χ.continuousAt_symm (χ.map_source hx)
    rwa [ContinuousAt, χ.left_inv hx] at this
  have hnear : ∀ᶠ z in 𝓝 (χ x), z ∈ χ.target ∧ φ (χ.symm z) ∈ χ'.source ∧
      hφ.localInverse (φ (χ.symm z)) = χ.symm z := by
    filter_upwards [χ.open_target.mem_nhds (χ.map_source hx),
      hsymm.eventually (hφ.contMDiffAt.continuousAt.eventually (χ'.open_source.mem_nhds hy)),
      hsymm.eventually hφ.localInverse_eventuallyEq_left] with z h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃⟩
  have hev : ((χ ∘ hφ.localInverse) ∘ χ'.symm) ∘ τ =ᶠ[𝓝 (χ x)] id := hnear.mono fun z hz => by
    simp [τ, χ'.left_inv hz.2.1, hz.2.2, χ.right_inv hz.1]
  have hderiv : deriv τ (χ x) ≠ 0 := by
    have h1 : deriv (((χ ∘ hφ.localInverse) ∘ χ'.symm) ∘ τ) (χ x) = 1 := by
      rw [hev.deriv_eq, deriv_id]
    rw [deriv_comp _ (by rw [hpt]; exact hτ'.differentiableAt) hτ.differentiableAt] at h1
    exact right_ne_zero_of_mul_eq_one h1
  have heq : (f ∘ φ) ∘ χ.symm =ᶠ[𝓝 (χ x)] (f ∘ χ'.symm) ∘ τ := hnear.mono fun z hz => by
    simp [τ, χ'.left_inv hz.2.1]
  change meromorphicOrderAt ((f ∘ φ) ∘ χ.symm) (χ x) = _
  rw [meromorphicOrderAt_congr (heq.filter_mono nhdsWithin_le_nhds),
    meromorphicOrderAt_comp_of_deriv_ne_zero hτ hderiv, hpt]
  rfl

/-- The order of `df` does not change under a local biholomorphism. -/
theorem ramification_comp {φ : X → Y} {x : X}
    (hφ : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω φ x) (f : Y → ℂ) :
    ramification (f ∘ φ) x = ramification f (φ x) := by
  unfold ramification
  rw [← order_comp_isLocalDiffeomorphAt hφ]
  rfl

omit [RiemannSurface X] in
/-- An inverse coordinate is a local biholomorphism. -/
theorem isLocalDiffeomorphAt_coord_symm {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) {z : ℂ} (hz : z ∈ e.target) :
    IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω e.symm z :=
  ⟨{ toPartialEquiv := e.symm.toPartialEquiv
     open_source := e.open_target
     open_target := e.open_source
     contMDiffOn_toFun := contMDiffOn_symm_of_mem_maximalAtlas he
     contMDiffOn_invFun := contMDiffOn_of_mem_maximalAtlas he }, hz, fun _ _ => rfl⟩

omit [RiemannSurface X] [RiemannSurface Y] in
/-- In the plane the order is the order of a function of one variable. -/
theorem order_eq_of_plane (f : ℂ → ℂ) (z : ℂ) :
    RiemannSurface.order f z = meromorphicOrderAt f z := by
  simp [RiemannSurface.order, chartAt_self_eq]

omit [RiemannSurface X] [RiemannSurface Y] in
/-- A factorisation gives the ramification in the plane. -/
theorem ramification_eq_of_factor {G g : ℂ → ℂ} {z₀ : ℂ} {m : ℕ} (hg : AnalyticAt ℂ g z₀)
    (h0 : g z₀ ≠ 0) (h : ∀ᶠ z in 𝓝 z₀, G z - G z₀ = (z - z₀) ^ m * g z) :
    RiemannSurface.order (fun z => G z - G z₀) z₀ = ((m : ℤ) : WithTop ℤ) ∧
      ramification G z₀ = m - 1 := by
  have ha : AnalyticAt ℂ (fun z => (z - z₀) ^ m * g z) z₀ :=
    ((analyticAt_id.sub analyticAt_const).pow m).mul hg
  have hm : MeromorphicAt (fun z => G z - G z₀) z₀ :=
    (ha.congr (h.mono fun z hz => hz.symm)).meromorphicAt
  have ho : RiemannSurface.order (fun z => G z - G z₀) z₀ = ((m : ℤ) : WithTop ℤ) := by
    rw [order_eq_of_plane]
    refine (meromorphicOrderAt_eq_int_iff hm).2 ⟨g, hg, h0, ?_⟩
    filter_upwards [h.filter_mono nhdsWithin_le_nhds] with z hz
    rw [hz, zpow_natCast, smul_eq_mul]
  refine ⟨ho, ?_⟩
  rw [ramification, ho]
  simp

/-- At a simple pole `df` has a double pole. -/
theorem ramification_eq_of_pole {f : X → ℂ} {x : X}
    (hx : RiemannSurface.order f x = ((-1 : ℤ) : WithTop ℤ)) : ramification f x = -2 := by
  classical
  have hmer : MeromorphicAt (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := by
    by_contra h
    have := hx
    rw [RiemannSurface.order, meromorphicOrderAt_of_not_meromorphicAt h] at this
    norm_cast at this
  have h : RiemannSurface.order (fun y => f y - f x) x = RiemannSurface.order f x := by
    change meromorphicOrderAt ((f ∘ (chartAt ℂ x).symm) + fun _ => -f x) _ = _
    refine meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const _ _) ?_
    rw [meromorphicOrderAt_const]
    have hx' : meromorphicOrderAt (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) =
        ((-1 : ℤ) : WithTop ℤ) := hx
    rw [hx']
    split_ifs
    · exact WithTop.coe_lt_top _
    · exact_mod_cast (by norm_num : (-1 : ℤ) < 0)
  rw [ramification, h, hx]
  simp

end General

namespace CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} {F : CoverDiscs C} {f : C.carrier → ℂ}
  {P : Finset C.carrier} {r : ℂ} (hF : F.Normalises f P r) {w : Param F.crit C.nodes n}
  (hw : ‖w‖ < 1 / 8)

omit hw in
include hF in
/-- The critical points of `f` are simple. -/
theorem Normalises.ramification_center (j : Fin F.crit) :
    RiemannSurface.order (fun y => f y - f (F.center (.inl (.inl j))))
        (F.center (.inl (.inl j))) = ((2 : ℤ) : WithTop ℤ) ∧
      ramification f (F.center (.inl (.inl j))) = 1 := by
  set e := F.coord (.inl (.inl j))
  have hz : (0 : ℂ) ∈ e.target := F.closedBall_subset _ (by simp)
  have hd := isLocalDiffeomorphAt_coord_symm (F.coord_mem (.inl (.inl j))) hz
  obtain ⟨h₁, -⟩ := ramification_eq_of_factor (G := f ∘ e.symm) (g := fun _ => r ^ 2)
    (z₀ := 0) (m := 2) analyticAt_const (pow_ne_zero 2 hF.scale_ne_zero) (by
      filter_upwards [ball_mem_nhds (0 : ℂ) two_pos] with z hz'
      simp only [comp_apply, e, hF.crit_eq j z (mem_ball_zero_iff.1 hz').le,
        hF.crit_eq j 0 (by simp)]
      ring)
  have ho : RiemannSurface.order (fun y => f y - f (F.center (.inl (.inl j))))
      (F.center (.inl (.inl j))) = ((2 : ℤ) : WithTop ℤ) :=
    (order_comp_isLocalDiffeomorphAt hd _).symm.trans h₁
  refine ⟨ho, ?_⟩
  rw [ramification, ho]
  simp

omit hw in
include hF in
/-- On the core `df` vanishes nowhere and has its poles at those of `f`. -/
theorem Normalises.ramification_core {x : C.carrier} (hx : x ∈ F.core) :
    RiemannSurface.order (fun y => f y - f x) x ≠ ⊤ ∧
      (x ∉ P → ramification f x = 0) ∧ (x ∈ P → ramification f x = -2) := by
  by_cases h : x ∈ P
  · have hr := ramification_eq_of_pole (hF.order_pole x h)
    refine ⟨fun ht => ?_, fun h' => absurd h h', fun _ => hr⟩
    rw [ramification, ht] at hr
    simp at hr
  · have ho := hF.regular x h fun j hj => by
      have h0 := (F.symm_mem_core_iff (s := .inl (.inl j)) (z := 0) (by simp)).1
        (show F.center (.inl (.inl j)) ∈ F.core from hj ▸ hx) rfl
      simp at h0
      linarith
    refine ⟨by rw [ho]; exact WithTop.coe_ne_top, fun _ => ?_, fun h' => absurd h' h⟩
    rw [ramification, ho]
    simp

include hF hw

/-- The core part of the model function has the ramification of `f`. -/
theorem Normalises.ramification_ofCore (x : F.core) :
    let _ := F.riemannSurface_carrier w hw
    RiemannSurface.order (fun y => F.coverFun f r w hw y - F.coverFun f r w hw (F.ofCore w hw x))
        (F.ofCore w hw x) ≠ ⊤ ∧
      ramification (F.coverFun f r w hw) (F.ofCore w hw x) = ramification f (x : C.carrier) := by
  let _ := F.riemannSurface_carrier w hw
  have hd := (F.isLocalDiffeomorph_ofCore_ofPiece w hw).1 x
  have hv : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (Subtype.val : F.core → C.carrier) x :=
    Manifold.isLocalDiffeomorph_subtype_val F.core x
  refine ⟨?_, ?_⟩
  · rw [← order_comp_isLocalDiffeomorphAt hd]
    have h := order_comp_isLocalDiffeomorphAt hv fun y => f y - f (x : C.carrier)
    exact ne_of_eq_of_ne h (hF.ramification_core x.2).1
  · rw [← ramification_comp hd, ← ramification_comp hv]
    rfl

open scoped Classical in
/-- In a model the only critical points are the distinguished points at critical points and
smoothed nodes, and they are simple. -/
theorem Normalises.ramification_ofPiece (y : F.pieces w) :
    let _ := F.riemannSurface_carrier w hw
    RiemannSurface.order (fun v => F.coverFun f r w hw v - F.coverFun f r w hw (F.ofPiece w hw y))
        (F.ofPiece w hw y) ≠ ⊤ ∧
      ramification (F.coverFun f r w hw) (F.ofPiece w hw y) =
        if ∃ s : Cut F.crit C.nodes, (∀ k b, s = .inr (k, b) → (w.2.1 k).2 ≠ 0) ∧
          y = F.specialPiece w hw s then 1 else 0 := by
  let _ := F.riemannSurface_carrier w hw
  obtain ⟨p, hp⟩ := mem_iUnion.1 y.2
  have hd := (F.isLocalDiffeomorph_ofCore_ofPiece w hw).2 y
  have hv : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (Subtype.val : F.pieces w → ℂ) y :=
    Manifold.isLocalDiffeomorph_subtype_val (F.pieces w) y
  have hfun : F.coverFun f r w hw ∘ F.ofPiece w hw = F.piecesFun f r w ∘ Subtype.val :=
    funext fun v => coverFun_ofPiece hF hw v
  have ho : RiemannSurface.order
        (fun v => F.coverFun f r w hw v - F.coverFun f r w hw (F.ofPiece w hw y))
        (F.ofPiece w hw y) =
      RiemannSurface.order (fun v => F.piecesFun f r w v - F.piecesFun f r w y) (y : ℂ) := by
    rw [← order_comp_isLocalDiffeomorphAt hd, ← order_comp_isLocalDiffeomorphAt hv]
    refine congrArg (fun h => RiemannSurface.order h y) (funext fun v => ?_)
    simp only [comp_apply, coverFun_ofPiece hF hw]
  have hram : ramification (F.coverFun f r w hw) (F.ofPiece w hw y) =
      ramification (F.piecesFun f r w) (y : ℂ) := by
    unfold ramification
    rw [ho]
  set u := (y : ℂ) - F.shift p with hudef
  have hspec : ∀ s : Cut F.crit C.nodes, y = F.specialPiece w hw s →
      p = pieceSource w s ∧ u = F.specialValue w s := by
    intro s hs
    have hy : (y : ℂ) = F.shift (pieceSource w s) + F.specialValue w s := by rw [hs]; rfl
    obtain rfl : p = pieceSource w s := piece_unique hw hp (by
      rw [hy, add_sub_cancel_left]
      exact (specialValue_mem hw s).1)
    exact ⟨rfl, by rw [hudef, hy, add_sub_cancel_left]⟩
  suffices key : ∃ (m : ℕ) (g : ℂ → ℂ), AnalyticAt ℂ g y ∧ g y ≠ 0 ∧
      (∀ᶠ v in 𝓝 (y : ℂ), F.pieceFun f r w p (v - F.shift p) - F.pieceFun f r w p u =
        (v - y) ^ m * g v) ∧
      m = if ∃ s : Cut F.crit C.nodes, (∀ k b, s = .inr (k, b) → (w.2.1 k).2 ≠ 0) ∧
        y = F.specialPiece w hw s then 2 else 1 by
    obtain ⟨m, g, hg, hg0, hfac, hm⟩ := key
    obtain ⟨h₁, h₂⟩ := ramification_eq_of_factor (G := F.piecesFun f r w) (z₀ := (y : ℂ))
      (m := m) hg hg0 (by
        filter_upwards [hfac, ((isOpen_pieceDom w p).preimage
          (by fun_prop : Continuous fun v : ℂ => v - F.shift p)).mem_nhds hp] with v hv' hdom
        rw [piecesFun_eq hw hdom, piecesFun_eq hw hp, hv'])
    refine ⟨?_, ?_⟩
    · rw [ho, h₁]
      exact WithTop.coe_ne_top
    · rw [hram, h₂, hm]
      split_ifs <;> simp
  rcases p with j | ⟨k, b⟩
  · by_cases hu : u = 0
    · refine ⟨2, fun _ => r ^ 2, analyticAt_const, pow_ne_zero 2 hF.scale_ne_zero,
        Eventually.of_forall fun v => ?_, ?_⟩
      · simp only [pieceFun]
        rw [hu]
        have e : v - F.shift (.inl j) = v - y := by
          rw [sub_eq_zero.1 (show (y : ℂ) - F.shift (.inl j) = 0 from hu)]
        rw [e]
        ring
      · refine (if_pos ⟨.inl j, fun k b h => by simp at h, Subtype.ext ?_⟩).symm
        simp [specialPiece, specialValue, pieceSource,
          sub_eq_zero.1 (show (y : ℂ) - F.shift (.inl j) = 0 from hu)]
    · refine ⟨1, fun v => r ^ 2 * (v - F.shift (.inl j) + u), by fun_prop, ?_,
        Eventually.of_forall fun v => ?_, ?_⟩
      · exact mul_ne_zero (pow_ne_zero 2 hF.scale_ne_zero) (by
          rw [← hudef]; simpa [← two_mul] using hu)
      · simp only [pieceFun, pow_one, hudef]
        ring
      · rw [if_neg]
        rintro ⟨s, -, hs⟩
        obtain ⟨h₁, h₂⟩ := hspec s hs
        rcases s with j' | ⟨k', b'⟩
        · exact hu h₂
        · simp [pieceSource] at h₁
  · set t := (w.2.1 k).2 with htdef
    by_cases ht : t = 0
    · refine ⟨1, fun _ => r, analyticAt_const, hF.scale_ne_zero,
        Eventually.of_forall fun v => ?_, ?_⟩
      · simp only [pieceFun, ← htdef, ht, zero_div, pow_one, hudef]
        ring
      · rw [if_neg]
        rintro ⟨s, hs', hs⟩
        obtain ⟨h₁, -⟩ := hspec s hs
        rcases s with j' | ⟨k', b'⟩
        · simp [pieceSource] at h₁
        · simp only [pieceSource, Sum.inr.injEq, Prod.mk.injEq] at h₁
          exact hs' k' b' rfl (h₁.1 ▸ ht)
    · obtain ⟨hu0, rfl⟩ := hp.1.resolve_left ht
      by_cases hcr : u ^ 2 = t
      · refine ⟨2, fun v => r / (v - F.shift (.inr (k, false))), ?_, ?_, ?_, ?_⟩
        · exact analyticAt_const.div (by fun_prop) hu0
        · exact div_ne_zero hF.scale_ne_zero hu0
        · filter_upwards [((continuous_id.sub continuous_const).continuousAt (x := (y : ℂ)))
            |>.eventually_ne hu0] with v hv0
          simp only [pieceFun, ← htdef]
          have hv0' : v - F.shift (.inr (k, false)) ≠ 0 := hv0
          have e : v - y = v - F.shift (.inr (k, false)) - u := by rw [hudef]; ring
          rw [e, ← hcr]
          field_simp
          ring
        · have hu' : u = halfPow t ∨ u = -halfPow t :=
            sq_eq_sq_iff_eq_or_eq_neg.1 (hcr.trans (halfPow_sq t).symm)
          rw [if_pos]
          rcases hu' with hu' | hu'
          · refine ⟨.inr (k, false), fun k' b' h => ?_, Subtype.ext ?_⟩
            · simp only [Sum.inr.injEq, Prod.mk.injEq] at h
              exact h.1 ▸ ht
            · simp [specialPiece, specialValue, pieceSource, ← htdef, ← hu', hudef]
          · refine ⟨.inr (k, true), fun k' b' h => ?_, Subtype.ext ?_⟩
            · simp only [Sum.inr.injEq, Prod.mk.injEq] at h
              exact h.1 ▸ ht
            · simp [specialPiece, specialValue, pieceSource, ← htdef, ht, ← hu', hudef]
      · refine ⟨1, fun v => r * (1 - t / ((v - F.shift (.inr (k, false))) * u)), ?_, ?_, ?_, ?_⟩
        · exact analyticAt_const.mul (analyticAt_const.sub
            (analyticAt_const.div (by fun_prop) (mul_ne_zero hu0 hu0)))
        · refine mul_ne_zero hF.scale_ne_zero (sub_ne_zero.2 fun h => hcr ?_)
          rw [← hudef, eq_div_iff (mul_ne_zero (hudef ▸ hu0) (hudef ▸ hu0)), one_mul] at h
          rw [sq, h]
        · filter_upwards [((continuous_id.sub continuous_const).continuousAt (x := (y : ℂ)))
            |>.eventually_ne hu0] with v hv0
          simp only [pieceFun, ← htdef, pow_one]
          have hv0' : v - F.shift (.inr (k, false)) ≠ 0 := hv0
          have hu1 : u ≠ 0 := hu0
          have e : v - y = v - F.shift (.inr (k, false)) - u := by rw [hudef]; ring
          rw [e]
          field_simp
          ring
        · rw [if_neg]
          rintro ⟨s, -, hs⟩
          obtain ⟨h₁, h₂⟩ := hspec s hs
          rcases s with j' | ⟨k', b'⟩
          · simp [pieceSource] at h₁
          · simp only [pieceSource, Sum.inr.injEq, Prod.mk.injEq] at h₁
            exact hcr (by rw [h₂, F.specialValue_inr w k' b', htdef, h₁.1])

include hF in
/-- The value of the cover at a special point. -/
theorem Normalises.coverFun_specialPoint (s : Cut F.crit C.nodes) :
    F.coverFun f r w hw (F.specialPoint w hw s) =
      F.pieceFun f r w (pieceSource w s) (F.specialValue w s) := by
  rw [specialPoint, coverFun_ofPiece hF hw, piecesFun_eq hw (p := pieceSource w s)]
  · simp [specialPiece]
  · simpa [specialPiece] using (specialValue_mem hw (F := F) s).1

end CoverDiscs

end StableMappingClass.Moduli
