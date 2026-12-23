/-
The caps of the old circle in the nice model of a slide.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Orientations.Proofs.FrameBigons

/-!
# The caps of a slide

In the nice model of a slide the old circle cuts a cap off the inner curve and one off the outer
curve.  These are the regions of two bigons.  After an exchange of two upper circles both are lenses
in which the point on the old circle moves.

## Main results

* `RefinedNotions.isLensBox_cap`: the caps are lenses.
* `RefinedNotions.exists_capArc`: their upper edges.
* `RefinedNotions.exists_hasDiskSign_cap`: the signs of the bigons are those of discs in the caps.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.HS FloerAnalysis.Isotopy
open HeegaardFloer.CurveFamily
open FloerAnalysis.Orientation FloerAnalysis.NiceModel FarFloer FarFloer.Based FarFloer.Signs
open FloerTheory.TwistedInfinity (TamedSystem)
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions

/-- The points of the circle on the left of a point above the axis form an arc from it to its
conjugate. -/
theorem exists_leftArc {w : Circle} (hw : 0 < (w : ℂ).im) :
    ∃ θ₀ θ₁ : ℝ, θ₀ < θ₁ ∧ θ₁ < θ₀ + 2 * π ∧ Circle.exp θ₀ = w ∧ Circle.exp θ₁ = w⁻¹ ∧
      {u : Circle | (u : ℂ).re ≤ (w : ℂ).re} ⊆ Circle.exp '' Icc θ₀ θ₁ := by
  set θ := Complex.arg w with hθ
  have h0 : 0 < θ := lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hw.le) fun h =>
    hw.ne' (Complex.arg_eq_zero_iff.1 h.symm).2
  have hπ : θ < π := lt_of_le_of_ne (Complex.arg_le_pi _) fun h =>
    hw.ne' (Complex.arg_eq_pi_iff.1 h).2
  have hre : ∀ u : Circle, (u : ℂ).re = Real.cos (Complex.arg u) := fun u => by
    rw [Complex.cos_arg (by simp), Circle.norm_coe, div_one]
  have hcos := fun {u : ℝ} (h : 0 ≤ u) (h' : u ≤ π) =>
    Real.strictAntiOn_cos.le_iff_ge ⟨h, h'⟩ ⟨h0.le, hπ.le⟩
  refine ⟨θ, 2 * π - θ, by linarith, by linarith, Circle.exp_arg w, ?_, fun u hu => ?_⟩
  · rw [Circle.exp_sub, Circle.exp_two_pi, Circle.exp_arg, one_div]
  · have hu' : Real.cos (Complex.arg u) ≤ Real.cos θ := by rw [← hre, hθ, ← hre]; exact hu
    have h1 := Complex.neg_pi_lt_arg (u : ℂ)
    rcases le_or_gt 0 (Complex.arg u) with h | h
    · have h2 := (hcos h (Complex.arg_le_pi _)).1 hu'
      exact ⟨Complex.arg u, ⟨h2, by linarith [Complex.arg_le_pi (u : ℂ)]⟩, Circle.exp_arg u⟩
    · rw [← Real.cos_neg] at hu'
      have h2 := (hcos (neg_pos.2 h).le (by linarith)).1 hu'
      exact ⟨Complex.arg u + 2 * π, ⟨by linarith, by linarith⟩, by
        rw [Circle.exp_add, Circle.exp_two_pi, mul_one, Circle.exp_arg]⟩

/-- On a round circle the form of another one, further left, is monotone along the axis. -/
theorem roundForm_roundCurve_nonpos_iff {x y l r : ℝ} (h : x + y < l + r) (hlr : l < r)
    {w : Circle} (hw : roundForm x y (roundCurve l r w) = 0) (u : Circle) :
    roundForm x y (roundCurve l r u) ≤ 0 ↔ (u : ℂ).re ≤ (w : ℂ).re := by
  have key : ∀ v : Circle, roundForm x y (roundCurve l r v) =
      (l + r - (x + y)) * ((l + r) / 2 + (r - l) / 2 * (v : ℂ).re) + (x * y - l * r) := fun v => by
    have h1 := roundForm_roundCurve l r v
    rw [roundForm_eq] at h1 ⊢
    have h2 : (roundCurve l r v).re = (l + r) / 2 + (r - l) / 2 * (v : ℂ).re := by
      simp [roundCurve]
    rw [← h2]
    linear_combination h1
  rw [← hw, key, key, add_le_add_iff_right, mul_le_mul_iff_right₀ (sub_pos.2 h),
    add_le_add_iff_left, mul_le_mul_iff_right₀ (by linarith)]

/-- Two points of a round circle on another one further left, the first above the axis, are the ends
of an arc that runs counterclockwise. -/
theorem exists_roundArc {x y l r : ℝ} (h : x + y < l + r) (hlr : l < r) {z₀ z₁ : ℂ}
    (h₀ : roundForm x y z₀ = 0 ∧ roundForm l r z₀ = 0 ∧ 0 < z₀.im)
    (h₁ : roundForm x y z₁ = 0 ∧ roundForm l r z₁ = 0 ∧ z₁.im < 0) :
    ∃ θ₀ θ₁ : ℝ, θ₀ < θ₁ ∧ θ₁ < θ₀ + 2 * π ∧ roundCurve l r (Circle.exp θ₀) = z₀ ∧
      roundCurve l r (Circle.exp θ₁) = z₁ ∧
      {u : Circle | roundForm x y (roundCurve l r u) ≤ 0} ⊆ Circle.exp '' Icc θ₀ θ₁ := by
  have him : ∀ w : Circle, (roundCurve l r w).im = (r - l) / 2 * (w : ℂ).im := fun w => by
    simp [roundCurve]
  have hρ : 0 < (r - l) / 2 := by linarith
  obtain ⟨w₀, rfl⟩ := (range_roundCurve hlr).ge h₀.2.1
  obtain ⟨w₁, rfl⟩ := (range_roundCurve hlr).ge h₁.2.1
  have h₂ := h₀.2.2
  have h₃ := h₁.2.2
  rw [him] at h₂ h₃
  have h₂' := (pos_iff_pos_of_mul_pos h₂).1 hρ
  have h₃' : (w₁ : ℂ).im < 0 := by nlinarith
  have hre : (w₁ : ℂ).re = (w₀ : ℂ).re :=
    le_antisymm ((roundForm_roundCurve_nonpos_iff h hlr h₀.1 w₁).1 h₁.1.le)
      ((roundForm_roundCurve_nonpos_iff h hlr h₁.1 w₀).1 h₀.1.le)
  have hw : w₁ = w₀⁻¹ := by
    have h₄ := Circle.normSq_coe w₀
    have h₅ := Circle.normSq_coe w₁
    rw [Complex.normSq_apply] at h₄ h₅
    refine Circle.ext (Complex.ext (by simp [hre]) ?_)
    rw [Circle.coe_inv_eq_conj, Complex.conj_im]
    have h₆ : ((w₁ : ℂ).im - (w₀ : ℂ).im) * ((w₁ : ℂ).im + (w₀ : ℂ).im) = 0 := by
      rw [hre] at h₅
      linear_combination h₅ - h₄
    rcases mul_eq_zero.1 h₆ with h₇ | h₇ <;> linarith
  subst hw
  obtain ⟨θ₀, θ₁, hlt, hlt', e₀, e₁, harc⟩ := exists_leftArc h₂'
  exact ⟨θ₀, θ₁, hlt, hlt', by rw [e₀], by rw [e₁], fun u hu =>
    harc ((roundForm_roundCurve_nonpos_iff h hlr h₀.1 _).1 hu)⟩

/-- The closed caps of the old circle: the lens with the inner curve (`true`) and the crescent off
the outer one (`false`). -/
def oldCap (p : PantsShape) (e : ℝ) (s : Bool) : Set ℂ :=
  if s then {z | p.oldForm z ≤ 0 ∧ p.innerForm e z ≤ 0}
  else {z | p.oldForm z ≤ 0 ∧ 0 ≤ p.outerForm e z}

/-- The caps are in the pants thickened by the margin. -/
theorem oldCap_subset {p : PantsShape} {e ε : ℝ} (h : p.IsPictureSmall e ε) (s : Bool) :
    oldCap p e s ⊆ p.thickened ε := by
  have hε : 0 < ε := by nlinarith [h.pos, h.margin, p.old_lt, p.oldRight_lt, p.kept_lt]
  have key : ∀ {z}, p.oldForm z ≤ 0 → 0 ≤ p.outerForm e z ∨ p.innerForm e z ≤ 0 →
      z ∈ p.thickened ε := fun hz hz' =>
    ⟨(h.out_neg (.inr (.inr (.inr hz)))).le.trans hε.le, (h.neg_lt_oldForm hz').le,
      (neg_nonpos.2 hε.le).trans (PantsShape.keptForm_pos hz).le⟩
  intro z hz
  cases s
  exacts [key hz.1 (.inl hz.2), key hz.1 (.inr hz.2)]

/-- The generators of the caps: that of `s` goes from `capGen s s` to `capGen s !s`. -/
def capGen (s b : Bool) : Gen := if s then genPF true b else genQE b true

/-- The domains of the caps. -/
def capCoeff (s : Bool) : Coeff := if s then ⟨0, 0, 1, 0, 0, 0, 0⟩ else ⟨0, 1, 0, 0, 0, 0, 0⟩

/-- The caps are domains of index one. -/
theorem capCoeff_mem (s : Bool) : capCoeff s ∈ indexOne (capGen s s) (capGen s !s) := by
  revert s
  decide +kernel

/-- The upper circles numbered by the points of a generator: for `true` the circles `κ` and `ς` are
exchanged. -/
def capPerm {d : ℕ} (κ ς : Fin d) (s : Bool) : Equiv.Perm (Fin d) := if s then Equiv.swap κ ς else 1

/-- The exchange is an involution. -/
theorem capPerm_apply_self {d : ℕ} (κ ς : Fin d) (s : Bool) (k : Fin d) :
    capPerm κ ς s (capPerm κ ς s k) = k := by
  cases s
  exacts [rfl, Equiv.swap_apply_self _ _ k]

section Frame

variable {N : BasedDiagram} {K : Set N.Surface} {B : SlideFrame N.Surface N.d K} {e : ℝ}
  {R : NiceRealisation N {l : Fin N.d // l ≠ B.kept ∧ l ≠ B.slid}} (hR : R.IsFramed B e)
  (he : B.shape.IsPictureSmall e (frameMargin B))
include hR

/-- The points of the generators of a cap are on the circles with their number. -/
theorem tuple_mem_upper (s b : Bool) (r : {l : Fin N.d // l ≠ B.kept ∧ l ≠ B.slid} → Bool)
    (k : Fin N.d) : R.tuple (capGen s b, r) k ∈ range (N.upper (capPerm B.kept B.slid s k)) := by
  obtain ⟨j, rfl⟩ := R.idx.surjective k
  have h := R.upper_mem (crossingAt (capGen s b, r) j)
  rw [upperIndex_crossingAt] at h
  rw [NiceRealisation.tuple, Equiv.symm_apply_apply]
  convert h using 3
  rw [hR.idx_eq]
  cases s
  · rcases j with (_ | _) | l <;> rfl
  · rcases j with (_ | _) | l
    exacts [Equiv.swap_apply_right _ _, Equiv.swap_apply_left _ _,
      Equiv.swap_apply_of_ne_of_ne l.2.1 l.2.2]

/-- The points of the generators of a cap on the kept and the old circle. -/
theorem tuple_capGen_core (s b : Bool) (r : {l : Fin N.d // l ≠ B.kept ∧ l ≠ B.slid} → Bool) :
    R.tuple (capGen s b, r) B.kept = R.table.crossing (.inl (if s then .p else .e, true)) ∧
      R.tuple (capGen s b, r) B.slid = R.table.crossing (.inl (if s then .f else .q, b)) := by
  have h : ∀ t : Bool, R.tuple (capGen s b, r) (niceIndex B (.inl t)) =
      R.table.crossing (crossingAt (capGen s b, r) (.inl t)) := fun t => by
    rw [NiceRealisation.tuple, hR.idx_eq, Equiv.symm_apply_apply]
  refine ⟨(h true).trans ?_, (h false).trans ?_⟩ <;> cases s <;> rfl

/-- The other points of a generator do not depend on the core. -/
theorem tuple_eq_of_ne (g g' : Gen) (r : {l : Fin N.d // l ≠ B.kept ∧ l ≠ B.slid} → Bool)
    {k : Fin N.d} (hk : k ≠ B.kept) (hk' : k ≠ B.slid) : R.tuple (g, r) k = R.tuple (g', r) k := by
  have h : k = niceIndex B (.inr ⟨k, hk, hk'⟩) := rfl
  rw [h, NiceRealisation.tuple, NiceRealisation.tuple, hR.idx_eq, Equiv.symm_apply_apply]
  rfl

/-- The generators of a cap are in its box. -/
theorem generator_mem_cap (s b : Bool) (r : {l : Fin N.d // l ≠ B.kept ∧ l ≠ B.slid} → Bool) :
    (R.generator (capGen s b, r)).1 ∈ boxSet (update (fun k => {R.tuple (capGen s s, r) k}) B.slid
      (B.chart '' oldCap B.shape e s)) := by
  refine ⟨R.tuple (capGen s b, r), fun k => ?_, rfl⟩
  rcases eq_or_ne k B.slid with rfl | hk
  · obtain ⟨z, hz, h1, h2, -⟩ := hR.crossing_core (if s then .f else .q, b)
    rw [update_self, (tuple_capGen_core hR s b r).2, hz]
    refine mem_image_of_mem _ ?_
    cases s
    exacts [⟨h1.le, h2.ge⟩, ⟨h1.le, h2.le⟩]
  · rw [update_of_ne hk]
    rcases eq_or_ne k B.kept with rfl | hk'
    · exact (tuple_capGen_core hR s b r).1.trans (tuple_capGen_core hR s s r).1.symm
    · exact tuple_eq_of_ne hR _ _ r hk' hk

include he

/-- The other points of the first generator of a cap are not in the cap. -/
theorem tuple_notMem_cap (s : Bool) (r : {l : Fin N.d // l ≠ B.kept ∧ l ≠ B.slid} → Bool)
    {k : Fin N.d} (hk : k ≠ B.slid) :
    R.tuple (capGen s s, r) k ∉ B.chart '' oldCap B.shape e s := by
  have hwin := (oldCap_subset he s).trans (thickened_subset_window B)
  obtain ⟨j, rfl⟩ := R.idx.surjective k
  rw [NiceRealisation.tuple, Equiv.symm_apply_apply]
  rcases j with (_ | _) | l
  · exact absurd (by rw [hR.idx_eq]; rfl) hk
  · have hkept : ∀ c : Kind × Bool, (c.1 = .p ∨ c.1 = .e) →
        (R.table.crossing (.inl c) : N.Surface) ∉ B.chart '' oldCap B.shape e s := by
      rintro c hc ⟨w, hw, h⟩
      obtain ⟨z, hz, hlo, hup, -⟩ := hR.crossing_core c
      have h1 : B.shape.keptForm z = 0 ∧
          (B.shape.outerForm e z = 0 ∨ B.shape.innerForm e z = 0) := by
        obtain ⟨k, b⟩ := c
        rcases hc with rfl | rfl
        exacts [⟨hlo, .inl hup⟩, ⟨hlo, .inr hup⟩]
      obtain rfl := B.isDisc.injOn (B.window_subset (hwin hw)) (B.window_subset
        (thickened_subset_window B (he.mem_planeZone h1.2).1)) (h.trans hz)
      have h2 : B.shape.oldForm w ≤ 0 := by
        cases s
        exacts [hw.1, hw.1]
      exact (PantsShape.keptForm_pos h2).ne' h1.1
    cases s
    exacts [hkept (.e, true) (.inr rfl), hkept (.p, true) (.inl rfl)]
  · obtain ⟨θ, hθ⟩ := exists_crossing_eq_shell hR (crossingAt (capGen s s, r) (.inr l))
    rw [lowerIndex_crossingAt] at hθ
    rw [← hθ]
    exact fun h => B.shell_window _ l.2.1 l.2.2 _ (by simp) (image_mono hwin h)

/-- **The caps of a slide** are lenses in charts. -/
theorem isLensBox_cap {a : Fin N.d → Circle → N.Surface} (ha : IsCurveFamily a)
    (hal : range ∘ a = range ∘ N.lower) (s : Bool)
    (r : {l : Fin N.d // l ≠ B.kept ∧ l ≠ B.slid} → Bool) :
    IsLensBox a (N.upper ∘ capPerm B.kept B.slid s) B.slid
      (update (fun k => {R.tuple (capGen s s, r) k}) B.slid (B.chart '' oldCap B.shape e s)) := by
  have hdom := ((oldCap_subset he s).trans (thickened_subset_window B)).trans B.window_subset
  have := he.pos; have := he.old; have := he.kept; have := he.gap
  have := B.shape.old_lt; have := B.shape.oldRight_lt; have := B.shape.kept_lt
  refine isLensBox_update ha (fun k => ?_) (tuple_mem_upper hR s s r) ?_ ?_ fun k hk =>
    tuple_notMem_cap hR he s r hk
  · have h := R.lower_mem (crossingAt (capGen s s, r) (R.idx.symm k))
    rw [lowerIndex_crossingAt, Equiv.apply_symm_apply] at h
    exact (congrFun hal k).ge h
  · refine IsCompact.isClosed (IsCompact.image_of_continuousOn ?_
      (B.isDisc.contMDiffOn.continuousOn.mono hdom))
    cases s
    exacts [isCompact_crescent _ _ _ _, (isCompact_and_convex_lens _ _ _ _).1]
  · cases s
    · exact exists_chart_crescent B.isDisc.isOpen B.isDisc.contMDiffOn.continuousOn B.isDisc.injOn
        (l := B.shape.keptLeft) (by nlinarith) (by nlinarith) hdom
    · exact exists_chart_lens B.isDisc.isOpen B.isDisc.contMDiffOn.continuousOn B.isDisc.injOn hdom

/-- **The upper edge of a cap** is an arc between its two generators. -/
theorem exists_capArc (s : Bool) (r : {l : Fin N.d // l ≠ B.kept ∧ l ≠ B.slid} → Bool) :
    ∃ θ : Bool → ℝ, θ false < θ true ∧ θ true < θ false + 2 * π ∧
      (∀ b, N.upper (capPerm B.kept B.slid s B.slid) (Circle.exp (θ b)) =
        R.tuple (capGen s b, r) B.slid) ∧
      {u | N.upper (capPerm B.kept B.slid s B.slid) u ∈ B.chart '' oldCap B.shape e s} ⊆
        Circle.exp '' Icc (θ false) (θ true) := by
  have := he.pos; have := he.old; have := he.kept; have := he.gap
  have := B.shape.old_lt; have := B.shape.oldRight_lt; have := B.shape.kept_lt
  set l := if s then B.shape.oldRight - e else B.shape.oldLeft + e
  set l' := if s then B.shape.keptRight - 2 * e else B.shape.keptRight - e
  have hup : ∀ u, N.upper (capPerm B.kept B.slid s B.slid) u = B.chart (roundCurve l l' u) := by
    intro u
    rw [hR.upper_eq]
    cases s <;> simp [niceAt, l, l', capPerm, B.kept_ne]
  obtain ⟨z₀, h₀, h₀'⟩ := hR.crossing_core (if s then .f else .q, false)
  obtain ⟨z₁, h₁, h₁'⟩ := hR.crossing_core (if s then .f else .q, true)
  obtain ⟨θ₀, θ₁, hlt, hlt', e₀, e₁, harc⟩ := exists_roundArc (x := B.shape.oldLeft)
    (y := B.shape.oldRight) (l := l) (r := l') (by cases s <;> simp [l, l'] <;> linarith)
    (by cases s <;> simp [l, l'] <;> linarith) (z₀ := z₀) (z₁ := z₁)
    (by cases s <;> exact h₀') (by cases s <;> exact h₁')
  refine ⟨fun b => if b then θ₁ else θ₀, hlt, hlt', fun b => ?_, fun u hu => harc ?_⟩
  · rw [hup, (tuple_capGen_core hR s b r).2]
    cases b
    exacts [(congrArg B.chart e₀).trans h₀.symm, (congrArg B.chart e₁).trans h₁.symm]
  · have hu' : N.upper (capPerm B.kept B.slid s B.slid) u ∈ B.chart '' oldCap B.shape e s := hu
    rw [hup] at hu'
    obtain ⟨w, hw, h⟩ := hu'
    have hform := roundForm_roundCurve l l' u
    have h1 := B.isDisc.injOn (B.window_subset ((oldCap_subset he s).trans
      (thickened_subset_window B) hw)) (B.window_subset (thickened_subset_window B
        (he.mem_planeZone (by cases s; exacts [.inl hform, .inr hform])).1)) h
    rw [mem_ofPred_eq, ← h1]
    cases s
    exacts [hw.1, hw.1]

omit he in
/-- The regions of the domain of a cap are in the cap. -/
theorem region_subset_cap (s : Bool) {n : RegionName {l : Fin N.d // l ≠ B.kept ∧ l ≠ B.slid}}
    (hn : ofCoeff (capCoeff s, 0) n ≠ 0) : R.table.region n ⊆ B.chart '' oldCap B.shape e s := by
  rcases n with n | n
  · rw [hR.region_core]
    refine image_mono fun z hz => ?_
    cases s <;> cases n <;> simp [ofCoeff, capCoeff] at hn
    exacts [⟨hz.1.le, hz.2.le⟩, ⟨hz.1.le, hz.2.le⟩]
  · simp [ofCoeff] at hn

end Frame

/-- **The sign of a cap is that of a disc** that moves the point on the old circle in the cap. -/
theorem exists_hasDiskSign_cap {D : PointedDiagram} {K : Set D.Surface}
    {B : SlideFrame D.Surface D.d K} {e : ℝ} (he : B.shape.IsPictureSmall e (frameMargin B))
    {R : NiceRealisation (toBasedDiagram D) {l : Fin D.d // l ≠ B.kept ∧ l ≠ B.slid}}
    (hR : NiceRealisation.IsFramed (D := toBasedDiagram D) B e R) (A : FloerAnalysis.AnalyticData D)
    (o : TamedSystem D) (ht : {J | A.IsPath J} ⊆ {J | Orientation.IsTamedPath
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J}) (s : Bool)
    (r : {l : Fin D.d // l ≠ B.kept ∧ l ≠ B.slid} → Bool) :
    ∃ (ψ : Degeneration.Cls D.lower D.upper (R.generator (capGen s s, r))
        (R.generator (capGen s !s, r)))
      (u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      o.HasDiskSign (x := R.generator (capGen s s, r)) (y := R.generator (capGen s !s, r))
        (complexPath D.d (SymmetricProductSpace D.Surface D.d)) ψ {v | IsTranslate u v}
        (Sutured.polygonSign (toBasedData A) (restrictPaths o ht) (R.generator (capGen s s, r))
          (R.generator (capGen s !s, r)) (R.table.spread (ofCoeff (capCoeff s, 0)))) ∧
      ∀ z, u z ∈ boxSet (update (fun k => {R.tuple (capGen s s, r) k}) B.slid
        (B.chart '' oldCap B.shape e s)) := by
  obtain ⟨⟨φ, hφ⟩, hclass, hpoly⟩ := isPolygonDomain_spread R
    ((isIndexOne_iff (capGen s s, r) (capGen s !s, r) (capCoeff s, 0)).2
      (.inl ⟨rfl, capCoeff_mem s, rfl⟩))
  refine exists_hasDiskSign_polygonSign A o (Q := R.tuple (capGen s s, r)) rfl
    (by simpa using ((isLensBox_cap hR he D.isCurveFamily_lower rfl s r).isCompact B.slid).isClosed)
    (fun k hk => tuple_notMem_cap hR he s r hk) hφ
    (((hclass _ hφ).1 1).2 rfl) hpoly (fun p _ hp => ?_) ht
  rw [RegionTable.spread] at hp
  split_ifs at hp with h'
  exacts [region_subset_cap hR s hp h'.choose_spec, absurd rfl hp]

end RefinedNotions
