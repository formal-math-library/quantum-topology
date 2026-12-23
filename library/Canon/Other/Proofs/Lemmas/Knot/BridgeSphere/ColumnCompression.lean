import Canon.Other.Proofs.Lemmas.Analysis.SmoothFlow
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.SphereCritical
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.ODE.Gronwall

/-!
# Compression of columns

Space is cut into columns, the lines of a norm-preserving isotopy through the origin. A function
of the column says how far each is compressed towards the origin within a shell; it is locally
zero or one at the placed knot, and at the placed sphere unless the sphere holds the column.

## Main definitions

* `Canon.BridgeSphere.columnValue`, `Canon.BridgeSphere.IsColumnProfile`.

## Main statements

* `Canon.BridgeSphere.IsColumnProfile.exists_compression`.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function Metric

namespace Canon.BridgeSphere

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The value of `α` on the column of `Ψ` through the point that the position `φ` gives to `x`. -/
def columnValue (φ Ψ : AmbientIsotopy) (α : E → ℝ) (x : E) : ℝ := α (Ψ.invFun 1 (φ.toFun 1 x))

/-- A profile of the columns of `Ψ` for the shell between the radii `l` and `u`: a function of the
direction with values in the unit interval, locally zero or one at the knot in the shell, and at
the sphere there unless the sphere holds the column through the shell. -/
structure IsColumnProfile (M : Knot) (φ Ψ : AmbientIsotopy) (l u : ℝ) (α : E → ℝ) : Prop where
  norm : ∀ y, ‖Ψ.toFun 1 y‖ = ‖y‖
  smooth : ∀ y, y ≠ 0 → ContDiffAt ℝ ∞ α y
  radial : ∀ c : ℝ, 0 < c → ∀ y, α (c • y) = α y
  mem_unit : ∀ y, α y ∈ Icc (0 : ℝ) 1
  knot : ∀ t, ‖φ.toFun 1 (M.curve t)‖ ∈ Ioo l u →
    (∀ᶠ z in 𝓝 (M.curve t), columnValue φ Ψ α z = 0) ∨
      ∀ᶠ z in 𝓝 (M.curve t), columnValue φ Ψ α z = 1
  sphere : ∀ x, ‖x‖ = 1 → ‖φ.toFun 1 x‖ ∈ Ioo l u →
    (∀ᶠ z in 𝓝 x, columnValue φ Ψ α z = 0) ∨ (∀ᶠ z in 𝓝 x, columnValue φ Ψ α z = 1) ∨
      ∀ r ∈ Ioo l u, Ψ.toFun 1 (r • ‖φ.toFun 1 x‖⁻¹ • Ψ.invFun 1 (φ.toFun 1 x)) ∈
        φ.toFun 1 '' Metric.sphere (0 : E) 1

/-- A flow of the line that moves no point up, fixes the points outside an interval and lowers
each point inside it below any other one there. -/
lemma exists_lineFlow {a b : ℝ} (hab : a < b) :
    ∃ Φ : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (fun p : ℝ × ℝ => Φ p.1 p.2) ∧ (∀ r, Φ 0 r = r) ∧
      (∀ s t r, Φ (s + t) r = Φ s (Φ t r)) ∧ (∀ t r, r ∉ Ioo a b → Φ t r = r) ∧
      (∀ t, StrictMono (Φ t)) ∧ (∀ t r, 0 < deriv (Φ t) r) ∧ (∀ r, Antitone fun t => Φ t r) ∧
      (∀ r ∈ Ioo a b, StrictAnti fun t => Φ t r) ∧
      ∀ r ∈ Ioo a b, ∀ s ∈ Ioo a b, ∃ T, ∀ t ≥ T, Φ t r < s := by
  let β : ContDiffBump ((a + b) / 2) :=
    ⟨(b - a) / 4, (b - a) / 2, by linarith, by linarith⟩
  have hin : ∀ r, r ∈ Ioo a b ↔ dist r ((a + b) / 2) < β.rOut := fun r => by
    simp only [β, Real.dist_eq, abs_lt, mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hpos : ∀ r ∈ Ioo a b, 0 < β r := fun r hr => β.pos_of_mem_ball ((hin r).1 hr)
  have hzero : ∀ r, r ∉ Ioo a b → β r = 0 := fun r hr =>
    β.zero_of_le_dist (not_lt.1 fun h => hr ((hin r).2 h))
  have hV : ContDiff ℝ ∞ fun r => -β r := β.contDiff.neg
  obtain ⟨K, hK⟩ := (hV.of_le (by simp) : ContDiff ℝ 1 fun r => -β r
    ).lipschitzWith_of_hasCompactSupport β.hasCompactSupport.neg one_ne_zero
  obtain ⟨Φ, hΦs, hΦ0, hΦa, hΦ⟩ := exists_smoothFlow (L := 1) hK (fun r => by
    simp [abs_of_nonneg β.nonneg, β.le_one]) hV
  have hfix : ∀ t r, r ∉ Ioo a b → Φ t r = r := fun t r hr =>
    congrFun (ODE_solution_unique_univ (v := fun _ x => -β x) (s := fun _ => univ) (t₀ := 0)
      (g := fun _ => r) (fun _ => hK.lipschitzOnWith) (fun u => ⟨hΦ r u, mem_univ _⟩)
      (fun u => ⟨by simpa [hzero r hr] using hasDerivAt_const u r, mem_univ _⟩) (hΦ0 r)) t
  have hinv : ∀ t, LeftInverse (Φ (-t)) (Φ t) := fun t r => by
    rw [← hΦa, neg_add_cancel, hΦ0]
  have hmem : ∀ t r, r ∈ Ioo a b → Φ t r ∈ Ioo a b := fun t r hr => by
    by_contra h
    have := hinv t r
    rw [hfix (-t) _ h] at this
    exact h (this.symm ▸ hr)
  have hd : ∀ r t, HasDerivAt (fun u => Φ u r) (-β (Φ t r)) t := hΦ
  have hcd : ∀ t, ContDiff ℝ ∞ (Φ t) := fun t =>
    hΦs.comp (contDiff_const.prodMk contDiff_id)
  have hmono : ∀ t, StrictMono (Φ t) := fun t =>
    ((hcd t).continuous.strictMono_of_inj (hinv t).injective).resolve_right fun h => by
      have := h (show a - 1 < b + 1 by linarith)
      rw [hfix t _ (fun hh => by linarith [hh.2]), hfix t _ (fun hh => by linarith [hh.1])] at this
      linarith
  have hderiv : ∀ t r, 0 < deriv (Φ t) r := fun t r => by
    refine lt_of_le_of_ne (hmono t).monotone.deriv_nonneg fun h0 => ?_
    have h1 := ((hcd (-t)).differentiable (by simp) _).hasDerivAt.comp r
      ((hcd t).differentiable (by simp) r).hasDerivAt
    rw [show Φ (-t) ∘ Φ t = id from funext (hinv t), ← h0, mul_zero] at h1
    exact one_ne_zero ((hasDerivAt_id r).unique h1)
  refine ⟨Φ, hΦs, hΦ0, hΦa, hfix, hmono, hderiv,
    fun r => antitone_of_deriv_nonpos (fun t => (hd r t).differentiableAt) fun t => by
      rw [(hd r t).deriv]; exact neg_nonpos.2 β.nonneg,
    fun r hr => strictAnti_of_deriv_neg fun t => by
      rw [(hd r t).deriv]; exact neg_neg_of_pos (hpos _ (hmem t r hr)), fun r hr s hs => ?_⟩
  by_contra! hno
  obtain ⟨m, hm, hβm⟩ : ∃ m > 0, ∀ x ∈ Icc s (max r s), m ≤ β x := by
    obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (le_max_right r s))
      β.continuous.continuousOn
    exact ⟨β x, hpos x ⟨hs.1.trans_le hx.1, hx.2.trans_lt (max_lt hr.2 hs.2)⟩,
      fun y hy => hmin hy⟩
  have hanti : Antitone fun t => Φ t r := antitone_of_deriv_nonpos
    (fun t => (hd r t).differentiableAt) fun t => by
      rw [(hd r t).deriv]; exact neg_nonpos.2 β.nonneg
  have hstay : ∀ t ≥ 0, Φ t r ∈ Icc s (max r s) := fun t ht => by
    obtain ⟨t', ht', h'⟩ := hno t
    exact ⟨h'.trans (hanti ht'), (hanti ht).trans ((hΦ0 r).le.trans (le_max_left _ _))⟩
  set T := (max r s - s + 1) / m
  have hT : 0 ≤ T := div_nonneg (by linarith [le_max_right r s]) hm.le
  have key := (convex_Icc 0 T).image_sub_le_mul_sub_of_deriv_le
    (f := fun t => Φ t r) (C := -m) (fun t _ => (hd r t).continuousAt.continuousWithinAt)
    (fun t _ => (hd r t).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [(hd r t).deriv]
      exact neg_le_neg (hβm _ (hstay t (interior_subset ht).1)))
    0 (left_mem_Icc.2 hT) T (right_mem_Icc.2 hT) hT
  have hmT : m * T = max r s - s + 1 := mul_div_cancel₀ _ hm.ne'
  simp only [hΦ0, sub_zero, neg_mul, hmT] at key
  linarith [(hstay T hT).1, le_max_left r s]

/-- The radial isotopy that at time `t` moves the norm of a point by the flow `Φ` for `t` times
the value of `α` on its line. -/
lemma exists_radialCompression {Φ : ℝ → ℝ → ℝ} (hΦs : ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 p.2)
    (hΦ0 : ∀ r, Φ 0 r = r) (hΦa : ∀ s t r, Φ (s + t) r = Φ s (Φ t r))
    (hΦm : ∀ t, StrictMono (Φ t)) {a : ℝ} (ha : 0 < a) (hΦf : ∀ t, ∀ r < a, Φ t r = r)
    {α : E → ℝ} (hα : ∀ y, y ≠ 0 → ContDiffAt ℝ ∞ α y)
    (hαr : ∀ c : ℝ, 0 < c → ∀ y, α (c • y) = α y) :
    ∃ R : AmbientIsotopy, ∀ t y, ‖R.toFun t y‖ = Φ (t * α y) ‖y‖ := by
  have hz : ∀ s, Φ s 0 = 0 := fun s => hΦf s 0 ha
  have hpos : ∀ s r, 0 < r → 0 < Φ s r := fun s r hr => by simpa [hz] using hΦm s hr
  let F : ℝ → E → E := fun t y => (Φ (t * α y) ‖y‖ / ‖y‖) • y
  have hnorm : ∀ t y, ‖F t y‖ = Φ (t * α y) ‖y‖ := fun t y => by
    rcases eq_or_ne y 0 with rfl | hy
    · simp [F, hz]
    · have h := norm_pos_iff.2 hy
      simp only [F, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos (hpos (t * α y) _ h) h), div_mul_cancel₀ _ h.ne']
  have hsmooth : ContDiff ℝ ∞ (uncurry F) := contDiff_iff_contDiffAt.2 fun ⟨t, y⟩ => by
    rcases eq_or_ne y 0 with rfl | hy
    · refine contDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [(continuous_snd.norm.tendsto (t, (0 : E))).eventually
        (gt_mem_nhds (show ‖((t, (0 : E))).2‖ < a by simpa using ha))] with p hp
      rcases eq_or_ne p.2 0 with hp0 | hp0
      · simp [uncurry, F, hp0]
      · simp [uncurry, F, hΦf _ _ hp, hp0]
    · have hn : ContDiffAt ℝ ∞ (fun p : ℝ × E => ‖p.2‖) (t, y) :=
        (contDiffAt_norm ℝ hy).comp (t, y) contDiffAt_snd
      exact ((hΦs.contDiffAt.comp (t, y) (f := fun p : ℝ × E => (p.1 * α p.2, ‖p.2‖))
        ((contDiffAt_fst.mul ((hα y hy).comp (t, y) contDiffAt_snd)).prodMk hn)).div hn
          (norm_ne_zero_iff.2 hy)).smul contDiffAt_snd
  have hinv : ∀ t y, F (-t) (F t y) = y := fun t y => by
    rcases eq_or_ne y 0 with rfl | hy
    · simp [F]
    have h := norm_pos_iff.2 hy
    have hα' : α (F t y) = α y := hαr _ (div_pos (hpos _ _ h) h) y
    have h' := hpos (t * α y) _ h
    change (Φ (-t * α (F t y)) ‖F t y‖ / ‖F t y‖) • F t y = y
    rw [hα', hnorm, ← hΦa, show -t * α y + t * α y = 0 by ring, hΦ0]
    simp only [F, smul_smul]
    rw [show ‖y‖ / Φ (t * α y) ‖y‖ * (Φ (t * α y) ‖y‖ / ‖y‖) = 1 by field_simp, one_smul]
  refine ⟨⟨F, fun t => F (-t), hsmooth, hsmooth.comp (contDiff_fst.neg.prodMk contDiff_snd), hinv,
    fun t y => by simpa using hinv (-t) y, fun y => ?_⟩, hnorm⟩
  rcases eq_or_ne y 0 with rfl | hy
  · simp [F]
  · simp [F, hΦ0, hy]

variable {M : Knot} {φ Ψ : AmbientIsotopy} {l u : ℝ} {α : E → ℝ}

/-- The columns in the shell from `l` to `u` are compressed towards the origin as far as the
profile says: the new height is no higher, is the same where the profile is zero, and is below
`s ^ 2` at the norm `t` where it is one; the critical points and punctures stay apart. -/
theorem IsColumnProfile.exists_compression (h : IsPosition M φ)
    (hp : IsColumnProfile M φ Ψ l u α) (hP : {x ∈ range M.curve | ‖x‖ = 1}.Finite)
    (hl : 0 < l) {s t : ℝ} (hs : l < s) (hst : s < t) (ht : t < u) :
    ∃ φ' : AmbientIsotopy, IsPosition M φ' ∧
      sphereCritical (radialHeight φ') = sphereCritical (radialHeight φ) ∧
      maxima φ' M ≤ maxima φ M ∧ (∀ x, radialHeight φ' x ≤ radialHeight φ x) ∧
      (∀ x, columnValue φ Ψ α x = 0 → radialHeight φ' x = radialHeight φ x) ∧
      ∀ x, columnValue φ Ψ α x = 1 → ‖φ.toFun 1 x‖ = t → radialHeight φ' x < s ^ 2 := by
  obtain ⟨a, hla, has⟩ := exists_between hs
  obtain ⟨b, htb, hbu⟩ := exists_between ht
  obtain ⟨Φ, hΦs, hΦ0, hΦa, hΦf, hΦm, hΦd, hΦle, hΦlt, hΦto⟩ :=
    exists_lineFlow (show a < b by linarith)
  obtain ⟨T, hT⟩ := hΦto t ⟨by linarith, htb⟩ s ⟨has, by linarith⟩
  set ρ : E → ℝ := fun x => ‖φ.toFun 1 x‖
  set S := sphereCritical (radialHeight φ) ∪ {x ∈ range M.curve | ‖x‖ = 1}
  have hS1 : ∀ x ∈ S, ‖x‖ = 1 := fun x hx => hx.elim norm_of_mem_sphereCritical And.right
  have hSf : S.Finite := (h.morse.finite_sphereCritical (contDiff_radialHeight φ)).union hP
  -- a time after which no two of the special heights collide
  obtain ⟨τ, hτT, hτ0, hτ⟩ : ∃ τ, T ≤ τ ∧ 0 ≤ τ ∧
      ∀ x ∈ S, ∀ y ∈ S, ρ x ∈ Ioo a b → Φ τ (ρ x) ≠ ρ y := by
    have hbad : (⋃ x ∈ S, ⋃ y ∈ S, {τ | ρ x ∈ Ioo a b ∧ Φ τ (ρ x) = ρ y}).Finite := by
      refine hSf.biUnion fun x _ => hSf.biUnion fun y _ => Set.Subsingleton.finite ?_
      rintro c ⟨hc, hc'⟩ c' ⟨-, hc''⟩
      exact (hΦlt _ hc).injective (hc'.trans hc''.symm)
    obtain ⟨τ, hτ, hτn⟩ := (Ici_infinite (max T 0)).exists_notMem_finset hbad.toFinset
    refine ⟨τ, (le_max_left _ _).trans hτ, (le_max_right _ _).trans hτ, fun x hx y hy hxI e =>
      hτn (hbad.mem_toFinset.2 ?_)⟩
    simp only [mem_iUnion, mem_ofPred_eq]
    exact ⟨x, hx, y, hy, hxI, e⟩
  have ha : 0 < a := hl.trans hla
  obtain ⟨R, hR⟩ := exists_radialCompression (Φ := Φ) hΦs hΦ0 hΦa hΦm ha
    (fun c r hr => hΦf c r fun hh => hh.1.not_gt hr) (α := fun y => τ * α y)
    (fun y hy => contDiffAt_const.mul (hp.smooth y hy))
    fun c hc y => by simp only [hp.radial c hc y]
  set w : E → E := fun x => Ψ.invFun 1 (φ.toFun 1 x)
  have hw : ∀ x, ‖w x‖ = ρ x := fun x => by
    have := hp.norm (w x)
    simp only [w, Ψ.right_inv] at this
    exact this.symm
  set φ' := (φ.trans Ψ.symm).trans R
  set cv := columnValue φ Ψ α
  have hρ' : ∀ x, ‖φ'.toFun 1 x‖ = Φ (τ * cv x) (ρ x) := fun x => by
    change ‖R.toFun 1 (w x)‖ = _
    rw [hR, one_mul, hw]
    rfl
  have hg : ∀ x, radialHeight φ' x = Φ (τ * cv x) (ρ x) ^ 2 := fun x => by
    change ‖φ'.toFun 1 x‖ ^ 2 = _
    rw [hρ']
  have hgρ : ∀ x, radialHeight φ x = ρ x ^ 2 := fun x => rfl
  have hpos : ∀ c r, 0 < r → 0 < Φ c r := fun c r hr => by
    simpa [hΦf c 0 fun hh => hh.1.not_gt ha] using hΦm c hr
  have hne : ∀ x, φ.toFun 1 x ≠ 0 → φ'.toFun 1 x ≠ 0 := fun x hx h0 => by
    have h1 := hρ' x
    rw [h0, norm_zero] at h1
    exact (hpos _ _ (norm_pos_iff.2 hx)).ne h1
  have hρc : Continuous ρ := (φ.smooth_at 1).continuous.norm
  -- where the height is scaled
  have hscaled : ∀ c x, 0 < ρ x → (∀ᶠ z in 𝓝 x, cv z = c) →
      IsScaled (radialHeight φ) (radialHeight φ') x := by
    intro c x hx hev
    have hsq : Real.sqrt (radialHeight φ x) = ρ x := by
      rw [hgρ, Real.sqrt_sq hx.le]
    have hg0 : radialHeight φ x ≠ 0 := by rw [hgρ]; exact (pow_pos hx 2).ne'
    have hcd : ContDiff ℝ ∞ (Φ (τ * c)) := hΦs.comp (contDiff_const.prodMk contDiff_id)
    have hF : HasDerivAt (fun v => Φ (τ * c) (Real.sqrt v) ^ 2)
        (2 * Φ (τ * c) (ρ x) * (deriv (Φ (τ * c)) (ρ x) * (1 / (2 * ρ x))))
        (radialHeight φ x) := by
      have : HasDerivAt (fun v => Φ (τ * c) (Real.sqrt v) ^ 2) _ (radialHeight φ x) :=
        (((hcd.differentiable (by simp) (Real.sqrt (radialHeight φ x))).hasDerivAt).comp _
          (Real.hasDerivAt_sqrt hg0)).pow 2
      refine this.congr_deriv ?_
      simp [hsq]
    refine ⟨_, (hcd.contDiffAt.comp _ (Real.contDiffAt_sqrt hg0)).pow 2, ?_, ?_⟩
    · change 0 < deriv (fun v => Φ (τ * c) (Real.sqrt v) ^ 2) _
      rw [hF.deriv]
      exact mul_pos (mul_pos two_pos (hpos _ _ hx)) (mul_pos (hΦd _ _) (by positivity))
    · filter_upwards [hev] with z hz
      simp [hg, hz, hgρ, ρ]
  have hfar : ∀ x, 0 < ρ x → ρ x ∉ Ioo l u → IsScaled (radialHeight φ) (radialHeight φ') x := by
    intro x hx hxI
    refine ⟨id, contDiffAt_id, by simp, ?_⟩
    filter_upwards [hρc.continuousAt.eventually (isClosed_Icc.isOpen_compl.mem_nhds
      (show ρ x ∉ Icc a b from fun hh => hxI ⟨hla.trans_le hh.1, hh.2.trans_lt hbu⟩))] with z hz
    simp [hg, hgρ, hΦf _ _ fun hh => hz (Ioo_subset_Icc_self hh)]
  have hSpos : ∀ x, ‖x‖ = 1 → 0 < ρ x := fun x hx => norm_pos_iff.2 (h.ne_zero x hx)
  -- on the sphere: scaled, or regular for both heights
  have hsphere : ∀ x, ‖x‖ = 1 →
      (IsScaled (radialHeight φ) (radialHeight φ') x ∧
        (ρ x ∈ Ioo l u → cv x = 0 ∨ cv x = 1)) ∨
      (IsRegularAt (radialHeight φ) x ∧ IsRegularAt (radialHeight φ') x) := by
    intro x hx
    have hx0 := hSpos x hx
    by_cases hxI : ρ x ∈ Ioo l u
    swap
    · exact Or.inl ⟨hfar x hx0 hxI, fun h' => absurd h' hxI⟩
    rcases hp.sphere x hx hxI with h0 | h1 | hline
    · exact Or.inl ⟨hscaled 0 x hx0 h0, fun _ => Or.inl h0.self_of_nhds⟩
    · exact Or.inl ⟨hscaled 1 x hx0 h1, fun _ => Or.inr h1.self_of_nhds⟩
    refine Or.inr ?_
    set d := (ρ x)⁻¹ • w x
    have hd : ‖d‖ = 1 := by
      rw [norm_smul, hw, Real.norm_eq_abs, abs_inv, abs_of_pos hx0, inv_mul_cancel₀ hx0.ne']
    have hdx : ρ x • d = w x := by rw [smul_smul, mul_inv_cancel₀ hx0.ne', one_smul]
    let γ : ℝ → E := fun r => φ.invFun 1 (Ψ.toFun 1 (r • d))
    have hγx : γ (ρ x) = x := by simp [γ, hdx, w, Ψ.right_inv, φ.left_inv]
    have hγd : DifferentiableAt ℝ γ (ρ x) := (((φ.smooth_inv_at 1).comp
      ((Ψ.smooth_at 1).comp (contDiff_id.smul contDiff_const))).differentiable (by simp)) _
    have hγ1 : ∀ᶠ r in 𝓝 (ρ x), ‖γ r‖ = 1 := by
      filter_upwards [isOpen_Ioo.mem_nhds hxI] with r hr
      obtain ⟨y, hy, hyr⟩ := hline r hr
      have hy' : γ r = y := by
        change φ.invFun 1 _ = y
        rw [show Ψ.toFun 1 (r • d) = φ.toFun 1 y from hyr.symm, φ.left_inv]
      rw [hy']
      simpa using hy
    have hγρ : ∀ r, 0 ≤ r → ρ (γ r) = r := fun r hr => by
      simp [ρ, γ, φ.right_inv, hp.norm, norm_smul, hd, abs_of_nonneg hr]
    have hγv : ∀ r, 0 < r → cv (γ r) = cv x := fun r hr => by
      simp only [cv, columnValue, γ, φ.right_inv, Ψ.left_inv]
      rw [hp.radial r hr, ← hp.radial (ρ x) hx0 d, hdx]
    constructor
    · refine ⟨γ, ρ x, hγx, hγd, hγ1, ?_⟩
      have : radialHeight φ ∘ γ =ᶠ[𝓝 (ρ x)] fun r => r ^ 2 := by
        filter_upwards [Ioi_mem_nhds hx0] with r hr
        simp [hgρ, hγρ r (le_of_lt hr)]
      rw [this.deriv_eq]
      simp [hx0.ne']
    · refine ⟨γ, ρ x, hγx, hγd, hγ1, ?_⟩
      have : radialHeight φ' ∘ γ =ᶠ[𝓝 (ρ x)] fun r => Φ (τ * cv x) r ^ 2 := by
        filter_upwards [Ioi_mem_nhds hx0] with r hr
        simp [hg, hγρ r (le_of_lt hr), hγv r hr]
      rw [this.deriv_eq]
      have hcd : ContDiff ℝ ∞ (Φ (τ * cv x)) := hΦs.comp (contDiff_const.prodMk contDiff_id)
      have hder : HasDerivAt (fun r => Φ (τ * cv x) r ^ 2) _ (ρ x) :=
        (hcd.differentiable (by simp) (ρ x)).hasDerivAt.pow 2
      rw [hder.deriv]
      simp [(hpos (τ * cv x) _ hx0).ne', (hΦd (τ * cv x) (ρ x)).ne']
  have hknot : ∀ c, 0 < ρ (M.curve c) ∧
      IsScaled (radialHeight φ) (radialHeight φ') (M.curve c) ∧
        (ρ (M.curve c) ∈ Ioo l u → cv (M.curve c) = 0 ∨ cv (M.curve c) = 1) := by
    intro c
    have hc0 : 0 < ρ (M.curve c) :=
      norm_pos_iff.2 (by simpa [Knot.move_curve_apply] using h.knot.ne_zero c)
    refine ⟨hc0, ?_⟩
    by_cases hI : ρ (M.curve c) ∈ Ioo l u
    swap
    · exact ⟨hfar _ hc0 hI, fun h' => absurd h' hI⟩
    rcases hp.knot c hI with h0 | h1
    exacts [⟨hscaled 0 _ hc0 h0, fun _ => Or.inl h0.self_of_nhds⟩,
      ⟨hscaled 1 _ hc0 h1, fun _ => Or.inr h1.self_of_nhds⟩]
  obtain ⟨hpre, hsub, hmax⟩ := h.toIsPrePosition.of_change (fun x hx => hne x (h.ne_zero x hx))
    (fun c => hne _ (norm_pos_iff.1 (hknot c).1))
    (fun x hx => (hsphere x hx).imp And.left And.right)
    fun c => Or.inl ((hknot c).2.1.comp M.contDiff_curve.continuous.continuousAt)
  have hgd := (contDiff_radialHeight φ).differentiable (by simp)
  have hgd' := (contDiff_radialHeight φ').differentiable (by simp)
  have hcrit : sphereCritical (radialHeight φ') = sphereCritical (radialHeight φ) := by
    refine subset_antisymm hsub fun x hx => ?_
    obtain ⟨hn, hperp⟩ := (mem_sphereCritical_iff hgd).1 hx
    rcases hsphere x hn with ⟨hsc, -⟩ | ⟨hreg, -⟩
    · obtain ⟨k, -, hk, -⟩ := hsc.fderiv_eq (contDiff_radialHeight φ)
      exact (mem_sphereCritical_iff hgd').2 ⟨hn, fun v hv => by simp [hk, hperp v hv]⟩
    · exact absurd hx (hreg.notMem_sphereCritical (contDiff_radialHeight φ))
  -- the special values stay apart
  have hbit : ∀ x ∈ S, Φ (τ * cv x) (ρ x) = ρ x ∨
      (ρ x ∈ Ioo a b ∧ Φ (τ * cv x) (ρ x) = Φ τ (ρ x)) := by
    intro x hx
    by_cases hI : ρ x ∈ Ioo a b
    swap
    · exact Or.inl (hΦf _ _ hI)
    have hI' : ρ x ∈ Ioo l u := ⟨hla.trans hI.1, hI.2.trans hbu⟩
    have hb : cv x = 0 ∨ cv x = 1 := by
      rcases hx with hx | ⟨⟨c, rfl⟩, -⟩
      · rcases hsphere x (norm_of_mem_sphereCritical hx) with ⟨-, hb⟩ | ⟨hreg, -⟩
        exacts [hb hI', absurd hx (hreg.notMem_sphereCritical (contDiff_radialHeight φ))]
      · exact (hknot c).2.2 hI'
    rcases hb with hb | hb
    · exact Or.inl (by rw [hb, mul_zero, hΦ0])
    · exact Or.inr ⟨hI, by rw [hb, mul_one]⟩
  have key : ∀ x ∈ S, ∀ y ∈ S, radialHeight φ' x = radialHeight φ' y →
      radialHeight φ x = radialHeight φ y := by
    intro x hx y hy e
    rw [hg, hg, sq_eq_sq₀ (hpos _ _ (hSpos x (hS1 x hx))).le
      (hpos _ _ (hSpos y (hS1 y hy))).le] at e
    rw [hgρ, hgρ]
    congr 1
    rcases hbit x hx with ex | ⟨xI, ex⟩ <;> rcases hbit y hy with ey | ⟨yI, ey⟩ <;> rw [ex, ey] at e
    · exact e
    · exact absurd e.symm (hτ y hy x hx yI)
    · exact absurd e (hτ x hx y hy xI)
    · exact (hΦm τ).injective e
  refine ⟨φ', ⟨hpre, fun x hx y hy e => ?_, fun c hc x hx e => ?_, fun x hx y hy e => ?_⟩,
    hcrit, hmax, fun x => ?_, fun x hx => ?_, fun x hx hxt => ?_⟩
  · exact h.injOn (hcrit ▸ hx) (hcrit ▸ hy)
      (key x (Or.inl (hcrit ▸ hx)) y (Or.inl (hcrit ▸ hy)) e)
  · exact h.regular c hc x (hcrit ▸ hx)
      (key x (Or.inl (hcrit ▸ hx)) _ (Or.inr ⟨mem_range_self c, hc⟩) e)
  · exact h.injOn_punctures hx hy (key x (Or.inr hx) y (Or.inr hy) e)
  · rw [hg, hgρ]
    have h0 : 0 ≤ Φ (τ * cv x) (ρ x) := hρ' x ▸ norm_nonneg _
    refine pow_le_pow_left₀ h0 ?_ 2
    have := hΦle (ρ x) (mul_nonneg hτ0 (hp.mem_unit (w x)).1)
    simpa [hΦ0, cv, columnValue, w] using this
  · rw [hg, show cv x = 0 from hx, mul_zero, hΦ0, hgρ]
  · rw [hg, show cv x = 1 from hx, mul_one, show ρ x = t from hxt]
    exact pow_lt_pow_left₀ (hT τ hτT) (hpos _ _ (by linarith)).le two_ne_zero

end Canon.BridgeSphere

end
