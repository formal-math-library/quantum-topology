/-
Replacing an arc of a core system inside a chart does not change its class for a core relation.
-/
import Canon.Lemmas.Skein.Homotopy.ArcChain
import Canon.Lemmas.Skein.Homotopy.Monotone
import Canon.Lemmas.Skein.CoreTube
import Canon.Lemmas.Skein.Embedding
import Canon.Lemmas.Skein.Fibred.StrandGraph

/-!
# Arc replacement in a chart

Let `c` and `c'` be core systems of an oriented three-manifold which differ only in one window
of one core, and suppose that both windows lie in the image of one smooth injective
orientation-preserving map `ψ` of `ℝ³`.  Then `c` and `c'` are related by every core relation
(`Skein.Homotopy.rel_of_arc`).  No monotonicity is assumed, and the rest of the two systems
may run through the image of `ψ`.

The two windows are arcs of `ℝ³` in the chart.  They are joined by a finite chain of admissible
arcs in which consecutive arcs differ by a monotone move
(`Skein.Homotopy.exists_chain_isMonotoneMove`), and a monotone move does not change the class by
the monotone arc replacement.

## Main definitions and results

* `Skein.Homotopy.restSet`: the rest of a core system, off a window, seen in a chart.
* `Skein.Homotopy.isCoreSystem_splice_of_isAdmissibleArc`: an admissible arc spliced into a core
  system gives a core system.
* `Skein.Homotopy.rel_splice_of_isMonotoneMove`: a monotone move relates the two systems.
* `Skein.Homotopy.rel_of_arc`: arc replacement in a chart.
-/

open Set Filter Topology Function

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Homotopy

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The rest of the system of curves `c`, off the window of radius `r` about `m` of its `i₀`-th
curve and the translates of the window by integers, seen in the chart `ψ`: the points of `ℝ³`
which `ψ` sends to points of the curves at parameters outside the window. -/
def restSet {n : ℕ} (c : Fin n → ℝ → M) (i₀ : Fin n) (m r : ℝ)
    (ψ : EuclideanSpace ℝ (Fin 3) → M) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∃ j t, ¬ (j = i₀ ∧ ∃ k : ℤ, |t + k - m| < r) ∧ c j t = ψ p}

/-- An integer of absolute value less than `1` is zero. -/
theorem int_eq_zero_of_abs_cast_lt_one {k : ℤ} (h : |(k : ℝ)| < 1) : k = 0 := by
  have h1 : |k| < 1 := by exact_mod_cast h
  exact Int.abs_lt_one_iff.1 h1

variable [IsManifold I ∞ M]

/-- A curve `ψ ∘ Γ` in the image of a smooth orientation-preserving map `ψ` of `ℝ³` has
injective differential at a parameter exactly if the velocity of `Γ` does not vanish there. -/
theorem injective_mfderiv_comp_iff_of_preserves {o : Manifold.Orientation I M}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ)
    (hψo : (Manifold.Orientation.euclidean 3).Preserves o ψ)
    {Γ : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ} (hΓ : DifferentiableAt ℝ Γ s) :
    Injective (mfderiv 𝓘(ℝ, ℝ) I (fun t => ψ (Γ t)) s) ↔ deriv Γ s ≠ 0 := by
  refine ⟨fun hi h0 => ?_, injective_mfderiv_comp_chart hψ hψo hΓ⟩
  have hψd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ (Γ s) :=
    hψ.mdifferentiable (by simp) (Γ s)
  have hΓ' : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Γ s :=
    hΓ.mdifferentiableAt
  have hcomp : mfderiv 𝓘(ℝ, ℝ) I (ψ ∘ Γ) s =
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ (Γ s)).comp
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Γ s) := mfderiv_comp s hψd hΓ'
  have hval : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t => ψ (Γ t)) s t =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ (Γ s) (t • deriv Γ s) := by
    intro t
    have h1 : (fun t => ψ (Γ t)) = ψ ∘ Γ := rfl
    rw [h1, hcomp, mfderiv_eq_fderiv, ← fderiv_eq_smul_deriv]
    rfl
  have h1 := hval 1
  have h2 := hval 0
  rw [h0, smul_zero] at h1 h2
  have h3 : (1 : ℝ) = 0 := hi (h1.trans h2.symm)
  exact one_ne_zero h3

/-- **An admissible arc spliced into a core system gives a core system.**  Let the window of
radius `r` about `m` of the `i₀`-th curve of the core system `c` be the arc `α` seen in the chart
`ψ`.  If the arc `a` is admissible for this window, the reference arc `α` and the rest of `c`,
then `c` with the window replaced by `ψ ∘ a` is a core system. -/
theorem isCoreSystem_splice_of_isAdmissibleArc {o : Manifold.Orientation I M} {n : ℕ}
    {c : Fin n → ℝ → M} (hc : IsCoreSystem I c) {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (hψ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ) (hψi : Function.Injective ψ)
    (hψo : (Manifold.Orientation.euclidean 3).Preserves o ψ) (i₀ : Fin n) {m r₁ r : ℝ}
    (hr₁ : r₁ < r) (hr : r < 1 / 2) {α : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hcα : ∀ s, |s - m| < r → c i₀ s = ψ (α s)) {a : ℝ → EuclideanSpace ℝ (Fin 3)}
    (ha : IsAdmissibleArc m r₁ r α (restSet c i₀ m r ψ) a) :
    IsCoreSystem I (splice c i₀ m r fun s => ψ (a s)) := by
  refine isCoreSystem_splice hc i₀ hr₁ hr ?_ (fun s hs1 hs2 => ?_) (fun s hs => ?_) ?_
    (fun s _ => ?_) fun s hs j s' hss' => ?_
  · exact (hψ.comp ha.contDiff.contMDiff).contMDiffOn
  · rw [ha.eq_of_le s hs1, hcα s hs2]
  · exact (injective_mfderiv_comp_iff_of_preserves hψ hψo
      (ha.contDiff.differentiable (by simp) s)).2 (ha.deriv_ne s hs)
  · intro s hs s' hs' hss'
    exact ha.injOn hs hs' (hψi hss')
  · exact isInteriorPoint_of_preserves hψ hψo BoundarylessManifold.isInteriorPoint
  · by_contra hcon
    exact ha.notMem s hs ⟨j, s', hcon, hss'.symm⟩

/-- **A monotone move relates.**  If two admissible arcs differ by a monotone move, the core
systems obtained by splicing them into `c` are related by every core relation. -/
theorem rel_splice_of_isMonotoneMove [T2Space M] {o : Manifold.Orientation I M}
    (rel : CoreRelation o) {n : ℕ}
    {c : Fin n → ℝ → M} (hc : IsCoreSystem I c) {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (hψ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ) (hψi : Function.Injective ψ)
    (hψo : (Manifold.Orientation.euclidean 3).Preserves o ψ) (i₀ : Fin n) {m r₁ r : ℝ}
    (hr₁ : r₁ < r) (hr : r < 1 / 2) {α : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hcα : ∀ s, |s - m| < r → c i₀ s = ψ (α s)) {a b : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsMonotoneMove m r₁ r α (restSet c i₀ m r ψ) a b) :
    rel.Rel (splice c i₀ m r fun s => ψ (a s)) (splice c i₀ m r fun s => ψ (b s)) := by
  obtain ⟨ha, hb, m', ρ', ρ, ℓ, hρ', hρ, hsub, heq, hma, hmb⟩ := h
  -- the window of the move is not larger than the window of the arcs
  have hρr : ρ ≤ r := by
    by_contra hlt
    rw [not_le] at hlt
    have hr0 : 0 < r := lt_of_le_of_lt (abs_nonneg _) (hsub m' (by simpa using hρ'.trans hρ))
    rcases le_total m m' with hm | hm
    · have h1 := hsub (m' + r) (by rw [add_sub_cancel_left, abs_of_pos hr0]; exact hlt)
      rw [abs_lt] at h1
      linarith [h1.2]
    · have h1 := hsub (m' - r) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hr0]; exact hlt)
      rw [abs_lt] at h1
      linarith [h1.1]
  refine rel_of_monotone_arc' rel
    (isCoreSystem_splice_of_isAdmissibleArc hc hψ hψi hψo i₀ hr₁ hr hcα ha)
    (isCoreSystem_splice_of_isAdmissibleArc hc hψ hψi hψo i₀ hr₁ hr hcα hb) hψ hψi hψo i₀ hρ' hρ
    (lt_of_le_of_lt hρr hr) ha.contDiff hb.contDiff
    (fun s hs => splice_of_abs_lt hr.le (hsub s hs))
    (fun s hs => splice_of_abs_lt hr.le (hsub s hs)) heq ℓ hma hmb fun j s hjs => ?_
  by_cases hwin : j = i₀ ∧ ∃ k : ℤ, |s + k - m| < r
  · obtain ⟨rfl, k, hk⟩ := hwin
    rw [splice_of_abs_add_lt hr.le hk, splice_of_abs_add_lt hr.le hk, heq]
    by_contra hcon
    rw [not_le] at hcon
    exact hjs ⟨rfl, k, hcon.trans hρ⟩
  · rw [splice_of_not hwin, splice_of_not hwin]

/-- A chain of monotone moves relates. -/
theorem rel_splice_of_reflTransGen [T2Space M] {o : Manifold.Orientation I M}
    (rel : CoreRelation o) {n : ℕ}
    {c : Fin n → ℝ → M} (hc : IsCoreSystem I c) {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (hψ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ) (hψi : Function.Injective ψ)
    (hψo : (Manifold.Orientation.euclidean 3).Preserves o ψ) (i₀ : Fin n) {m r₁ r : ℝ}
    (hr₁ : r₁ < r) (hr : r < 1 / 2) {α : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hcα : ∀ s, |s - m| < r → c i₀ s = ψ (α s)) {a b : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : Relation.ReflTransGen (IsMonotoneMove m r₁ r α (restSet c i₀ m r ψ)) a b) :
    rel.Rel (splice c i₀ m r fun s => ψ (a s)) (splice c i₀ m r fun s => ψ (b s)) := by
  induction h with
  | refl => exact rel.refl _
  | tail _ hbc ih =>
    exact rel.trans (isCoreSystem_splice_of_isAdmissibleArc hc hψ hψi hψo i₀ hr₁ hr hcα hbc.1) ih
      (rel_splice_of_isMonotoneMove rel hc hψ hψi hψo i₀ hr₁ hr hcα hbc)

/-- **The two windows in the chart.**  Let the core systems `c` and `c'` differ only in the
window of radius `ρ` about `m` of their `i₀`-th curves, and let both closed windows lie in the
image of the chart `ψ`.  Then on a slightly larger window both curves are arcs `α` and `β` of
`ℝ³` seen in the chart, which agree off the window of radius `ρ` and are admissible for the
larger window and the rest of `c`. -/
theorem exists_chart_arcs {o : Manifold.Orientation I M} {n : ℕ} {c c' : Fin n → ℝ → M}
    (hc : IsCoreSystem I c) (hc' : IsCoreSystem I c') {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (hψ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ) (hψi : Function.Injective ψ)
    (hψo : (Manifold.Orientation.euclidean 3).Preserves o ψ) (i₀ : Fin n) {m ρ : ℝ}
    (hρ : 0 < ρ) (hρ2 : ρ < 1 / 2) (hcψ : ∀ s, |s - m| ≤ ρ → c i₀ s ∈ range ψ)
    (hc'ψ : ∀ s, |s - m| ≤ ρ → c' i₀ s ∈ range ψ)
    (hout : ∀ j s, ¬ (j = i₀ ∧ ∃ k : ℤ, |s + k - m| < ρ) → c' j s = c j s) :
    ∃ (r₁ r : ℝ) (α β : ℝ → EuclideanSpace ℝ (Fin 3)), ρ < r₁ ∧ r₁ < r ∧ r < 1 / 2 ∧
      (∀ s, |s - m| < r → c i₀ s = ψ (α s)) ∧ (∀ s, |s - m| < r → c' i₀ s = ψ (β s)) ∧
      (∀ s, ρ ≤ |s - m| → β s = α s) ∧ IsAdmissibleArc m r₁ r α (restSet c i₀ m r ψ) α ∧
      IsAdmissibleArc m r₁ r α (restSet c i₀ m r ψ) β := by
  classical
  have hopen : IsOpen (range ψ) := CoreTube.isOpen_range_of_preserves hψ hψo
  set κ : M → EuclideanSpace ℝ (Fin 3) := Function.invFunOn ψ univ with hκdef
  have hκ : ∀ p, κ (ψ p) = p := fun p => hψi.injOn.leftInvOn_invFunOn (mem_univ p)
  have hψκ : ∀ x ∈ range ψ, ψ (κ x) = x := by
    rintro _ ⟨p, rfl⟩
    rw [hκ]
  have hκs : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ κ (range ψ) :=
    CoreTube.contMDiffOn_invFunOn_of_preserves hψ hψi hψo
  -- the parameters at which the old curve lies in the chart form an open set; widen the window
  set U : Set ℝ := {s | c i₀ s ∈ range ψ} with hUdef
  have hU : IsOpen U := hopen.preimage (hc.1 i₀).continuous
  have hKU : Icc (m - ρ) (m + ρ) ⊆ U := fun s hs =>
    hcψ s (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  obtain ⟨δ, hδ, hδU⟩ := isCompact_Icc.exists_cthickening_subset_open hU hKU
  set r : ℝ := ρ + min δ ((1 / 2 - ρ) / 2) with hr
  have hmin : 0 < min δ ((1 / 2 - ρ) / 2) := lt_min hδ (by linarith)
  have hminδ : min δ ((1 / 2 - ρ) / 2) ≤ δ := min_le_left _ _
  have hρr : ρ < r := by linarith
  have hr2 : r < 1 / 2 := by
    have := min_le_right δ ((1 / 2 - ρ) / 2)
    linarith
  have hrU : Icc (m - r) (m + r) ⊆ U := by
    intro s hs
    refine hδU ?_
    rcases le_total s (m - ρ) with h1 | h1
    · refine Metric.mem_cthickening_of_dist_le s (m - ρ) δ _ ?_ ?_
      · exact ⟨le_rfl, by linarith⟩
      · rw [Real.dist_eq, abs_of_nonpos (by linarith)]
        linarith [hs.1]
    · rcases le_total s (m + ρ) with h2 | h2
      · exact Metric.self_subset_cthickening _ ⟨h1, h2⟩
      · refine Metric.mem_cthickening_of_dist_le s (m + ρ) δ _ ?_ ?_
        · exact ⟨by linarith, le_rfl⟩
        · rw [Real.dist_eq, abs_of_nonneg (by linarith)]
          linarith [hs.2]
  have hIcc : ∀ s, |s - m| < r → s ∈ Icc (m - r) (m + r) := fun s hs =>
    ⟨by linarith [(abs_lt.1 hs).1], by linarith [(abs_lt.1 hs).2]⟩
  -- on the collar of the window the two curves agree
  have hcollar : ∀ s, ρ ≤ |s - m| → |s - m| < r → c' i₀ s = c i₀ s := by
    intro s hs1 hs2
    refine hout i₀ s ?_
    rintro ⟨-, k, hk⟩
    have hk0 : k = 0 := by
      refine int_eq_zero_of_abs_cast_lt_one ?_
      have h1 : (k : ℝ) = (s + k - m) - (s - m) := by ring
      rw [h1]
      calc |s + k - m - (s - m)| ≤ |s + k - m| + |s - m| := abs_sub _ _
        _ < 1 := by linarith
    rw [hk0, Int.cast_zero, add_zero] at hk
    linarith
  have hU' : ∀ s, |s - m| < r → c' i₀ s ∈ range ψ := by
    intro s hs
    rcases lt_or_ge |s - m| ρ with h1 | h1
    · exact hc'ψ s h1.le
    · rw [hcollar s h1 hs]
      exact hrU (hIcc s hs)
  -- the two curves seen in the chart
  set P : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => κ (c i₀ s) with hP
  set P' : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => κ (c' i₀ s) with hP'
  have hPs : ∀ x ∈ U, ContDiffAt ℝ ∞ P x := by
    intro x hx
    have h1 : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ κ (c i₀ x) :=
      hκs.contMDiffAt (hopen.mem_nhds hx)
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (κ ∘ c i₀) x :=
      h1.comp x (hc.1 i₀).contMDiffAt
    exact contMDiffAt_iff_contDiffAt.1 h2
  have hP's : ∀ x, |x - m| < r → ContDiffAt ℝ ∞ P' x := by
    intro x hx
    have h1 : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ κ (c' i₀ x) :=
      hκs.contMDiffAt (hopen.mem_nhds (hU' x hx))
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (κ ∘ c' i₀) x :=
      h1.comp x (hc'.1 i₀).contMDiffAt
    exact contMDiffAt_iff_contDiffAt.1 h2
  obtain ⟨α, hαs, hαP⟩ := exists_contDiff_eventuallyEq_of_Icc_subset hU (a := m - r)
    (b := m + r) (by linarith) hrU hPs
  have hαeq : ∀ s, |s - m| < r → α s = P s := fun s hs => (hαP s (hIcc s hs)).eq_of_nhds
  -- the difference of the two arcs, cut off outside the window
  set D : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => if |s - m| < ρ then P' s - P s else 0 with hD
  have hDeq : ∀ s, |s - m| < r → D s = P' s - P s := by
    intro s hs
    by_cases h1 : |s - m| < ρ
    · simp only [hD, if_pos h1]
    · simp only [hD, if_neg h1, hP, hP']
      rw [hcollar s (not_lt.1 h1) hs, sub_self]
  have hD0 : ∀ s, ρ ≤ |s - m| → D s = 0 := fun s hs => by
    simp only [hD, if_neg (not_lt.2 hs)]
  have hball : IsOpen {s : ℝ | |s - m| < r} := isOpen_lt (by fun_prop) continuous_const
  have hDs : ContDiff ℝ ∞ D := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : |x - m| < r
    · have h1 : D =ᶠ[𝓝 x] fun s => P' s - P s := by
        filter_upwards [hball.mem_nhds hx] with s hs using hDeq s hs
      exact ((hP's x hx).sub (hPs x (hrU (hIcc x hx)))).congr_of_eventuallyEq h1
    · have hopen2 : IsOpen {s : ℝ | ρ < |s - m|} := isOpen_lt continuous_const (by fun_prop)
      have h1 : D =ᶠ[𝓝 x] fun _ => (0 : EuclideanSpace ℝ (Fin 3)) := by
        filter_upwards [hopen2.mem_nhds (show ρ < |x - m| by linarith [not_lt.1 hx])] with s hs
          using hD0 s (le_of_lt hs)
      exact contDiffAt_const.congr_of_eventuallyEq h1
  have hcα : ∀ s, |s - m| < r → c i₀ s = ψ (α s) := fun s hs => by
    rw [hαeq s hs]
    exact (hψκ _ (hrU (hIcc s hs))).symm
  have hcβ : ∀ s, |s - m| < r → c' i₀ s = ψ (α s + D s) := fun s hs => by
    rw [hαeq s hs, hDeq s hs, add_sub_cancel]
    exact (hψκ _ (hU' s hs)).symm
  -- admissibility, for both curves at once
  have key : ∀ {d : Fin n → ℝ → M}, IsCoreSystem I d → ∀ {γ : ℝ → EuclideanSpace ℝ (Fin 3)},
      ContDiff ℝ ∞ γ → (∀ s, |s - m| < r → d i₀ s = ψ (γ s)) →
      (∀ s, (ρ + r) / 2 ≤ |s - m| → γ s = α s) →
      (∀ j t, ¬ (j = i₀ ∧ ∃ k : ℤ, |t + k - m| < r) → d j t = c j t) →
      IsAdmissibleArc m ((ρ + r) / 2) r α (restSet c i₀ m r ψ) γ := by
    intro d hd γ hγ hdγ hγα hdc
    refine ⟨hγ, hγα, fun s hs => ?_, fun s hs s' hs' hss' => ?_, fun s hs hT => ?_⟩
    · have hev : d i₀ =ᶠ[𝓝 s] fun t => ψ (γ t) := by
        filter_upwards [hball.mem_nhds hs] with t ht using hdγ t ht
      have h1 := hd.2.2.1 i₀ s
      rw [hev.mfderiv_eq] at h1
      exact (injective_mfderiv_comp_iff_of_preserves hψ hψo
        (hγ.differentiable (by simp) s)).1 h1
    · rw [Metric.mem_ball, Real.dist_eq] at hs hs'
      have h1 : d i₀ s = d i₀ s' := by rw [hdγ s hs, hdγ s' hs', hss']
      obtain ⟨k, hk⟩ := (hd.2.2.2.1 i₀ i₀ s s' h1).2
      have hk0 : k = 0 := by
        refine int_eq_zero_of_abs_cast_lt_one ?_
        have h2 : (k : ℝ) = (s' - m) - (s - m) := by
          rw [hk]
          ring
        rw [h2]
        calc |s' - m - (s - m)| ≤ |s' - m| + |s - m| := abs_sub _ _
          _ < 1 := by linarith
      rw [hk0, Int.cast_zero, add_zero] at hk
      exact hk.symm
    · obtain ⟨j, t, hjt, hct⟩ := hT
      have h1 : d j t = d i₀ s := by rw [hdc j t hjt, hct, hdγ s hs]
      obtain ⟨rfl, k, hk⟩ := hd.2.2.2.1 j i₀ t s h1
      exact hjt ⟨rfl, k, by rwa [← hk]⟩
  refine ⟨(ρ + r) / 2, r, α, fun s => α s + D s, by linarith, by linarith, hr2, hcα, hcβ,
    fun s hs => by simp only [hD0 s hs, add_zero], key hc hαs hcα (fun _ _ => rfl) fun _ _ _ => rfl,
    key hc' (hαs.add hDs) hcβ (fun s hs => by simp only [hD0 s (by linarith), add_zero])
      fun j t hjt => hout j t fun h => hjt ⟨h.1, h.2.imp fun k hk => hk.trans hρr⟩⟩

/-- **Arc replacement in a chart.**  Let `c` and `c'` be core systems of an oriented
three-manifold and `ψ` a smooth injective orientation-preserving map of `ℝ³`.  If `c` and `c'`
agree outside the window of radius `ρ < 1/2` about `m` of their `i₀`-th curves and its translates
by integers, and the closed windows of both curves lie in the image of `ψ`, then `c` and `c'` are
related by every core relation.  The two arcs are arbitrary, and the rest of the two systems may
meet the image of `ψ`. -/
theorem rel_of_arc [T2Space M] {o : Manifold.Orientation I M}
    (rel : CoreRelation o) {n : ℕ}
    {c c' : Fin n → ℝ → M} (hc : IsCoreSystem I c)
    (hc' : IsCoreSystem I c') {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (hψ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ) (hψi : Function.Injective ψ)
    (hψo : (Manifold.Orientation.euclidean 3).Preserves o ψ) (i₀ : Fin n) {m ρ : ℝ}
    (hρ : 0 < ρ) (hρ2 : ρ < 1 / 2) (hcψ : ∀ s, |s - m| ≤ ρ → c i₀ s ∈ range ψ)
    (hc'ψ : ∀ s, |s - m| ≤ ρ → c' i₀ s ∈ range ψ)
    (hout : ∀ j s, ¬ (j = i₀ ∧ ∃ k : ℤ, |s + k - m| < ρ) → c' j s = c j s) :
    rel.Rel c c' := by
  obtain ⟨r₁, r, α, β, hρr₁, hr₁, hr, hcα, hcβ, hαβ, hα, hβ⟩ :=
    exists_chart_arcs hc hc' hψ hψi hψo i₀ hρ hρ2 hcψ hc'ψ hout
  have hopen : IsOpen (range ψ) := CoreTube.isOpen_range_of_preserves hψ hψo
  set κ : M → EuclideanSpace ℝ (Fin 3) := Function.invFunOn ψ univ with hκdef
  have hκ : ∀ p, κ (ψ p) = p := fun p => hψi.injOn.leftInvOn_invFunOn (mem_univ p)
  have hκs : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ κ (range ψ) :=
    CoreTube.contMDiffOn_invFunOn_of_preserves hψ hψi hψo
  -- the rest of `c` is covered by the curves of `c` seen in the chart
  have hchain := exists_chain_isMonotoneMove hρ hρr₁ hr₁ hα hβ hαβ (fun j s => κ (c j s))
    (fun j => {s | c j s ∈ range ψ}) (fun j => hopen.preimage (hc.1 j).continuous)
    (fun j => by
      have h1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (κ ∘ c j)
          {s | c j s ∈ range ψ} := hκs.comp (hc.1 j).contMDiffOn fun s hs => hs
      exact (contMDiffOn_iff_contDiffOn.1 h1).of_le (by simp))
    (by
      rintro p ⟨j, t, -, hct⟩
      exact mem_iUnion.2 ⟨j, t, ⟨p, hct.symm⟩, by simp only [hct, hκ]⟩)
  have h := rel_splice_of_reflTransGen rel hc hψ hψi hψo i₀ hr₁ hr hcα hchain
  have hsα : splice c i₀ m r (fun s => ψ (α s)) = c :=
    splice_eq_self (fun j s k => hc.apply_add_intCast j s k) hr.le fun s hs => (hcα s hs).symm
  have hsβ : splice c i₀ m r (fun s => ψ (β s)) = c' := by
    funext j s
    by_cases hwin : j = i₀ ∧ ∃ k : ℤ, |s + k - m| < r
    · obtain ⟨rfl, k, hk⟩ := hwin
      rw [splice_of_abs_add_lt hr.le hk, ← hcβ _ hk, hc'.apply_add_intCast]
    · rw [splice_of_not hwin]
      exact (hout j s fun h => hwin ⟨h.1, h.2.imp fun k hk => hk.trans (hρr₁.trans hr₁)⟩).symm
  rwa [hsα, hsβ] at h

end Skein.Homotopy
