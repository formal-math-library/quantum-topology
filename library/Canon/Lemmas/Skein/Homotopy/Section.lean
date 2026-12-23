/-
Sliding an arc of a core system along a field of directions in a chart.
-/
import Canon.Lemmas.Skein.Homotopy.CoreRelation
import Canon.Lemmas.Skein.WideStrip.Basic

/-!
# Sliding an arc of a core system

Let `c` be a core system of an oriented three-manifold `M`, and let a window of its `i₀`-th curve
be the arc `ψ ∘ α` in a chart `ψ : ℝ³ → M`.  Given a field of directions `D` along the arc and a
function `θ`, we slide the arc to `ψ ∘ (α + θ • D)` (`Skein.Homotopy.slide`).  We suppose that `D`
vanishes near the ends of the window and lies in the kernel of a linear form `ℓ` which increases
along the arc (`Skein.Homotopy.IsSlide`).  Then every slid arc is embedded, and the slid system is
a core system as soon as the slid arc misses the rest of the system, that is, if the graph of `θ`
misses the set of *meetings* (`Skein.Homotopy.meetingSet`): the pairs `(s, τ)` such that the point
`ψ (α s + τ • D s)` lies on the rest of the system.  Two functions with the same position
relative to the meetings give systems related by every core relation (`Skein.Homotopy.CoreRelation`).

## Main definitions and results

* `Skein.Fibred.IsCoreSystem.isCompact_setOf_not_window`: the part of a core system outside a
  window is compact.
* `Skein.Fibred.IsCoreSystem.exists_isOpen_forall_abs_lt`: a point of a core system has a
  neighbourhood which the system meets only at the parameters near the one of the point.
* `Skein.Homotopy.contDiffOn_fibreInv_comp`: a curve read in a chart is smooth.
* `Skein.Homotopy.slide`, `Skein.Homotopy.meetingSet`, `Skein.Homotopy.IsSlide`.
* `Skein.Homotopy.IsSlide.isCoreFamily_slide`, `Skein.Homotopy.IsSlide.isCoreSystem_slide`:
  slides missing the meetings are core systems.
* `Skein.Homotopy.IsSlide.rel_slide_of_segment`: two slides are related by a core relation if
  the segment between them misses the meetings.
-/

open scoped Manifold ContDiff Topology

open Set Function

noncomputable section

namespace Skein.Homotopy

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-! ### Core systems are embedded -/

omit [IsManifold I ∞ M] in
/-- The points of a core system at the parameters outside the translates of a window of one of
its curves form a compact set. -/
theorem _root_.Skein.Fibred.IsCoreSystem.isCompact_setOf_not_window {n : ℕ}
    {c : Fin n → ℝ → M} (hc : IsCoreSystem I c) (i₀ : Fin n) (m ρ : ℝ) :
    IsCompact {x | ∃ j t, ¬(j = i₀ ∧ ∃ k : ℤ, |t + k - m| < ρ) ∧ c j t = x} := by
  set W : Fin n → Set ℝ := fun j => {t | j = i₀ ∧ ∃ k : ℤ, |t + k - m| < ρ} with hW
  have hWopen : ∀ j, IsOpen (W j) := by
    intro j
    by_cases hj : j = i₀
    · have h1 : W j = ⋃ k : ℤ, {t | |t + k - m| < ρ} := by
        ext t
        simp [hW, hj]
      rw [h1]
      exact isOpen_iUnion fun k => isOpen_lt (by fun_prop) continuous_const
    · have h1 : W j = ∅ := by
        ext t
        simp [hW, hj]
      rw [h1]
      exact isOpen_empty
  have hKc : IsCompact (⋃ j, c j '' (Icc (0 : ℝ) 1 \ W j)) :=
    isCompact_iUnion fun j => (isCompact_Icc.diff (hWopen j)).image (hc.1 j).continuous
  convert hKc using 1
  ext x
  constructor
  · rintro ⟨j, t, hw, rfl⟩
    refine mem_iUnion.2 ⟨j, Int.fract t,
      ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, fun hfr => hw ?_⟩, ?_⟩
    · obtain ⟨hj, k, hk⟩ := hfr
      refine ⟨hj, k - ⌊t⌋, ?_⟩
      have h1 : t + ((k - ⌊t⌋ : ℤ) : ℝ) - m = Int.fract t + k - m := by
        rw [Int.fract]
        push_cast
        ring
      rwa [h1]
    · have h1 := hc.apply_add_intCast j (Int.fract t) ⌊t⌋
      rw [Int.fract_add_floor] at h1
      exact h1.symm
  · intro hx
    obtain ⟨j, t, ⟨-, ht⟩, rfl⟩ := mem_iUnion.1 hx
    exact ⟨j, t, ht, rfl⟩

omit [IsManifold I ∞ M] in
/-- A point `c j t` of a core system has a neighbourhood which the curves of the system meet only
on the `j`-th curve, at parameters within `δ` of a translate of `t` by an integer. -/
theorem _root_.Skein.Fibred.IsCoreSystem.exists_isOpen_forall_abs_lt [T2Space M] {n : ℕ}
    {c : Fin n → ℝ → M} (hc : IsCoreSystem I c) (j : Fin n) (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : Set M, IsOpen N ∧ c j t ∈ N ∧
      ∀ j' t', c j' t' ∈ N → j' = j ∧ ∃ k : ℤ, |t' + k - t| < δ := by
  refine ⟨{x | ∃ j' t', ¬(j' = j ∧ ∃ k : ℤ, |t' + k - t| < δ) ∧ c j' t' = x}ᶜ,
    (hc.isCompact_setOf_not_window j t δ).isClosed.isOpen_compl, ?_, fun j' t' hN => ?_⟩
  · rintro ⟨j', t', hw, heq⟩
    obtain ⟨hjj, k, hk⟩ := hc.2.2.2.1 j' j t' t heq
    exact hw ⟨hjj, k, by rw [hk, sub_self, abs_zero]; exact hδ⟩
  · by_contra hcon
    exact hN ⟨j', t', hcon, rfl⟩

/-! ### Reading a curve in a chart -/

omit [TopologicalSpace M] in
/-- The inverse of an injective map `ψ : ℝ³ → M` is a left inverse. -/
theorem fibreInv_apply_of_injective {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψi : Injective ψ)
    (q : EuclideanSpace ℝ (Fin 3)) : fibreInv ψ (ψ q) = q :=
  hψi.injOn.leftInvOn_invFunOn (mem_univ q)

/-- The image of a smooth orientation-preserving map `ψ : ℝ³ → M` is open. -/
theorem isOpen_range_of_preserves {o : Manifold.Orientation I M}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ)
    (hψo : (Manifold.Orientation.euclidean 3).Preserves o ψ) : IsOpen (range ψ) :=
  (isLocalDiffeomorph_of_preserves hψ hψo).isOpenMap.isOpen_range

/-- A smooth curve of `M`, read in a smooth injective orientation-preserving chart
`ψ : ℝ³ → M`, is smooth on the open set of the parameters at which it lies in the image of the
chart. -/
theorem contDiffOn_fibreInv_comp {o : Manifold.Orientation I M}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ)
    (hψi : Injective ψ) (hψo : (Manifold.Orientation.euclidean 3).Preserves o ψ) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) :
    ContDiffOn ℝ ∞ (fun t => fibreInv ψ (γ t)) {t | γ t ∈ range ψ} := by
  rintro t ⟨q, hq⟩
  have h1 : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (fibreInv ψ) (γ t) := by
    rw [← hq]
    exact contMDiffAt_invFunOn isOpen_univ hψi.injOn (mem_univ q)
      (isLocalDiffeomorph_of_preserves hψ hψo q)
  have h2 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (fun t => fibreInv ψ (γ t)) t :=
    h1.comp t (hγ t)
  exact (contMDiffAt_iff_contDiffAt.1 h2).contDiffWithinAt

/-! ### Slides -/

/-- The system of curves `c` with the window of its `i₀`-th curve at the parameters within `ρ` of
`m` replaced by the arc `s ↦ ψ (α s + θ s • D s)`: the arc `ψ ∘ α` slid along the field of
directions `D` by the amounts `θ`. -/
def slide {n : ℕ} (c : Fin n → ℝ → M) (ψ : EuclideanSpace ℝ (Fin 3) → M) (i₀ : Fin n)
    (m ρ : ℝ) (α D : ℝ → EuclideanSpace ℝ (Fin 3)) (θ : ℝ → ℝ) : Fin n → ℝ → M :=
  splice c i₀ m ρ fun s => ψ (α s + θ s • D s)

/-- The **meetings** of the arc `ψ ∘ α`, slid along the field of directions `D`, with the rest
of the system of curves `c`: the pairs `(s, τ)` of a parameter `s` of the window and an amount
`τ` such that the point `ψ (α s + τ • D s)` is a point of `c` at a parameter outside the window
of the `i₀`-th curve. -/
def meetingSet {n : ℕ} (c : Fin n → ℝ → M) (ψ : EuclideanSpace ℝ (Fin 3) → M) (i₀ : Fin n)
    (m ρ : ℝ) (α D : ℝ → EuclideanSpace ℝ (Fin 3)) : Set (ℝ × ℝ) :=
  {e | |e.1 - m| < ρ ∧ ∃ j t, ¬(j = i₀ ∧ ∃ k : ℤ, |t + k - m| < ρ) ∧
    ψ (α e.1 + e.2 • D e.1) = c j t}

/-- The data of a **slide** of an arc of a core system `c` of the oriented three-manifold `M`:
a smooth injective orientation-preserving chart `ψ : ℝ³ → M`; a window of the `i₀`-th curve, at
the parameters within `ρ < 1 / 2` of `m`, which is the arc `ψ ∘ α`; a smooth field of directions
`D` along it, which vanishes at the parameters at distance at least `ρ' < ρ` from `m`; and a
linear form `ℓ` which vanishes on `D` and increases along `α` on the window. -/
structure IsSlide (o : Manifold.Orientation I M) {n : ℕ} (c : Fin n → ℝ → M)
    (ψ : EuclideanSpace ℝ (Fin 3) → M) (i₀ : Fin n) (m ρ ρ' : ℝ)
    (α D : ℝ → EuclideanSpace ℝ (Fin 3)) (ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) : Prop where
  /-- The curves form a core system. -/
  isCoreSystem : IsCoreSystem I c
  /-- The chart is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ
  /-- The chart is injective. -/
  injective : Injective ψ
  /-- The chart preserves the orientation. -/
  preserves : (Manifold.Orientation.euclidean 3).Preserves o ψ
  /-- The field of directions vanishes near the ends of the window. -/
  lt : ρ' < ρ
  /-- The window is shorter than a period. -/
  lt_half : ρ < 1 / 2
  /-- The arc is smooth. -/
  contDiff_arc : ContDiff ℝ ∞ α
  /-- The field of directions is smooth. -/
  contDiff_field : ContDiff ℝ ∞ D
  /-- The window of the `i₀`-th curve is the arc, in the chart. -/
  eq_chart : ∀ s, |s - m| < ρ → c i₀ s = ψ (α s)
  /-- The field of directions vanishes near the ends of the window. -/
  field_eq_zero : ∀ s, ρ' ≤ |s - m| → D s = 0
  /-- The linear form vanishes on the field of directions. -/
  apply_field : ∀ s, ℓ (D s) = 0
  /-- The linear form increases along the arc. -/
  deriv_pos : ∀ s, |s - m| < ρ → 0 < deriv (fun s => ℓ (α s)) s

omit [TopologicalSpace M] in
/-- Outside the window the slid system is the old one. -/
theorem slide_of_not {n : ℕ} {c : Fin n → ℝ → M} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    {i₀ : Fin n} {m ρ : ℝ} {α D : ℝ → EuclideanSpace ℝ (Fin 3)} (θ : ℝ → ℝ) {j : Fin n}
    {t : ℝ} (hw : ¬(j = i₀ ∧ ∃ k : ℤ, |t + k - m| < ρ)) :
    slide c ψ i₀ m ρ α D θ j t = c j t :=
  splice_of_not hw

namespace IsSlide

variable {o : Manifold.Orientation I M} {n : ℕ} {c : Fin n → ℝ → M}
  {ψ : EuclideanSpace ℝ (Fin 3) → M} {i₀ : Fin n} {m ρ ρ' : ℝ}
  {α D : ℝ → EuclideanSpace ℝ (Fin 3)} {ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}

/-- The linear form of a slide does not change along the field of directions. -/
theorem apply_add_smul (h : IsSlide o c ψ i₀ m ρ ρ' α D ℓ) (s τ : ℝ) :
    ℓ (α s + τ • D s) = ℓ (α s) := by
  rw [map_add, map_smul, h.apply_field, smul_zero, add_zero]

/-- The linear form of a slide is strictly increasing along the arc, on the window. -/
theorem strictMonoOn (h : IsSlide o c ψ i₀ m ρ ρ' α D ℓ) :
    StrictMonoOn (fun s => ℓ (α s)) (Metric.ball m ρ) := by
  refine strictMonoOn_of_deriv_pos (convex_ball m ρ)
    (ℓ.continuous.comp h.contDiff_arc.continuous).continuousOn fun s hs => ?_
  rw [Metric.isOpen_ball.interior_eq, Metric.mem_ball, Real.dist_eq] at hs
  exact h.deriv_pos s hs

/-- Two points of slides of the arc, by any amounts, coincide only at the same parameter. -/
theorem eq_of_add_smul_eq (h : IsSlide o c ψ i₀ m ρ ρ' α D ℓ) {s s' τ τ' : ℝ}
    (hs : |s - m| < ρ) (hs' : |s' - m| < ρ) (heq : α s + τ • D s = α s' + τ' • D s') :
    s = s' := by
  have h1 : ℓ (α s) = ℓ (α s') := by
    rw [← h.apply_add_smul s τ, heq, h.apply_add_smul]
  exact h.strictMonoOn.injOn (by rwa [Metric.mem_ball, Real.dist_eq])
    (by rwa [Metric.mem_ball, Real.dist_eq]) h1

/-- A slide of the arc has nonzero velocity on the window. -/
theorem deriv_add_smul_ne_zero (h : IsSlide o c ψ i₀ m ρ ρ' α D ℓ) {θ : ℝ → ℝ} {s : ℝ}
    (hθ : DifferentiableAt ℝ θ s) (hs : |s - m| < ρ) :
    deriv (fun s => α s + θ s • D s) s ≠ 0 := by
  intro h0
  have hΓ : DifferentiableAt ℝ (fun s => α s + θ s • D s) s :=
    (h.contDiff_arc.differentiable (by simp) s).add
      (hθ.smul (h.contDiff_field.differentiable (by simp) s))
  have h1 : HasDerivAt (fun s => ℓ (α s + θ s • D s))
      (ℓ (deriv (fun s => α s + θ s • D s) s)) s :=
    ℓ.hasFDerivAt.comp_hasDerivAt s hΓ.hasDerivAt
  have h2 : (fun s => ℓ (α s + θ s • D s)) = fun s => ℓ (α s) :=
    funext fun s => h.apply_add_smul s (θ s)
  rw [h2, h0, map_zero] at h1
  exact (h.deriv_pos s hs).ne' h1.deriv

/-- A point of the window of the `i₀`-th curve is not a point of the system at a parameter
outside the window. -/
theorem eq_window (h : IsSlide o c ψ i₀ m ρ ρ' α D ℓ) {s : ℝ} (hs : |s - m| < ρ) {j : Fin n}
    {t : ℝ} (heq : c i₀ s = c j t) : j = i₀ ∧ ∃ k : ℤ, |t + k - m| < ρ := by
  obtain ⟨hj, k, hk⟩ := h.isCoreSystem.2.2.2.1 i₀ j s t heq
  refine ⟨hj.symm, -k, ?_⟩
  have h1 : t + ((-k : ℤ) : ℝ) - m = s - m := by
    rw [hk]
    push_cast
    ring
  rwa [h1]

/-- The meetings of a slide lie at the parameters at which the field of directions may be
nonzero. -/
theorem abs_sub_lt_of_mem_meetingSet (h : IsSlide o c ψ i₀ m ρ ρ' α D ℓ) {e : ℝ × ℝ}
    (he : e ∈ meetingSet c ψ i₀ m ρ α D) : |e.1 - m| < ρ' := by
  by_contra hlt
  obtain ⟨hs, j, t, hw, heq⟩ := he
  rw [h.field_eq_zero _ (not_lt.1 hlt), smul_zero, add_zero, ← h.eq_chart _ hs] at heq
  exact hw (h.eq_window hs heq)

/-- There is no meeting for the amount zero. -/
theorem zero_notMem_meetingSet (h : IsSlide o c ψ i₀ m ρ ρ' α D ℓ) (s : ℝ) :
    (s, (0 : ℝ)) ∉ meetingSet c ψ i₀ m ρ α D := by
  rintro ⟨hs, j, t, hw, heq⟩
  rw [zero_smul, add_zero, ← h.eq_chart _ hs] at heq
  exact hw (h.eq_window hs heq)

/-- The slide by the amount zero is the system itself. -/
theorem slide_zero (h : IsSlide o c ψ i₀ m ρ ρ' α D ℓ) :
    slide c ψ i₀ m ρ α D (fun _ => 0) = c :=
  splice_eq_self h.isCoreSystem.apply_add_intCast h.lt_half.le fun s hs => by
    rw [zero_smul, add_zero, h.eq_chart s hs]

/-- On the translates of the window the slid system is the slid arc. -/
theorem slide_of_abs_add_lt (h : IsSlide o c ψ i₀ m ρ ρ' α D ℓ) (θ : ℝ → ℝ) {s : ℝ} {k : ℤ}
    (hk : |s + k - m| < ρ) :
    slide c ψ i₀ m ρ α D θ i₀ s = ψ (α (s + k) + θ (s + k) • D (s + k)) :=
  splice_of_abs_add_lt h.lt_half.le hk

/-- On the window the slid system is the slid arc. -/
theorem slide_of_abs_lt (h : IsSlide o c ψ i₀ m ρ ρ' α D ℓ) (θ : ℝ → ℝ) {s : ℝ}
    (hs : |s - m| < ρ) : slide c ψ i₀ m ρ α D θ i₀ s = ψ (α s + θ s • D s) :=
  splice_of_abs_lt h.lt_half.le hs

/-- Where the field of directions vanishes the slid system is the old one. -/
theorem slide_of_forall_le (h : IsSlide o c ψ i₀ m ρ ρ' α D ℓ) (θ : ℝ → ℝ) (j : Fin n) {s : ℝ}
    (hs : j = i₀ → ∀ k : ℤ, ρ' ≤ |s + k - m|) : slide c ψ i₀ m ρ α D θ j s = c j s :=
  splice_of_forall_le h.isCoreSystem.apply_add_intCast h.lt_half.le
    (fun t ht ht' => by rw [h.field_eq_zero t ht, smul_zero, add_zero, h.eq_chart t ht']) j hs

/-- **Slides missing the meetings form a family of core systems.**  If the amounts `θ u s`
depend smoothly on `(u, s)` and no pair `(s, θ u s)` with `0 ≤ u ≤ 1` is a meeting, the slid
systems form a smooth family of core systems. -/
theorem isCoreFamily_slide (h : IsSlide o c ψ i₀ m ρ ρ' α D ℓ) {θ : ℝ → ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ fun q : ℝ × ℝ => θ q.1 q.2)
    (hev : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, (s, θ u s) ∉ meetingSet c ψ i₀ m ρ α D) :
    IsCoreFamily I fun u => slide c ψ i₀ m ρ α D (θ u) := by
  have hball : IsOrientedBall o ψ := ⟨h.contMDiff, h.preserves, h.injective.injOn⟩
  have hΓs : ContDiff ℝ ∞ fun q : ℝ × ℝ => α q.2 + θ q.1 q.2 • D q.2 :=
    (h.contDiff_arc.comp contDiff_snd).add (hθ.smul (h.contDiff_field.comp contDiff_snd))
  have hθu : ∀ u, ContDiff ℝ ∞ (θ u) := fun u =>
    hθ.comp (contDiff_const.prodMk contDiff_id)
  refine isCoreFamily_splice h.isCoreSystem i₀ h.lt h.lt_half
    (γ := fun u s => ψ (α s + θ u s • D s)) (h.contMDiff.comp hΓs.contMDiff).contMDiffOn
    (fun u s hs hs' => ?_) (fun u _ s hs => ?_) (fun u _ s hs s' hs' heq => ?_)
    (fun u _ s _ => StripSurgery.isInteriorPoint_of_isOrientedBall hball _)
    fun u hu s hs j s' heq => ?_
  · rw [h.field_eq_zero s hs, smul_zero, add_zero, h.eq_chart s hs']
  · have hd : DifferentiableAt ℝ (fun s => α s + θ u s • D s) s :=
      (h.contDiff_arc.differentiable (by simp) s).add
        (((hθu u).differentiable (by simp) s).smul (h.contDiff_field.differentiable (by simp) s))
    exact injective_mfderiv_comp_chart h.contMDiff h.preserves hd
      (h.deriv_add_smul_ne_zero ((hθu u).differentiable (by simp) s) hs)
  · rw [Metric.mem_ball, Real.dist_eq] at hs hs'
    exact h.eq_of_add_smul_eq hs hs' (h.injective heq)
  · by_contra hw
    exact hev u hu s ⟨hs, j, s', hw, heq⟩

/-- **A slide missing the meetings is a core system.** -/
theorem isCoreSystem_slide (h : IsSlide o c ψ i₀ m ρ ρ' α D ℓ) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hev : ∀ s, (s, θ s) ∉ meetingSet c ψ i₀ m ρ α D) :
    IsCoreSystem I (slide c ψ i₀ m ρ α D θ) :=
  (h.isCoreFamily_slide (θ := fun _ => θ) (hθ.comp contDiff_snd) fun _ _ => hev).2 0
    ⟨le_rfl, zero_le_one⟩

/-- **Slides with the same position relative to the meetings are related.**  If no point of the
segment between the amounts `θ₀` and `θ₁` is a meeting, the two slid systems are related by
every core relation. -/
theorem rel_slide_of_segment (h : IsSlide o c ψ i₀ m ρ ρ' α D ℓ) (r : CoreRelation o)
    {θ₀ θ₁ : ℝ → ℝ} (hθ₀ : ContDiff ℝ ∞ θ₀) (hθ₁ : ContDiff ℝ ∞ θ₁)
    (hev : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s,
      (s, (1 - u) * θ₀ s + u * θ₁ s) ∉ meetingSet c ψ i₀ m ρ α D) :
    r.Rel (slide c ψ i₀ m ρ α D θ₀) (slide c ψ i₀ m ρ α D θ₁) := by
  have hfam := h.isCoreFamily_slide (θ := fun u s => (1 - u) * θ₀ s + u * θ₁ s)
    (((contDiff_const.sub contDiff_fst).mul (hθ₀.comp contDiff_snd)).add
      (contDiff_fst.mul (hθ₁.comp contDiff_snd))) hev
  simpa using r.of_isCoreFamily hfam

end IsSlide

end Skein.Homotopy
