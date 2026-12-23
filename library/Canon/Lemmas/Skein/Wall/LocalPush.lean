/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Fibred.AmbientPush
import Canon.Lemmas.Skein.Wall.EndHeight
import Canon.Lemmas.Skein.Wall.GermDiffeo
import Canon.Lemmas.Skein.Wall.GermOfTangle
import Canon.Lemmas.Skein.Wall.WallFinite

/-!
# A local family pushed in a wall chart

A family of germs of tangles which moves only over the unit disc of a wall chart is pushed by a
displacement of the chart: a smooth family `V (a, ·)` of displacements of `ℝ³` with compact
support over the open disc of radius `3/2`, zero for `a = 0`, and a time profile `β` which
vanishes at the two ends.  For small `a` the cores at the time `u` are moved by the implanted
map `ψ q ↦ ψ (q + V (β u • a, q))`, the ends of the family are kept, and the new family moves
only over the disc of radius `2`.

The strength of the push is cut off along the parameter of the cores: the transversal of the
parameter `s` is moved as a whole by the diffeomorphism of strength `β u * ζ s`, where `ζ s` is a
cut-off function of the surface at the shadow of the core point at the time `0`, equal to `1`
over the disc of radius `13/8` and to `0` off the disc of radius `7/4`.  So stationary
transversals far from the support stay stationary, and near every core the new maps are the old
ones followed by the diffeomorphism of strength `β u`.

## Main results

* `Skein.KRel.IsTangleGerm.congr_of_eventuallyEq`: maps which agree with a germ of a tangle near
  every point of the cores form a germ of a tangle.
* `Skein.KRel.IsWallChart.exists_pos_forall_exists_pushed_family`: the pushed family.
-/

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {n m : ℕ}

/-- **A germ of a tangle depends only on the maps near the points of the cores.**  Maps `c' i`,
`a' j` which are smooth, periodic for the closed components, agree with a germ of a tangle
`(c, a)` near every point of the cores, and whose transversals of the arcs meet the boundary
exactly at the two ends, where they are vertical, form a germ of a tangle. -/
theorem IsTangleGerm.congr_of_eventuallyEq {c c' : Fin n → ℝ × ℝ → S × ℝ}
    {a a' : Fin m → ℝ × ℝ → S × ℝ} (hg : IsTangleGerm I X c a)
    (hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (c' i))
    (hper : ∀ i s t, c' i (s + 1, t) = c' i (s, t))
    (hcc : ∀ i s, c' i =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] c i)
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (a' j) (Icc (0 : ℝ) 1 ×ˢ univ))
    (haa : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      a' j =ᶠ[𝓝[Icc (0 : ℝ) 1 ×ˢ univ] ((t, 0) : ℝ × ℝ)] a j)
    (hbd : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s,
      (a' j (t, s) ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔ t = 0 ∨ t = 1))
    (hvert : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s, (a' j (t, s)).1 = (a' j (t, 0)).1) :
    IsTangleGerm I X c' a' := by
  have hcore : ∀ i s, c' i (s, 0) = c i (s, 0) := fun i s => (hcc i s).self_of_nhds
  have hcore' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, a' j (t, 0) = a j (t, 0) := fun j t ht =>
    (haa j t ht).self_of_nhdsWithin ⟨ht, mem_univ _⟩
  have hend : ∀ t ∈ ({0, 1} : Set ℝ), t ∈ Icc (0 : ℝ) 1 := by
    rintro t (rfl | rfl)
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  refine ⟨⟨hc, hper, fun i s => ?_, fun i j s s' e => ?_, fun i s => ?_⟩, ha, fun j t ht => ?_,
    fun j j' t ht t' ht' e => ?_, fun i s j t ht => ?_, hbd, fun j t ht s => ?_,
    fun j t ht => ?_, fun j j' t ht t' ht' hcomp hh => ?_⟩
  · rw [(hcc i s).mfderiv_eq]
    exact hg.closed.2.2.1 i s
  · rw [hcore, hcore] at e
    exact hg.closed.2.2.2.1 i j s s' e
  · rw [hcore]
    exact hg.closed.2.2.2.2 i s
  · rw [(haa j t ht).mfderivWithin_eq (hcore' j t ht)]
    exact hg.injective_mfderivWithin j t ht
  · rw [hcore' j t ht, hcore' j' t' ht'] at e
    exact hg.arc_injective j j' t ht t' ht' e
  · rw [hcore, hcore' j t ht]
    exact hg.closed_ne_arc i s j t ht
  · refine ⟨hvert j t ht s, ?_⟩
    rw [hcore' j t (hend t ht)]
    exact (hg.end_vertical j t ht 0).2
  · have hmap : Tendsto (fun s : ℝ => ((t, s) : ℝ × ℝ)) (𝓝 0)
        (𝓝[Icc (0 : ℝ) 1 ×ˢ univ] ((t, 0) : ℝ × ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (Continuous.tendsto (by fun_prop) 0)
        (Eventually.of_forall fun s => ⟨hend t ht, mem_univ _⟩)
    have hev : (fun s => (a' j (t, s)).2) =ᶠ[𝓝 0] fun s => (a j (t, s)).2 := by
      filter_upwards [hmap.eventually (haa j t (hend t ht))] with s hs
      rw [hs]
    rw [hev.deriv_eq]
    exact hg.end_upward j t ht
  · rw [hcore' j t (hend t ht), hcore' j' t' (hend t' ht')] at hcomp hh
    exact hg.end_height j j' t ht t' ht' hcomp hh

/-- An injective map which fixes the points outside a set maps the set into itself. -/
theorem apply_mem_of_forall_notMem_eq {α : Type*} {f : α → α} (hf : Injective f) {F : Set α}
    (hfix : ∀ x, x ∉ F → f x = x) {x : α} (hx : x ∈ F) : f x ∈ F := by
  by_contra h
  have h1 : f (f x) = f x := hfix _ h
  exact h (by rw [hf h1]; exact hx)

/-- **Cutting off the strength of a push along the first variable.**  Let the maps `φ r` fix the
points outside a closed set `F`.  If near the point `p₀` the cut-off `ζ` of the first variable
is `1`, or if `g p₀` does not lie in `F`, then near `p₀` the push of `g` with the strength
`r * ζ` is the push with the strength `r`. -/
theorem eventuallyEq_apply_mul_of_eventually_or {Y : Type*} [TopologicalSpace Y]
    {D : Set (ℝ × ℝ)} {g : ℝ × ℝ → Y} {ζ : ℝ → ℝ} {φ : ℝ → Y → Y} {F : Set Y} (hF : IsClosed F)
    (hφ : ∀ r x, x ∉ F → φ r x = x) {p₀ : ℝ × ℝ} (hg : ContinuousWithinAt g D p₀) (r : ℝ)
    (h : (∀ᶠ p in 𝓝[D] p₀, ζ p.1 = 1) ∨ g p₀ ∉ F) :
    (fun p => φ (r * ζ p.1) (g p)) =ᶠ[𝓝[D] p₀] fun p => φ r (g p) := by
  rcases h with h | h
  · filter_upwards [h] with p hp
    rw [hp, mul_one]
  · filter_upwards [hg (hF.isOpen_compl.mem_nhds h)] with p hp
    rw [hφ _ _ hp, hφ _ _ hp]

section Push

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S] {o : Manifold.Orientation I S} {W : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}

/-- **A local family pushed in a wall chart, keeping the ends and strict locality.**  `(C, A)`
moves only over the unit disc of the wall chart `(e, ψ)`.  `V (a, ·)` is a smooth family of
displacements of `ℝ³`, supported in a compact set `Q` over the open disc of radius `3/2`, zero
for `a = 0`; `β` is a time profile with values in `[0, 1]`, zero at the times `0` and `1`.
For all small `a` there is a family `(K, L)` of germs of tangles with the same ends, moving
only over the disc of radius `2`, whose cores are the cores of `(C, A)` moved by the implanted
map `ψ q ↦ ψ (q + V (β u • a, q))` at the time `u`, and points of cores over the closed disc of
radius `3/2` stay over it. -/
theorem IsWallChart.exists_pos_forall_exists_pushed_family [T2Space S]
    (hψ : IsWallChart o W e ψ) {C : ℝ → Fin n → ℝ × ℝ → S × ℝ}
    {A : ℝ → Fin m → ℝ × ℝ → S × ℝ} (hG : IsTangleGermFamily I X C A)
    (hloc : IsLocalTangleFamily e C A) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {V : P × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hV : ContDiff ℝ ∞ V)
    {Q : Set (EuclideanSpace ℝ (Fin 3))} (hQ : IsCompact Q)
    (hsupp : ∀ a q, q ∉ Q → V (a, q) = 0) (hV0 : ∀ q, V (0, q) = 0)
    (hQdisc : ∀ q ∈ Q, ‖(!₂[q 0, q 1] : EuclideanSpace ℝ (Fin 2))‖ < 3 / 2)
    {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (hβ01 : ∀ u, β u ∈ Icc (0 : ℝ) 1) (hβ0 : β 0 = 0)
    (hβ1 : β 1 = 0) :
    ∃ ε > 0, ∀ a : P, ‖a‖ < ε →
      ∃ (K : ℝ → Fin n → ℝ × ℝ → S × ℝ) (L : ℝ → Fin m → ℝ × ℝ → S × ℝ),
        IsTangleGermFamily I X K L ∧ K 0 = C 0 ∧ L 0 = A 0 ∧ K 1 = C 1 ∧ L 1 = A 1 ∧
        IsLocalTangleFamilyOn (e.symm '' Metric.closedBall 0 2) K L ∧
        (∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, ∀ q,
          core (C u) (A u) k s = ψ q → core (K u) (L u) k s = ψ (q + V (β u • a, q))) ∧
        (∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
          core (C u) (A u) k s ∉ range ψ → core (K u) (L u) k s = core (C u) (A u) k s) ∧
        ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
          (core (C u) (A u) k s).1 ∈ e.symm '' Metric.closedBall 0 (3 / 2) →
          (core (K u) (L u) k s).1 ∈ e.symm '' Metric.closedBall 0 (3 / 2) := by
  have hF := hψ.isFibreChart
  obtain ⟨ε₀, hε₀, hlip⟩ := Fibred.exists_pos_forall_lipschitzWith hV hQ hsupp hV0
    (c := 1 / 2) (by norm_num)
  refine ⟨ε₀ / 2, by positivity, fun a ha => ?_⟩
  -- the diffeomorphisms `φ r`, implanting `q ↦ q + V (r • a, q)` for `0 ≤ r ≤ 1`
  have hθ : ContDiff ℝ ∞ fun v : ℝ => 2 * bandClamp (v / 2) :=
    contDiff_const.mul (contDiff_bandClamp.comp (contDiff_id.div_const 2))
  have hθ1 : ∀ v ∈ Icc (0 : ℝ) 1, 2 * bandClamp (v / 2) = v := fun v hv => by
    have h1 : |v / 2| ≤ 1 / 2 := by
      rw [abs_of_nonneg (by linarith [hv.1])]
      linarith [hv.2]
    rw [bandClamp_of_abs_le h1]
    ring
  have hθ2 : ∀ v : ℝ, ‖(2 * bandClamp (v / 2)) • a‖ < ε₀ := fun v => by
    have h1 := abs_bandClamp_le (v / 2)
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
    nlinarith [norm_nonneg a]
  have hW : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 3) =>
      V ((2 * bandClamp (z.1 / 2)) • a, z.2) :=
    hV.comp (((hθ.comp contDiff_fst).smul contDiff_const).prodMk contDiff_snd)
  have hWs : ∀ (v : ℝ) (q : EuclideanSpace ℝ (Fin 3)), q ∉ Q →
      V ((2 * bandClamp (v / 2)) • a, q) = 0 := fun v q hq => hsupp _ q hq
  have hc : (1 / 2 : ℝ≥0) < 1 := by norm_num
  have hWl : ∀ v : ℝ, LipschitzWith (1 / 2 : ℝ≥0) fun q : EuclideanSpace ℝ (Fin 3) =>
      V ((2 * bandClamp (v / 2)) • a, q) := fun v => hlip _ (hθ2 v)
  obtain ⟨φ, hφsm, hφψ, hφfix⟩ := hF.exists_diffeomorph_family
    (W := fun z : ℝ × EuclideanSpace ℝ (Fin 3) => V ((2 * bandClamp (z.1 / 2)) • a, z.2))
    hW hQ hWs hc hWl
  have hFcl : IsClosed (ψ '' Q) := (hQ.image hF.contMDiff.continuous).isClosed
  have hφ01 : ∀ r ∈ Icc (0 : ℝ) 1, ∀ q, φ r (ψ q) = ψ (q + V (r • a, q)) := fun r hr q => by
    rw [hφψ]
    simp only [hθ1 r hr]
  have hφ0 : ∀ x, φ 0 x = x := fun x => by
    by_cases hx : x ∈ ψ '' Q
    · obtain ⟨q, -, rfl⟩ := hx
      rw [hφ01 0 ⟨le_rfl, zero_le_one⟩, zero_smul, hV0, add_zero]
    · exact hφfix 0 x hx
  have hφbd : ∀ v x, x.1 ∈ I.boundary S → φ v x = x := fun v x hx => by
    refine hφfix v x ?_
    rintro ⟨q, -, rfl⟩
    have h1 : I.IsInteriorPoint (ψ q).1 := isInteriorPoint_prod_real_iff.1 (hF.isInteriorPoint q)
    exact (ModelWithCorners.disjoint_interior_boundary (I := I) (M := S)).le_bot ⟨h1, hx⟩
  have hφQ : ∀ v x, x ∈ ψ '' Q → φ v x ∈ ψ '' Q := fun v x hx =>
    apply_mem_of_forall_notMem_eq (φ v).injective (hφfix v) hx
  have hφdisc : ∀ v x (ρ : ℝ), 3 / 2 ≤ ρ → x.1 ∈ e.symm '' Metric.closedBall 0 ρ →
      (φ v x).1 ∈ e.symm '' Metric.closedBall 0 ρ := fun v x ρ hρ hx => by
    by_cases hxQ : x ∈ ψ '' Q
    · obtain ⟨q, hq, hqx⟩ := hφQ v x hxQ
      rw [← hqx]
      exact ⟨!₂[q 0, q 1], mem_closedBall_zero_iff.2 ((hQdisc q hq).le.trans hρ),
        (hF.proj q).symm⟩
    · rwa [hφfix v x hxQ]
  -- the cut-off function
  have hopenball : ∀ ρ : ℝ, IsOpen (e.symm '' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ) := by
    intro ρ
    have h1 : e.symm '' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ =
        e.source ∩ e ⁻¹' Metric.ball 0 ρ := by
      ext y
      rw [hF.mem_symm_image_iff]
      rfl
    rw [h1]
    exact e.isOpen_inter_preimage Metric.isOpen_ball
  obtain ⟨ζ₀, hζsm, hζ0, hζ1, hζK, hζU⟩ := exists_contMDiff_cutoff_of_isCompact (I := I)
    (hF.isCompact_symm_image (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (13 / 8)))
    (hopenball (7 / 4)) (image_mono (Metric.closedBall_subset_ball (by norm_num)))
  set ζ : Fin n ⊕ Fin m → ℝ → ℝ := fun k s => ζ₀ (core (C 0) (A 0) k s).1 with hζdef
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hg0 := hG.isTangleGerm h0mem
  have hr01 : ∀ u k s, β u * ζ k s ∈ Icc (0 : ℝ) 1 := fun u k s =>
    ⟨mul_nonneg (hβ01 u).1 (hζ0 _), mul_le_one₀ (hβ01 u).2 (hζ0 _) (hζ1 _)⟩
  have hcoreE : ∀ u k s, core (C u) (A u) k s = Sum.elim (C u) (A u) k (s, 0) := by
    intro u k s
    cases k <;> rfl
  -- a parameter whose core point at the time `0` is not over the disc of radius `13/8` has a
  -- stationary transversal, and its core point is not moved by the diffeomorphisms
  have hstat : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      (core (C 0) (A 0) k s).1 ∉ e.symm '' Metric.ball 0 (13 / 8) →
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ t,
        Sum.elim (C u) (A u) k (s, t) = Sum.elim (C 0) (A 0) k (s, t)) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, core (C u) (A u) k s ∉ ψ '' Q := by
    intro k s hs hin
    have hst : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t,
        Sum.elim (C u) (A u) k (s, t) = Sum.elim (C 0) (A 0) k (s, t) := by
      rcases hloc k s hs with h | h
      · exact h
      · exact absurd (image_mono (Metric.closedBall_subset_ball (by norm_num)) (h 0 h0mem)) hin
    refine ⟨hst, fun u hu => ?_⟩
    have h1 : core (C u) (A u) k s = core (C 0) (A 0) k s := by
      rw [hcoreE, hcoreE]
      exact hst u hu 0
    rw [h1]
    rintro ⟨q, hq, hqx⟩
    apply hin
    rw [← hqx]
    exact ⟨!₂[q 0, q 1], mem_ball_zero_iff.2 ((hQdisc q hq).trans (by norm_num)),
      (hF.proj q).symm⟩
  have hζne : ∀ k s, ζ k s ≠ 1 → (core (C 0) (A 0) k s).1 ∉ e.symm '' Metric.ball 0 (13 / 8) :=
    fun k s hne hin => hne (hζK _ (image_mono Metric.ball_subset_closedBall hin))
  -- near a parameter the cut-off is `1`, or the core point is not moved
  have hdich : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      (∀ᶠ s' in 𝓝[coreDom (n := n) (m := m) k] s, ζ k s' = 1) ∨
        core (C u) (A u) k s ∉ ψ '' Q := by
    intro u hu k s hs
    by_cases hin : (core (C 0) (A 0) k s).1 ∈ e.symm '' Metric.ball 0 (13 / 8)
    · left
      have hcont : ContinuousWithinAt (fun s' => (core (C 0) (A 0) k s').1)
          (coreDom (n := n) (m := m) k) s :=
        (continuous_fst.comp_continuousOn (hg0.continuousOn_core k)) s hs
      filter_upwards [hcont ((hopenball (13 / 8)).mem_nhds hin)] with s' hs'
      exact hζK _ (image_mono Metric.ball_subset_closedBall hs')
    · exact Or.inr ((hstat k s hs hin).2 u hu)
  -- the pushed family
  set K : ℝ → Fin n → ℝ × ℝ → S × ℝ :=
    fun u i p => φ (β u * ζ (Sum.inl i) p.1) (C u i p) with hKdef
  set L : ℝ → Fin m → ℝ × ℝ → S × ℝ :=
    fun u j p => φ (β u * ζ (Sum.inr j) p.1) (A u j p) with hLdef
  have helim : ∀ u k s t, Sum.elim (K u) (L u) k (s, t) =
      φ (β u * ζ k s) (Sum.elim (C u) (A u) k (s, t)) := by
    intro u k s t
    cases k <;> rfl
  have hcoreK : ∀ u k s, core (K u) (L u) k s = φ (β u * ζ k s) (core (C u) (A u) k s) := by
    intro u k s
    cases k <;> rfl
  have hpar : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      fun q : ℝ × ℝ × ℝ => ((q.2.1, 0) : ℝ × ℝ) :=
    contMDiff_iff_contDiff.2 ((contDiff_fst.comp contDiff_snd).prodMk contDiff_const)
  have hβsm : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × ℝ × ℝ => β q.1 :=
    contMDiff_iff_contDiff.2 (hβ.comp contDiff_fst)
  have hKsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × ℝ × ℝ => K q.1 i q.2 := by
    intro i
    have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞
        fun q : ℝ × ℝ × ℝ => ζ₀ (C 0 i (q.2.1, 0)).1 :=
      hζsm.comp (contMDiff_fst.comp ((hg0.closed.1 i).comp hpar))
    exact hφsm.comp ((hβsm.mul h2).prodMk (hG.contMDiff i))
  have hLsm : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℝ × ℝ => L q.1 j q.2) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) := by
    intro j
    have h2 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × ℝ × ℝ => ζ₀ (A 0 j (q.2.1, 0)).1) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) :=
      hζsm.comp_contMDiffOn (contMDiff_fst.comp_contMDiffOn
        ((hg0.contMDiffOn j).comp hpar.contMDiffOn fun q hq => ⟨hq.2.1, mem_univ _⟩))
    exact hφsm.comp_contMDiffOn ((hβsm.contMDiffOn.mul h2).prodMk (hG.contMDiffOn j))
  refine ⟨K, L, ⟨hKsm, hLsm, fun u hu => ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the germ at the time `u`
    have hgu := hG.isTangleGerm hu
    refine (hgu.comp_diffeomorph (φ (β u)) (hφbd (β u))).congr_of_eventuallyEq
      (fun i => contMDiff_slice (hKsm i) u) (fun i s t => ?_) (fun i s => ?_) (fun j => ?_)
      (fun j t ht => ?_) (fun j t ht s => ?_) (fun j t ht s => ?_)
    · have h1 : ζ (Sum.inl i) (s + 1) = ζ (Sum.inl i) s := by
        show ζ₀ (C 0 i (s + 1, 0)).1 = ζ₀ (C 0 i (s, 0)).1
        rw [hg0.closed.2.1 i s 0]
      show φ (β u * ζ (Sum.inl i) (s + 1)) (C u i (s + 1, t)) =
        φ (β u * ζ (Sum.inl i) s) (C u i (s, t))
      rw [h1, hgu.closed.2.1 i s t]
    · have h2 : (∀ᶠ p in 𝓝[univ] ((s, 0) : ℝ × ℝ), ζ (Sum.inl i) p.1 = 1) ∨
          C u i (s, 0) ∉ ψ '' Q := by
        have hfst : Tendsto (fun p : ℝ × ℝ => p.1) (𝓝[univ] ((s, 0) : ℝ × ℝ))
            (𝓝[coreDom (n := n) (m := m) (Sum.inl i)] s) :=
          continuous_fst.continuousWithinAt.tendsto_nhdsWithin fun p _ => mem_univ _
        exact (hdich u hu (Sum.inl i) s (mem_univ _)).imp (fun h => hfst.eventually h) id
      have h3 := eventuallyEq_apply_mul_of_eventually_or hFcl (fun r x hx => hφfix r x hx)
        (hgu.closed.1 i).continuous.continuousWithinAt (β u) h2
      rw [nhdsWithin_univ] at h3
      exact h3
    · have hsl : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ fun p : ℝ × ℝ => (u, p) :=
        contMDiff_iff_contDiff.2 (contDiff_const.prodMk contDiff_id)
      exact (hLsm j).comp hsl.contMDiffOn fun p hp => ⟨mem_univ _, hp⟩
    · have h2 : (∀ᶠ p in 𝓝[Icc (0 : ℝ) 1 ×ˢ univ] ((t, 0) : ℝ × ℝ), ζ (Sum.inr j) p.1 = 1) ∨
          A u j (t, 0) ∉ ψ '' Q := by
        have hfst : Tendsto (fun p : ℝ × ℝ => p.1) (𝓝[Icc (0 : ℝ) 1 ×ˢ univ] ((t, 0) : ℝ × ℝ))
            (𝓝[coreDom (n := n) (m := m) (Sum.inr j)] t) :=
          continuous_fst.continuousWithinAt.tendsto_nhdsWithin fun p hp => hp.1
        exact (hdich u hu (Sum.inr j) t ht).imp (fun h => hfst.eventually h) id
      exact eventuallyEq_apply_mul_of_eventually_or hFcl (fun r x hx => hφfix r x hx)
        ((hgu.contMDiffOn j).continuousOn (t, 0) ⟨ht, mem_univ _⟩) (β u) h2
    · show φ (β u * ζ (Sum.inr j) t) (A u j (t, s)) ∈ _ ↔ _
      rw [mem_boundary_diffeomorph_iff]
      exact hgu.mem_boundary_iff j t ht s
    · have ht' : t ∈ Icc (0 : ℝ) 1 := by
        rcases ht with rfl | rfl
        · exact ⟨le_rfl, zero_le_one⟩
        · exact ⟨zero_le_one, le_rfl⟩
      have hfixend : ∀ (r s' : ℝ), φ r (A u j (t, s')) = A u j (t, s') := fun r s' => by
        have hb := (hgu.mem_boundary_iff j t ht' s').2 ht
        rw [ModelWithCorners.boundary_of_boundaryless_right] at hb
        exact hφbd r _ hb.1
      show (φ (β u * ζ (Sum.inr j) t) (A u j (t, s))).1 =
        (φ (β u * ζ (Sum.inr j) t) (A u j (t, 0))).1
      rw [hfixend, hfixend]
      exact (hgu.end_vertical j t ht s).1
  · funext i p
    show φ (β 0 * ζ (Sum.inl i) p.1) (C 0 i p) = C 0 i p
    rw [hβ0, zero_mul, hφ0]
  · funext j p
    show φ (β 0 * ζ (Sum.inr j) p.1) (A 0 j p) = A 0 j p
    rw [hβ0, zero_mul, hφ0]
  · funext i p
    show φ (β 1 * ζ (Sum.inl i) p.1) (C 1 i p) = C 1 i p
    rw [hβ1, zero_mul, hφ0]
  · funext j p
    show φ (β 1 * ζ (Sum.inr j) p.1) (A 1 j p) = A 1 j p
    rw [hβ1, zero_mul, hφ0]
  · -- strict locality over the disc of radius `2`
    intro k s hs
    by_cases hz : ζ k s = 0
    · rcases hloc k s hs with h | h
      · left
        intro u hu t
        rw [helim, helim, hz, mul_zero, mul_zero, hφ0, hφ0]
        exact h u hu t
      · right
        intro u hu
        rw [hcoreK]
        exact hφdisc _ _ 2 (by norm_num)
          (image_mono (Metric.closedBall_subset_closedBall (by norm_num)) (h u hu))
    · right
      intro u hu
      rw [hcoreK]
      refine hφdisc _ _ 2 (by norm_num) ?_
      rcases hloc k s hs with h | h
      · have h1 : core (C u) (A u) k s = core (C 0) (A 0) k s := by
          rw [hcoreE, hcoreE]
          exact h u hu 0
        have h2 : (core (C 0) (A 0) k s).1 ∈ e.symm '' Metric.ball 0 (7 / 4) := by
          by_contra hcon
          exact hz (hζU _ hcon)
        rw [h1]
        exact image_mono (Metric.ball_subset_closedBall.trans
          (Metric.closedBall_subset_closedBall (by norm_num))) h2
      · exact image_mono (Metric.closedBall_subset_closedBall (by norm_num)) (h u hu)
  · -- the cores are moved by the implanted map
    intro u hu k s hs q hq
    rw [hcoreK, hq, hφ01 _ (hr01 u k s)]
    by_cases hz : ζ k s = 1
    · rw [hz, mul_one]
    · have hqQ : q ∉ Q := fun hqQ =>
        (hstat k s hs (hζne k s hz)).2 u hu ⟨q, hqQ, hq.symm⟩
      rw [hsupp _ q hqQ, hsupp _ q hqQ]
  · intro u hu k s hs hnr
    rw [hcoreK]
    exact hφfix _ _ fun h => hnr (image_subset_range ψ Q h)
  · intro u hu k s hs h
    rw [hcoreK]
    exact hφdisc _ _ (3 / 2) le_rfl h

end Push

end Skein.KRel
