/-
Parallel copies of the curves of an integer lamination, from collars of its curves.
-/
import Canon.MarkedSurface.Lamination
import Canon.Lemmas.MarkedSurface.Parallel.Basic
import Canon.Lemmas.MarkedSurface.SimpleCurves
import Canon.Lemmas.MarkedSurface.StarRigidity
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Parallel copies of the curves of an integer lamination

An integer lamination of a compact marked surface has parallel copies
(`MarkedSurface.IsCopies`), as soon as its simple closed curves and its simple arcs between
marked points have collars and a collar carries an isotopy that slides its core.

The curves of the lamination, without their marked points, have pairwise disjoint open
neighbourhoods that contain no marked point.  Each curve has a collar inside its neighbourhood
and, from it, an isotopy which is the identity outside the neighbourhood and whose images of
the curve at two different times meet at most in marked points.  The `i`-th copy of the curve
is its image at the time `1 / (i + 1)`, and the isotopy that moves every curve to a chosen copy
is the composition of the isotopies of the curves, run to the chosen times: their supports are
pairwise disjoint.

## Main statements

* `MarkedSurface.exists_isotopy_of_pairwise_disjoint`: finitely many isotopies with pairwise
  disjoint supports compose to one isotopy.
* `MarkedSurface.exists_isOpen_pairwise_disjoint`: finitely many closed sets that meet one
  another only in a closed set `M` have, off `M`, pairwise disjoint open neighbourhoods that
  do not meet `M`.
* `MarkedSurface.IsIrreducible.exists_circle_or_arc`: an irreducible diagram that is connected
  off the marked points is a simple closed curve without marked points or a simple arc between
  marked points.
* `MarkedSurface.IsIntegerLamination.exists_isCopies_of`: an integer lamination has parallel
  copies, given collars of circles and of arcs and the isotopies of collars.
-/

open Set Topology

namespace MarkedSurface

/-! ### Isotopies with disjoint supports -/

/-- **Finitely many isotopies with pairwise disjoint supports compose to one isotopy.**  Let
the isotopies `Φ a`, for `a` in the finite set `s`, be the identity outside the pairwise
disjoint sets `W a`, and let `τ a` be a time for each `a`.  Then one isotopy `h` is the identity
outside the union of the `W a` and its time-`1` map is `Φ a (τ a)` on `W a`. -/
theorem exists_isotopy_of_pairwise_disjoint {X : Type*} [TopologicalSpace X] {ι : Type*}
    (s : Finset ι) (W : ι → Set X)
    (hW : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (W a) (W b))
    (Φ : ι → unitInterval → X ≃ₜ X)
    (hΦc : ∀ a ∈ s, Continuous fun x : unitInterval × X => Φ a x.1 x.2)
    (hΦ0 : ∀ a ∈ s, Φ a 0 = Homeomorph.refl X)
    (hΦW : ∀ a ∈ s, ∀ t, ∀ x ∉ W a, Φ a t x = x) (τ : ι → unitInterval) :
    ∃ h : unitInterval → X ≃ₜ X, Continuous (fun x : unitInterval × X => h x.1 x.2) ∧
      h 0 = Homeomorph.refl X ∧ (∀ t x, (∀ a ∈ s, x ∉ W a) → h t x = x) ∧
      ∀ a ∈ s, ∀ x ∈ W a, h 1 x = Φ a (τ a) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => Homeomorph.refl X, continuous_snd, rfl, fun _ _ _ => rfl,
      fun a ha => absurd ha (Finset.notMem_empty a)⟩
  | insert a s ha ih =>
    obtain ⟨h, hc, h0, hfix, h1⟩ := ih
      (fun b hb c hc hbc => hW b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc) hbc)
      (fun b hb => hΦc b (Finset.mem_insert_of_mem hb))
      (fun b hb => hΦ0 b (Finset.mem_insert_of_mem hb))
      (fun b hb => hΦW b (Finset.mem_insert_of_mem hb))
    have haI : a ∈ insert a s := Finset.mem_insert_self a s
    -- the isotopy of `a`, run to the time `τ a`
    let ρ : unitInterval → unitInterval := fun t =>
      ⟨(t : ℝ) * (τ a : ℝ), unitInterval.mul_mem t.2 (τ a).2⟩
    have hρ : Continuous ρ :=
      Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _
    have hρ0 : ρ 0 = 0 := Subtype.ext (by simp [ρ])
    have hρ1 : ρ 1 = τ a := Subtype.ext (by simp [ρ])
    refine ⟨fun t => (Φ a (ρ t)).trans (h t), ?_, ?_, ?_, ?_⟩
    · exact hc.comp (continuous_fst.prodMk
        ((hΦc a haI).comp ((hρ.comp continuous_fst).prodMk continuous_snd)))
    · ext x
      simp only [Homeomorph.trans_apply, hρ0, hΦ0 a haI, h0, Homeomorph.refl_apply]
      rfl
    · intro t x hx
      simp only [Homeomorph.trans_apply]
      rw [hΦW a haI (ρ t) x (hx a haI), hfix t x fun b hb => hx b (Finset.mem_insert_of_mem hb)]
    · intro b hb x hxb
      simp only [Homeomorph.trans_apply, hρ1]
      rcases Finset.mem_insert.1 hb with rfl | hb'
      · have hmem : Φ b (τ b) x ∈ W b := by
          by_contra hn
          have hfixed := hΦW b haI (τ b) _ hn
          rw [(Φ b (τ b)).injective hfixed] at hn
          exact hn hxb
        exact hfix 1 _ fun c hc => Set.disjoint_left.1
          (hW b haI c (Finset.mem_insert_of_mem hc) fun hbc => ha (hbc ▸ hc)) hmem
      · have hxa : x ∉ W a := Set.disjoint_right.1
          (hW a haI b hb fun hab => ha (hab ▸ hb')) hxb
        rw [hΦW a haI _ x hxa]
        exact h1 b hb' x hxb

/-! ### Disjoint neighbourhoods -/

/-- **Disjoint neighbourhoods off the marked points.**  In a compact Hausdorff space with a
countable basis, let finitely many nonempty closed sets meet one another only in the closed set
`M`.  Then they have, off `M`, pairwise disjoint open neighbourhoods that do not meet `M`. -/
theorem exists_isOpen_pairwise_disjoint {S : Type*} [TopologicalSpace S] [T2Space S]
    [SecondCountableTopology S] [CompactSpace S] {M : Set S} (hM : IsClosed M)
    (s : Finset (Set S)) (hcl : ∀ C ∈ s, IsClosed C) (hne : ∀ C ∈ s, C.Nonempty)
    (hd : ∀ C ∈ s, ∀ C' ∈ s, C ≠ C' → C ∩ C' ⊆ M) :
    ∃ W : Set S → Set S, (∀ C ∈ s, IsOpen (W C)) ∧ (∀ C ∈ s, C \ M ⊆ W C) ∧
      (∀ C ∈ s, Disjoint (W C) M) ∧
      ∀ C ∈ s, ∀ C' ∈ s, C ≠ C' → Disjoint (W C) (W C') := by
  classical
  have : TopologicalSpace.MetrizableSpace S :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable S
  let _ : MetricSpace S := TopologicalSpace.metrizableSpaceMetric S
  refine ⟨fun C => Mᶜ ∩
      ⋂ C' ∈ s, {x | C' ≠ C → Metric.infDist x C < Metric.infDist x C'},
    fun C _ => ?_, fun C hC => ?_, fun C _ => ?_, fun C _ C' hC' hne' => ?_⟩
  · refine hM.isOpen_compl.inter (isOpen_biInter_finset fun C' _ => ?_)
    by_cases hCC : C' = C
    · simp [hCC]
    · simp only [ne_eq, hCC, not_false_eq_true, forall_const]
      exact isOpen_lt (Metric.continuous_infDist_pt C) (Metric.continuous_infDist_pt C')
  · rintro x ⟨hxC, hxM⟩
    refine ⟨hxM, Set.mem_iInter₂.2 fun C' hC' hCC => ?_⟩
    rw [Metric.infDist_zero_of_mem hxC]
    refine (Metric.infDist_pos_iff_notMem_closure (hne C' hC')).1 ?_
    rw [(hcl C' hC').closure_eq]
    exact fun hxC' => hxM (hd C hC C' hC' (Ne.symm hCC) ⟨hxC, hxC'⟩)
  · exact Set.disjoint_left.2 fun x hx hxM => hx.1 hxM
  · refine Set.disjoint_left.2 fun x hx hx' => ?_
    have h1 := Set.mem_iInter₂.1 hx.2 C' hC' (Ne.symm hne')
    have h2 := Set.mem_iInter₂.1 hx'.2 C ‹C ∈ s› hne'
    exact lt_asymm h1 h2

/-! ### The curves of a lamination -/

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-- **A connected irreducible diagram is a simple closed curve or a simple arc.**  An
irreducible diagram which is connected off the marked points is the image of an embedding of
the circle that avoids the marked points, or the image of a path that starts and ends at marked
points, avoids the marked points in between, and is injective except that its two end points
may agree. -/
theorem IsIrreducible.exists_circle_or_arc [T2Space S] {C : Set S} (h : IsIrreducible M C)
    (hc : IsConnected (C \ M)) :
    (C ∩ M = ∅ ∧ ∃ γ : Circle → S, IsEmbedding γ ∧ range γ = C) ∨
      ∃ γ : unitInterval → S, Continuous γ ∧ range γ = C ∧ γ 0 ∈ M ∧ γ 1 ∈ M ∧
        (∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ M) ∧
        ∀ s t, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  classical
  have hcross : ∀ p, ¬ IsCrossing M C p := by
    rintro p ⟨hpC, hpM, e₂, h₂, h₂0, h₂C⟩
    obtain ⟨e₁, h₁, h₁0, h₁C⟩ := h.2.1 p hpC hpM
    exact not_line_and_cross e₁ e₂ h₁ h₁0 h₁C h₂ h₂0 h₂C
  obtain ⟨𝒞, hfin, hU, hdisj, hmem⟩ := h.1.exists_finite_simple_curves hcross
  have hcompact : ∀ D ∈ 𝒞, IsCompact D := by
    intro D hD
    rcases hmem D hD with ⟨-, γ, hγ, rfl⟩ | ⟨γ, hγ, rfl, -⟩
    · exact isCompact_range hγ.continuous
    · exact isCompact_range hγ
  have hoff : ∀ D ∈ 𝒞, (D \ M).Nonempty := by
    intro D hD
    rcases hmem D hD with ⟨hDM, γ, hγ, rfl⟩ | ⟨γ, hγ, rfl, -, -, hint, -⟩
    · exact ⟨γ 1, mem_range_self _, fun hM =>
        Set.eq_empty_iff_forall_notMem.1 hDM (γ 1) ⟨mem_range_self _, hM⟩⟩
    · refine ⟨γ ⟨1 / 2, by norm_num, by norm_num⟩, mem_range_self _, hint _ ?_ ?_⟩
      · exact fun h0 => by
          have := congrArg Subtype.val h0
          norm_num at this
      · exact fun h1 => by
          have := congrArg Subtype.val h1
          norm_num at this
  obtain ⟨x₀, hx₀C, hx₀M⟩ := hc.nonempty
  obtain ⟨C₀, hC₀, hx₀⟩ : ∃ D ∈ 𝒞, x₀ ∈ D := by
    rw [← hU] at hx₀C
    exact hx₀C
  have hall : ∀ D ∈ 𝒞, D = C₀ := by
    intro D hD
    by_contra hne
    have ht : IsClosed C₀ := (hcompact C₀ hC₀).isClosed
    have ht' : IsClosed (⋃₀ (𝒞 \ {C₀})) := by
      rw [Set.sUnion_eq_biUnion]
      exact (hfin.subset sdiff_subset).isClosed_biUnion fun D' hD' =>
        (hcompact D' hD'.1).isClosed
    have hcov : C \ M ⊆ C₀ ∪ ⋃₀ (𝒞 \ {C₀}) := by
      rintro x ⟨hx, -⟩
      rw [← hU] at hx
      obtain ⟨D', hD', hxD'⟩ := hx
      by_cases hD'C : D' = C₀
      · exact Or.inl (hD'C ▸ hxD')
      · exact Or.inr ⟨D', ⟨hD', hD'C⟩, hxD'⟩
    have h1 : ((C \ M) ∩ C₀).Nonempty := ⟨x₀, ⟨hx₀C, hx₀M⟩, hx₀⟩
    have h2 : ((C \ M) ∩ ⋃₀ (𝒞 \ {C₀})).Nonempty := by
      obtain ⟨y, hyD, hyM⟩ := hoff D hD
      exact ⟨y, ⟨hU ▸ ⟨D, hD, hyD⟩, hyM⟩, D, ⟨hD, hne⟩, hyD⟩
    obtain ⟨z, ⟨-, hzM⟩, hzC₀, D', ⟨hD', hD'ne⟩, hzD'⟩ :=
      isPreconnected_closed_iff.1 hc.isPreconnected C₀ _ ht ht' hcov h1 h2
    exact hzM (hdisj C₀ hC₀ D' hD' (Ne.symm hD'ne) ⟨hzC₀, hzD'⟩)
  have hCC₀ : C = C₀ := by
    rw [← hU]
    apply Subset.antisymm
    · rintro x ⟨D, hD, hx⟩
      rwa [← hall D hD]
    · exact subset_sUnion_of_mem hC₀
  rw [hCC₀]
  exact hmem C₀ hC₀

/-! ### The isotopy of one curve -/

/-- **The isotopy of a simple closed curve.**  Let the simple closed curve `C`, the image of the
embedding `γ` of the circle, be flat and lie in the open set `W`.  Given collars of such curves
(`hloop`) and the isotopies of collars (`hslide`), there is an isotopy of the surface which is
the identity outside `W` and whose images of `C` at two different times are disjoint. -/
theorem exists_isotopy_of_circle
    (hloop : ∀ {γ : Circle → S}, IsEmbedding γ →
      (∀ z, PlanarAt (range γ) (γ z) {w | w.im = 0}) →
      ∀ {W : Set S}, IsOpen W → range γ ⊆ W →
      ∃ c : Circle × ℝ → S, ContinuousOn c (univ ×ˢ Icc (-1) 1) ∧
        InjOn c (univ ×ˢ Icc (-1) 1) ∧ IsOpen (c '' (univ ×ˢ Ioo (-1) 1)) ∧
        c '' (univ ×ˢ Icc (-1) 1) ⊆ W ∧ ∀ z, c (z, 0) = γ z)
    (hslide : ∀ {c : Circle × ℝ → S}, ContinuousOn c (univ ×ˢ Icc (-1) 1) →
      InjOn c (univ ×ˢ Icc (-1) 1) → IsOpen (c '' (univ ×ˢ Ioo (-1) 1)) →
      ∃ Φ : unitInterval → S ≃ₜ S, Continuous (fun x : unitInterval × S => Φ x.1 x.2) ∧
        Φ 0 = Homeomorph.refl S ∧ (∀ s, ∀ x ∉ c '' (univ ×ˢ Icc (-1) 1), Φ s x = x) ∧
        ∀ (s : unitInterval) (z : Circle), Φ s (c (z, 0)) = c (z, (s : ℝ) / 2))
    {γ : Circle → S} (hγ : IsEmbedding γ)
    (hflat : ∀ z, PlanarAt (range γ) (γ z) {w | w.im = 0}) {W : Set S} (hW : IsOpen W)
    (hγW : range γ ⊆ W) :
    ∃ Φ : unitInterval → S ≃ₜ S, Continuous (fun x : unitInterval × S => Φ x.1 x.2) ∧
      Φ 0 = Homeomorph.refl S ∧ (∀ s, ∀ x ∉ W, Φ s x = x) ∧
      ∀ s s' : unitInterval, s ≠ s' → Φ s '' range γ ∩ Φ s' '' range γ ⊆ ∅ := by
  obtain ⟨c, hc, hinj, hopen, hcW, hc0⟩ := hloop hγ hflat hW hγW
  obtain ⟨Φ, hΦc, hΦ0, hΦfix, hΦ⟩ := hslide hc hinj hopen
  refine ⟨Φ, hΦc, hΦ0, fun s x hx => hΦfix s x fun hxc => hx (hcW hxc), ?_⟩
  rintro s s' hss x ⟨⟨_, ⟨z, rfl⟩, rfl⟩, ⟨_, ⟨z', rfl⟩, hx⟩⟩
  rw [← hc0 z, ← hc0 z', hΦ, hΦ] at hx
  have hmem : ∀ (t : unitInterval) (w : Circle),
      ((w, (t : ℝ) / 2) : Circle × ℝ) ∈ (univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1 :=
    fun t w =>
    ⟨mem_univ _, by linarith [t.2.1], by linarith [t.2.2]⟩
  have h := hinj (hmem s' z') (hmem s z) hx
  exact hss (Subtype.ext (by linarith [(Prod.mk.inj h).2]))

/-- **The isotopy of a simple arc between marked points.**  Let the arc `γ '' [0, 1]` start and
end at marked points, avoid the marked points in between, and run, away from its end points,
in the open set `W`, which contains no marked point.  Given collars of such arcs (`harc`) and
the isotopies of pinched collars (`hslide`), there is an isotopy of the surface which is the
identity outside `W` and whose images of the arc at two different times meet only in marked
points. -/
theorem exists_isotopy_of_arc
    (harc : ∀ {γ : ℝ → S}, IsCurveDiagram M (γ '' Icc 0 1) → ContinuousOn γ (Icc 0 1) →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ s = γ t →
        s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) →
      (∀ t ∈ Ioo (0 : ℝ) 1, PlanarAt (γ '' Icc 0 1) (γ t) {w | w.im = 0}) →
      γ 0 ∈ M → γ 1 ∈ M → (∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ M) →
      ∀ {W : Set S}, IsOpen W → γ '' Ioo 0 1 ⊆ W →
      ∃ c : ℝ × ℝ → S, ContinuousOn c (Icc 0 1 ×ˢ Icc (-1) 1) ∧
        (∀ y ∈ Icc (-1 : ℝ) 1, c (0, y) = γ 0 ∧ c (1, y) = γ 1) ∧
        InjOn c (Ioo 0 1 ×ˢ Icc (-1) 1) ∧ IsOpen (c '' (Ioo 0 1 ×ˢ Ioo (-1) 1)) ∧
        c '' (Ioo 0 1 ×ˢ Icc (-1) 1) ⊆ W ∧ ∀ t ∈ Icc (0 : ℝ) 1, c (t, 0) = γ t)
    (hslide : ∀ {c : ℝ × ℝ → S}, ContinuousOn c (Icc 0 1 ×ˢ Icc (-1) 1) →
      (∀ y ∈ Icc (-1 : ℝ) 1, c (0, y) = c (0, 0) ∧ c (1, y) = c (1, 0)) →
      InjOn c (Ioo 0 1 ×ˢ Icc (-1) 1) →
      (∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, c q ≠ c (0, 0) ∧ c q ≠ c (1, 0)) →
      IsOpen (c '' (Ioo 0 1 ×ˢ Ioo (-1) 1)) →
      ∃ Φ : unitInterval → S ≃ₜ S, Continuous (fun x : unitInterval × S => Φ x.1 x.2) ∧
        Φ 0 = Homeomorph.refl S ∧
        (∀ s, ∀ x ∉ c '' (Ioo 0 1 ×ˢ Icc (-1) 1), Φ s x = x) ∧
        ∀ (s : unitInterval), ∀ t ∈ Icc (0 : ℝ) 1, Φ s (c (t, 0)) = c (t, (s : ℝ) / 2))
    {γ : ℝ → S} (hγ : IsCurveDiagram M (γ '' Icc 0 1)) (hγc : ContinuousOn γ (Icc 0 1))
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ s = γ t →
      s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0))
    (hflat : ∀ t ∈ Ioo (0 : ℝ) 1, PlanarAt (γ '' Icc 0 1) (γ t) {w | w.im = 0})
    (h0 : γ 0 ∈ M) (h1 : γ 1 ∈ M) (hM : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ M)
    {W : Set S} (hW : IsOpen W) (hγW : γ '' Ioo 0 1 ⊆ W) (hWM : Disjoint W M) :
    ∃ Φ : unitInterval → S ≃ₜ S, Continuous (fun x : unitInterval × S => Φ x.1 x.2) ∧
      Φ 0 = Homeomorph.refl S ∧ (∀ s, ∀ x ∉ W, Φ s x = x) ∧
      ∀ s s' : unitInterval, s ≠ s' →
        Φ s '' (γ '' Icc 0 1) ∩ Φ s' '' (γ '' Icc 0 1) ⊆ M := by
  obtain ⟨c, hc, hend, hcinj, hopen, hcW, hc0⟩ := harc hγ hγc hinj hflat h0 h1 hM hW hγW
  have hzero : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hend' : ∀ y ∈ Icc (-1 : ℝ) 1, c (0, y) = c (0, 0) ∧ c (1, y) = c (1, 0) :=
    fun y hy =>
    ⟨(hend y hy).1.trans (hend 0 hzero).1.symm, (hend y hy).2.trans (hend 0 hzero).2.symm⟩
  have hne : ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      c q ≠ c (0, 0) ∧ c q ≠ c (1, 0) := by
    intro q hq
    have hqW : c q ∈ W := hcW (mem_image_of_mem c hq)
    constructor
    · intro e
      rw [e, (hend 0 hzero).1] at hqW
      exact Set.disjoint_left.1 hWM hqW h0
    · intro e
      rw [e, (hend 0 hzero).2] at hqW
      exact Set.disjoint_left.1 hWM hqW h1
  obtain ⟨Φ, hΦc, hΦ0, hΦfix, hΦ⟩ := hslide hc hend' hcinj hne hopen
  refine ⟨Φ, hΦc, hΦ0, fun s x hx => hΦfix s x fun hxc => hx (hcW hxc), ?_⟩
  rintro s s' hss x ⟨⟨_, ⟨a, ha, rfl⟩, rfl⟩, ⟨_, ⟨b, hb, rfl⟩, hx⟩⟩
  rw [← hc0 a ha, ← hc0 b hb, hΦ s a ha, hΦ s' b hb] at hx
  have hlev : ∀ t : unitInterval, (t : ℝ) / 2 ∈ Icc (-1 : ℝ) 1 := fun t =>
    ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  rw [← hc0 a ha, hΦ s a ha]
  -- an end point of the arc goes to a marked point
  by_cases ha0 : a = 0
  · rw [ha0, (hend _ (hlev s)).1]
    exact h0
  by_cases ha1 : a = 1
  · rw [ha1, (hend _ (hlev s)).2]
    exact h1
  by_cases hb0 : b = 0
  · rw [← hx, hb0, (hend _ (hlev s')).1]
    exact h0
  by_cases hb1 : b = 1
  · rw [← hx, hb1, (hend _ (hlev s')).2]
    exact h1
  -- two interior points: the collar is injective there
  have haI : a ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne ha.1 (Ne.symm ha0), lt_of_le_of_ne ha.2 ha1⟩
  have hbI : b ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hb.1 (Ne.symm hb0), lt_of_le_of_ne hb.2 hb1⟩
  have hb' : ((b, (s' : ℝ) / 2) : ℝ × ℝ) ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨hbI, hlev s'⟩
  have ha' : ((a, (s : ℝ) / 2) : ℝ × ℝ) ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨haI, hlev s⟩
  have h := hcinj hb' ha' hx
  exact absurd (Subtype.ext (by linarith [(Prod.mk.inj h).2])) hss

/-- **The isotopy of a curve of a lamination.**  Let `C` be an irreducible diagram that is
connected off the marked points, and `W` an open set without marked points that contains `C`
without its marked points.  Given collars of circles and of arcs and the isotopies of collars,
there is an isotopy of the surface which is the identity outside `W` and whose images of `C`
at two different times meet only in marked points. -/
theorem IsIrreducible.exists_isotopy_of [T2Space S]
    (hloop : ∀ {γ : Circle → S}, IsEmbedding γ →
      (∀ z, PlanarAt (range γ) (γ z) {w | w.im = 0}) →
      ∀ {W : Set S}, IsOpen W → range γ ⊆ W →
      ∃ c : Circle × ℝ → S, ContinuousOn c (univ ×ˢ Icc (-1) 1) ∧
        InjOn c (univ ×ˢ Icc (-1) 1) ∧ IsOpen (c '' (univ ×ˢ Ioo (-1) 1)) ∧
        c '' (univ ×ˢ Icc (-1) 1) ⊆ W ∧ ∀ z, c (z, 0) = γ z)
    (harc : ∀ {γ : ℝ → S}, IsCurveDiagram M (γ '' Icc 0 1) → ContinuousOn γ (Icc 0 1) →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ s = γ t →
        s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) →
      (∀ t ∈ Ioo (0 : ℝ) 1, PlanarAt (γ '' Icc 0 1) (γ t) {w | w.im = 0}) →
      γ 0 ∈ M → γ 1 ∈ M → (∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ M) →
      ∀ {W : Set S}, IsOpen W → γ '' Ioo 0 1 ⊆ W →
      ∃ c : ℝ × ℝ → S, ContinuousOn c (Icc 0 1 ×ˢ Icc (-1) 1) ∧
        (∀ y ∈ Icc (-1 : ℝ) 1, c (0, y) = γ 0 ∧ c (1, y) = γ 1) ∧
        InjOn c (Ioo 0 1 ×ˢ Icc (-1) 1) ∧ IsOpen (c '' (Ioo 0 1 ×ˢ Ioo (-1) 1)) ∧
        c '' (Ioo 0 1 ×ˢ Icc (-1) 1) ⊆ W ∧ ∀ t ∈ Icc (0 : ℝ) 1, c (t, 0) = γ t)
    (hslideLoop : ∀ {c : Circle × ℝ → S}, ContinuousOn c (univ ×ˢ Icc (-1) 1) →
      InjOn c (univ ×ˢ Icc (-1) 1) → IsOpen (c '' (univ ×ˢ Ioo (-1) 1)) →
      ∃ Φ : unitInterval → S ≃ₜ S, Continuous (fun x : unitInterval × S => Φ x.1 x.2) ∧
        Φ 0 = Homeomorph.refl S ∧ (∀ s, ∀ x ∉ c '' (univ ×ˢ Icc (-1) 1), Φ s x = x) ∧
        ∀ (s : unitInterval) (z : Circle), Φ s (c (z, 0)) = c (z, (s : ℝ) / 2))
    (hslideArc : ∀ {c : ℝ × ℝ → S}, ContinuousOn c (Icc 0 1 ×ˢ Icc (-1) 1) →
      (∀ y ∈ Icc (-1 : ℝ) 1, c (0, y) = c (0, 0) ∧ c (1, y) = c (1, 0)) →
      InjOn c (Ioo 0 1 ×ˢ Icc (-1) 1) →
      (∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, c q ≠ c (0, 0) ∧ c q ≠ c (1, 0)) →
      IsOpen (c '' (Ioo 0 1 ×ˢ Ioo (-1) 1)) →
      ∃ Φ : unitInterval → S ≃ₜ S, Continuous (fun x : unitInterval × S => Φ x.1 x.2) ∧
        Φ 0 = Homeomorph.refl S ∧
        (∀ s, ∀ x ∉ c '' (Ioo 0 1 ×ˢ Icc (-1) 1), Φ s x = x) ∧
        ∀ (s : unitInterval), ∀ t ∈ Icc (0 : ℝ) 1, Φ s (c (t, 0)) = c (t, (s : ℝ) / 2))
    {C : Set S} (hC : IsIrreducible M C) (hCc : IsConnected (C \ M)) {W : Set S}
    (hW : IsOpen W) (hCW : C \ M ⊆ W) (hWM : Disjoint W M) :
    ∃ Φ : unitInterval → S ≃ₜ S, Continuous (fun x : unitInterval × S => Φ x.1 x.2) ∧
      Φ 0 = Homeomorph.refl S ∧ (∀ s, ∀ x ∉ W, Φ s x = x) ∧
      ∀ s s' : unitInterval, s ≠ s' → Φ s '' C ∩ Φ s' '' C ⊆ M := by
  rcases hC.exists_circle_or_arc hCc with
    ⟨hCM, γ, hγ, rfl⟩ | ⟨γ, hγ, rfl, h0, h1, hint, hinj⟩
  · have hoff : ∀ x ∈ range γ, x ∉ M := fun x hx hM =>
      Set.eq_empty_iff_forall_notMem.1 hCM x ⟨hx, hM⟩
    obtain ⟨Φ, p1, p2, p3, p4⟩ := exists_isotopy_of_circle hloop hslideLoop hγ
      (fun z => hC.2.1 _ (mem_range_self z) (hoff _ (mem_range_self z))) hW
      fun x hx => hCW ⟨hx, hoff x hx⟩
    exact ⟨Φ, p1, p2, p3, fun s s' hss => (p4 s s' hss).trans (empty_subset _)⟩
  · -- the arc as a function on the real line
    have hval : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1),
        γ (Set.projIcc 0 1 zero_le_one t) = γ ⟨t, ht⟩ := fun t ht => by
      rw [Set.projIcc_of_mem _ ht]
    have himg : (fun t : ℝ => γ (Set.projIcc 0 1 zero_le_one t)) '' Icc 0 1 = range γ := by
      ext x
      constructor
      · rintro ⟨t, -, rfl⟩
        exact mem_range_self _
      · rintro ⟨t, rfl⟩
        exact ⟨t, t.2, hval t t.2⟩
    have hcont : ContinuousOn (fun t : ℝ => γ (Set.projIcc 0 1 zero_le_one t)) (Icc 0 1) :=
      (hγ.comp continuous_projIcc).continuousOn
    have hinj' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        γ (Set.projIcc 0 1 zero_le_one s) = γ (Set.projIcc 0 1 zero_le_one t) →
        s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
      intro s hs t ht e
      rw [hval s hs, hval t ht] at e
      rcases hinj _ _ e with h | ⟨h, h'⟩ | ⟨h, h'⟩
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr (Or.inl ⟨congrArg Subtype.val h, congrArg Subtype.val h'⟩)
      · exact Or.inr (Or.inr ⟨congrArg Subtype.val h, congrArg Subtype.val h'⟩)
    have hM' : ∀ t ∈ Ioo (0 : ℝ) 1, γ (Set.projIcc 0 1 zero_le_one t) ∉ M := by
      intro t ht
      rw [hval t ⟨ht.1.le, ht.2.le⟩]
      exact hint _ (fun e => ht.1.ne' (congrArg Subtype.val e))
        fun e => ht.2.ne (congrArg Subtype.val e)
    have hmemC : ∀ t ∈ Ioo (0 : ℝ) 1, γ (Set.projIcc 0 1 zero_le_one t) ∈ range γ :=
      fun t _ => mem_range_self _
    have hflat : ∀ t ∈ Ioo (0 : ℝ) 1,
        PlanarAt ((fun t : ℝ => γ (Set.projIcc 0 1 zero_le_one t)) '' Icc 0 1)
          (γ (Set.projIcc 0 1 zero_le_one t)) {w | w.im = 0} := by
      intro t ht
      rw [himg]
      exact hC.2.1 _ (hmemC t ht) (hM' t ht)
    have h0' : γ (Set.projIcc 0 1 zero_le_one 0) ∈ M := by
      rw [hval 0 ⟨le_rfl, zero_le_one⟩]
      exact h0
    have h1' : γ (Set.projIcc 0 1 zero_le_one 1) ∈ M := by
      rw [hval 1 ⟨zero_le_one, le_rfl⟩]
      exact h1
    have hγW : (fun t : ℝ => γ (Set.projIcc 0 1 zero_le_one t)) '' Ioo 0 1 ⊆ W := by
      rintro _ ⟨t, ht, rfl⟩
      exact hCW ⟨hmemC t ht, hM' t ht⟩
    have hdiag : IsCurveDiagram M
        ((fun t : ℝ => γ (Set.projIcc 0 1 zero_le_one t)) '' Icc 0 1) := by
      rw [himg]
      exact hC.1
    obtain ⟨Φ, p1, p2, p3, p4⟩ := exists_isotopy_of_arc harc hslideArc hdiag hcont hinj' hflat
      h0' h1' hM' hW hγW hWM
    rw [himg] at p4
    exact ⟨Φ, p1, p2, p3, p4⟩

/-! ### Parallel copies -/

/-- **An integer lamination of a compact marked surface has parallel copies**, given collars of
flat simple closed curves (`hloop`) and of simple arcs between marked points (`harc`) inside
given neighbourhoods, and the isotopies that slide the core of a collar of a circle
(`hslideLoop`) and of a pinched collar of an arc (`hslideArc`).

The curves of the lamination without their marked points have pairwise disjoint open
neighbourhoods without marked points; each curve has an isotopy supported in its neighbourhood
whose images of the curve at different times meet only in marked points; the `i`-th copy of a
curve is its image at the time `1 / (i + 1)`, and the isotopies of the different curves, run to
the chosen times, compose to the isotopy that moves every curve to its chosen copy. -/
theorem IsIntegerLamination.exists_isCopies_of [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] (hMfin : M.Finite)
    (hloop : ∀ {γ : Circle → S}, IsEmbedding γ →
      (∀ z, PlanarAt (range γ) (γ z) {w | w.im = 0}) →
      ∀ {W : Set S}, IsOpen W → range γ ⊆ W →
      ∃ c : Circle × ℝ → S, ContinuousOn c (univ ×ˢ Icc (-1) 1) ∧
        InjOn c (univ ×ˢ Icc (-1) 1) ∧ IsOpen (c '' (univ ×ˢ Ioo (-1) 1)) ∧
        c '' (univ ×ˢ Icc (-1) 1) ⊆ W ∧ ∀ z, c (z, 0) = γ z)
    (harc : ∀ {γ : ℝ → S}, IsCurveDiagram M (γ '' Icc 0 1) → ContinuousOn γ (Icc 0 1) →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ s = γ t →
        s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) →
      (∀ t ∈ Ioo (0 : ℝ) 1, PlanarAt (γ '' Icc 0 1) (γ t) {w | w.im = 0}) →
      γ 0 ∈ M → γ 1 ∈ M → (∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ M) →
      ∀ {W : Set S}, IsOpen W → γ '' Ioo 0 1 ⊆ W →
      ∃ c : ℝ × ℝ → S, ContinuousOn c (Icc 0 1 ×ˢ Icc (-1) 1) ∧
        (∀ y ∈ Icc (-1 : ℝ) 1, c (0, y) = γ 0 ∧ c (1, y) = γ 1) ∧
        InjOn c (Ioo 0 1 ×ˢ Icc (-1) 1) ∧ IsOpen (c '' (Ioo 0 1 ×ˢ Ioo (-1) 1)) ∧
        c '' (Ioo 0 1 ×ˢ Icc (-1) 1) ⊆ W ∧ ∀ t ∈ Icc (0 : ℝ) 1, c (t, 0) = γ t)
    (hslideLoop : ∀ {c : Circle × ℝ → S}, ContinuousOn c (univ ×ˢ Icc (-1) 1) →
      InjOn c (univ ×ˢ Icc (-1) 1) → IsOpen (c '' (univ ×ˢ Ioo (-1) 1)) →
      ∃ Φ : unitInterval → S ≃ₜ S, Continuous (fun x : unitInterval × S => Φ x.1 x.2) ∧
        Φ 0 = Homeomorph.refl S ∧ (∀ s, ∀ x ∉ c '' (univ ×ˢ Icc (-1) 1), Φ s x = x) ∧
        ∀ (s : unitInterval) (z : Circle), Φ s (c (z, 0)) = c (z, (s : ℝ) / 2))
    (hslideArc : ∀ {c : ℝ × ℝ → S}, ContinuousOn c (Icc 0 1 ×ˢ Icc (-1) 1) →
      (∀ y ∈ Icc (-1 : ℝ) 1, c (0, y) = c (0, 0) ∧ c (1, y) = c (1, 0)) →
      InjOn c (Ioo 0 1 ×ˢ Icc (-1) 1) →
      (∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, c q ≠ c (0, 0) ∧ c q ≠ c (1, 0)) →
      IsOpen (c '' (Ioo 0 1 ×ˢ Ioo (-1) 1)) →
      ∃ Φ : unitInterval → S ≃ₜ S, Continuous (fun x : unitInterval × S => Φ x.1 x.2) ∧
        Φ 0 = Homeomorph.refl S ∧
        (∀ s, ∀ x ∉ c '' (Ioo 0 1 ×ˢ Icc (-1) 1), Φ s x = x) ∧
        ∀ (s : unitInterval), ∀ t ∈ Icc (0 : ℝ) 1, Φ s (c (t, 0)) = c (t, (s : ℝ) / 2))
    {μ : Set S →₀ ℕ} (hμ : IsIntegerLamination M μ) :
    ∃ P : Set S → ℕ → Set S, IsCopies M μ P := by
  classical
  obtain ⟨W, hWo, hWC, hWM, hWd⟩ := exists_isOpen_pairwise_disjoint hMfin.isClosed μ.support
    (fun C hC => (hμ.1 C hC).1.1.isCompact.isClosed)
    (fun C hC => (hμ.1 C hC).2.nonempty.mono sdiff_subset)
    (fun C hC C' hC' hne => (hμ.2 C hC C' hC' hne).1)
  have hdatum : ∀ C : Set S, ∃ Φ : unitInterval → S ≃ₜ S, C ∈ μ.support →
      Continuous (fun x : unitInterval × S => Φ x.1 x.2) ∧ Φ 0 = Homeomorph.refl S ∧
      (∀ s, ∀ x ∉ W C, Φ s x = x) ∧
      ∀ s s' : unitInterval, s ≠ s' → Φ s '' C ∩ Φ s' '' C ⊆ M := by
    intro C
    by_cases hC : C ∈ μ.support
    · obtain ⟨Φ, hΦ⟩ := (hμ.1 C hC).1.exists_isotopy_of hloop harc hslideLoop hslideArc
        (hμ.1 C hC).2 (hWo C hC) (hWC C hC) (hWM C hC)
      exact ⟨Φ, fun _ => hΦ⟩
    · exact ⟨fun _ => Homeomorph.refl S, fun h => absurd h hC⟩
  choose Φ hΦ using hdatum
  -- the times `1 / (i + 1)`
  have hσmem : ∀ i : ℕ, (1 : ℝ) / ((i : ℝ) + 1) ∈ unitInterval := fun i => by
    have hpos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    exact ⟨by positivity,
      by rw [div_le_one hpos]; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]⟩
  have hσinj : ∀ i i' : ℕ, (⟨1 / ((i : ℝ) + 1), hσmem i⟩ : unitInterval) =
      ⟨1 / ((i' : ℝ) + 1), hσmem i'⟩ → i = i' := by
    intro i i' e
    have e' : (1 : ℝ) / ((i : ℝ) + 1) = 1 / ((i' : ℝ) + 1) := congrArg Subtype.val e
    have hpos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hpos' : (0 : ℝ) < (i' : ℝ) + 1 := by positivity
    rw [div_eq_div_iff hpos.ne' hpos'.ne'] at e'
    exact_mod_cast (by linarith : (i : ℝ) = i')
  -- the image of a curve under its isotopy stays in its neighbourhood, up to marked points
  have hstay : ∀ D ∈ μ.support, ∀ (s : unitInterval) (z : S), z ∈ D → Φ D s z ∉ M →
      Φ D s z ∈ W D := by
    intro D hD s z hz hzM
    by_contra hnW
    have hfixed := (hΦ D hD).2.2.1 s _ hnW
    have hz' : Φ D s z = z := (Φ D s).injective hfixed
    rw [hz'] at hnW hzM
    exact hnW (hWC D hD ⟨hz, hzM⟩)
  refine ⟨fun C i => Φ C ⟨1 / ((i : ℝ) + 1), hσmem i⟩ '' C, ?_, ?_⟩
  · intro j
    obtain ⟨h, hc, h0, hfix, h1⟩ := exists_isotopy_of_pairwise_disjoint μ.support W hWd Φ
      (fun C hC => (hΦ C hC).1) (fun C hC => (hΦ C hC).2.1) (fun C hC => (hΦ C hC).2.2.1)
      fun C => ⟨1 / ((j C : ℝ) + 1), hσmem (j C)⟩
    have hfixM : ∀ t, ∀ x ∈ M, h t x = x := fun t x hx =>
      hfix t x fun C hC hxW => Set.disjoint_left.1 (hWM C hC) hxW hx
    refine ⟨h, hc, h0, hfixM, fun C hC => Set.image_congr fun x hx => ?_⟩
    by_cases hxM : x ∈ M
    · rw [hfixM 1 x hxM, (hΦ C hC).2.2.1 _ x fun hxW => Set.disjoint_left.1 (hWM C hC) hxW hxM]
    · exact h1 C hC x (hWC C hC ⟨hx, hxM⟩)
  · intro C hC C' hC' i i' hne
    by_cases hCC : C = C'
    · subst hCC
      exact (hΦ C hC).2.2.2 _ _ fun e =>
        hne.elim (fun h => h rfl) fun h => h (hσinj i i' e)
    · rintro x ⟨⟨y, hy, rfl⟩, ⟨y', hy', hxy⟩⟩
      by_contra hxM
      have h1 := hstay C hC _ y hy hxM
      have h2 := hstay C' hC' _ y' hy' (hxy ▸ hxM)
      rw [hxy] at h2
      exact Set.disjoint_left.1 (hWd C hC C' hC' hCC) h1 h2

end MarkedSurface
