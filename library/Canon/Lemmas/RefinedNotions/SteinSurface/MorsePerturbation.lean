/-
Strictly plurisubharmonic Morse functions.
-/
import Canon.Lemmas.BordismPresentation.Generation.MorseGeneric
import Canon.Lemmas.RefinedNotions.SteinSurface.LeviForm

/-!
# Strictly plurisubharmonic Morse functions

A compact Stein domain, given by a strictly plurisubharmonic function, has a strictly
plurisubharmonic defining function with non-degenerate critical points.

## Main results

* `RefinedNotions.exists_forall_nondegenerate_of_stable`: Morse perturbations that keep a property
  which survives small changes.
* `RefinedNotions.exists_isStrictlyPlurisubharmonicAt_morse`: the Morse function of a Stein domain.
-/

open Function Manifold3 Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace RefinedNotions

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- **Morse perturbations with a stable property.**  Let `P` be a property of functions that is
kept when a small linear form of a smooth map that vanishes outside `O` is added.  A smooth function
with this property can be changed into one that has no degenerate critical point in a compact part
of `O`, nor in a given compact set in which it had none. -/
theorem exists_forall_nondegenerate_of_stable {P : (M → ℝ) → Prop} {O : Set M} (hO : IsOpen O)
    (hP : ∀ g, ContMDiff I 𝓘(ℝ, ℝ) ∞ g → P g → ∀ Λ : M → E, ContMDiff I 𝓘(ℝ, E) ∞ Λ →
      (∀ x ∉ O, Λ x = 0) → ∀ᶠ a : E →L[ℝ] ℝ in 𝓝 0, P fun x => g x + a (Λ x))
    {C : Set M} (hC : IsCompact C) (hCO : C ⊆ O) {Z : Set M} (hZ : IsCompact Z) {g : M → ℝ}
    (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g) (hgP : P g)
    (hgood : ∀ x ∈ Z, Manifold.IsCriticalPoint I g x →
      Manifold.IsNondegenerateCriticalPointB I g x) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ P f ∧ ∀ x ∈ Z ∪ C, Manifold.IsCriticalPoint I f x →
      Manifold.IsNondegenerateCriticalPointB I f x := by
  suffices ∃ f : M → ℝ, ∃ Y, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ P f ∧ IsCompact Y ∧ Z ∪ C ⊆ Y ∧
      ∀ x ∈ Y, Manifold.IsCriticalPoint I f x → Manifold.IsNondegenerateCriticalPointB I f x from
    let ⟨f, _, hf, hfP, _, h1, h2⟩ := this
    ⟨f, hf, hfP, fun x hx => h2 x (h1 hx)⟩
  refine hC.induction_on (p := fun C => ∀ (Z : Set M) (g : M → ℝ), IsCompact Z →
    ContMDiff I 𝓘(ℝ, ℝ) ∞ g → P g → (∀ x ∈ Z, Manifold.IsCriticalPoint I g x →
      Manifold.IsNondegenerateCriticalPointB I g x) → ∃ (f : M → ℝ) (Y : Set M),
        ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ P f ∧ IsCompact Y ∧ Z ∪ C ⊆ Y ∧ ∀ x ∈ Y,
          Manifold.IsCriticalPoint I f x → Manifold.IsNondegenerateCriticalPointB I f x)
    ?_ ?_ ?_ ?_ Z g hZ hg hgP hgood
  · exact fun Z g hZ hg hgP h => ⟨g, Z, hg, hgP, hZ, by simp, h⟩
  · intro s t hst ht Z g hZ hg hgP h
    obtain ⟨f, Y, h1, h2, h3, h4, h5⟩ := ht Z g hZ hg hgP h
    exact ⟨f, Y, h1, h2, h3, (union_subset_union_right Z hst).trans h4, h5⟩
  · intro s t hs ht Z g hZ hg hgP h
    obtain ⟨f, Y, h1, h2, h3, h4, h5⟩ := hs Z g hZ hg hgP h
    obtain ⟨f', Y', h1', h2', h3', h4', h5'⟩ := ht Y f h3 h1 h2 h5
    refine ⟨f', Y', h1', h2', h3', ?_, h5'⟩
    rw [← union_assoc]
    exact (union_subset_union_left t h4).trans h4'
  · intro x hx
    have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
    obtain ⟨φ, -, hφ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1
      (hO.mem_nhds (hCO hx))
    have hΛ : ContMDiff I 𝓘(ℝ, E) ∞ fun y => φ y • extChartAt I x y :=
      φ.contMDiff_smul contMDiffOn_extChartAt
    have hΛO (y) (hy : y ∉ O) : φ y • extChartAt I x y = 0 := by
      rw [image_eq_zero_of_notMem_tsupport fun h => hy (hφ h), zero_smul]
    -- the points near which the map is the chart
    let W : Set M := interior {y | φ y = 1} ∩ (extChartAt I x).source
    obtain ⟨K, hKx, hKW, hK⟩ := local_compact_nhds (x := x) (n := W)
      (((isOpen_interior.inter (isOpen_extChartAt_source x)).mem_nhds
        ⟨mem_interior_iff_mem_nhds.2 φ.eventuallyEq_one, mem_extChartAt_source x⟩))
    refine ⟨K, mem_nhdsWithin_of_mem_nhds hKx, fun Z g hZ hg hgP h => ?_⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hP g hg hgP _ hΛ hΛO)
    let U : Set E := (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' interior {y | φ y = 1}
    have hΛU (y) (hy : y ∈ U) :
        φ ((extChartAt I x).symm y) • extChartAt I x ((extChartAt I x).symm y) = y := by
      have h1 : (extChartAt I x).symm y ∈ {y | φ y = 1} := interior_subset hy.2
      rw [show φ _ = 1 from h1, one_smul, (extChartAt I x).right_inv hy.1]
    obtain ⟨a, ha, hgood⟩ := BordismPresentation.exists_norm_lt_forall_nondegenerate hg hΛ hZ
      (fun _ _ => BoundarylessManifold.isInteriorPoint) h x
      ((continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x)
        isOpen_interior) inter_subset_left hΛU hδ
    refine ⟨_, Z ∪ K, hg.add (a.contMDiff.comp hΛ), hball (mem_ball_zero_iff.2 ha), hZ.union hK,
      subset_rfl, fun y hy => hgood y (hy.imp_right fun hy => ?_)⟩
    refine ⟨extChartAt I x y, ⟨(extChartAt I x).map_source (hKW hy).2, ?_⟩,
      (extChartAt I x).left_inv (hKW hy).2⟩
    rw [mem_preimage, (extChartAt I x).left_inv (hKW hy).2]
    exact (hKW hy).1

end Generic

/-- Positivity of the form `B v v + B (i v) (i v)` is an open condition on the bilinear form `B`. -/
theorem isOpen_setOf_levi_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] : IsOpen {B : E →L[ℝ] E →L[ℝ] ℝ |
      ∀ v, v ≠ 0 → 0 < B v v + B (Complex.I • v) (Complex.I • v)} := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  refine isOpen_iff_eventually.2 fun B hB => ?_
  have h1 : ∀ᶠ B' in 𝓝 B, ∀ v ∈ sphere (0 : E) 1,
      0 < B' v v + B' (Complex.I • v) (Complex.I • v) := by
    refine (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually fun v hv => ?_
    have h : Continuous fun p : (E →L[ℝ] E →L[ℝ] ℝ) × E =>
        p.1 p.2 p.2 + p.1 (Complex.I • p.2) (Complex.I • p.2) := by fun_prop
    exact (isOpen_lt continuous_const h).mem_nhds
      (hB v (ne_zero_of_mem_unit_sphere ⟨v, hv⟩))
  filter_upwards [h1] with B' h v hv
  have h2 := h (‖v‖⁻¹ • v) (by simp [norm_smul, hv])
  rw [smul_comm Complex.I] at h2
  simp only [map_smul, smul_apply, smul_eq_mul, ← mul_add] at h2
  have h3 : 0 < ‖v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hv)
  exact pos_of_mul_pos_right (pos_of_mul_pos_right h2 h3.le) h3.le

variable {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V] [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V]

/-- Small changes along a smooth map keep a function strictly plurisubharmonic on a compact set. -/
theorem eventually_isStrictlyPlurisubharmonicAt {K : Set V} (hK : IsCompact K) {g : V → ℝ}
    (hg : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ g)
    (hgK : ∀ x ∈ K, IsSteinFillable.IsStrictlyPlurisubharmonicAt g x) {Λ : V → ℂ × ℂ}
    (hΛ : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ Λ) : ∀ᶠ a : ℂ × ℂ →L[ℝ] ℝ in 𝓝 0, ∀ x ∈ K,
      IsSteinFillable.IsStrictlyPlurisubharmonicAt (fun x => g x + a (Λ x)) x := by
  refine hK.eventually_forall_of_forall_eventually fun x hx => ?_
  set e := chartAt (ℂ × ℂ) x
  have he : e ∈ atlas (ℂ × ℂ) V := chart_mem_atlas _ x
  have hxe : x ∈ e.source := mem_chart_source _ x
  have hs : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ e.symm e.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)
  have hG : ContDiffOn ℝ 2 (fun q : (ℂ × ℂ →L[ℝ] ℝ) × (ℂ × ℂ) =>
      (g ∘ e.symm) q.2 + q.1 ((Λ ∘ e.symm) q.2)) (univ ×ˢ e.target) := by
    have h1 := (contMDiffOn_iff_contDiffOn.1 (hg.comp_contMDiffOn hs)).comp contDiffOn_snd
      fun q (hq : q ∈ (univ : Set (ℂ × ℂ →L[ℝ] ℝ)) ×ˢ e.target) => hq.2
    have h2 := (contMDiffOn_iff_contDiffOn.1 (hΛ.comp_contMDiffOn hs)).comp contDiffOn_snd
      fun q (hq : q ∈ (univ : Set (ℂ × ℂ →L[ℝ] ℝ)) ×ˢ e.target) => hq.2
    exact (h1.add (contDiffOn_fst.clm_apply h2)).of_le (by norm_cast)
  have h1 := (Manifold.continuousOn_fderiv_snd e.open_target hG).2.continuousAt (x := (0, e x))
    ((isOpen_univ.prod e.open_target).mem_nhds ⟨mem_univ _, e.map_source hxe⟩)
  have h2 : ContinuousAt (fun q : (ℂ × ℂ →L[ℝ] ℝ) × V => (q.1, e q.2)) (0, x) :=
    continuousAt_fst.prodMk ((e.continuousAt hxe).comp continuousAt_snd)
  have h3 := (h1.comp_of_eq h2 rfl).eventually_mem (isOpen_setOf_levi_pos.mem_nhds ?_)
  · filter_upwards [h3, continuousAt_snd.eventually (e.open_source.mem_nhds hxe)] with q hq hqe
    exact (isStrictlyPlurisubharmonicAt_iff (hg.add (q.1.contMDiff.comp hΛ)) he hqe).2 hq
  · simp only [comp_apply, zero_apply, add_zero]
    exact hgK x hx

/-- **The Morse function of a Stein domain.**  The domain of a strictly plurisubharmonic function at
a regular value is that of a strictly plurisubharmonic function with non-degenerate critical points,
which is not negative and has the value one on the boundary, where the differentials are
proportional. -/
theorem exists_isStrictlyPlurisubharmonicAt_morse [T2Space V] {ρ : V → ℝ} {c : ℝ}
    (h : IsSteinFillable.IsSteinDomain ρ c) :
    ∃ f : V → ℝ, ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ x, f x ≤ 1 ↔ ρ x ≤ c) ∧ (∀ x, 0 ≤ f x) ∧
      (∀ x, f x ≤ 1 → IsSteinFillable.IsStrictlyPlurisubharmonicAt f x) ∧
      (∀ x, f x ≤ 1 → Manifold.IsCriticalPoint 𝓘(ℝ, ℂ × ℂ) f x →
        Manifold.IsNondegenerateCriticalPointB 𝓘(ℝ, ℂ × ℂ) f x) ∧
      (∀ x, f x = 1 ↔ ρ x = c) ∧ ∃ k : ℝ, 0 < k ∧ ∀ x, ρ x = c → ∀ v : ℂ × ℂ,
        (show ℝ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) f x v) =
          k * (show ℝ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ρ x v) := by
  obtain ⟨hρ, hK, hpsh, hreg⟩ := h
  have := Manifold.locallyCompact_of_finiteDimensional (M := V) 𝓘(ℝ, ℂ × ℂ)
  -- the function on the scale of the conclusion
  obtain ⟨m, hmc, hm⟩ : ∃ m < c, ∀ x, m < ρ x := by
    obtain ⟨m, hm⟩ := (hK.image hρ.continuous).bddBelow
    refine ⟨min m c - 1, by linarith [min_le_right m c], fun x => ?_⟩
    rcases le_or_gt (ρ x) c with hx | hx
    · linarith [min_le_left m c, hm (mem_image_of_mem ρ hx)]
    · linarith [min_le_right m c]
  have hk : 0 < (c - m)⁻¹ := inv_pos.2 (sub_pos.2 hmc)
  obtain ⟨r, hr⟩ : ∃ r : V → ℝ, r = fun x => (c - m)⁻¹ * (ρ x - m) := ⟨_, rfl⟩
  have hr0 : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ r := by
    have h1 : ContDiff ℝ ∞ fun t : ℝ => (c - m)⁻¹ * (t - m) := by fun_prop
    exact hr ▸ h1.contMDiff.comp hρ
  have hrc (x) : r x ≤ 1 ↔ ρ x ≤ c := by
    rw [hr, inv_mul_le_one₀ (sub_pos.2 hmc), sub_le_sub_iff_right]
  have hrc' (x) : r x = 1 ↔ ρ x = c := by
    rw [hr, inv_mul_eq_one₀ (sub_pos.2 hmc).ne', sub_left_inj, eq_comm]
  have hrm (x) : 0 < r x := hr ▸ mul_pos hk (sub_pos.2 (hm x))
  have hr1 (x) : fderiv ℝ (r ∘ (chartAt (ℂ × ℂ) x).symm) =
      (c - m)⁻¹ • fderiv ℝ (ρ ∘ (chartAt (ℂ × ℂ) x).symm) := by
    have h1 : r ∘ (chartAt (ℂ × ℂ) x).symm =
        (c - m)⁻¹ • fun z => (ρ ∘ (chartAt (ℂ × ℂ) x).symm) z - m := hr ▸ rfl
    rw [h1]
    funext z
    rw [fderiv_const_smul_field, Pi.smul_apply, Pi.smul_apply, fderiv_sub_const]
  have hrd (x) : mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) r x =
      (c - m)⁻¹ • (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ρ x : ℂ × ℂ →L[ℝ] ℝ) := by
    rw [mfderiv_eq_fderiv_chartAt (hr0.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv_chartAt (hρ.mdifferentiableAt (by simp)), hr1]
    rfl
  have hrp (x) (hx : r x ≤ 1) : IsSteinFillable.IsStrictlyPlurisubharmonicAt r x := fun v hv => by
    have h1 := mul_pos hk (hpsh x ((hrc x).1 hx) v hv)
    have h2 := fderiv_const_smul_field (𝕜 := ℝ) (R := ℝ) (c - m)⁻¹
      (f := fderiv ℝ (ρ ∘ (chartAt (ℂ × ℂ) x).symm))
    rw [hr1, h2]
    rwa [mul_add] at h1
  have hrK : IsCompact {x | r x ≤ 1} := by simpa only [hrc] using hK
  -- the critical points in the domain and two neighbourhoods of them inside it
  have hlt : IsOpen {x | r x < 1} := isOpen_lt hr0.continuous continuous_const
  have hC : IsCompact ({x | r x ≤ 1} ∩ {x | Manifold.IsCriticalPoint 𝓘(ℝ, ℂ × ℂ) r x}) :=
    hrK.inter_right (Manifold.isClosed_setOf_isCriticalPoint (hr0.of_le (by simp)))
  obtain ⟨A, hA, hCA, hAc, hAK⟩ := exists_open_between_and_isCompact_closure hC hlt fun x hx =>
    lt_of_le_of_ne hx.1 fun h1 => hreg x ((hrc' x).1 h1) <| by
      have h2 := hx.2.2
      rw [hrd] at h2
      exact (smul_eq_zero_iff_right hk.ne').1 h2
  obtain ⟨B, hB, hAB, hBc, hBK⟩ := exists_open_between_and_isCompact_closure hAK hlt hAc
  -- the perturbation
  obtain ⟨f, hf, ⟨hf1, hf2, hf3⟩, hgood⟩ := exists_forall_nondegenerate_of_stable (E := ℂ × ℂ)
    (I := 𝓘(ℝ, ℂ × ℂ)) (P := fun f : V → ℝ => (∀ x ∉ B, f x = r x) ∧
      (∀ x ∈ closure B, f x ∈ Ioo 0 1) ∧
      ∀ x ∈ {x | r x ≤ 1}, IsSteinFillable.IsStrictlyPlurisubharmonicAt f x) hB
    (fun g hg ⟨h1, h2, h3⟩ Λ hΛ hΛB => by
      have h4 := hBK.eventually_forall_of_forall_eventually (x₀ := (0 : ℂ × ℂ →L[ℝ] ℝ))
        (P := fun a x => g x + a (Λ x) ∈ Ioo 0 1) fun x hx => by
          have h5 : Continuous fun q : (ℂ × ℂ →L[ℝ] ℝ) × V => g q.2 + q.1 (Λ q.2) :=
            (hg.continuous.comp continuous_snd).add
              (continuous_fst.clm_apply (hΛ.continuous.comp continuous_snd))
          exact h5.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds (by simpa using h2 x hx))
      filter_upwards [h4, eventually_isStrictlyPlurisubharmonicAt hrK hg h3 hΛ] with a ha ha'
      exact ⟨fun x hx => by rw [hΛB x hx, map_zero, add_zero, h1 x hx], ha, ha'⟩)
    hAK hAB (hrK.diff hA) hr0 ⟨fun _ _ => rfl, fun x hx => ⟨hrm x, hBc hx⟩, hrp⟩
    fun x hx hx' => absurd (hCA ⟨hx.1, hx'⟩) hx.2
  have hfc (x) : (f x ≤ 1 ↔ r x ≤ 1) ∧ (f x = 1 ↔ r x = 1) ∧ 0 ≤ f x := by
    by_cases hx : x ∈ B
    · have h1 := hf2 x (subset_closure hx)
      have h2 : r x < 1 := hBc (subset_closure hx)
      exact ⟨iff_of_true h1.2.le h2.le, iff_of_false h1.2.ne h2.ne, h1.1.le⟩
    · rw [hf1 x hx]
      exact ⟨Iff.rfl, Iff.rfl, (hrm x).le⟩
  refine ⟨f, hf, fun x => (hfc x).1.trans (hrc x), fun x => (hfc x).2.2,
    fun x hx => hf3 x ((hfc x).1.1 hx), fun x hx => hgood x ?_,
    fun x => (hfc x).2.1.trans (hrc' x), (c - m)⁻¹, hk, fun x hx v => ?_⟩
  · by_cases hxA : x ∈ A
    exacts [.inr (subset_closure hxA), .inl ⟨(hfc x).1.1 hx, hxA⟩]
  · have h1 : f =ᶠ[𝓝 x] r := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds fun h : x ∈ closure B =>
        (hBc h).ne ((hrc' x).2 hx)] with y hy
      exact hf1 y fun h => hy (subset_closure h)
    rw [h1.mfderiv_eq, hrd]
    rfl

end RefinedNotions
