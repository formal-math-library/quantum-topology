import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.GeneralPosition
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.MorseFilling

/-!
# The middle of an ordered Morse function in general position

An ordered Morse function can be changed away from its two dividing levels so that it has Morse
charts at all critical points. A gradient-like field can then be chosen so that the descending
circles of the middle points meet the lower level off a given closed set covered by curves.

## Main results

* `Canon.Bordism.IsRegularLevel.congr`, `Canon.Bordism.RestrictsTo.congr`;
* `Canon.Bordism.IsOrderedMorse.exists_morseChart`: Morse charts at all critical points;
* `Canon.Bordism.IsOrderedMorse.exists_field_descendsOff`: the field in general position.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

namespace Bordism

variable {M : ClosedOrientedManifold 3} {W : Bordism M (ClosedOrientedManifold.empty 3)}
  {N : ClosedOrientedManifold 3} {f f' : W.carrier → ℝ} {a b c : ℝ} {ι : N.carrier → W.carrier}

/-- A level stays regular when the function changes away from it. -/
theorem IsRegularLevel.congr (h : W.IsRegularLevel f c ι) (hlev : ∀ x, f' x = c ↔ f x = c)
    (hev : ∀ x, f x = c → f' =ᶠ[𝓝 x] f) : W.IsRegularLevel f' c ι where
  isInteriorPoint x hx := h.isInteriorPoint x ((hlev x).1 hx)
  regular x hx hc := by
    have he := hev x ((hlev x).1 hx)
    rw [IsCriticalPoint, he.mdifferentiableAt_iff, he.mfderiv_eq] at hc
    exact h.regular x ((hlev x).1 hx) hc
  contMDiff := h.contMDiff
  isEmbedding := h.isEmbedding
  range_eq := h.range_eq.trans (Set.ext fun x => (hlev x).symm)
  differential_injective := h.differential_injective
  oriented x e w he hpos hw hd := by
    refine h.oriented x e w he hpos hw ?_
    have hx : f w.proj = c := by rw [hw]; exact h.range_eq.le (mem_range_self x)
    simpa only [differential, (hev _ hx).mfderiv_eq] using hd

/-- A spin structure restricts to the same structure of a level when the function changes away
from it. -/
theorem RestrictsTo.congr {τ : ManifoldSpinStructure W.orientation 4}
    {s : ManifoldSpinStructure N.orientation 3} (h : W.RestrictsTo τ f ι s)
    (hev : ∀ x, f' =ᶠ[𝓝 (ι x)] f) : W.RestrictsTo τ f' ι s := fun γ δ h1 h2 => by
  refine h γ δ h1 fun z => ?_
  obtain ⟨x, -, hx, -⟩ := (δ z).2
  have hp : ((δ z).1 (Fin.last 3)).proj = ι ((γ z).1 0).proj := by
    rw [hx, ← hx (Fin.castSucc 0), h1 z 0]
    rfl
  simpa only [differential, (hp ▸ hev _ : f' =ᶠ[𝓝 ((δ z).1 (Fin.last 3)).proj] f).mfderiv_eq]
    using h2 z

/-- A function with the same critical values that agrees with an adapted one on a level has the
same sublevel there. -/
theorem lt_iff_and_eq_iff_of_eq (hf : IsAdaptedMorseFunction (collarModel 3) f ∅ W.inBoundary)
    (hf' : IsAdaptedMorseFunction (collarModel 3) f' ∅ W.inBoundary) (hc1 : c < 1)
    (hiff : ∀ x, IsCriticalPoint (collarModel 3) f' x → f' x = f x)
    (hlev : ∀ x, f x = c → f' x = c) :
    ∀ x, (f' x < c ↔ f x < c) ∧ (f' x = c ↔ f x = c) := by
  have hext : ∀ z, (collarModel 3).IsInteriorPoint z →
      IsLocalMin f' z ∨ IsLocalMax f' z → IsCriticalPoint (collarModel 3) f' z := by
    intro z hz hext
    obtain ⟨y, rfl⟩ := W.range_interiorIncl.ge hz
    refine (W.isCriticalPoint_interiorIncl_iff hf'.isMorse.1 y).1 ?_
    have hd : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (f' ∘ W.interiorIncl) y :=
      (W.isMorseFunction_comp_interiorIncl hf'.isMorse).1.mdifferentiableAt (by simp)
    refine (isCriticalPoint_iff_fderiv_eq_zero BoundarylessManifold.isInteriorPoint hd).2 ?_
    have hy : (extChartAt (𝓡 4) y).symm (extChartAt (𝓡 4) y y) = y := extChartAt_to_inv y
    have hc := (W.contMDiff_interiorIncl.continuous.continuousAt.comp
      (continuousAt_extChartAt_symm (I := 𝓡 4) y))
    rcases hext with h | h
    · exact IsLocalMin.fderiv_eq_zero (by
        simpa [IsLocalMin, IsMinFilter, Function.comp_def, hy] using
          hc.eventually (p := fun x => f' (W.interiorIncl y) ≤ f' x)
            (by simpa [hy, IsLocalMin, IsMinFilter] using h))
    · exact IsLocalMax.fderiv_eq_zero (by
        simpa [IsLocalMax, IsMaxFilter, Function.comp_def, hy] using
          hc.eventually (p := fun x => f' x ≤ f' (W.interiorIncl y))
            (by simpa [hy, IsLocalMax, IsMaxFilter] using h))
  have hcont := hf.isMorse.1.continuous
  have hcont' := hf'.isMorse.1.continuous
  -- below the level
  have hbelow : ∀ x, f x ≤ c → f' x ≤ c ∧ (f' x = c → f x = c) := fun x hx => by
    obtain ⟨z, hz, hmax⟩ := (isClosed_le hcont continuous_const).isCompact.exists_isMaxOn
      ⟨x, hx⟩ hcont'.continuousOn
    have key : ∀ z, f z < c → (∀ y, f y ≤ c → f' y ≤ f' z) → f' z < c := fun z hz hm => by
      have hzc := hext z (isInteriorPoint_of_lt_one hf (hz.trans hc1))
        (.inr (eventually_of_mem ((isOpen_lt hcont continuous_const).mem_nhds hz)
          fun y hy => hm y (le_of_lt (show f y < c from hy))))
      exact (hiff z hzc).trans_lt hz
    have hle : f' z ≤ c := by
      rcases lt_or_eq_of_le (show f z ≤ c from hz) with hlt | heq
      · exact (key z hlt fun y hy => hmax hy).le
      · exact (hlev z heq).le
    refine ⟨(hmax hx).trans hle, fun h => by_contra fun hn => ?_⟩
    exact (key x (lt_of_le_of_ne hx hn) fun y hy => h ▸ (hmax hy).trans hle).ne h
  -- above it
  have habove : ∀ x, c ≤ f x → c ≤ f' x ∧ (f' x = c → f x = c) := fun x hx => by
    obtain ⟨z, hz, hmin⟩ := (isClosed_le continuous_const hcont).isCompact.exists_isMinOn
      ⟨x, hx⟩ hcont'.continuousOn
    have key : ∀ z, c < f z → (∀ y, c ≤ f y → f' z ≤ f' y) → c < f' z := fun z hz hm => by
      by_cases h1 : z ∈ W.inBoundary
      · rwa [show f' z = 1 from hf'.preimage_one.ge h1]
      have hzi : (collarModel 3).IsInteriorPoint z := by
        rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
        intro h
        rcases hf.boundary_eq.le h with h | h
        · exact h
        · exact h1 h
      have hzc := hext z hzi (.inl (eventually_of_mem
        ((isOpen_lt continuous_const hcont).mem_nhds hz)
          fun y hy => hm y (le_of_lt (show c < f y from hy))))
      exact hz.trans_eq (hiff z hzc).symm
    have hle : c ≤ f' z := by
      rcases lt_or_eq_of_le (show c ≤ f z from hz) with hlt | heq
      · exact (key z hlt fun y hy => hmin hy).le
      · exact (hlev z heq.symm).ge
    refine ⟨hle.trans (hmin hx), fun h => by_contra fun hn => ?_⟩
    exact (key x (lt_of_le_of_ne hx (Ne.symm hn)) fun y hy => h ▸ hle.trans (hmin hy)).ne' h
  intro x
  have hce := hlev x
  rcases lt_trichotomy (f x) c with h | h | h
  · obtain ⟨h1, h2⟩ := hbelow x h.le
    exact ⟨iff_of_true (lt_of_le_of_ne h1 fun e => h.ne (h2 e)) h,
      iff_of_false (fun e => h.ne (h2 e)) h.ne⟩
  · exact ⟨iff_of_false (hce h).not_lt h.not_lt, iff_of_true (hce h) h⟩
  · obtain ⟨h1, h2⟩ := habove x h.le
    exact ⟨iff_of_false h1.not_gt h.not_gt, iff_of_false (fun e => h.ne' (h2 e)) h.ne'⟩

/-- An ordered Morse function can be changed away from its dividing levels to one with Morse
charts at every critical point, with the same levels there. -/
theorem IsOrderedMorse.exists_morseChart (hf : W.IsOrderedMorse f a b) :
    ∃ f', W.IsOrderedMorse f' a b ∧ (∀ x, f' x = a ↔ f x = a) ∧ (∀ x, f' x = b ↔ f x = b) ∧
      (∀ x, f x = a ∨ f x = b → f' =ᶠ[𝓝 x] f) ∧
      ∀ p, IsCriticalPoint (𝓡 4) (f' ∘ W.interiorIncl) p →
        ∃ i χ, IsMorseChart (n := 4) (f' ∘ W.interiorIncl) p i χ := by
  obtain ⟨δ, hδ, hδ0⟩ : ∃ δ : ℝ, (∀ x ∈ {x | IsCriticalPoint (collarModel 3) f x},
      δ < |f x - a| ∧ δ < |f x - b|) ∧ δ ∈ Ioi 0 :=
    (((hf.isAdapted.finite_criticalPoints.eventually_all (l := 𝓝[>] (0 : ℝ))).2 fun x hx =>
      eventually_nhdsWithin_of_eventually_nhds ((eventually_lt_nhds
        (abs_pos.2 (sub_ne_zero.2 (hf.ne_value x hx).1))).and (eventually_lt_nhds
        (abs_pos.2 (sub_ne_zero.2 (hf.ne_value x hx).2))))).and self_mem_nhdsWithin).exists
  have hcont := hf.isAdapted.isMorse.1.continuous
  set C := {x | |f x - a| ≤ δ ∨ |f x - b| ≤ δ}
  have hC : IsClosed C :=
    (isClosed_le ((hcont.sub continuous_const).abs) continuous_const).union
      (isClosed_le ((hcont.sub continuous_const).abs) continuous_const)
  obtain ⟨f', hf', heq, hiff, hval, hchart⟩ := W.exists_morseChart_modification hf.isAdapted hC
    fun x hx h => h.elim (hδ x hx).1.not_ge (hδ x hx).2.not_ge
  have hord := hf.of_eq hf' hiff hval
  have hev : ∀ x, f x = a ∨ f x = b → f' =ᶠ[𝓝 x] f := fun x hx => by
    have hO : IsOpen {y | |f y - a| < δ ∨ |f y - b| < δ} :=
      (isOpen_lt ((hcont.sub continuous_const).abs) continuous_const).union
        (isOpen_lt ((hcont.sub continuous_const).abs) continuous_const)
    refine eventually_of_mem (hO.mem_nhds ?_) fun y hy => heq (hy.imp le_of_lt le_of_lt)
    rcases hx with h | h
    · exact .inl (by simpa [h] using hδ0)
    · exact .inr (by simpa [h] using hδ0)
  refine ⟨f', hord, fun x => ?_, fun x => ?_, hev, hchart⟩
  · exact (lt_iff_and_eq_iff_of_eq hf.isAdapted hf' (hf.lt.trans hf.lt_one)
      (fun y hy => (hval y ((hiff y).1 hy)).1)
      (fun y hy => (hev y (.inl hy)).eq_of_nhds.trans hy) x).2
  · exact (lt_iff_and_eq_iff_of_eq hf.isAdapted hf' hf.lt_one
      (fun y hy => (hval y ((hiff y).1 hy)).1)
      (fun y hy => (hev y (.inr hy)).eq_of_nhds.trans hy) x).2

/-- A gradient-like field in general position: the orbits into the middle points pass the lower
level outside a given closed set covered by curves. -/
theorem IsOrderedMorse.exists_field_descendsOff (hf : W.IsOrderedMorse f a b)
    (hι : W.IsRegularLevel f a ι)
    (hchart : ∀ p, IsCriticalPoint (𝓡 4) (f ∘ W.interiorIncl) p →
      ∃ i χ, IsMorseChart (n := 4) (f ∘ W.interiorIncl) p i χ)
    {Z : Set N.carrier} (hZ : IsClosed Z) (hZc : CoveredByCurves (𝓡 3) Z) :
    ∃ V φ, IsGradientLike (n := 4) (f ∘ W.interiorIncl) V ∧ IsFlowOf φ V ∧
      ∀ p x, IsCriticalPoint (𝓡 4) (f ∘ W.interiorIncl) p → f (W.interiorIncl p) ∈ Ioo a b →
        x ≠ p → Tendsto (fun t => φ t x) atTop (𝓝 p) →
        ∃ t z, z ∉ Z ∧ W.interiorIncl (φ t x) = ι z := by
  obtain ⟨V, φ, hV, -⟩ := W.exists_isGradientLike_interior hf.isAdapted hchart
  have hfs := hf.isAdapted.isMorse
  have ha1 := hf.lt.trans hf.lt_one
  have hlift : ∀ z, ∃ y, W.interiorIncl y = ι z := fun z =>
    W.range_interiorIncl.ge (hι.isInteriorPoint _ (hι.range_eq.le (mem_range_self z)))
  choose ι₀ hι₀ using hlift
  have hcomp : W.interiorIncl ∘ ι₀ = ι := funext hι₀
  have hι₀c : Continuous ι₀ :=
    W.isOpenEmbedding_interiorIncl.isEmbedding.isInducing.continuous_iff.2
    (hcomp ▸ hι.contMDiff.continuous)
  have hι₀s : ContMDiff (𝓡 3) (𝓡 4) ∞ ι₀ := fun z =>
    (W.isLocalDiffeomorph_interiorIncl _).contMDiffAt_of_comp_o hι₀c.continuousAt
      (hcomp ▸ hι.contMDiff z)
  have hZX : W.interiorIncl ⁻¹' (ι '' Z) = ι₀ '' (Z ∩ univ) := by
    rw [inter_univ]
    refine Set.ext fun y => ⟨fun ⟨z, hz, he⟩ => ⟨z, hz, ?_⟩, ?_⟩
    · exact W.isOpenEmbedding_interiorIncl.injective ((hι₀ z).trans he)
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, (hι₀ z).symm⟩
  obtain ⟨V', φ', hV', hφ', hdesc, -⟩ := exists_isGradientLike_descendsOff
    (W.isMorseFunction_comp_interiorIncl hfs) (top := 1) (b := b)
    (fun x => (hf.isAdapted.mem_Icc _).2.lt_of_ne fun h => by
      have hb : W.interiorIncl x ∈ (collarModel 3).boundary W.carrier := by
        rw [hf.isAdapted.boundary_eq, empty_union, ← hf.isAdapted.preimage_one]; exact h
      exact ((collarModel 3).disjoint_interior_boundary).le_bot
        ⟨W.isInteriorPoint_interiorIncl x, hb⟩)
    (fun c hc => isCompact_interior_sublevel hf.isAdapted hc)
    (finite_criticalPoints_interior hf.isAdapted)
    (fun x hx y hy h => W.isOpenEmbedding_interiorIncl.injective
      (hf.isAdapted.injOn_criticalPoints ((W.isCriticalPoint_interiorIncl_iff hfs.1 x).1 hx)
        ((W.isCriticalPoint_interiorIncl_iff hfs.1 y).1 hy) h))
    (fun x hx => (hf.ne_value _ ((W.isCriticalPoint_interiorIncl_iff hfs.1 x).1 hx)).1)
    (fun x hx hI => by
      obtain ⟨i, χ, h₁, h₂, h₃, h₄⟩ := hchart x hx
      have hχ : IsMorseChart (n := 4) (f ∘ W.interiorIncl) x (min i 4) χ :=
        ⟨h₁, h₂, h₃, fun y hy => by rw [h₄ y hy]; simp only [morseSign_min]⟩
      have h2 := hf.index_middle _ ((W.isCriticalPoint_interiorIncl_iff hfs.1 x).1 hx) hI
      rw [W.hessianIndex_interiorIncl hfs (min_le_right _ _) hχ] at h2
      exact ⟨le_of_eq_of_le h2.symm (min_le_right _ _), χ, h2 ▸ hχ⟩)
    (Z := W.interiorIncl ⁻¹' (ι '' Z))
    ((hZ.isCompact.image hι.contMDiff.continuous).isClosed.preimage
      W.contMDiff_interiorIncl.continuous)
    (hZX ▸ hZc.image isOpen_univ hι₀s.contMDiffOn) hV
  refine ⟨V', φ', hV', hφ', fun p x hp hpI hxp hx => ?_⟩
  obtain ⟨t, hta, htZ⟩ := hdesc p hp hpI x hxp hx
  obtain ⟨z, hz⟩ := hι.range_eq.ge (show W.interiorIncl (φ' t x) ∈ f ⁻¹' {a} from hta)
  exact ⟨t, z, fun h => htZ ⟨z, h, hz⟩, hz.symm⟩

end Bordism

end Canon

end
