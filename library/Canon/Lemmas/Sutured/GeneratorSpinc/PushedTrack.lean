/-
The Spin^c structures of the generators of the diagrams of pushed fields.
-/
import Canon.Lemmas.Sutured.GeneratorSpinc.SameHeight
import Canon.Lemmas.Sutured.Moves.IsotopedDiagram

/-!
# Diagrams of pushed fields and their generators

Fix for a balanced diagram a height flow and a slab about the surface without zeros.  An isotopy
of the surface, applied to the upper circles, is carried out by a field pushed in the slab, so
that the upward half of a trajectory of the new diagram is read from the moment by moment places
of an old starting point.  So two pushed diagrams give the same `Spin^c` structure to generators
whose crossings are the same points and have had the same tracks.  In particular a point that did
not move keeps its structure, whatever the isotopy does elsewhere.

## Main definitions

* `Sutured.BalancedDiagram.SlabFlow D`: a height flow with a slab.
* `Sutured.BalancedDiagram.SlabFlow.IsPushed F φ E`: `E` is the diagram of the field pushed along
  the family `φ` of maps of the surface.

## Main results

* `Sutured.BalancedDiagram.nonempty_slabFlow`.
* `Sutured.BalancedDiagram.SlabFlow.exists_isPushed_pushedDiagram`,
  `Sutured.BalancedDiagram.SlabFlow.exists_isPushed`: the diagram of an isotopy.
* `Sutured.BalancedDiagram.SlabFlow.isPushed_id`: the diagram itself is pushed along the identity.
* `Sutured.BalancedDiagram.SlabFlow.IsPushed.isGeneratorSpinc`: the same tracks give the same
  structure.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured.BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- A height flow of a diagram that follows its field up to the height `top`, with a slab of
half-width `width` about the surface below which no zero lies. -/
structure SlabFlow (D : BalancedDiagram γ) where
  /-- The field slowed down near the extreme levels. -/
  vel : ∀ q : M, TangentSpace (𝓡∂ 3) q
  /-- Its flow. -/
  flow : ℝ → M → M
  /-- The height up to which the flow follows the field. -/
  top : ℝ
  /-- The half-width of the slab. -/
  width : ℝ
  width_pos : 0 < width
  width_lt_top : width < top
  top_lt_one : top < 1
  isHeightFlow : IsHeightFlow vel D.height flow
  vel_eq : ∀ q, |D.height q| ≤ top → vel q = D.field q
  width_lt : ∀ q, D.field q = 0 → width < |D.height q|
  abs_lt_top : ∀ q, D.field q = 0 → |D.height q| < top

variable (D : BalancedDiagram γ)

/-- Every diagram has a height flow with a slab. -/
theorem nonempty_slabFlow : Nonempty D.SlabFlow := by
  obtain ⟨-, -, -, hzero, hlz, huz, -, -, -⟩ := id D.isGradientLike
  have hlt : ∀ q, D.field q = 0 → |D.height q| < 1 := fun q hq =>
    D.isGradientLike.abs_lt_one_of_zero hq
  have hZ : {q | D.field q = 0}.Finite :=
    ((finite_range D.lowerZero).union (finite_range D.upperZero)).subset
      fun q hq => (hzero q).1 hq
  have hne0 : ∀ q, D.field q = 0 → 0 < |D.height q| := fun q h0 => by
    rcases (hzero q).1 h0 with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact abs_pos.2 (hlz i).2.ne
    · exact abs_pos.2 (huz j).2.ne'
  obtain ⟨ε, ⟨hε1, hεz⟩, hε⟩ : ∃ ε : ℝ, (ε < 1 ∧ ∀ q, D.field q = 0 → ε < |D.height q|) ∧ 0 < ε :=
    ((((eventually_lt_nhds one_pos).and (hZ.eventually_all.2 fun q hq =>
      eventually_lt_nhds (hne0 q hq))).filter_mono nhdsWithin_le_nhds).and
        self_mem_nhdsWithin : ∀ᶠ x in 𝓝[>] (0 : ℝ), _).exists
  obtain ⟨s, ⟨hεs, hsz⟩, hs1⟩ : ∃ s : ℝ, (ε < s ∧ ∀ q, D.field q = 0 → |D.height q| < s) ∧ s < 1 :=
    ((((eventually_gt_nhds hε1).and (hZ.eventually_all.2 fun q hq =>
      eventually_gt_nhds (hlt q hq))).filter_mono nhdsWithin_le_nhds).and
        self_mem_nhdsWithin : ∀ᶠ x in 𝓝[<] (1 : ℝ), _).exists
  obtain ⟨v, Θ, h, hvw, -⟩ :=
    D.isGradientLike.exists_heightFlow D.tori_eq_empty (hε.trans hεs).le hs1 hlt
  exact ⟨⟨v, Θ, s, ε, hε, hεs, hs1, h, hvw, hεz, hsz⟩⟩

variable {D}

namespace SlabFlow

variable (F : D.SlabFlow) {φ φ' : ℝ → D.Surface → D.Surface}

/-- The diagram `E` has the height and the zeros of `D`, the field of `D` below the surface, and
the upward half of each of its trajectories from the surface to a zero of index two consists of
the slab track along `φ` of a point whose upward half for `D` goes to the same zero. -/
structure IsPushed (φ : ℝ → D.Surface → D.Surface) (E : BalancedDiagram γ) : Prop where
  size_eq : E.size = D.size
  height_eq : E.height = D.height
  field_eq_zero_iff : ∀ q, E.field q = 0 ↔ D.field q = 0
  field_eq : ∀ q, D.height q ≤ 0 → E.field q = D.field q
  track : ∀ j (c : ℝ → M), IsMIntegralCurve c E.field → c 0 ∈ range D.inclusion →
    Tendsto c atTop (𝓝 (D.upperZero j)) →
    ∃ z, c 0 = D.inclusion (φ 1 z) ∧
      Tendsto (fun t => F.flow t (D.inclusion z)) atTop (𝓝 (D.upperZero j)) ∧
      ∀ t, 0 ≤ t → c t = slabTrack D.height F.flow D.inclusion φ F.width (D.height (c t)) z

/-- **The field of an isotopy.**  An isotopy of compact support whose moved upper circles cross
the lower ones transversally has a pushed field, whose diagram has the surface, the lower circles
and the moved upper circles. -/
theorem exists_isPushed_pushedDiagram {L : Set D.Surface} (hL : IsCompact L)
    (Φ : FloerAnalysis.Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ)
    (hcr : HeegaardFloer.CurveFamily.Crosses D.lower (fun j => Φ.map 1 ∘ D.upper j)) :
    ∃ (w' : ∀ q : M, TangentSpace (𝓡∂ 3) q)
      (hgl : IsGradientLike γ w' D.height D.lowerZero D.upperZero)
      (hlow : ∀ q, D.height q ≤ 0 → w' q = D.field q)
      (hA : ∀ i, ascendingTrace w' D.height (D.lowerZero i) =
        ascendingTrace D.field D.height (D.lowerZero i))
      (hB : ∀ j, ascendingTrace (fun q => -w' q) (fun q => -D.height q) (D.upperZero j) =
        D.inclusion '' (Φ.map 1 '' (D.inclusion ⁻¹'
          ascendingTrace (fun q => -D.field q) (fun q => -D.height q) (D.upperZero j)))),
      F.IsPushed (fun σ => Φ.map σ) (D.pushedDiagram hL Φ hcr hgl hlow hA hB) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
  obtain ⟨w', hgl, hlow, -, -, hA, hB, htr⟩ := D.isGradientLike.exists_push_track D.tori_eq_empty
    (fun _ hq => D.isGradientLike.abs_lt_one_of_zero hq) F.width_pos F.width_lt_top F.top_lt_one
    F.width_lt (fun q hq => (F.abs_lt_top q hq).le) F.isHeightFlow F.vel_eq D.contMDiff
    D.isEmbedding D.range_inclusion
    (fun z => Manifold.exists_localRetraction D.contMDiff (D.injective_mfderiv z)) hL Φ
  exact ⟨w', hgl, hlow, hA, hB, rfl, rfl,
    fun q => (hgl.2.2.2.1 q).trans (D.isGradientLike.2.2.2.1 q).symm, fun q hq => hlow q hq,
    fun j c hc => htr j c hc⟩

/-- **The diagram of an isotopy.**  An isotopy of compact support whose moved upper circles cross
the lower ones transversally gives an isotopic diagram of the pushed field. -/
theorem exists_isPushed {L : Set D.Surface} (hL : IsCompact L)
    (Φ : FloerAnalysis.Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ)
    (hcr : HeegaardFloer.CurveFamily.Crosses D.lower (fun j => Φ.map 1 ∘ D.upper j)) :
    ∃ E : BalancedDiagram γ, F.IsPushed (fun σ => Φ.map σ) E ∧ IsIsotopy D E ∧
      ∃ h : E.size = D.size, range E.inclusion = range D.inclusion ∧
        (∀ i, range (E.lowerInM i) = range (D.lowerInM (Fin.cast h i))) ∧
        (∀ j, range (E.upperInM j) =
          D.inclusion '' (Φ.map 1 '' range (D.upper (Fin.cast h j)))) ∧
        (Manifold3.IsAdmissibleDiagram univ D.lower (fun j => Φ.map 1 ∘ D.upper j)
          {q | q ∉ Manifold3.circleSet D.lower ∪
              Manifold3.circleSet (fun j => Φ.map 1 ∘ D.upper j) ∧
            (closure (D.inclusion '' connectedComponentIn
              (Manifold3.circleSet D.lower ∪
                Manifold3.circleSet fun j => Φ.map 1 ∘ D.upper j)ᶜ q) ∩
                (𝓡∂ 3).boundary M).Nonempty} → E.IsAdmissible) := by
  obtain ⟨w', hgl, hlow, hA, hB, hE⟩ := F.exists_isPushed_pushedDiagram hL Φ hcr
  obtain ⟨E, hiso, he, hr, hl, hu, hadm, hheight, hfield, huz⟩ :=
    D.exists_diagram_of_pushedField hL Φ hcr hgl hlow hA hB
  refine ⟨E, ⟨he, hheight, fun q => ?_, fun q hq => by rw [hfield]; exact hlow q hq,
    fun j c hc => ?_⟩, hiso, he, hr, hl, hu, hadm⟩
  · rw [hfield]
    exact hE.field_eq_zero_iff q
  · exact hE.track j c (hfield ▸ hc)

/-- The upward half of an orbit from the surface is its own slab track. -/
theorem flow_eq_slabTrack_id {t : ℝ} {z : D.Surface} :
    F.flow t (D.inclusion z) = slabTrack D.height F.flow D.inclusion (fun _ x => x) F.width
      (D.height (F.flow t (D.inclusion z))) z := by
  have hv : F.vel (D.inclusion z) ≠ 0 := fun h0 => by
    have h1 := (D.range_inclusion.subset (mem_range_self z)).2
    rw [F.vel_eq _ (by rw [h1, abs_zero]; linarith [F.width_pos, F.width_lt_top])] at h0
    have h2 := F.width_lt _ h0
    rw [h1, abs_zero] at h2
    linarith [F.width_pos]
  rw [slabTrack, levelPoint, F.isHeightFlow.levelTime_eq hv rfl]

/-- **The diagram is pushed along the identity.** -/
theorem isPushed_id : F.IsPushed (fun _ x => x) D where
  size_eq := rfl
  height_eq := rfl
  field_eq_zero_iff _ := Iff.rfl
  field_eq _ _ := rfl
  track j c hc hc0 hcl := by
    obtain ⟨z, hz⟩ := hc0
    have hmono := D.monotone_height_comp hc
    have h0 : D.height (c 0) = 0 := by
      rw [← hz]; exact (D.range_inclusion.subset (mem_range_self z)).2
    have hb : |D.height (D.upperZero j)| < F.top :=
      F.abs_lt_top _ ((D.isGradientLike.2.2.2.1 _).2 (Or.inr ⟨j, rfl⟩))
    have horb : ∀ t, 0 ≤ t → c t = F.flow t (D.inclusion z) := fun t ht => by
      have hcurve : IsMIntegralCurveOn c F.vel (Icc 0 t) := fun r hr => by
        have h1 : 0 ≤ D.height (c r) := h0.ge.trans (hmono hr.1)
        have h2 : D.height (c r) ≤ D.height (D.upperZero j) :=
          hmono.ge_of_tendsto ((D.isGradientLike.2.1.continuous.tendsto _).comp hcl) r
        rw [F.vel_eq _ (abs_le.2 ⟨by linarith [abs_nonneg (D.height (D.upperZero j))],
          by linarith [le_abs_self (D.height (D.upperZero j))]⟩)]
        exact (hc r).hasMFDerivWithinAt
      rw [F.isHeightFlow.eq_flow_of_Icc hcurve (right_mem_Icc.2 ht), sub_zero, hz]
    exact ⟨z, hz.symm, hcl.congr' ((eventually_ge_atTop 0).mono horb), fun t ht => by
      rw [horb t ht]; exact F.flow_eq_slabTrack_id⟩

variable {F} {E E' : BalancedDiagram γ}

/-- A zero of `E` is the zero of `D` of the same kind. -/
theorem IsPushed.exists_upperZero_eq (hE : F.IsPushed φ E) (j : Fin E.size) :
    ∃ i, D.upperZero i = E.upperZero j := by
  have h0 : D.field (E.upperZero j) = 0 :=
    (hE.field_eq_zero_iff _).1 ((E.isGradientLike.2.2.2.1 _).2 (Or.inr ⟨j, rfl⟩))
  rcases (D.isGradientLike.2.2.2.1 _).1 h0 with ⟨i, hi⟩ | hu
  · have h1 := (E.isGradientLike.2.2.2.2.2.1 j).2
    rw [hE.height_eq, ← hi] at h1
    linarith [(D.isGradientLike.2.2.2.2.1 i).2]
  · exact hu

/-- **The same tracks give the same structure.**  Two pushed diagrams give the same structure to
generators whose crossings are the images, equal points, of old points with equal tracks. -/
theorem IsPushed.isGeneratorSpinc (hE : F.IsPushed φ E) (hE' : F.IsPushed φ' E')
    (hinj : Injective (φ 1)) (hinj' : Injective (φ' 1)) {x : E.Generator}
    {p : Fin E.size → E.Surface} (hp : SymmetricProductSpace.mk p = (x : E.SymProduct))
    {x' : E'.Generator} {p' : Fin E'.size → E'.Surface}
    (hp' : SymmetricProductSpace.mk p' = (x' : E'.SymProduct))
    (htrack : ∀ k, ∃ z, E.inclusion (p (Fin.cast (hE'.size_eq.trans hE.size_eq.symm) k)) =
      D.inclusion (φ 1 z) ∧ E'.inclusion (p' k) = D.inclusion (φ' 1 z) ∧
        ∀ σ ∈ Icc (0 : ℝ) 1, φ σ z = φ' σ z)
    {s : γ.Spinc} (hs : E.IsGeneratorSpinc x s) : E'.IsGeneratorSpinc x' s := by
  set hsize := hE'.size_eq.trans hE.size_eq.symm
  obtain ⟨σ, τ, hσ, hτ, -⟩ := E.exists_perm_mem_circles hp
  obtain ⟨σ', τ', hσ', hτ', -⟩ := E'.exists_perm_mem_circles hp'
  choose c hc hc0 hca hcb _ _ hmono using fun k => E.exists_trajectory (hσ k) (hτ k)
  choose c' hc' hc'0 hc'a hc'b _ _ hmono' using fun k => E'.exists_trajectory (hσ' k) (hτ' k)
  obtain ⟨B, hB, hBc, hBd, -⟩ := E.exists_balls_of_generator hp hc hc0
    (N := fun _ => univ) (fun _ => isOpen_univ) fun _ => subset_univ _
  have hzero : ∀ q, E'.field q = 0 ↔ E.field q = 0 := fun q =>
    (hE'.field_eq_zero_iff q).trans (hE.field_eq_zero_iff q).symm
  refine isGeneratorSpinc_of_same_height hsize (hE'.height_eq.trans hE.height_eq.symm) hzero hp hB
    hBd (fun k => ⟨hc k, hc0 k, (hBc k).2⟩) hp' (c' := c') (fun k => ⟨hc' k, hc'0 k, ?_⟩) hs
  refine (closure_mono ?_).trans (hBc (Fin.cast hsize k)).2
  obtain ⟨z, hz, hz', heq⟩ := htrack k
  set l := Fin.cast hsize k
  have hy : c' k 0 = c l 0 := by
    rw [hc0 l, hz, hc'0 k, hz', heq 1 (right_mem_Icc.2 zero_le_one)]
  have hf := D.isGradientLike.2.1.continuous
  have hm : StrictMono fun t => D.height (c l t) := by
    simpa [comp_def, hE.height_eq] using hmono l
  have hm' : StrictMono fun t => D.height (c' k t) := by
    simpa [comp_def, hE'.height_eq] using hmono' k
  have h0 : D.height (c l 0) = 0 := by
    rw [hc0 l, hz]; exact (D.range_inclusion.subset (mem_range_self _)).2
  have h0' : D.height (c' k 0) = 0 := by rw [hy, h0]
  rintro _ ⟨t, rfl⟩
  rcases le_total t 0 with ht | ht
  · -- below the surface both follow the field of `D`
    refine ⟨t, (eqOn_Iic_of_isMIntegralCurveOn D.isGradientLike.1 (fun r hr => ?_) (fun r hr => ?_)
      hy (show t ∈ Iic (0 : ℝ) from ht)).symm⟩
    · rw [← hE'.field_eq _ ((hm'.monotone hr).trans h0'.le)]
      exact (hc' k r).hasMFDerivWithinAt
    · rw [← hE.field_eq _ ((hm.monotone hr).trans h0.le)]
      exact (hc l r).hasMFDerivWithinAt
  · -- above it both consist of the same slab track
    obtain ⟨j, hj⟩ := hE.exists_upperZero_eq (τ l)
    obtain ⟨j', hj'⟩ := hE'.exists_upperZero_eq (τ' k)
    obtain ⟨z₁, hz₁, hlim, htr⟩ := hE.track j (c l) (hc l)
      (by rw [hc0 l, hz]; exact mem_range_self _) (hj ▸ hcb l)
    obtain ⟨z₂, hz₂, hlim', htr'⟩ := hE'.track j' (c' k) (hc' k)
      (by rw [hy, hc0 l, hz]; exact mem_range_self _) (hj' ▸ hc'b k)
    obtain rfl : z₁ = z := hinj (D.isEmbedding.injective (hz₁.symm.trans ((hc0 l).trans hz)))
    obtain rfl : z₂ = z₁ := hinj' (D.isEmbedding.injective (hz₂.symm.trans ((hc'0 k).trans hz')))
    have hjj : D.upperZero j' = D.upperZero j := tendsto_nhds_unique hlim' hlim
    have hlimh : Tendsto (fun r => D.height (c l r)) atTop (𝓝 (D.height (D.upperZero j))) :=
      (hf.tendsto _).comp (hj ▸ hcb l)
    have hlt : D.height (c' k t) < D.height (D.upperZero j) := by
      rw [← hjj]
      exact (hm' (lt_add_one t)).trans_le (hm'.monotone.ge_of_tendsto
        ((hf.tendsto _).comp (hj' ▸ hc'b k)) _)
    obtain ⟨T, hT, hTb⟩ := ((eventually_ge_atTop (0 : ℝ)).and
      (hlimh.eventually (eventually_gt_nhds hlt))).exists
    obtain ⟨r, hr, hrt⟩ := intermediate_value_Icc hT (hf.comp (hc l).continuous).continuousOn
      ⟨show D.height (c l 0) ≤ D.height (c' k t) by rw [h0, ← h0']; exact hm'.monotone ht, hTb.le⟩
    refine ⟨r, ?_⟩
    rw [htr r hr.1, htr' t ht, show D.height (c l r) = D.height (c' k t) from hrt]
    simp only [slabTrack]
    rw [heq _ ⟨sub_nonneg.2 (SmoothReparam.step_le_one _ _ _),
      sub_le_self _ (SmoothReparam.step_nonneg _ _ _)⟩]

end SlabFlow

end Sutured.BalancedDiagram
