/-
The skein relation at a crossing of the shadows of a relative framed link over a surface.
-/
import Canon.Lemmas.Skein.RelFibred.Span.Induction
import Canon.Lemmas.Skein.RelFibred.Span.SmoothingCores
import Canon.Lemmas.Skein.RelFibred.Span.StandardChart
import Canon.Lemmas.Skein.RelFibred.Span.ThinBand
import Canon.Lemmas.Skein.RelFibred.Span.Widen
import Canon.Lemmas.Skein.Relative.SmoothingZone

/-!
# The skein relation at a crossing

Let `p : W → F` be a smoothly fibred map from an oriented three-manifold to a surface with
boundary, with a section `s`, and let the framed points `ξ` be in standard position.  A good
parametrisation of a relative framed link (`Skein.RelFibred.IsGenericParam`) whose centre lines
have a crossing over `y` is, in the relative skein module, the combination `A [L₀] + A⁻¹ [L₁]`
of two good parametrisations whose crossings are crossings of the given one other than `y`.

The crossing is read in a fibre chart in which the centre lines are standard
(`Skein.RelFibred.IsRelBandGerm.exists_isStandardCoresOn_near`), the bands are made the
standard crossing in the ball of the chart
(`Skein.RelFibred.IsStandardCoresOn.exists_thin_band`,
`Skein.RelFibred.IsStandardCoresOn.exists_band_of_thin`), and the two smoothings are relative
framed links (`Skein.IsRelLinkParam.exists_isRelLinkParam_smoothing_of_zone`) with good
parametrisations (`Skein.RelFibred.IsStandardCoresOn.isGenericParam_smoothing`).

## Main results

* `Skein.RelFibred.isRelSkeinTriple_of_smoothings`: a crossing in standard position and its two
  smoothings form a skein triple of relative framed links.
* `Skein.RelFibred.IsGenericParam.exists_smoothings`: the skein relation at a crossing.
* `Skein.RelFibred.IsGenericParam.mk_mem_simpleSpan`: the class of a good parametrisation is a
  combination of classes of good parametrisations without crossings.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred KauffmanSphere KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [T2Space W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {o : Manifold.Orientation I W} {p : W → F} {s : F → W} {k : ℕ} {ξ : Fin k → ℝ → W}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {R : Type*} [CommRing R] {A : Rˣ}
  {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} {δ : ℝ}

/-! ### The skein triple -/

omit [TopologicalSpace W] [T2Space W] [ChartedSpace H W] [IsManifold I ∞ W] in
/-- A strip of a standard picture which is a lengthwise piece of a map of the system
`relGerm b a` is a piece of a closed band or of a rectangle. -/
theorem isCrossStrip_or_isArcCrossStrip {φ : EuclideanSpace ℝ (Fin 3) → W}
    {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {x : Fin (n + m)} {t₀ c e : ℝ} (hc : c ≠ 0)
    (he : |e| = 1) (hwin : ∀ t ∈ Icc (-3 : ℝ) 3, t₀ + c * t ∈ window (relPer n m) x)
    (h : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ r ∈ Icc (-1 : ℝ) 1,
      relGerm b a x (t₀ + c * t, e * r) = φ (σ (t, r))) :
    IsCrossStrip b φ σ ∨ IsArcCrossStrip a φ σ := by
  induction x using Fin.addCases with
  | left i =>
    exact Or.inl ⟨i, t₀, c, e, hc, he, fun t ht r hr => by
      simpa only [relGerm_castAdd] using h t ht r hr⟩
  | right j =>
    refine Or.inr ⟨j, t₀, c, e, hc, he, fun t ht r hr => ?_⟩
    have hw := hwin t ht
    rw [window_eq_Icc (relPer_natAdd j)] at hw
    exact ⟨hw.1, hw.2, by simpa only [relGerm_natAdd] using h t ht r hr⟩

/-- **The skein triple of a crossing in standard position.**  A parametrised relative framed
link which is the standard crossing in an oriented coordinate ball, with the two bands of the
crossing lengthwise pieces of its bands, forms a skein triple with the two relative framed
links obtained by replacing the crossing by its smoothings. -/
theorem isRelSkeinTriple_of_smoothings {φ : EuclideanSpace ℝ (Fin 3) → W}
    (hφ : IsOrientedBall o φ) (h : IsRelLinkParam I univ ξ b a)
    (hover : IsCrossStrip b φ overStrip ∨ IsArcCrossStrip a φ overStrip)
    (hunder : IsCrossStrip b φ underStrip ∨ IsArcCrossStrip a φ underStrip)
    (hinter : (bandSet b ∪ arcSet a) ∩ φ '' standardBall =
      φ '' (crossingTangle ∩ standardBall))
    {L0 Li : Set W} (hL0 : Directed.IsRelLink I univ ξ L0) (hLi : Directed.IsRelLink I univ ξ Li)
    (h0 : L0 = ((bandSet b ∪ arcSet a) \ φ '' standardBall) ∪
      φ '' (zeroSmoothing ∩ standardBall))
    (hi : Li = ((bandSet b ∪ arcSet a) \ φ '' standardBall) ∪
      φ '' (inftySmoothing ∩ standardBall)) :
    Directed.IsRelSkeinTriple o univ ξ (bandSet b ∪ arcSet a) L0 Li := by
  have hin : ∀ T : Set (EuclideanSpace ℝ (Fin 3)),
      ((bandSet b ∪ arcSet a) \ φ '' standardBall ∪ φ '' (T ∩ standardBall)) ∩
        φ '' standardBall = φ '' (T ∩ standardBall) := fun T => by
    rw [union_inter_distrib_right, Set.sdiff_inter_self, empty_union,
      inter_eq_left.2 (image_mono inter_subset_right)]
  have hout : ∀ T : Set (EuclideanSpace ℝ (Fin 3)),
      ((bandSet b ∪ arcSet a) \ φ '' standardBall ∪ φ '' (T ∩ standardBall)) \
        φ '' standardBall = (bandSet b ∪ arcSet a) \ φ '' standardBall := fun T => by
    rw [Set.union_sdiff_distrib, Set.sdiff_sdiff, union_self,
      Set.sdiff_eq_empty.2 (image_mono inter_subset_right), union_empty]
  refine ⟨hL0, hLi, φ, hφ, by rw [interior_univ]; exact subset_univ _,
    ⟨n, m, b, a, h, rfl, hover, hunder⟩, hinter, ?_, ?_, ?_, ?_⟩
  · rw [h0, hin]
  · rw [hi, hin]
  · rw [h0, hout]
  · rw [hi, hout]

/-! ### The crossing step -/

variable [IsManifold (𝓡∂ 2) ∞ F] [T2Space F]

/-- **The skein relation at a crossing.**  A good parametrisation of a relative framed link
whose centre lines have a crossing over `y` is, in the relative skein module, the combination
`A [L₀] + A⁻¹ [L₁]` of two good parametrisations, of one size, whose crossings are crossings of
the given one other than `y`. -/
theorem IsGenericParam.exists_smoothings (hp : IsSmoothlyFibred o p)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ)
    (h : IsGenericParam o p s ξ χ δ b a) {y : F}
    (hy : y ∈ shadowCrossings p (relCoreSet b a)) :
    ∃ (δ' : ℝ) (n₀ m₀ : ℕ) (b₀ : Fin n₀ → ℝ × ℝ → W) (a₀ : Fin m₀ → ℝ × ℝ → W)
      (n₁ m₁ : ℕ) (b₁ : Fin n₁ → ℝ × ℝ → W) (a₁ : Fin m₁ → ℝ × ℝ → W),
      IsGenericParam o p s ξ χ δ' b₀ a₀ ∧ IsGenericParam o p s ξ χ δ' b₁ a₁ ∧
      shadowCrossings p (relCoreSet b₀ a₀) ⊆ shadowCrossings p (relCoreSet b a) \ {y} ∧
      shadowCrossings p (relCoreSet b₁ a₁) ⊆ shadowCrossings p (relCoreSet b a) \ {y} ∧
      Directed.RelSkeinModule.mk o univ ξ R A (bandSet b ∪ arcSet a) =
        (A : R) • Directed.RelSkeinModule.mk o univ ξ R A (bandSet b₀ ∪ arcSet a₀) +
          ((A⁻¹ : Rˣ) : R) • Directed.RelSkeinModule.mk o univ ξ R A (bandSet b₁ ∪ arcSet a₁) := by
  have hpc : Continuous p := hps.contMDiff_proj.continuous
  have hba := h.isRelBandGerm hst
  obtain ⟨hzone, x₁, x₂, σ₁, σ₂, hσ₁, hσ₂, hp₁, hp₂, hne⟩ :=
    h.exists_param_of_mem_shadowCrossings hps.proj_section hst hy
  have hδ1 : δ ≤ 1 := by linarith [h.isCollared.2.1]
  have hU : (zone χ δ)ᶜ ∈ 𝓝 (p (relGerm b a x₁ (σ₁, 0))) := by
    rw [hp₁]
    exact (isClosed_zone hst hδ1).isOpen_compl.mem_nhds hzone
  -- the standard chart at the crossing, with its square off the zone
  obtain ⟨e, φ, y₁, y₂, t₁, c₁, t₂, c₂, hstd, hφ0, hsq⟩ :=
    hba.exists_isStandardCoresOn_near hp hpc h.isRegularOverOn hσ₁ hσ₂ (hp₁.trans hp₂.symm)
      hne hU
  have hchart := hstd.chart
  have : FiniteDimensional ℝ E := hchart.finiteDimensional
  -- the signs: the same side up at a self-crossing
  obtain ⟨e₂, he₂, hside⟩ : ∃ e₂ : ℝ, |e₂| = 1 ∧ c₁ * 1 * (c₂ * e₂) < 0 := by
    rcases lt_or_gt_of_ne (mul_ne_zero hstd.speed_over hstd.speed_under) with h' | h'
    · exact ⟨1, abs_one, by simpa using h'⟩
    · exact ⟨-1, by simp, by simp only [mul_one, mul_neg]; linarith⟩
  -- the bands made the standard crossing in the ball
  obtain ⟨b₂, a₂, δ₂, κ₁, κ₂, hδ₂, h₂, hcol₂, hiso₂, hcore₂, hκ₁, hκ₁', hκ₂, hκ₂', hover₂,
    hunder₂, htube₂⟩ := hstd.exists_thin_band hpc hps.proj_section hst h.isRelLinkParam
      h.isCollared hsq abs_one he₂
  have hsq₂ : ∀ q : EuclideanSpace ℝ (Fin 3), |q 0| ≤ 4 → |q 1| ≤ 4 → p (φ q) ∉ zone χ δ₂ :=
    fun q h0 h1 hz => hsq q h0 h1 (zone_mono χ hδ₂ hz)
  obtain ⟨b₃, a₃, h₃, hcol₃, hiso₃, hcore₃, hover₃, hunder₃, hinter₃⟩ :=
    (hstd.congr (c' := fun x σ => relGerm b₂ a₂ x (σ, 0)) hcore₂).exists_band_of_thin
      hps.proj_section h₂ hcol₂ hsq₂ abs_one he₂ hκ₁ hκ₁' hκ₂ hκ₂' hover₂ hunder₂ htube₂
  have hcore : ∀ x, ∀ σ ∈ window (relPer n m) x,
      relGerm b₃ a₃ x (σ, 0) = relGerm b a x (σ, 0) :=
    fun x σ hσ => (hcore₃ x σ hσ).trans (hcore₂ x σ hσ)
  have hgen₃ : IsGenericParam o p s ξ χ δ₂ b₃ a₃ := h.of_core_eq hps hst h₃ hcol₃ hδ₂ hcore
  have hstd₃ := hstd.congr (c' := fun x σ => relGerm b₃ a₃ x (σ, 0)) hcore
  have hmk : Directed.RelSkeinModule.mk o univ ξ R A (bandSet b ∪ arcSet a) =
      Directed.RelSkeinModule.mk o univ ξ R A (bandSet b₃ ∪ arcSet a₃) := by
    have key : ∀ L L' : Set W, Relation.EqvGen (Directed.RelBandIsotopic I univ ξ) L L' →
        Directed.RelSkeinModule.mk o univ ξ R A L = Directed.RelSkeinModule.mk o univ ξ R A L' := by
      intro L L' hLL
      induction hLL with
      | rel L L' hr => exact Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o univ ξ R A hr
      | refl L => rfl
      | symm L L' _ ih => exact ih.symm
      | trans L L' L'' _ _ ih ih' => exact ih.trans ih'
    exact key _ _ (hiso₂.trans _ _ _ hiso₃)
  -- the two strands in the numbering by a sum
  have hwin₁ : ∀ x ∈ Icc (-3 : ℝ) 3, t₁ + c₁ * x ∈ window (relPer n m) y₁ := fun x hx =>
    (hstd.strand_over x ⟨by linarith [hx.1], by linarith [hx.2]⟩).1
  have hwin₂ : ∀ x ∈ Icc (-3 : ℝ) 3, t₂ + c₂ * x ∈ window (relPer n m) y₂ := fun x hx =>
    (hstd.strand_under x ⟨by linarith [hx.1], by linarith [hx.2]⟩).1
  have hey₁ : finSumFinEquiv (finSumFinEquiv.symm y₁) = y₁ := finSumFinEquiv.apply_symm_apply y₁
  have hey₂ : finSumFinEquiv (finSumFinEquiv.symm y₂) = y₂ := finSumFinEquiv.apply_symm_apply y₂
  have hover' : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ r ∈ Icc (-1 : ℝ) 1,
      t₁ + c₁ * x ∈ coreDom (n := n) (m := m) (finSumFinEquiv.symm y₁) ∧
        Sum.elim b₃ a₃ (finSumFinEquiv.symm y₁) (t₁ + c₁ * x, 1 * r) = φ (overStrip (x, r)) := by
    intro x hx r hr
    rw [← window_finSumFinEquiv, ← relGerm_finSumFinEquiv, hey₁]
    exact ⟨hwin₁ x hx, hover₃ x hx r hr⟩
  have hunder' : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ r ∈ Icc (-1 : ℝ) 1,
      t₂ + c₂ * x ∈ coreDom (n := n) (m := m) (finSumFinEquiv.symm y₂) ∧
        Sum.elim b₃ a₃ (finSumFinEquiv.symm y₂) (t₂ + c₂ * x, e₂ * r) =
          φ (underStrip (x, r)) := by
    intro x hx r hr
    rw [← window_finSumFinEquiv, ← relGerm_finSumFinEquiv, hey₂]
    exact ⟨hwin₂ x hx, hunder₃ x hx r hr⟩
  -- the collars miss the ball
  have hδ₂0 := hcol₃.1
  have hδ₂1 := hcol₃.2.1
  have hball : ∀ q ∈ standardBall, p (φ q) ∉ zone χ δ₂ := fun q hq =>
    hsq₂ q ((hq 0).trans (by norm_num)) ((hq 1).trans (by norm_num))
  have hends : ∀ j, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, (σ ≤ δ₂ ∨ 1 - δ₂ ≤ σ) →
      a₃ j (σ, t) ∉ φ '' standardBall := by
    rintro j σ hσ t ht hσ' ⟨q, hq, hqe⟩
    obtain ⟨i, i', hc⟩ := hcol₃.2.2 j
    apply hball q hq
    rw [hqe]
    rcases hσ' with hl | hr
    · rw [(hc σ ⟨hσ.1, hl⟩ t ht).1, proj_collarBand hps.proj_section]
      exact symm_halfPoint_mem_zone i hσ.1 hl (by rw [abs_neg]; exact abs_le.2 ht)
    · have e1 : (σ, t) = ((1 - (1 - σ), t) : ℝ × ℝ) := by rw [sub_sub_cancel]
      rw [e1, (hc (1 - σ) ⟨by linarith [hσ.2], by linarith⟩ t ht).2,
        proj_collarBand hps.proj_section]
      exact symm_halfPoint_mem_zone i' (by linarith [hσ.2]) (by linarith) (abs_le.2 ht)
  -- the two smoothings
  obtain ⟨n₀, m₀, b₀, a₀, hb₀, hset₀, hcore₀, hloc₀, -, -, hends₀⟩ :=
    h₃.exists_isRelLinkParam_smoothing_of_zone hchart.contMDiff hchart.injective.injOn
      (fun q _ => hchart.injective_mfderiv q) (fun q _ => hchart.isInteriorPoint q)
      hstd.speed_over hstd.speed_under abs_one he₂ hover' hunder' hinter₃ (fun _ => hside)
      hδ₂0 hδ₂1 hends (T := zeroSmoothing) (C := zeroArcs) (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨n₁, m₁, b₁, a₁, hb₁, hset₁, hcore₁, hloc₁, -, -, hends₁⟩ :=
    h₃.exists_isRelLinkParam_smoothing_of_zone hchart.contMDiff hchart.injective.injOn
      (fun q _ => hchart.injective_mfderiv q) (fun q _ => hchart.isInteriorPoint q)
      hstd.speed_over hstd.speed_under abs_one he₂ hover' hunder' hinter₃ (fun _ => hside)
      hδ₂0 hδ₂1 hends (T := inftySmoothing) (C := inftyArcs) (Or.inr ⟨rfl, rfl⟩)
  obtain ⟨hgen₀, hcr₀⟩ := hstd₃.isGenericParam_smoothing hp hps.proj_section hst hgen₃ hsq₂
    (Or.inl rfl) hb₀ hcore₀ hloc₀ hends₀
  obtain ⟨hgen₁, hcr₁⟩ := hstd₃.isGenericParam_smoothing hp hps.proj_section hst hgen₃ hsq₂
    (Or.inr rfl) hb₁ hcore₁ hloc₁ hends₁
  rw [relCoreSet_eq_of_core_eq hcore, hφ0, hp₁] at hcr₀ hcr₁
  -- the skein triple
  have htriple : Directed.IsRelSkeinTriple o univ ξ (bandSet b₃ ∪ arcSet a₃)
      (bandSet b₀ ∪ arcSet a₀)
      (bandSet b₁ ∪ arcSet a₁) :=
    isRelSkeinTriple_of_smoothings hchart.isOrientedBall h₃
      (isCrossStrip_or_isArcCrossStrip hstd.speed_over abs_one hwin₁ hover₃)
      (isCrossStrip_or_isArcCrossStrip hstd.speed_under he₂ hwin₂ hunder₃) hinter₃
      ⟨n₀, m₀, b₀, a₀, hb₀, rfl⟩ ⟨n₁, m₁, b₁, a₁, hb₁, rfl⟩ hset₀ hset₁
  exact ⟨δ₂, n₀, m₀, b₀, a₀, n₁, m₁, b₁, a₁, hgen₀, hgen₁, hcr₀, hcr₁,
    hmk.trans (Directed.RelSkeinModule.mk_eq_of_isRelSkeinTriple o univ ξ R A htriple)⟩

/-- **Resolution of the crossings.**  The class of every good parametrisation of a relative
framed link is a combination of classes of good parametrisations whose centre lines have
shadows without crossings. -/
theorem IsGenericParam.mk_mem_simpleSpan (hp : IsSmoothlyFibred o p)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ)
    (h : IsGenericParam o p s ξ χ δ b a) :
    Directed.RelSkeinModule.mk o univ ξ R A (bandSet b ∪ arcSet a) ∈ simpleSpan o p s ξ χ R A :=
  IsGenericParam.mk_mem_simpleSpan_of_forall
    (fun _ _ _ _ _ h' _ hy => h'.exists_smoothings hp hps hst hy) h

end Skein.RelFibred
