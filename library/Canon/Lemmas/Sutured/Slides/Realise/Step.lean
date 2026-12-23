/-
Steps between systems of circles below the surface of a balanced diagram are realised by moves.
-/
import Canon.Lemmas.Sutured.DiagramOfField.Admissible
import Canon.Lemmas.Sutured.Slides.LowerKilled
import Canon.Lemmas.Sutured.Slides.Realise.Isotopy
import Canon.Lemmas.Sutured.Slides.Realise.SideChange
import Canon.Lemmas.Sutured.Slides.Realise.SideSlide

/-!
# Steps of the lower family are realised

For a handleslide of the lower family of a balanced diagram, first move the new circle by an
isotopy of compact support that keeps the others, until it crosses the upper circles
transversally; then change the field and height below the surface so that the points that descend
to the lower zeros form the new family.  The diagram so obtained is a handleslide away.

## Main results

* `Sutured.BalancedDiagram.realises_lower_of_isSmoothHandleslide`.
* `Sutured.BalancedDiagram.realises_lower_of_isSystemStep`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Topology FloerAnalysis

noncomputable section

namespace Sutured

/-- The three boundary circles of an embedded pair of pants are disjoint, so when they are the
three given sets, any two of these are disjoint. -/
theorem disjoint_of_pants_boundary {X : Type*} {U : Set ℂ} {P : ℂ → X}
    (hsub : Manifold3.discWithHoles 2 ⊆ U) (hinj : InjOn P U) {A B C : Set X}
    (h : ({P '' Metric.sphere 0 3, P '' Metric.sphere 0 (1 / 4), P '' Metric.sphere 1 (1 / 4)} :
      Set (Set X)) = {A, B, C}) : Disjoint B C := by
  have key : ∀ (c : ℂ) (r : ℝ), (c = 0 ∧ (r = 3 ∨ r = 1 / 4)) ∨ (c = 1 ∧ r = 1 / 4) →
      Metric.sphere c r ⊆ U ∧ (Metric.sphere c r).Nonempty := by
    intro c r hcr
    refine ⟨fun z hz => hsub (FloerAnalysis.mem_discWithHoles_two.2 ?_),
      NormedSpace.sphere_nonempty.2 (by rcases hcr with ⟨-, rfl | rfl⟩ | ⟨-, rfl⟩ <;> norm_num)⟩
    rw [mem_sphere_iff_norm] at hz
    have h1 := norm_sub_norm_le z 1
    have h2 := norm_sub_norm_le (1 : ℂ) z
    rw [norm_sub_rev] at h2
    rcases hcr with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num at hz h1 h2 <;>
      exact ⟨by linarith, by linarith, by linarith⟩
  have hd : ∀ (c c' : ℂ) (r r' : ℝ), ((c = 0 ∧ (r = 3 ∨ r = 1 / 4)) ∨ (c = 1 ∧ r = 1 / 4)) →
      ((c' = 0 ∧ (r' = 3 ∨ r' = 1 / 4)) ∨ (c' = 1 ∧ r' = 1 / 4)) → (c, r) ≠ (c', r') →
      Disjoint (P '' Metric.sphere c r) (P '' Metric.sphere c' r') := by
    intro c c' r r' hc hc' hne
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    obtain rfl := hinj ((key c' r' hc').1 hw) ((key c r hc).1 hz) hwz
    rw [mem_sphere_iff_norm] at hz hw
    have h1 := norm_sub_norm_le w 1
    have h2 := norm_sub_norm_le (1 : ℂ) w
    rw [norm_sub_rev] at h2
    rcases hc with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hc' with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | exact hne rfl | (norm_num at hz hw h1 h2; linarith)
  have p0 : ((0 : ℂ) = 0 ∧ ((3 : ℝ) = 3 ∨ (3 : ℝ) = 1 / 4)) ∨ ((0 : ℂ) = 1 ∧ (3 : ℝ) = 1 / 4) :=
    Or.inl ⟨rfl, Or.inl rfl⟩
  have p1 : ((0 : ℂ) = 0 ∧ ((1 / 4 : ℝ) = 3 ∨ (1 / 4 : ℝ) = 1 / 4)) ∨
      ((0 : ℂ) = 1 ∧ (1 / 4 : ℝ) = 1 / 4) := Or.inl ⟨rfl, Or.inr rfl⟩
  have p2 : ((1 : ℂ) = 0 ∧ ((1 / 4 : ℝ) = 3 ∨ (1 / 4 : ℝ) = 1 / 4)) ∨
      ((1 : ℂ) = 1 ∧ (1 / 4 : ℝ) = 1 / 4) := Or.inr ⟨rfl, rfl⟩
  have h01 := hd 0 0 3 (1 / 4) p0 p1 (by simp; norm_num)
  have h02 := hd 0 1 3 (1 / 4) p0 p2 (by simp)
  have h12 := hd 0 1 (1 / 4) (1 / 4) p1 p2 (by simp)
  have hne : ∀ {S T : Set X}, Disjoint S T → S.Nonempty → S ≠ T := fun hST hS he =>
    hS.ne_empty (disjoint_self.1 (he ▸ hST))
  have hBC : B ≠ C := fun he => by
    have h3 : ({P '' Metric.sphere 0 3, P '' Metric.sphere 0 (1 / 4),
        P '' Metric.sphere 1 (1 / 4)} : Set (Set X)).ncard = 3 := by
      rw [ncard_eq_three]
      exact ⟨_, _, _, hne h01 ((key _ _ p0).2.image P), hne h02 ((key _ _ p0).2.image P),
        hne h12 ((key _ _ p1).2.image P), rfl⟩
    rw [h, he, insert_eq_of_mem (by simp : C ∈ ({C} : Set (Set X)))] at h3
    linarith [ncard_insert_le A ({C} : Set (Set X)), ncard_singleton C]
  have hB : B ∈ ({A, B, C} : Set (Set X)) := by simp
  have hC : C ∈ ({A, B, C} : Set (Set X)) := by simp
  rw [← h] at hB hC
  simp only [mem_insert_iff, mem_singleton_iff] at hB hC
  rcases hB with rfl | rfl | rfl <;> rcases hC with rfl | rfl | rfl
  exacts [absurd rfl hBC, h01, h02, h01.symm, absurd rfl hBC, h12, h02.symm, h12.symm,
    absurd rfl hBC]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

namespace BalancedDiagram

/-- **A handleslide of the lower family is realised.** -/
theorem realises_lower_of_isSmoothHandleslide (E : BalancedDiagram γ) {n : ℕ}
    {δ : Fin n → Circle → E.Surface} (hδ : Slides.IsCompleteSystem δ)
    (h : IsSmoothHandleslide ∅ E.lower δ) :
    Realises (fun E => E.lower) (fun E => E.upper) E δ := by
  classical
  have := E.t2Space_surface
  have := E.secondCountableTopology_surface
  have : LocallyCompactSpace E.Surface := ChartedSpace.locallyCompactSpace ℂ E.Surface
  have : IsManifold 𝓘(ℝ, ℂ) ∞ E.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
  obtain ⟨σ, i, j, hij, hl, U, P, hU, hsub, hinj, hP, hPd, -, hdis, hbd⟩ := h
  -- the new circle misses the old family
  have hmiss : ∀ l, Disjoint (range (δ (σ j))) (range (E.lower l)) := fun l => by
    by_cases hlj : l = j
    · exact hlj ▸ (disjoint_of_pants_boundary hsub hinj hbd).symm
    · exact hl l hlj ▸ hδ.disjoint (σ.injective.ne (Ne.symm hlj))
  -- and is moved to a general position
  obtain ⟨L, hL, hjL⟩ := exists_compact_superset
    (isCompact_range (hδ.isSmoothEmbedding (σ j)).isEmbedding.continuous)
  set K := (interior L)ᶜ ∪ ⋃ l, range (E.lower l)
  have hK : IsClosed K := isOpen_interior.isClosed_compl.union (isClosed_iUnion_of_finite fun l =>
    (isCompact_range (E.lower_isSmoothEmbedding l).isEmbedding.continuous).isClosed)
  have hjK : Disjoint (range (δ (σ j))) K :=
    (disjoint_compl_right_iff_subset.2 hjL).union_right (disjoint_iUnion_right.2 hmiss)
  obtain ⟨Ψ, hΨ⟩ := exists_transversalIsotopy_of_disjoint (A := E.upper)
    (B := fun _ : Unit => δ (σ j)) E.upper_isSmoothEmbedding
    (fun _ => hδ.isSmoothEmbedding (σ j))
    (fun a b hab => absurd (Subsingleton.elim a b) hab) hK hL
    (by
      rw [compl_union, compl_compl]
      exact inter_subset_left.trans interior_subset)
    fun _ => hjK
  have hfix : ∀ l, Ψ.map 1 '' range (E.lower l) = range (E.lower l) := fun l =>
    (image_congr fun x hx => Ψ.map_eq_self 1 x (Or.inr (mem_iUnion.2 ⟨l, hx⟩))).trans (image_id' _)
  set c' := update E.lower j (Ψ.map 1 ∘ δ (σ j)) with hc'
  have hrange : ∀ l, range (c' l) = Ψ.map 1 '' range (δ (σ l)) := fun l => by
    by_cases hlj : l = j
    · subst hlj
      rw [hc', update_self, range_comp]
    · rw [hc', update_of_ne hlj, hl l hlj, hfix]
  have hc'e : ∀ l, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c' l) := fun l => by
    by_cases hlj : l = j
    · subst hlj
      rw [hc', update_self]
      exact (hδ.isSmoothEmbedding _).diffeomorph_comp (Ψ.map 1)
    · rw [hc', update_of_ne hlj]
      exact E.lower_isSmoothEmbedding l
  have hc'c : Slides.IsCompleteSystem c' :=
    ((hδ.comp σ).map (Ψ.map 1)).of_range_eq hc'e fun l => (hrange l).trans (range_comp _ _).symm
  have hP' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Ψ.map 1 ∘ P) U :=
    (Ψ.map 1).contMDiff.comp_contMDiffOn hP
  have hPd' : ∀ ζ ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Ψ.map 1 ∘ P) ζ) := fun ζ hζ => by
    rw [mfderiv_comp ζ (((Ψ.map 1).contMDiff _).mdifferentiableAt (by simp))
      (((hP ζ hζ).contMDiffAt (hU.mem_nhds hζ)).mdifferentiableAt (by simp))]
    exact ((Ψ.map 1).mfderivToContinuousLinearEquiv (by simp) (P ζ)).injective.comp (hPd ζ hζ)
  have hdis' : ∀ l, l ≠ i → l ≠ j →
      Disjoint ((Ψ.map 1 ∘ P) '' Manifold3.discWithHoles 2) (range (E.lower l)) :=
    fun l hli hlj => by
    rw [← hfix l, image_comp]
    exact (disjoint_image_iff (Ψ.map 1).injective).2 (hdis l hli hlj)
  have hbd' : ({(Ψ.map 1 ∘ P) '' Metric.sphere 0 3, (Ψ.map 1 ∘ P) '' Metric.sphere 0 (1 / 4),
      (Ψ.map 1 ∘ P) '' Metric.sphere 1 (1 / 4)} : Set (Set E.Surface)) =
      {range (E.lower i), range (E.lower j), range (Ψ.map 1 ∘ δ (σ j))} := by
    have h := congrArg (fun S : Set (Set E.Surface) => (fun T => Ψ.map 1 '' T) '' S) hbd
    simpa only [image_insert_eq, image_singleton, ← image_comp, hfix, ← range_comp] using h
  -- the field and height below the surface
  obtain ⟨v, Θ, s, hs0, hs1, hvw, has, H, -⟩ := E.exists_isSideFlow
  obtain ⟨-, -, -, hzero, hlz, huz, ⟨hlev, -, -, -⟩, -, -⟩ := id E.isGradientLike
  have ha : ∀ l, |E.height (E.lowerZero l)| < s := fun l => has _ ((hzero _).2 (Or.inl ⟨l, rfl⟩))
  have hsad : ∀ l, ∃ k Φ, IsSaddleChart v (E.lowerZero l) k Φ := fun l => by
    obtain ⟨Φ, hΦ, -⟩ := (hlz l).1.exists_isSaddleChart (v := v)
      (isOpen_Iio.preimage E.isGradientLike.2.1.continuous.abs) (ha l)
      fun q (hq : |E.height q| < s) => hvw q hq.le
    exact ⟨0, Φ, hΦ⟩
  obtain ⟨g', u, C, hC, hCsub, hg', hu, hoff, hpos, hnear, -, hdesc⟩ := H.exists_slide o E.contMDiff
    E.injective_mfderiv hsad E.isGradientLike.1 hs1 hvw (fun l => (abs_lt.1 (ha l)).1) hij
    hU hsub ((Ψ.map 1).injective.comp_injOn hinj) hP' hPd' hdis' hbd' isOpen_univ
    (fun _ => subset_univ _) (subset_univ _)
  have hCneg : ∀ q ∈ C, E.height q < 0 ∧ g' q < 0 := fun q hq =>
    ⟨(hCsub hq).2.1.2, (hCsub hq).2.2.2⟩
  have hgl : IsGradientLike γ u g' E.lowerZero E.upperZero := by
    refine E.isGradientLike.congr_on_compact hC (fun q hq => (hCsub hq).1) hu hg'
      (fun q hq => (hoff q hq).symm) (fun q hq => ⟨by linarith [(hCsub hq).2.2.1], by
        linarith [(hCsub hq).2.2.2]⟩) (fun q h0 => ⟨?_, fun hneg => ?_, fun hpos' => ?_⟩) hpos
    · rcases (hzero q).1 h0 with ⟨l, rfl⟩ | ⟨k, rfl⟩
      · exact hnear l
      · filter_upwards [hC.isClosed.isOpen_compl.mem_nhds
          fun hq => ((hCneg _ hq).1.trans (huz k).2).false] with y hy using (hoff y hy).2
    · by_cases hq : q ∈ C
      exacts [(hCneg q hq).2, (hoff q hq).1 ▸ hneg]
    · by_cases hq : q ∈ C
      exacts [absurd (hCneg q hq).1 hpos'.not_gt, (hoff q hq).1 ▸ hpos']
  have hcr : HeegaardFloer.CurveFamily.Crosses c' E.upper := fun a b x y hxy => by
    by_cases haj : a = j
    · subst haj
      rw [hc', update_self] at hxy ⊢
      intro h0
      refine hΨ b () y x hxy.symm ?_
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h0 ⊢
      linarith
    · rw [hc', update_of_ne haj] at hxy ⊢
      exact E.transverse a b x y hxy
  obtain ⟨E', hE', hr, -, -, hlow, hupp⟩ := E.exists_lowerChanged hgl
    (fun q => by
      by_cases hq : q ∈ C
      exacts [Or.inl (hCneg q hq), Or.inr (hoff q hq)])
    hs0 hs1 (fun l => by
      by_cases hq : E.lowerZero l ∈ C
      · exact abs_le.2 ⟨(hCsub hq).2.2.1.le, (hCneg _ hq).2.le.trans hs0⟩
      · rw [(hoff _ hq).1]; exact (ha l).le)
    hc'c hcr hdesc
  refine ⟨E', .single (Or.inr ⟨hE', hr, Or.inl ⟨?_, fun l => ?_⟩⟩), hr,
      ⟨finCongr hE', fun l => ?_⟩, L, hL,
      Ψ.restrict fun x hx => Or.inl fun hxi => hx (interior_subset hxi),
      (finCongr hE').trans σ, fun l => ?_⟩
  · have h1 := Slides.isCircleHandleslide_comp E.isEmbedding
        (Slides.isCircleHandleslide_of_smooth (γ := E.lower) (γ' := c') hij
          (fun l hlj => by rw [hc', update_of_ne hlj]) hsub
          ((Ψ.map 1).injective.comp_injOn hinj) hP' hdis' (by rwa [hc', update_self]))
    rw [show (fun l => E'.lowerInM (Fin.cast hE'.symm l)) = fun l => E.inclusion ∘ c' l from
      funext fun l => (hlow _).trans (by rw [Fin.cast_cast, Fin.cast_eq_self])]
    exact h1
  · rw [hupp]
    rfl
  · rw [← range_comp, ← range_comp]
    exact congrArg range (hupp l)
  · rw [← range_comp E'.inclusion]
    show range (E'.lowerInM l) = _
    rw [hlow, range_comp, hrange]
    simp [FloerAnalysis.Isotopy.AmbientIsotopy.restrict]

/-- **Every step of the lower family is realised.** -/
theorem realises_lower_of_isSystemStep (E : BalancedDiagram γ)
    {δ : Fin E.size → Circle → E.Surface} (h : Slides.IsSystemStep E.lower δ) :
    Realises (fun E => E.lower) (fun E => E.upper) E δ := by
  obtain ⟨h₁, h₂, h₃ | h₃⟩ := h
  exacts [realises_of_isSmoothCircleIsotopy h₁ h₂ h₃,
    E.realises_lower_of_isSmoothHandleslide h₂ h₃]

end BalancedDiagram

end Sutured

end
