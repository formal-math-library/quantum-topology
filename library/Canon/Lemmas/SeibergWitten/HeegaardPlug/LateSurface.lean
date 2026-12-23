/-
The surface of a holomorphic disc at early and late times.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedBounds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelMass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StartPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Variant

/-!
# The surface of a disc at late times

At early and late times the surface of a holomorphic disc between two generators is, in the middle
of the plug, near the lines of these generators and near the short orbit.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.eventually_notMem_surface`: points off the lines
  of the generator.
* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.exists_forall_notMem_zeros`: compact sets of
  such points.
-/

open Complex Filter FloerAnalysis HeegaardFloer Manifold Metric Set SymmetricProductSpace Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {K κ ℓ η : ℝ} {C : ℕ → ℝ} {q : ℂ → SymmetricProductSpace S g} [RiemannSurface S]

/-- **At late times the surface of a disc** does not meet the middle of the plug off the lines of
the generator at which the disc ends. -/
theorem AlignedField.IsGuided.eventually_notMem_surface {G : ℝ → ExactField o}
    {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}
    (h : N.IsGuided K κ ℓ η q G ξ V) (hD : IsPlugDiagram a b c T) (hA : IsClosed A)
    (hAF : Disjoint A F.middle) (hAt : ∀ y ∈ A, ∃ t : ℝ, (|t - 1| < 1 / 8 ∨ |t - 2| < 1 / 8) ∧
      F.winding y = exp (2 * π / T * (t * I)))
    (hμ : 0 < μ) (hd : 0 ≤ d) (hε : ε ∈ Ioo 0 (1 / 4)) (hB : H.radius 0 < B)
    (hs : ∀ y ∈ F.short.image F.short.radius, ‖F.winding y‖ < 1 / 2)
    (hq : ∃ R : ℝ, ∀ ζ : ℂ, ζ.re ∈ Icc ε (1 - ε) → ∀ p ∈ points (narrowDisc ε μ q ζ),
      p ∈ c.symm '' closedBall 0 1 → |ζ.im| ≤ R) {ς : ℝ} (hς : ς = 1 ∨ ς = -1)
    {y : SymmetricProductSpace S g}
    (hy : ∀ W ∈ 𝓝 y, ∃ R, ∀ s ∈ Icc ε (1 - ε), ∀ t ≥ R, narrowDisc ε μ q ⟨s, ς * t⟩ ∈ W) {x : M}
    (hx : x ∈ F.middle) (hx0 : F.winding x ≠ 0)
    (hxy : ∀ p ∈ points y, ∀ t ∈ Ioo 1 2, x ≠ F.page (p, t)) :
    ∀ᶠ v in atTop ×ˢ 𝓝 x, (ς * v.1, v.2) ∉ N.surface q ξ := by
  have hς1 : ς * ς = 1 := by obtain rfl | rfl := hς <;> norm_num
  have hςa (t : ℝ) : |ς * t| = |t| := by obtain rfl | rfl := hς <;> simp
  have hxA : x ∉ A := fun h1 => disjoint_left.1 hAF h1 hx
  have hT : 0 < T := by linarith [hD.lt]
  obtain (⟨⟨p, t⟩, ⟨hp, ht⟩, rfl⟩ | ⟨⟨w, t⟩, ⟨-, ht⟩, rfl⟩) | ⟨p, hp, rfl⟩ := hx
  · -- the pages
    have hp0 : p ≠ c.symm 0 := (F.page_source ▸ hp).1
    have := ChartedSpace.locallyCompactSpace ℂ S
    obtain ⟨V, ⟨hV, hVc⟩, hVy⟩ := (closed_nhds_basis p).mem_iff.1
      ((points y).finite_toSet.isClosed.isOpen_compl.mem_nhds fun h1 => hxy p h1 t
        ⟨by linarith [ht.1], by linarith [ht.2]⟩ rfl)
    obtain ⟨R, hR⟩ := hy {s | ∀ p ∈ points s, p ∈ Vᶜ}
      ((isOpen_setOf_forall_mem hVc.isOpen_compl).mem_nhds fun p hp hpV => hVy hpV hp)
    have h1 : Tendsto (fun v : ℝ × (S × ℝ) => v.1 + ς * F.height v.2.1) (atTop ×ˢ 𝓝 (p, t)) atTop :=
      tendsto_fst.atTop_add (((F.continuousAt_height hT hp0).tendsto.comp
        ((continuous_fst.tendsto (p, t)).comp tendsto_snd)).const_mul ς)
    have h2 : ∀ᶠ v : S × ℝ in 𝓝 (p, t), v ∈ F.page.source ∧ F.page v ∉ A ∧
        v.2 ∈ Ioo (5 / 4) (7 / 4) ∧ v.1 ∈ V := by
      filter_upwards [F.page.open_source.mem_nhds hp, (F.page.continuousAt hp).eventually
        (hA.isOpen_compl.mem_nhds hxA), continuous_snd.continuousAt.eventually
          (isOpen_Ioo.mem_nhds ht), continuous_fst.continuousAt.eventually hV] with v h1 h2 h3 h4
        using ⟨h1, h2, h3, h4⟩
    rw [← F.page.map_nhds_eq hp, prod_map_right]
    refine eventually_map.2 ?_
    filter_upwards [h1.eventually_ge_atTop R, tendsto_snd.eventually h2] with v h3 h4 h5
    obtain ⟨h4, h6, h7, h8⟩ := h4
    let ζ : ℂ := ⟨2 - v.2.2, ς * (v.1 + ς * F.height v.2.1)⟩
    have h9 : F.pageMap (ζ, v.2.1) = (ς * v.1, F.page v.2) := by
      refine Prod.ext ?_ (congrArg F.page (Prod.ext rfl (sub_sub_cancel 2 v.2.2)))
      change ς * (v.1 + ς * F.height v.2.1) - F.height v.2.1 = ς * v.1
      linear_combination F.height v.2.1 * hς1
    have h10 := hR (2 - v.2.2) ⟨by linarith [h7.2, hε.2], by linarith [h7.1, hε.2]⟩ _ h3
    refine h10 v.2.1 (h.mem_points_of_mem_surface hμ hB hε.1 ⟨by linarith [h7.2, hε.2], by
      linarith [h7.1, hε.2]⟩ (F.page_source ▸ h4).1 ?_ ?_) h8
    · rwa [h9]
    · rwa [h9]
  · -- the lines outside the plug
    have h1 : (w, t) ∈ F.back.source :=
      F.back_source ▸ ⟨⟨by linarith [ht.1], ht.2⟩, fun h => absurd ht.1 h.not_gt⟩
    rw [← F.back.map_nhds_eq h1, prod_map_right]
    refine eventually_map.2 ?_
    filter_upwards [tendsto_snd.eventually (F.back.open_source.mem_nhds h1), tendsto_snd.eventually
      (continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds ht))] with v h2 h3 h4
    exact h.notMem_slice hμ ⟨hε.1, by linarith [hε.2]⟩ hB hAt hT h3 h4
      (F.mem_slice (F.winding_back _ h2))
  · -- the tube about the short orbit
    obtain ⟨R, hR⟩ := h.exists_norm_winding_lt hD.lt hD.irrational hμ hd hB hε.1 hq
      (half_pos (norm_pos_iff.2 hx0))
    have h1 : F.short p ∈ F.short.image F.short.radius :=
      ⟨p, lt_of_le_of_lt hp (half_lt_self F.short.radius_pos), rfl⟩
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop R), tendsto_snd.eventually
      ((F.short.isOpen_image F.isFrame le_rfl).mem_nhds h1), tendsto_snd.eventually
      (F.contMDiff_winding.continuous.norm.continuousAt.eventually_const_lt
        (half_lt_self (norm_pos_iff.2 hx0)))] with v h2 h3 h4 h5
    refine (hR _ h5 ?_ h3 (by linarith [hs _ h3])).not_gt h4
    exact (h2.trans (le_abs_self _)).trans_eq (hςa _).symm

variable {δ₁ η₁ : ℝ} {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o}
  {x : SymmetricProductSpace S g} {k m n : ℕ} [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [T2Space M]

/-- **At late times the zeros of a rigid surface** are not near a given compact set in the middle of
the plug, off the lines of the generator at which its disc ends. -/
theorem AlignedField.RigidSurface.exists_forall_notMem_zeros
    {σ₀ : Option ℂ} (R : N.RigidSurface K κ ℓ C η q u G₁ G₂ x k m n δ₁ η₁ σ₀)
    (hD : IsPlugDiagram a b c T) (hA : IsClosed A) (hAF : Disjoint A F.middle)
    (hAt : ∀ y ∈ A, ∃ t : ℝ, (|t - 1| < 1 / 8 ∨ |t - 2| < 1 / 8) ∧
      F.winding y = exp (2 * π / T * (t * I)))
    (hμ : 0 < μ) (hd : 0 ≤ d) (hε : ε ∈ Ioo 0 (1 / 4)) (hB : H.radius 0 < B)
    (hs : ∀ y ∈ F.short.image F.short.radius, ‖F.winding y‖ < 1 / 2)
    (hq : ∃ R : ℝ, ∀ ζ : ℂ, ζ.re ∈ Icc ε (1 - ε) → ∀ p ∈ points (narrowDisc ε μ q ζ),
      p ∈ c.symm '' closedBall 0 1 → |ζ.im| ≤ R) {ς : ℝ} (hς : ς = 1 ∨ ς = -1)
    {y : SymmetricProductSpace S g}
    (hy : ∀ W ∈ 𝓝 y, ∃ R, ∀ s ∈ Icc ε (1 - ε), ∀ t ≥ R, narrowDisc ε μ q ⟨s, ς * t⟩ ∈ W)
    {Z : Set M} (hZ : IsCompact Z) (hZF : ∀ x ∈ Z, x ∈ F.middle ∧ F.winding x ≠ 0 ∧
      ∀ p ∈ points y, ∀ t ∈ Ioo 1 2, x ≠ F.page (p, t)) :
    ∃ O, IsOpen O ∧ Z ⊆ O ∧ ∃ t₀, ∀ t ≥ t₀, ∀ x ∈ O, (ς * t, x) ∉ R.zeros := by
  have h1 : ∀ᶠ v in atTop ×ˢ 𝓝ˢ Z, (ς * v.1, v.2) ∉ R.zeros := by
    refine hZ.mem_prod_nhdsSet_of_forall fun x hx => ?_
    obtain ⟨hxF, hx0, hxy⟩ := hZF x hx
    have hx1 := F.contMDiff_winding.continuous.continuousAt.eventually_ne hx0
    have h0 : ∀ᶠ v in atTop ×ˢ 𝓝 x, ∀ σ ∈ σ₀, (ς * v.1, v.2) ∉ F.plane σ := by
      obtain _ | σ := σ₀
      · exact .of_forall fun _ _ h => (Option.not_mem_none _ h).elim
      obtain ⟨Z', hZ', hZ'x, hZ'c⟩ := local_compact_nhds hx1
      obtain ⟨S', hS'⟩ := F.exists_abs_le_of_mem_plane (by linarith [hD.lt]) σ hZ'c hZ'x
      filter_upwards [tendsto_fst.eventually (eventually_gt_atTop S'), tendsto_snd.eventually hZ']
        with v h1 h2 σ' hσ' h3
      obtain rfl := Option.mem_some_iff.1 hσ'
      have h4 := hS' _ h3 h2
      have h5 : |ς * v.1| = |v.1| := by obtain rfl | rfl := hς <;> simp
      linarith [le_abs_self v.1]
    filter_upwards [R.isGuided.eventually_notMem_surface hD hA hAF hAt hμ hd hε hB hs hq hς hy hxF
      hx0 hxy, tendsto_snd.eventually (hA.isOpen_compl.mem_nhds fun h => disjoint_left.1 hAF h hxF),
      tendsto_snd.eventually hx1, h0] with v h1 h2 h3 h0
    rintro (h4 | h4 | ⟨-, t, h4⟩)
    · obtain _ | σ := σ₀
      exacts [h1 h4, h4.elim h1 (h0 σ rfl)]
    · obtain ⟨h5, h6⟩ := N.field_eq_of_notMem hA hB h2
      rw [← h5, h4, zero_dotProduct] at h6
      exact zero_ne_one h6
    · exact h3 ((F.winding_eq_zero_iff _).2 ⟨t, h4.symm⟩)
  obtain ⟨s, hs, W, hW, h2⟩ := mem_prod_iff.1 h1
  obtain ⟨t₀, ht₀⟩ := mem_atTop_sets.1 hs
  obtain ⟨O, hO, hZO, hOW⟩ := mem_nhdsSet_iff_exists.1 hW
  exact ⟨O, hO, hZO, t₀, fun t ht x hx => h2 (a := (t, x)) ⟨ht₀ t ht, hOW hx⟩⟩

end SeibergWitten.HeegaardPlug
