/-
Sections with the zeros of a generator, for the fields of a slide.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelSection
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlideLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlideRigid

/-!
# The section of a generator along a slide

When a line of a generator slides in the neck of a handle, the section with the zeros of the
generator can be carried along.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsSlide.isLabelSection`
-/

open Filter HeegaardFloer Manifold Metric Set SymmetricProductSpace Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {j : Fin g ⊕ Fin g} {E : Slide} {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {K : ℝ → ExactField o}

/-- The isotopy carries the zeros of the fields to each other. -/
theorem AlignedField.IsSlide.field_eq_zero_iff (hK : N.IsSlide j E Θ K) (s s' : ℝ) (y : M) :
    (K s).field (Θ s ((Θ s').symm y)) = 0 ↔ (K s').field y = 0 := by
  rw [ExactField.field_apply_eq_zero_iff hK.isIsotopy (hK.pullback_form s),
    ← ExactField.field_apply_eq_zero_iff hK.isIsotopy (hK.pullback_form s'),
    Diffeomorph.apply_symm_apply]

variable [CompactSpace M] [RiemannSurface S] [CompactSpace S] [Nonempty S]

/-- **The section of a generator along a slide.** Its zeros are the moved lines and, if `k` is not
zero, the short orbit. -/
theorem AlignedField.IsSlide.isLabelSection (hK : N.IsSlide j E Θ K) (hD : IsPlugDiagram a b c T)
    (hA : IsClosed A) (hAF : Disjoint A F.middle)
    (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.page q ∉ A ∧ F.toExactField.IsProductAt F.height F.page q)
    (hμ : 0 < μ) (hε : ε ∈ Ioo 0 (1 / 4)) (hd : 0 ≤ d) (hB : H.radius (d + 1) + 1 ≤ B)
    {x : SymmetricProductSpace S g} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    {x' : Fin g ⊕ Fin g → ℝ} {K₁ κ ℓ η : ℝ} (hℓ : 0 < ℓ) {G : ExactField o}
    {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} (hG : N.IsGuided K₁ κ ℓ η (fun _ => x) (fun _ => G)
      (fun j => (N.guide j fun _ => x' j).curve) V) {s₁ : ℝ} (hKG : N.IsStillAt j E K x x' G s₁)
    {n : M → Fin 3 → ℝ} {k : ℕ} {σ : M → ℍ[ℝ]} (hσ : F.IsLabelSection G n x k σ)
    (hσ0 : ∀ y, G.field y ≠ 0 →
      (σ y = 0 ↔ y ∈ N.stillLines x x' ∨ k ≠ 0 ∧ ∃ t, F.short (t, 0) = y)) (s : ℝ) :
    F.IsLabelSection (K s) n x k (fun y => σ (Θ s₁ ((Θ s).symm y))) ∧
      ∀ y, (K s).field y = 0 ∨ σ (Θ s₁ ((Θ s).symm y)) = 0 ↔
        y ∈ (fun y => Θ s ((Θ s₁).symm y)) '' N.stillLines x x' ∨ N.field y = 0 ∨
          k ≠ 0 ∧ ∃ t, F.short (t, 0) = y := by
  have hB0 : H.radius 0 < B := by linarith [H.strictMono_radius (by linarith : 0 < d + 1)]
  have hBd : H.radius d + 1 ≤ B := by linarith [H.strictMono_radius (lt_add_one d)]
  have hmA {z : M} (hz : z ∈ F.middle) : z ∉ A := fun h1 => disjoint_left.1 hAF h1 hz
  have hmid {z : M} (hz : z ∈ F.screen) := F.screen_subset_middle hD.lt hz
  -- off the handles nothing moves
  have hQ : N.handle j '' E.part H ⊆ (N.handle j).target := by
    rintro _ ⟨p, hp, rfl⟩
    exact (N.handle j).map_source ((N.isScaled j).source_eq ▸ hK.isFlat.part_subset hBd hp)
  have hrest {z : M} (hz : z ∉ A) (t t' : ℝ) : Θ t ((Θ t').symm z) = z :=
    (hK.apply_eq_or t t' z).elim And.right fun h => (hz (N.handle_subset j (hQ h.1))).elim
  have hform {z : M} (hz : z ∉ A) (t : ℝ) : (K t).form z = (K 0).form z := by
    rw [← hK.pullback_form t, pullback_congr (g := id), pullback_id]
    filter_upwards [hA.isOpen_compl.mem_nhds hz] with q hq
    exact (hK.eq_of_notMem q fun h => hq (N.handle_subset j (hQ h))).1 t
  have hcalm {z : M} (hz : z ∈ N.calm x x' j) : (K s₁).field z = G.field z :=
    (hKG.eventually_eq.self_of_nhdsSet z hz).1
  have hKs {z : M} (hz : z ∉ A) : (K s).field z = G.field z := by
    rw [← hcalm (.inr fun h => hz (N.handle_subset j h))]
    refine ExactField.field_eq_of_eventually ?_ fun k => by rw [hK.frame_eq s, hK.frame_eq s₁]
    filter_upwards [hA.isOpen_compl.mem_nhds hz] with q hq
    exact (hform hq s).trans (hform hq s₁).symm
  -- the zeros of the fields
  have hGN (z : M) : G.field z = 0 ↔ N.field z = 0 := by
    obtain h | h := hG.field_eq_or 0 z
    · rw [← h]
    · exact iff_of_false (fun h0 => by simp [h0] at h; linarith) fun h0 => by simp [h0] at h
  have hcenter {z : M} (hz : N.field z = 0) :
      z ∈ N.calm x x' j ∧ ∀ t t', Θ t ((Θ t').symm z) = z := by
    obtain ⟨i, rfl⟩ := N.exists_handle_eq ((H.le_radius 0 le_rfl).trans_lt hB0) hz
    have h0 : N.handle i 0 = N.handle i (spacePoint (((0 : ℝ) : ℂ), 0)) := by
      congr 1
      ext k
      fin_cases k <;> simp [spacePoint]
    have h1 : (0 : ℝ) ∈ Icc 0 (H.radius 0) := left_mem_Icc.2 (H.radius_pos le_rfl).le
    exact ⟨.inl (.inl (.inr ⟨i, 0, h1, h0.symm⟩)), fun t t' =>
      (hK.apply_eq_or t t' _).elim And.right fun h => (hK.axis_notMem hd hBd i h1 (h0 ▸ h.1)).elim⟩
  have hKN (y : M) : (K s₁).field y = 0 ↔ N.field y = 0 := by
    rw [← hGN]
    exact ⟨fun h => hKG.eq_zero y 1 ⟨zero_le_one, le_rfl⟩ (by simp [h]), fun h =>
      (hcalm (hcenter ((hGN y).1 h)).1).trans h⟩
  have hG0 {z : M} (hz : z ∈ F.middle) : G.field z ≠ 0 := fun h => by
    obtain ⟨i, rfl⟩ := N.exists_handle_eq ((H.le_radius 0 le_rfl).trans_lt hB0) ((hGN z).1 h)
    exact hmA hz (N.handle_subset i ((N.handle i).map_source ((N.isScaled i).source_eq ▸
      mem_ball_self ((H.radius_pos le_rfl).trans hB0))))
  have hshort (t : ℝ) : F.short (t, 0) ∈ F.middle :=
    .inr ⟨(t, 0), by simpa using (half_pos F.short.radius_pos).le, rfl⟩
  have hpage {p : S} (hp : p ∈ points x) : (p, (3 / 2 : ℝ)) ∈ F.page.source :=
    PlugField.mem_page_source_of_mem_Ioo (hD.ne_basepoint hx.1 hp) (by norm_num)
  have hpm {p : S} (hp : p ∈ points x) : F.page (p, 3 / 2) ∈ F.middle :=
    F.page_mem_middle (hpage hp) (by norm_num)
  refine ⟨⟨fun z hz => ?_, fun z hz => ?_, ?_, fun z hz h => ?_, fun p hp => ?_, ?_⟩, fun z => ?_⟩
  · have h1 : G.field (Θ s₁ ((Θ s).symm z)) ≠ 0 := by
      rwa [ne_eq, hGN, ← hKN, hK.field_eq_zero_iff]
    exact (hσ.continuousAt _ h1).comp (f := fun z => Θ s₁ ((Θ s).symm z))
      ((Θ s₁).continuous.comp (Θ s).symm.continuous).continuousAt
  · rw [hrest (hmA (hmid hz)), hKs (hmA (hmid hz))]
    exact hσ.imQ_mul z hz
  · rintro γ hγ (⟨p, hp, t₀, ht₀⟩ | ⟨hk, h0⟩)
    · have h0 : F.page (p, 3 / 2) ∈ N.stillLines x x' :=
        .inl (.inl ⟨⟨1 / 2, F.height p⟩, ⟨by linarith [hε.2], by linarith [hε.2]⟩, p, hp,
          hD.ne_basepoint hx.1 hp, Prod.ext (sub_self _) (by norm_num [discMap])⟩)
      obtain ⟨y, hy, hyγ⟩ := hK.mem_of_isTrajectory hD hA hF hμ hε hd hB hx hℓ hG hKG hγ (t := t₀)
        ⟨_, h0, (hrest (hmA (hpm hp)) s s₁).trans ht₀.symm⟩ 0
      have h1 : (K s).field (γ 0) ≠ 0 := by
        have h1 : (K s).IsTrajectory fun r => γ (r + t₀) := hγ.comp_add t₀
        simpa using h1.field_ne_zero
          (by simpa [ht₀, hKs (hmA (hpm hp))] using hG0 (hpm hp)) (0 - t₀)
      rw [← hyγ] at h1 ⊢
      beta_reduce at h1 ⊢
      rw [ne_eq, hK.field_eq_zero_iff, hKN, ← hGN] at h1
      rw [Diffeomorph.symm_apply_apply, Diffeomorph.apply_symm_apply]
      exact (hσ0 y h1).2 (.inl hy)
    · obtain ⟨t, ht⟩ := (F.winding_eq_zero_iff _).1 h0
      rw [ht, hrest (hmA (hshort t))]
      exact (hσ0 _ (hG0 (hshort t))).2 (.inr ⟨hk, t, rfl⟩)
  · rw [hrest (hmA (hmid hz))] at h
    exact hσ.winding_eq_zero_or z hz h
  · obtain ⟨f, hf, hf0, h⟩ := hσ.exists_page p hp
    refine ⟨f, hf, hf0, ?_⟩
    have h1 : ContinuousAt (fun w => F.page ((chartAt ℂ p).symm (chartAt ℂ p p + w), 3 / 2)) 0 := by
      have h2 : ContinuousAt (fun w => (chartAt ℂ p).symm (chartAt ℂ p p + w)) 0 :=
        ContinuousAt.comp (by
          simpa using (chartAt ℂ p).symm.continuousAt (mem_chart_target ℂ p))
          (continuous_const_add _).continuousAt
      exact ContinuousAt.comp (f := fun w => ((chartAt ℂ p).symm (chartAt ℂ p p + w), (3 / 2 : ℝ)))
        (by simpa using F.page.continuousAt (hpage hp)) (h2.prodMk continuousAt_const)
    filter_upwards [h, h1.eventually_mem (hA.isOpen_compl.mem_nhds (by simpa using hmA (hpm hp)))]
      with w hw hw'
    intro z
    rw [show Θ s₁ ((Θ s).symm z) = z from hrest hw' s₁ s]
    exact hw
  · obtain ⟨f, hf, hf0, h⟩ := hσ.exists_short
    refine ⟨f, hf, hf0, ?_⟩
    filter_upwards [h, ball_mem_nhds 0 (half_pos F.short.radius_pos)] with w hw hw'
    rw [hrest (hmA (.inr ⟨(0, w), (mem_ball_zero_iff.1 hw').le, rfl⟩))]
    exact hw
  · obtain ⟨y, rfl⟩ : ∃ y, Θ s ((Θ s₁).symm y) = z := ⟨Θ s₁ ((Θ s).symm z), by simp⟩
    have h1 : Θ s ((Θ s₁).symm y) ∈ (fun y => Θ s ((Θ s₁).symm y)) '' N.stillLines x x' ↔
        y ∈ N.stillLines x x' := (((Θ s₁).symm.toEquiv.trans (Θ s).toEquiv).injective).mem_set_image
    rw [h1, hK.field_eq_zero_iff, hKN, Diffeomorph.symm_apply_apply, Diffeomorph.apply_symm_apply]
    by_cases h0 : N.field y = 0
    · rw [(hcenter h0).2]
      simp [h0]
    · have hy : Θ s₁ ((Θ s).symm (Θ s ((Θ s₁).symm y))) = y := by simp
      have h2 : N.field (Θ s ((Θ s₁).symm y)) ≠ 0 := fun h2 => h0 (by
        rwa [(hcenter h2).2 s₁ s |>.symm.trans hy] at h2)
      have h3 (t : ℝ) : F.short (t, 0) = Θ s ((Θ s₁).symm y) ↔ F.short (t, 0) = y := by
        have h4 := hrest (hmA (hshort t))
        exact ⟨fun h3 => (h4 s₁ s).symm.trans (h3 ▸ hy), fun h3 => (h4 s s₁).symm.trans (h3 ▸ rfl)⟩
      simp only [h0, h2, h3, false_or, hσ0 y (mt (hGN y).1 h0)]

end SeibergWitten.HeegaardPlug
