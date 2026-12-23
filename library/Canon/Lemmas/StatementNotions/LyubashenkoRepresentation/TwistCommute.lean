import Canon.Lemmas.Surface.AnnulusExtension
import Canon.Surface.DehnTwist

/-!
# Twists about disjoint curves

A Dehn twist has a representative that only moves points near its curve, as the annulus of the twist
can be made thin. So twists about disjoint curves commute.

## Main results

* `StatementNotions.exists_rep_supported`, `StatementNotions.commute_of_disjoint`
-/

open Set Function Surface
open scoped Manifold ContDiff

namespace StatementNotions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] {o : Manifold.Orientation I S} {P c c' : Set S}
  {s s' : Mod o P}

/-- A twist has a representative that only moves points near its curve. -/
theorem exists_rep_supported (h : IsDehnTwist o P c s) {U : Set S} (hU : IsOpen U) (hc : c ⊆ U) :
    ∃ f : diffeoGroup o P, (QuotientGroup.mk f : Mod o P) = s ∧ ∀ x ∉ U, (f : S ≃ₜ S) x = x := by
  obtain ⟨e, f, he, hsm, hor, hP, hcore, hfe, hfo, rfl⟩ := h
  obtain ⟨u, v, -, hv, hu, hhv, huv⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
    (isCompact_singleton (x := (⟨1 / 2, by norm_num⟩ : Icc (0 : ℝ) 1)))
    (hU.preimage hsm.continuous) fun p hp =>
      hc (hcore.subset ⟨p, congrArg Subtype.val hp.2, rfl⟩)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv _ (hhv rfl)
  have h1 := min_le_right ε 1
  have h2 := min_le_left ε 1
  have h3 := lt_min hε one_pos
  have hα : 0 ≤ (1 - min ε 1) / 2 := by linarith
  have hαβ : (1 - min ε 1) / 2 + min ε 1 ≤ 1 := by linarith
  obtain ⟨g, -, hgo, hg⟩ := AnnulusExtension.exists_twist_rescale o he.injective hsm
    (AnnulusExtension.bijective_mfderiv_of_preserves hor) hP hfe hfo hα h3 hαβ
  refine ⟨g, hg, fun x hx => hgo x ?_⟩
  rintro ⟨p, rfl⟩
  refine hx (huv ⟨hu (mem_univ _), hball ?_⟩)
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, AnnulusExtension.coe_rescale_snd hα h3.le hαβ,
    abs_lt]
  have := p.2.2.1
  have := p.2.2.2
  constructor <;> nlinarith

/-- The curve of a twist is compact. -/
theorem isCompact_of_isDehnTwist (h : IsDehnTwist o P c s) : IsCompact c := by
  obtain ⟨e, -, -, hsm, -, -, rfl, -⟩ := h
  exact (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const).isCompact.image
    hsm.continuous

/-- **Twists about disjoint curves commute.** -/
theorem commute_of_disjoint (h : IsDehnTwist o P c s) (h' : IsDehnTwist o P c' s')
    (hcc : Disjoint c c') : Commute s s' := by
  obtain ⟨U, U', hU, hU', hc, hc', hUU⟩ := SeparatedNhds.of_isCompact_isCompact
    (isCompact_of_isDehnTwist h) (isCompact_of_isDehnTwist h') hcc
  obtain ⟨f, rfl, hf⟩ := exists_rep_supported h hU hc
  obtain ⟨f', rfl, hf'⟩ := exists_rep_supported h' hU' hc'
  have hff : Equiv.Perm.Disjoint (f : S ≃ₜ S).toEquiv (f' : S ≃ₜ S).toEquiv := fun x => by
    by_cases hx : x ∈ U
    exacts [.inr (hf' x (disjoint_left.1 hUU hx)), .inl (hf x hx)]
  refine congrArg (QuotientGroup.mk : diffeoGroup o P → Mod o P) (a₁ := f * f') (a₂ := f' * f)
    (Subtype.ext (Homeomorph.ext fun x => ?_))
  exact DFunLike.congr_fun hff.commute.eq x

end StatementNotions
