/-
Blobs in a one-dimensional manifold that lies in the line.
-/
import Canon.BlobComplex.Glued
import Canon.Lemmas.BlobComplex.Stages

/-!
# Blobs in the line

A ball component of a stage is injective away from its boundary.  If the manifold has dimension
one and maps continuously and injectively to the line, its two ends cannot go to one point either,
by the intermediate value theorem.  So every blob is an embedded ball with its set of points, and
blobs that may be glued to themselves add nothing.

## Main results

* `QuantisationTheory.GluedBlob.isBlobAt_of_line`: every glued blob in the line is embedded.
* `QuantisationTheory.GluedBlob.exists_isBlobAt_of_mem`: so are all blobs of a diagram.
-/

noncomputable section

open Set BlobComplex

namespace QuantisationTheory.GluedBlob

/-- A continuous function on an interval that takes no interior value twice takes different
values at the ends. -/
theorem ne_ends {h : ℝ → ℝ} (hc : ContinuousOn h (Icc (-1) 1))
    (hinj : ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, h x = h y → x = y) :
    h (-1) ≠ h 1 := fun heq => by
  have h0 : h 0 ≠ h 1 := fun e => zero_ne_one (hinj 0 (by norm_num) 1 (by norm_num) e)
  have hc0 : ContinuousOn h (Icc (-1) 0) := hc.mono (Icc_subset_Icc le_rfl (by norm_num))
  have hc1 : ContinuousOn h (Icc 0 1) := hc.mono (Icc_subset_Icc (by norm_num) le_rfl)
  set v := (h 0 + h 1) / 2 with hv
  obtain ⟨⟨a, ha, hav⟩, b, hb, hbv⟩ : v ∈ h '' Ioo (-1) 0 ∧ v ∈ h '' Ioo 0 1 := by
    rcases h0.lt_or_gt with hlt | hlt
    · exact ⟨intermediate_value_Ioo' (by norm_num) hc0 ⟨by linarith, by linarith⟩,
        intermediate_value_Ioo (by norm_num) hc1 ⟨by linarith, by linarith⟩⟩
    · exact ⟨intermediate_value_Ioo (by norm_num) hc0 ⟨by linarith, by linarith⟩,
        intermediate_value_Ioo' (by norm_num) hc1 ⟨by linarith, by linarith⟩⟩
  have := hinj a ⟨ha.1, ha.2.trans one_pos⟩ b ⟨by linarith [hb.1], hb.2.le⟩ (hav.trans hbv.symm)
  linarith [ha.2, hb.1]

variable {M : Manifold 1} {g : M → ℝ}

/-- In a manifold in the line the ball of every blob is mapped injectively: the blob is the
embedded ball with the same points. -/
theorem isBlobAt_of_line (hg : Continuous g) (hg' : Function.Injective g)
    {M₀ Z P R : Manifold 1} {h : GluingSequence M₀ M} {B : GluedBlob M}
    {d₁ : GluingSequence M₀ Z} {d₂ : GluingSequence Z M} {e : P.sum R ≃ₜ Z}
    (hat : IsGluedBlobAt h B d₁ d₂ e) : IsBlobAt h (blobSupport B) d₁ d₂ e := by
  refine ⟨hat.1, hat.2.1, ?_, hat.blobSupport_eq.symm⟩
  obtain ⟨ψ⟩ := hat.2.1
  have hint : ∀ p q : P, p ∉ TopManifold.boundary 1 P →
      d₂.proj (e (Sum.inl p)) = d₂.proj (e (Sum.inl q)) → p = q := fun p q hp hpq =>
    Sum.inl_injective (e.injective (d₂.eq_of_proj_eq (fun hb => hp
      ((TopManifold.mem_boundary_iff_of_isOpenEmbedding
        (e.isOpenEmbedding.comp Topology.IsOpenEmbedding.inl) p).1 hb)) hpq))
  let pt : ℝ → Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := fun t =>
    ⟨EuclideanSpace.single 0 (projIcc (-1 : ℝ) 1 (by norm_num) t : ℝ), by
      simpa using abs_le.2 (projIcc (-1 : ℝ) 1 (by norm_num) t).2⟩
  have hpt : ∀ t ∈ Icc (-1 : ℝ) 1, (pt t : EuclideanSpace ℝ (Fin 1)) 0 = t := fun t ht => by
    simp [pt, projIcc_of_mem _ ht]
  have hsurj : ∀ x, ∃ t ∈ Icc (-1 : ℝ) 1, pt t = x := fun x => by
    have hx : |(x : EuclideanSpace ℝ (Fin 1)) 0| ≤ 1 := by
      simpa [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs] using mem_closedBall_zero_iff.1 x.2
    refine ⟨(x : EuclideanSpace ℝ (Fin 1)) 0, abs_le.1 hx, Subtype.ext ?_⟩
    ext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact hpt _ (abs_le.1 hx)
  let f : ℝ → ℝ := fun t => g (d₂.proj (e (Sum.inl (ψ.symm (pt t)))))
  have hf : Continuous f := hg.comp (d₂.proj.continuous.comp (e.continuous.comp
    (continuous_inl.comp (ψ.symm.continuous.comp (((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => by
        obtain rfl : i = 0 := Subsingleton.elim _ _
        simpa using continuous_projIcc.subtype_val)).subtype_mk _)))))
  have key : ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, f s = f t → s = t := by
    intro s hs t ht hst
    have := hint _ _ (fun hb => ?_) (hg' hst)
    · rw [← hpt s (Ioo_subset_Icc_self hs), ← hpt t ht, ψ.symm.injective this]
    · rw [← TopManifold.mem_boundary_iff_of_isOpenEmbedding ψ.isOpenEmbedding,
        ψ.apply_symm_apply, TopManifold.boundary_closedBall] at hb
      have h1 : |(pt s : EuclideanSpace ℝ (Fin 1)) 0| = 1 := by
        simpa [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs] using hb
      rw [hpt s (Ioo_subset_Icc_self hs)] at h1
      linarith [abs_lt.2 hs]
  intro p q hpq
  obtain ⟨s, hs, hsp⟩ := hsurj (ψ p)
  obtain ⟨t, ht, htq⟩ := hsurj (ψ q)
  have hst : f s = f t := by simp only [f, hsp, htq, ψ.symm_apply_apply]; exact congrArg g hpq
  refine ψ.injective (hsp ▸ htq ▸ congrArg pt ?_)
  rcases hs.1.lt_or_eq with h1 | h1
  · rcases hs.2.lt_or_eq with h2 | h2
    · exact key s ⟨h1, h2⟩ t ht hst
    · rcases ht.1.lt_or_eq with h3 | h3
      · rcases ht.2.lt_or_eq with h4 | h4
        · exact (key t ⟨h3, h4⟩ s hs hst.symm).symm
        · rw [h2, h4]
      · exact absurd (by rw [← h3, h2] at hst; exact hst.symm) (ne_ends hf.continuousOn key)
  · rcases ht.2.lt_or_eq with h4 | h4
    · rcases ht.1.lt_or_eq with h3 | h3
      · exact (key t ⟨h3, h4⟩ s hs hst.symm).symm
      · rw [← h1, ← h3]
    · exact absurd (by rw [← h1, h4] at hst; exact hst) (ne_ends hf.continuousOn key)

/-- In a manifold in the line every blob of a diagram with non-zero field is an embedded ball. -/
theorem exists_isBlobAt_of_mem (hg : Continuous g) (hg' : Function.Injective g)
    {S : SystemOfFields 1} {K : Type*} [CommRing K] (U : S.LocalRelations K)
    {c : S.Field M.boundary} {m : ℕ} {B : Fin m → GluedBlob M} {x : S.LinearFields K M}
    (hx : x ∈ U.gluedBlobLabels M c B) (hne : x ≠ 0) (i : Fin m) :
    ∃ (M₀ Z P R : Manifold 1) (h : GluingSequence M₀ M) (d₁ : GluingSequence M₀ Z)
      (d₂ : GluingSequence Z M) (e : P.sum R ≃ₜ Z),
      IsGluedBlobAt h (B i) d₁ d₂ e ∧ IsBlobAt h (blobSupport (B i)) d₁ d₂ e := by
  by_contra hno
  refine hne ((Submodule.mem_bot K).1 (Submodule.span_le.2 ?_ hx))
  rintro y ⟨-, -, M₀, h, -, hh, -⟩
  obtain ⟨Z, P, R, d₁, d₂, e, hat⟩ := hh i
  exact absurd ⟨M₀, Z, P, R, h, d₁, d₂, e, hat, isBlobAt_of_line hg hg' hat⟩ hno

end QuantisationTheory.GluedBlob

end
