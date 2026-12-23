import Canon.Lemmas.Manifold.LocalDiffeomorphCancel
import Canon.Lemmas.FurtherProofs.Excision.Proofs.Double

/-!
# The standard cobordism of an excision is unique

Two standard cobordisms of an excision along tori are diffeomorphic by one diffeomorphism that
respects the two pieces, the line times the complement of the tori and the neck.

## Main results

* `FarTopology.Excision.TorusExcision.StandardCobordism.existsUnique_diffeomorph`
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace FarTopology.Excision.TorusExcision.StandardCobordism

variable {X X' : TwistedLink} {D : TorusExcision X X'} (S S' : D.StandardCobordism)

/-- Between two standard cobordisms there is a smooth map that respects the two pieces. -/
theorem exists_contMDiff :
    ∃ f : S.W → S'.W, ContMDiff (𝓡 4) (𝓡 4) ∞ f ∧
      (∀ t, ∀ y ∉ D.tori, f (S.body (t, y)) = S'.body (t, y)) ∧
      ∀ q, f (S.neck q) = S'.neck q := by
  have glue {p : ℝ × X.Y} (hp : p.2 ∉ D.tori) {q : (Circle × Circle) × ℂ}
      (h : S.body p = S.neck q) : S'.body p = S'.neck q := by
    obtain ⟨h₁, h₂⟩ := S.eq_of_body_eq_neck hp h
    rw [h₂]
    exact (S'.neck_eq _ _ h₁).symm
  have H (w : S.W) : ∃ w' : S'.W, (∀ p : ℝ × X.Y, p.2 ∉ D.tori → S.body p = w → S'.body p = w') ∧
      ∀ q, S.neck q = w → S'.neck q = w' := by
    obtain ⟨p, hp, rfl⟩ | ⟨q, rfl⟩ := S.cover.ge (mem_univ w)
    · exact ⟨S'.body p, fun p' hp' h => congrArg _ (S.injOn_body ⟨trivial, hp'⟩ hp h),
        fun q h => (glue hp.2 h.symm).symm⟩
    · exact ⟨S'.neck q, fun p hp h => glue hp h, fun q' h => congrArg _ (S.injective_neck h)⟩
  choose f hb hn using H
  have hT : IsClosed D.tori := isClosed_tori D
  refine ⟨f, fun w => ?_, fun t y hy => (hb _ _ hy rfl).symm, fun q => (hn _ _ rfl).symm⟩
  obtain ⟨p, hp, rfl⟩ | ⟨q, rfl⟩ := S.cover.ge (mem_univ w)
  · refine (S.isLocalDiffeomorphOn_body ⟨p, hp⟩).contMDiffAt_of_comp
      ((S'.isLocalDiffeomorphOn_body ⟨p, hp⟩).contMDiffAt.congr_of_eventuallyEq ?_)
    filter_upwards [(isOpen_univ.prod hT.isOpen_compl).mem_nhds hp] with p' hp'
    exact (hb _ _ hp'.2 rfl).symm
  · refine (S.isLocalDiffeomorph_neck q).contMDiffAt_of_comp
      ((S'.isLocalDiffeomorph_neck q).contMDiffAt.congr_of_eventuallyEq ?_)
    exact Filter.Eventually.of_forall fun q' => (hn _ _ rfl).symm

/-- **The standard cobordism of an excision is unique** up to a unique diffeomorphism that respects
the two pieces. -/
theorem existsUnique_diffeomorph :
    ∃! f : S.W ≃ₘ⟮𝓡 4, 𝓡 4⟯ S'.W,
      (∀ t, ∀ y ∉ D.tori, f (S.body (t, y)) = S'.body (t, y)) ∧ ∀ q, f (S.neck q) = S'.neck q := by
  obtain ⟨f, hf, hb, hn⟩ := S.exists_contMDiff S'
  obtain ⟨g, hg, hb', hn'⟩ := S'.exists_contMDiff S
  refine ⟨⟨⟨f, g, fun w => ?_, fun w => ?_⟩, hf, hg⟩, ⟨hb, hn⟩, fun f' h => ?_⟩
  · obtain ⟨p, hp, rfl⟩ | ⟨q, rfl⟩ := S.cover.ge (mem_univ w)
    · exact (congrArg g (hb _ _ hp.2)).trans (hb' _ _ hp.2)
    · rw [hn, hn']
  · obtain ⟨p, hp, rfl⟩ | ⟨q, rfl⟩ := S'.cover.ge (mem_univ w)
    · exact (congrArg f (hb' _ _ hp.2)).trans (hb _ _ hp.2)
    · rw [hn', hn]
  · ext w
    obtain ⟨p, hp, rfl⟩ | ⟨q, rfl⟩ := S.cover.ge (mem_univ w)
    · exact (h.1 _ _ hp.2).trans (hb _ _ hp.2).symm
    · exact (h.2 q).trans (hn q).symm

end FarTopology.Excision.TorusExcision.StandardCobordism
