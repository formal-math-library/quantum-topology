/-
The collar of a family of germs of tangles of the bigon is a family of germs.
-/
import Canon.Lemmas.Skein.BigonCollarGerm
import Canon.Lemmas.Skein.BigonCollarImm
import Canon.Lemmas.Skein.BigonCollarInj

/-!
# The collar of a family of germs is a family of germs

For small widths the collar (`Skein.Bigon.collarArc`, `Skein.Bigon.collarClosed`) of a family of
germs of tangles of the thickened strip is a family of germs, along every smooth path of widths,
collar times and times: `Skein.Bigon.exists_collarWidth`.  The collar is immersed along the cores
(`Skein.Bigon.exists_pos_forall_injective_mfderivWithin_collar`), its cores are embedded
(`Skein.Bigon.exists_pos_forall_injective_collar`), and the other clauses of a germ hold for
every width (`Skein.Bigon.isTangleGerm_collar`).
-/

open scoped Manifold ContDiff
open Set Skein.KRel

noncomputable section

namespace Skein

namespace Bigon

/-- **The collar of a family of germs is a family of germs**, along every smooth path of
widths, collar times and times, for small widths. -/
theorem exists_collarWidth {n m : ℕ} {C : ℝ → Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {A : ℝ → Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (h : IsTangleGermFamily ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) C A) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ δ ϑ υ : ℝ → ℝ, ContDiff ℝ ∞ δ → ContDiff ℝ ∞ ϑ →
      ContDiff ℝ ∞ υ → (∀ v, δ v ∈ Ioc 0 δ₀) → (∀ v, ϑ v ∈ Icc (0 : ℝ) 1) →
      (∀ v, υ v ∈ Icc (0 : ℝ) 1) →
      IsTangleGermFamily ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
        (fun v i => collarClosed (ϑ v) (C (υ v) i))
        (fun v j => collarArc (δ v) (ϑ v) (A (υ v) j)) := by
  obtain ⟨δ₁, hδ₁, hδ₁1, himm⟩ := exists_pos_forall_injective_mfderivWithin_collar h
  obtain ⟨δ₂, hδ₂, hδ₂1, hinj⟩ := exists_pos_forall_injective_collar h
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, (min_le_left _ _).trans hδ₁1,
    fun δ ϑ υ hδ hϑ hυ hδmem hϑmem hυmem => ⟨fun i => ?_, fun j => ?_, fun v _ => ?_⟩⟩
  · exact contMDiff_collarClosed_family (C := fun u => C u i) (h.contMDiff i) hϑ hυ
  · exact contMDiffOn_collarArc_family (A := fun u => A u j) (h.contMDiffOn j) hδ hϑ hυ
      fun v => ⟨(hδmem v).1.le, (hδmem v).2.trans ((min_le_left _ _).trans hδ₁1)⟩
  · have hd1 : δ v ∈ Ioc 0 δ₁ := ⟨(hδmem v).1, (hδmem v).2.trans (min_le_left _ _)⟩
    have hd2 : δ v ∈ Ioc 0 δ₂ := ⟨(hδmem v).1, (hδmem v).2.trans (min_le_right _ _)⟩
    obtain ⟨hi1, hi2⟩ := hinj (δ v) hd2 (ϑ v) (hϑmem v) (υ v) (hυmem v)
    exact isTangleGerm_collar (h.isTangleGerm (hυmem v)) ⟨hd1.1, hd1.2.trans hδ₁1⟩ (ϑ v)
      (himm (δ v) hd1 (ϑ v) (hϑmem v) (υ v) (hυmem v)) hi1 hi2

end Bigon

end Skein
