/-
Ends of supported diffeotopies of a normed space are the final stages of compactly supported
isotopies.
-/
import Canon.Lemmas.Manifold.InverseDiffeomorph
import Canon.Lemmas.Port.Manifold.LocalDiffeotopy
import Canon.Manifold.CompactIsotopy

/-!
# Supported diffeotopies of a vector space

`Port.IsSupportedDiffeotopic G` asks for a smooth family of injective immersions of a normed space
that begins at the identity, ends at `G` and fixes every point outside one compact set.  Each of
these maps is onto, since its range is open and closed, so it is a diffeomorphism, and the family is
a compactly supported isotopy in the official sense `Manifold.IsCompactlySupportedIsotopy`.  Hence
the maps in question are exactly the stages at time `1` of these isotopies.  In a space of infinite
dimension both sides leave the identity only.

## Main results

* `Published3.Links.SupportedDiffeotopy.isSupportedDiffeotopic_iff`
-/

open Set Function
open scoped Manifold ContDiff Topology

namespace Published3.Links.SupportedDiffeotopy

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- An injective immersion of a normed space into itself that fixes all points outside a compact
set is a diffeomorphism. -/
theorem exists_diffeomorph {f : V → V} {C : Set V} (hC : IsCompact C) (hf : ContDiff ℝ ∞ f)
    (hfix : ∀ x ∉ C, f x = x) (hinj : Injective f) (hd : ∀ x, Injective (fderiv ℝ f x)) :
    ∃ φ : V ≃ₘ⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V, ⇑φ = f := by
  by_cases hV : FiniteDimensional ℝ V
  · have : CompleteSpace V := FiniteDimensional.complete ℝ V
    have hbd : ∀ x, Bijective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) f x) := fun x => by
      rw [mfderiv_eq_fderiv]
      exact ⟨hd x, (LinearMap.injective_iff_surjective (f := (fderiv ℝ f x).toLinearMap)).1 (hd x)⟩
    have hopen : IsOpenMap f :=
      Manifold.isOpenMap_of_bijective_mfderiv (hf.contMDiff.of_le (by simp)) hbd
    have hrange : range f = f '' C ∪ {x | f x = x} := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        by_cases hx : x ∈ C
        · exact Or.inl ⟨x, hx, rfl⟩
        · exact Or.inr (congrArg f (hfix x hx))
      · rintro (⟨x, -, rfl⟩ | h)
        · exact ⟨x, rfl⟩
        · exact ⟨y, h⟩
    have hclosed : IsClosed (range f) := by
      rw [hrange]
      exact (hC.image hf.continuous).isClosed.union (isClosed_eq hf.continuous continuous_id)
    have hsurj : range f = univ :=
      IsClopen.eq_univ ⟨hclosed, hopen.isOpen_range⟩ (range_nonempty f)
    exact Manifold.exists_diffeomorph_of_bijective_mfderiv (by simp) hf.contMDiff
      ⟨hinj, range_eq_univ.1 hsurj⟩ hbd
  · refine ⟨Diffeomorph.refl _ _ _, ?_⟩
    have hs : HasCompactSupport fun x => f x - x :=
      HasCompactSupport.intro hC fun x hx => by rw [hfix x hx, sub_self]
    have h0 :=
      (hs.eq_zero_or_finiteDimensional ℝ (hf.continuous.sub continuous_id)).resolve_right hV
    funext x
    exact (sub_eq_zero.1 (congrFun h0 x)).symm

/-- **Ends of supported diffeotopies**: a self-map of a normed space is the end of a smooth family
of injective immersions that begins at the identity and is fixed outside a compact set exactly when
it is the stage at time `1` of a compactly supported isotopy. -/
theorem isSupportedDiffeotopic_iff (G : V → V) :
    Port.IsSupportedDiffeotopic G ↔ ∃ ψ : ℝ → V ≃ₘ⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V,
      Manifold.IsCompactlySupportedIsotopy 𝓘(ℝ, V) ψ ∧ ⇑(ψ 1) = G := by
  constructor
  · rintro ⟨g, C, hC, hg, hfix, h0, rfl, hinj, hd⟩
    have hs : ∀ s, ContDiff ℝ ∞ (g s) := fun s => hg.comp (contDiff_const.prodMk contDiff_id)
    choose ψ hψ using fun s => exists_diffeomorph hC (hs s) (hfix s) (hinj s) (hd s)
    refine ⟨ψ, ⟨?_, ?_, C, hC, fun t x hx => by rw [hψ, hfix t x hx]⟩, hψ 1⟩
    · simp only [hψ]
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact hg.contMDiff
    · ext x
      rw [hψ, h0]
      rfl
  · rintro ⟨ψ, ⟨hψ, h0, C, hC, hfix⟩, rfl⟩
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hψ
    refine ⟨fun s => ψ s, C, hC, hψ.contDiff, hfix, fun q => by
      show ψ 0 q = q
      rw [h0]
      rfl, rfl,
      fun s => (ψ s).injective, fun s q => ?_⟩
    have h1 : DifferentiableAt ℝ (ψ s) q := (ψ s).contMDiff.contDiff.differentiable (by simp) q
    have h2 : DifferentiableAt ℝ (ψ s).symm (ψ s q) :=
      (ψ s).symm.contMDiff.contDiff.differentiable (by simp) _
    have e : fderiv ℝ (ψ s).symm (ψ s q) ∘L fderiv ℝ (ψ s) q = ContinuousLinearMap.id ℝ V := by
      rw [← fderiv_comp q h2 h1, show (ψ s).symm ∘ ψ s = id from funext (ψ s).symm_apply_apply,
        fderiv_id]
    exact LeftInverse.injective fun v => DFunLike.congr_fun e v

end Published3.Links.SupportedDiffeotopy
