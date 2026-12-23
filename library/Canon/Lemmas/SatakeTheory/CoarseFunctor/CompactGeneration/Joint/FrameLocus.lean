import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.FrameLength
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.TargetCharts

/-!
# The open locus without first cohomology and the lengths of frames

The locus of a family where a twist has no first cohomology is cut out by finitely many functions.
Where one of them is invertible the next twist has a frame of the length of the frames at this
twist.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.IsFrameLength.exists_openLocus`
-/

noncomputable section

universe u

open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation

namespace SatakeTheory.CoarseFunctor.Joint

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {C : TwoChartCurve k} {n : ℕ} {c : Fin n → Fin n → H} {m : ℤ} {a : ℕ}

/-- **The open locus without first cohomology** with frames of the length of the twist. -/
theorem IsFrameLength.exists_openLocus (hc : FDComod.IsComatrix (k := k) c)
    (hdet : (Matrix.of c).det = 1) (ha : IsFrameLength C c m a) {R : Type u} [CommRing R]
    [Algebra k R] [Algebra.FiniteType k R] (T : TwoChartTorsor H C R) : ∃ s : Finset R,
      (∀ {S : Type u} [CommRing S] [Algebra k S] {f : R →ₐ[k] S} {T' : TwoChartTorsor H C S},
        TwoChartTorsor.Hom f T T' →
          (Function.Surjective (T'.cech c (m - 1)) ↔ Ideal.span (f '' s) = ⊤)) ∧
        ∀ g ∈ s, ∀ {S : Type u} [CommRing S] [Algebra k S] {f : R →ₐ[k] S}
          {T' : TwoChartTorsor H C S}, TwoChartTorsor.Hom f T T' → IsUnit (f g) →
            ∃ v : Fin a → T'.P₀.rows c × T'.P₁.rows c, T'.IsFrame c m v := by
  obtain ⟨a₀, ha₀⟩ := Presentation.exists_openLocus C hc hdet m
  obtain ⟨s, hs, hfr⟩ := ha₀ T
  by_cases h : a = a₀
  · exact h ▸ ⟨s, hs, hfr⟩
  -- no family over a field has no first cohomology
  refine ⟨∅, fun {S} _ _ f T' h' ↦ ⟨fun hT ↦ ?_, fun h₀ ↦ ?_⟩, by simp⟩
  · by_contra hne
    obtain ⟨q, hq, -⟩ := Ideal.exists_le_maximal _ hne
    let _ := Ideal.Quotient.field q
    obtain ⟨F, ⟨g⟩⟩ := T'.exists_hom (Ideal.Quotient.mkₐ k q)
    have hF := g.surjective_cech hc hT
    have key {s : Set (S ⧸ q)} (hs : Ideal.span s = ⊤) : ∃ x ∈ s, IsUnit x := by
      by_contra! h
      refine bot_ne_top ((Ideal.span_eq_bot.2 fun x hx ↦ ?_).symm.trans hs)
      by_contra hx₀
      exact h x hx (isUnit_iff_ne_zero.2 hx₀)
    obtain ⟨t, ht, hft⟩ := ha F hF
    obtain ⟨x, hx, hxu⟩ := key ht
    obtain ⟨v, hv⟩ := hft x hx (f := AlgHom.id k _) (.id F) hxu
    obtain ⟨_, ⟨x', hx', rfl⟩, hxu'⟩ := key ((hs (g.comp h')).1 hF)
    obtain ⟨v', hv'⟩ := hfr x' hx' (g.comp h') hxu'
    have e := hv.length_add (j := 0) hc (TwoChartTorsor.surjective_cech_mono hF (by omega))
      (v' := v') (by simpa using hv')
    have : Subsingleton (C.A₁ ⧸ Ideal.span {C.s ^ 0}) := by
      rw [pow_zero, Ideal.span_singleton_one]
      exact Ideal.Quotient.subsingleton_iff.2 rfl
    rw [Module.finrank_zero_of_subsingleton, mul_zero, add_zero] at e
    exact h e.symm
  · rw [Finset.coe_empty, Set.image_empty, Ideal.span_empty] at h₀
    have := subsingleton_of_bot_eq_top h₀
    exact (hs h').2 (Subsingleton.elim _ _)

end SatakeTheory.CoarseFunctor.Joint
