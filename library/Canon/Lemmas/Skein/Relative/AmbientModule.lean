import Canon.Lemmas.Skein.Relative.Ambient.Isotopy
import Canon.Lemmas.Skein.Relative.ClosedModule

/-!
# The relative skein module by ambient isotopies

The relative skein module of an oriented three-manifold with framed points on its boundary is the
quotient of the free module on the relative framed links by their ambient isotopies that fix the
boundary and by the two skein relations.

## Main results

* `Skein.RelSkeinModule.existsUnique_linearMap_iff`
-/

open Set

open scoped Manifold ContDiff

namespace Skein

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 3) W] [T2Space W]
  [IsManifold (𝓡∂ 3) ∞ W] {k : ℕ} {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- **The relative skein module by ambient isotopies and skein relations.** A function of the
relative framed links of an oriented three-manifold comes from exactly one linear map on the
relative skein module if and only if it has the same value on links that an ambient isotopy fixing
the boundary carries to each other, and satisfies the two skein relations. -/
theorem RelSkeinModule.existsUnique_linearMap_iff (o : Manifold.Orientation (𝓡∂ 3) W)
    (ξ : Fin k → ℝ → W) (A : Rˣ) (Φ : RelLink (𝓡∂ 3) (univ : Set W) ξ → M) :
    (∃! f : RelSkeinModule o univ ξ R A →ₗ[R] M, ∀ L : RelLink (𝓡∂ 3) (univ : Set W) ξ,
      f (RelSkeinModule.mk o univ ξ R A L.1) = Φ L) ↔
      (∀ F : ℝ → W ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ W,
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun z : ℝ × W => F z.1 z.2) →
        (∀ x, F 0 x = x) → (∀ u, ∀ x ∈ (𝓡∂ 3).boundary W, F u x = x) →
        ∀ L L' : RelLink (𝓡∂ 3) (univ : Set W) ξ, F 1 '' L.1 = L'.1 → Φ L = Φ L') ∧
      (∀ Lp L0 Li : RelLink (𝓡∂ 3) (univ : Set W) ξ, IsRelSkeinTriple o univ ξ Lp.1 L0.1 Li.1 →
        Φ Lp = (A : R) • Φ L0 + ((A⁻¹ : Rˣ) : R) • Φ Li) ∧
      ∀ L L' : RelLink (𝓡∂ 3) (univ : Set W) ξ, IsRelTrivialUnion o univ ξ L.1 L'.1 →
        Φ L' = -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • Φ L) := by
  classical
  constructor
  · rintro ⟨f, hf, -⟩
    refine ⟨fun F hF h0 hb L L' h => ?_, fun Lp L0 Li h => ?_, fun L L' h => ?_⟩
    · rw [← hf, ← hf, RelSkeinModule.mk_eq_mk_of_relIsotopic o univ ξ R A
        (relIsotopic_iff_exists_ambient.2 ⟨F, hF, h0, hb, h⟩)]
    · rw [← hf, ← hf, ← hf, RelSkeinModule.mk_eq_of_isRelSkeinTriple o univ ξ R A h, map_add,
        map_smul, map_smul]
    · rw [← hf, ← hf, RelSkeinModule.mk_eq_of_isRelTrivialUnion o univ ξ R A h, map_neg, map_smul]
  · rintro ⟨hiso, htriple, hunion⟩
    let Ψ (L : Set W) : M := if h : IsRelLink (𝓡∂ 3) univ ξ L then Φ ⟨L, h⟩ else 0
    have hΨ (L : RelLink (𝓡∂ 3) (univ : Set W) ξ) : Ψ L.1 = Φ L := dif_pos L.2
    have h1 (L L' : Set W) (h : RelBandIsotopic (𝓡∂ 3) univ ξ L L') : Ψ L = Ψ L' := by
      obtain ⟨F, hF, h0, hb, h1⟩ := relIsotopic_iff_exists_ambient.1
        (Relation.EqvGen.rel (⟨L, h.isRelLink_fst⟩ : RelLink (𝓡∂ 3) (univ : Set W) ξ)
          ⟨L', h.isRelLink_snd⟩ h)
      exact (hΨ ⟨L, _⟩).trans ((hiso F hF h0 hb _ _ h1).trans (hΨ ⟨L', _⟩).symm)
    obtain ⟨f, hf, huniq⟩ := RelSkeinModule.existsUnique_linearMap (o := o) (A := A) Ψ h1
      (fun Lp L0 Li h => by
        have := htriple ⟨Lp, h.isRelLink_pos⟩ ⟨L0, h.1⟩ ⟨Li, h.2.1⟩ h
        rwa [← hΨ, ← hΨ, ← hΨ] at this)
      (fun L L' h => by
        have := hunion ⟨L, h.1⟩ ⟨L', h.2.1⟩ h
        rwa [← hΨ, ← hΨ] at this)
    exact ⟨f, fun L => (hf L.1 L.2).trans (hΨ L), fun g hg => huniq g fun L hL =>
      (hg ⟨L, hL⟩).trans (hΨ ⟨L, hL⟩).symm⟩

end Skein
