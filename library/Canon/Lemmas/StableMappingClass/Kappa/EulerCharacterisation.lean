import Canon.Lemmas.StableMappingClass.Capping.EveryCapping
import Canon.Lemmas.StableMappingClass.FibreIntegral.CappingTransfer
import Canon.Lemmas.StableMappingClass.Kappa.CappingTransport
import Canon.Lemmas.StableMappingClass.Kappa.PullbackKernel
import Canon.Lemmas.StableMappingClass.Kappa.SignedEuler

/-!
# The vertical Euler class by its properties

Every capping of a surface of genus at least one has exactly one vertical Euler class.  The classes
pulled back along the moving point from classes of the pointed mapping class group that capping
kills are its multiples, so it is the one among them with the right value on the fibre.

## Main results

* `StableMappingClass.existsUnique_isVerticalEulerClass`: existence and uniqueness.
* `StableMappingClass.IsVerticalEulerClass.iff_isFibreValue`: the characterisation.
-/

open CategoryTheory
open scoped Manifold ContDiff

namespace StableMappingClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {g : ℕ}
  {A : Type} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) A]
  [IsManifold (𝓡 2) ∞ A] {oA : Manifold.Orientation (𝓡 2) A} {x : A}
  {cap : Surface.Mod o (∅ : Set S) →* Surface.Mod oA ({x} : Set A)}

/-- **Every capping has exactly one vertical Euler class**, for genus at least one. -/
theorem existsUnique_isVerticalEulerClass (hS : Surface.IsOfType S g 1 0) (hg : 1 ≤ g)
    [T2Space A] [CompactSpace A] {e : S → A} (he : IsGluingOn o oA e 0 1) (hx : x ∉ Set.range e)
    (hcap : IsPointedExtensionHom o oA x cap e) :
    ∃! ev : groupCohomology (Rep.trivial ℚ (bundleGroup o oA x cap) ℚ) 2,
      IsVerticalEulerClass o oA x cap ev := by
  obtain ⟨hs, t, ht, hc, hk⟩ := hcap.exact hS he hx
  obtain ⟨c, hcl⟩ := exists_isExtensionClass (k := ℚ) hs hc
    (not_isOfFinOrder_boundaryTwist hS hg ht) hk
  have h : IsVerticalEulerClass o oA x cap
      (groupCohomology.map (bundlePoint o oA x cap) (𝟙 _) 2 c) :=
    ⟨⟨e, he, hx, hcap⟩, t, c, ht, hcl, rfl⟩
  exact ⟨_, h, fun _ h' => h'.unique hS hg h⟩

/-- **The vertical Euler class by its properties**: it is the class pulled back from a class of the
pointed mapping class group killed by capping that has the right value on the fibre. -/
theorem IsVerticalEulerClass.iff_isFibreValue (hS : Surface.IsOfType S g 1 0) (hg : 1 ≤ g)
    {ev : groupCohomology (Rep.trivial ℚ (bundleGroup o oA x cap) ℚ) 2}
    (h : IsVerticalEulerClass o oA x cap ev)
    {z : FibreChain ℚ (Surface.Mod o (∅ : Set S)) (bundleGroup o oA x cap) 2} {r : ℚ}
    (hr : r ≠ 0) (hz : IsFibreValue (bundleProj o oA x cap) ev z r)
    (ev' : groupCohomology (Rep.trivial ℚ (bundleGroup o oA x cap) ℚ) 2) :
    IsVerticalEulerClass o oA x cap ev' ↔
      IsFibreValue (bundleProj o oA x cap) ev' z r ∧
        ∃ c : groupCohomology (Rep.trivial ℚ (Surface.Mod oA ({x} : Set A)) ℚ) 2,
          groupCohomology.map cap (𝟙 (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ)) 2 c = 0 ∧
            ev' = groupCohomology.map (bundlePoint o oA x cap) (𝟙 _) 2 c := by
  obtain ⟨-, t, c, -, hc, hev⟩ := id h
  constructor
  · intro h'
    obtain rfl := h.unique hS hg h'
    exact ⟨hz, c, (hc.map_eq_zero_iff c).2 ⟨1, (one_smul _ _).symm⟩, hev⟩
  · rintro ⟨hz', c', hc', hev'⟩
    obtain ⟨s, rfl⟩ := (hc.map_eq_zero_iff c').1 hc'
    obtain rfl : ev' = s • ev := by rw [hev', hev, map_smul]; rfl
    obtain rfl : s = 1 :=
      mul_right_cancel₀ hr (((hz.smul s).unique hz').trans (one_mul r).symm)
    rwa [one_smul]

end StableMappingClass
