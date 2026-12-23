/-
The skein module of projective space from the algebraic model: spanning and the quadratic
relation.
-/
import Canon.Lemmas.Skein.ProjectiveSpace.Model
import Canon.Lemmas.Skein.ProjectiveSpace.Conclusion
import Canon.Lemmas.Skein.LensSpace

/-!
# The conclusion for projective space with the orientation of the torus chart

The algebraic model `Skein.LensSkein R A 1 1 2 1` of the skein module of `L(2, 1)` is spanned by
`1 ⊗ 1` and `1 ⊗ α`, and `1 ⊗ α² = A³ (A + A⁻¹) (A² + A⁻²) (1 ⊗ 1)` in it.  A surjection of the
model onto the skein module of projective space which carries `1 ⊗ αᵏ` to the class of `k`
parallel copies of the framed core therefore gives the spanning and the relation of
`Skein.RP3.Conclusion`; linear independence is a separate input.

* `Skein.RP3.conclusion_modelOrientation`: the conclusion for the orientation
  `Skein.RP3.modelOrientation`, from the surjection and the independence.
-/

open Function

namespace Skein.RP3

/-- The conclusion for projective space with the orientation of the torus chart, from a
surjection of the algebraic model which carries `1 ⊗ αᵏ` to the class of the `k`-th cable of the
framed core, and the linear independence of the classes of the empty link and of the framed
core. -/
theorem conclusion_modelOrientation (R : Type*) [CommRing R] (A : Rˣ)
    (hΦ : ∃ Φ : LensSkein R A 1 1 2 1 →ₗ[R] SkeinModule modelOrientation R A,
      Surjective Φ ∧ ∀ k : ℕ, Φ (LensSkein.corePow R A 1 1 2 1 k) =
        SkeinModule.mk modelOrientation R A (coreCable k))
    (hli : LinearIndependent R ![SkeinModule.mk modelOrientation R A ∅,
      SkeinModule.mk modelOrientation R A coreLink])
    (hfr : coreLink.IsFramingOf coreA) (hcab : (coreCable 2).IsCableOf 2 coreLink)
    (h0 : coreCable 0 = ∅) (h1 : coreCable 1 = coreLink) :
    Conclusion modelOrientation coreA R A := by
  obtain ⟨Φ, hsurj, hΦk⟩ := hΦ
  refine ⟨coreLink, coreCable 2, hfr, hcab, hli, ?_, ?_⟩
  · have h := congrArg (Submodule.map Φ) (projective_span_corePow R A)
    rw [Submodule.map_span, Submodule.map_top, LinearMap.range_eq_top.2 hsurj, Set.image_pair,
      hΦk 0, hΦk 1, h0, h1] at h
    exact h
  · have h := congrArg Φ (projective_corePow_two R A)
    rw [map_smul, hΦk 2, hΦk 0, h0] at h
    exact h

end Skein.RP3
