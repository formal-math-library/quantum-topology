/-
The invariants of Witten, Reshetikhin and Turaev have exactly one value.
-/
import Canon.Bridge.Proofs.WRT.UnifiedValue
import Canon.Lemmas.HabiroRing.Injective
import Canon.Lemmas.Links3.Proofs.WRT.SO3Components

/-!
# The invariants of Witten, Reshetikhin and Turaev are well defined

The `SO(3)` invariant of a closed 3-manifold and the unified invariant of a homology sphere are given
as relations between the manifold and its values, through surgery presentations.  Each of them holds
of exactly one value: presentations exist and all of them give the same value.

## Main results

* `WRT.existsUnique_isUnifiedSurgeryValue`: the unified invariant of an integral homology sphere.
* `WRT.existsUnique_isSO3ValueOfComponents`: the `SO(3)` invariant of a closed 3-manifold.
-/

open scoped Manifold ContDiff

namespace WRT

/-- **The unified invariant is well defined**: Habiro's surgery formula has exactly one value on an
oriented integral homology sphere. -/
theorem existsUnique_isUnifiedSurgeryValue {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) :
    ∃! J : HabiroRingB, IsUnifiedSurgeryValue M o J := by
  obtain ⟨J, hJ⟩ := exists_isUnifiedSurgeryValue M o hM
  refine ⟨J, hJ, fun J' hJ' => HabiroRingB.eq_of_forall_eval_eq fun ζ hζ => ?_⟩
  obtain ⟨A, hA, hprim⟩ := exists_isPrimitiveRoot_pow_four_eq hζ
  exact (hJ.isValue_iff ζ hζ A hA hprim _).1 ((hJ'.isValue_iff ζ hζ A hA hprim _).2 rfl)

/-- **The `SO(3)` invariant is well defined**: for odd `r ≥ 3` it has exactly one value on every
closed oriented 3-manifold. -/
theorem existsUnique_isSO3ValueOfComponents (M : BordismB.ClosedOrientedManifold 3) {r : ℕ}
    (h3 : 3 ≤ r) (hr : Odd r) : ∃! t : ℂ, IsSO3ValueOfComponents r M.carrier M.orientation t := by
  simp_rw [Published3.Links.SO3.isSO3ValueOfComponents_iff]
  exact M.toOther.existsUnique_isMultiplicativeSO3RTInvariant h3 hr
    (IsSO3Value.isPrimitiveRoot_root h3)

end WRT
