import Canon.Bridge.Proofs.Knot.Link
import Canon.Lemmas.Knot.ParametrizedBridge

/-!
# The two sets of knot types

`KnotType` is the set of smooth embeddings of the circle in `ℝ³` up to orientation preserving
reparametrization and isotopy, `Canon.KnotType` that of injective closed curves of period one up to
ambient isotopy.  The two are the same set (`existsUnique_knotTypeEquiv`): the class of a curve of
period `2π` corresponds to that of the curve run through in time one.
-/

open Real Knot

open scoped Manifold

namespace SharedLemmasB

/-- Every knot of period one is one of period `2π` run through in time one. -/
theorem toPeriodOneKnot_surjective : Function.Surjective
    (Link.toPeriodOneKnot : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 → Canon.Knot) := by
  rintro ⟨⟨n, γ, h₁, h₂, h₃, h₄⟩, h⟩
  obtain rfl : n = 1 := h
  refine ⟨Link.ofPeriodOne ⟨1, γ, h₁, h₂, h₃, h₄⟩ (Equiv.refl _), Subtype.ext ?_⟩
  change Canon.Link.mk 1 _ _ _ _ _ = Canon.Link.mk 1 _ _ _ _ _
  congr 1
  funext i t
  change γ i ((2 * π)⁻¹ * (2 * π * t)) = γ i t
  rw [inv_mul_cancel_left₀ (by positivity)]

/-- The two sets of knot types are the same: the class of a curve of period `2π` corresponds to the
class of the curve run through in time one. -/
theorem existsUnique_knotTypeEquiv : ∃! e : KnotType ≃ Canon.KnotType,
    ∀ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, e K.knotType = K.toPeriodOneKnot.type := by
  choose K hK using Link.knotType_surjective
  have key (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
      (K L.knotType).toPeriodOneKnot.type = L.toPeriodOneKnot.type :=
    Link.type_toPeriodOneKnot_eq_iff.2 (Link.knotType_eq_iff.1 (hK _))
  refine ⟨.ofBijective (fun T => (K T).toPeriodOneKnot.type) ⟨fun T T' h => ?_, fun T => ?_⟩, key,
    fun e he => Equiv.ext fun T => (congrArg e (hK T)).symm.trans (he _)⟩
  · exact (hK T).symm.trans ((Link.knotType_eq_iff.2
      (Link.type_toPeriodOneKnot_eq_iff.1 h)).trans (hK T'))
  · obtain ⟨L, rfl⟩ := Quotient.exists_rep T
    obtain ⟨L, rfl⟩ := toPeriodOneKnot_surjective L
    exact ⟨L.knotType, key L⟩

end SharedLemmasB
