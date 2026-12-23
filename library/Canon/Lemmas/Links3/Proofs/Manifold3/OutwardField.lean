import Canon.Lemmas.Links3.Manifold3.OutwardLine
import Canon.Lemmas.Links3.Manifold3.StraightField
import Canon.Lemmas.Links3.Proofs.Manifold3.TorusEndedManifold
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.OutwardField
import Canon.Published3.Manifold3.OutwardField

/-!
# Outward fields on manifolds with torus ends

* `isOutwardField`, `exists_toFun_eq_iff`: the outward fields of the proofs are those which run
  straight out of the ends.
* `exists_deformation`: every outward field is deformed to one of them.
-/

namespace Published3.Links.OutwardField

open SeibergWitten.TorsionSide Manifold
open scoped Manifold ContDiff

/-- The direction along an end. -/
theorem endDirection_eq (P : TorusManifold) (i : Fin P.numEnds) (p : (Circle × Circle) × ℝ) :
    (TorusEnds.equiv P).2.endDirection i p =
      mfderiv endModel (𝓡 3) (P.torusEnd i) p (endDirection p) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) endModel (fun t : ℝ => (p.1, t)) p.2
      ((0 : TangentSpace 𝓘(ℝ, ℝ) p.2 →L[ℝ] TangentSpace ((𝓡 1).prod (𝓡 1)) p.1).prod
        (ContinuousLinearMap.id ℝ ℝ)) :=
    (hasMFDerivAt_const p.1 p.2).prodMk (hasMFDerivAt_id p.2)
  have h2 : HasMFDerivAt endModel (𝓡 3) (P.torusEnd i) (p.1, p.2)
      (mfderiv endModel (𝓡 3) (P.torusEnd i) p) :=
    ((P.isLocalDiffeomorph_torusEnd i).contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
  exact DFunLike.congr_fun (h2.comp p.2 h1).mfderiv (1 : ℝ)

/-- The outward fields of the proofs are outward. -/
theorem isOutwardField {P : TorusManifold} (Q : P.OutwardField) :
    (TorusEnds.equiv P).2.IsOutwardField Q.toFun :=
  TorusEndedManifold.isOutwardField_of_eq_line Q.contMDiff Q.ne_zero ⟨Q.bound,
    fun i p hp => (Q.apply_torusEnd i p hp).trans (endDirection_eq P i p).symm⟩

/-- They are the outward fields which from some point on are the coordinate direction along the
ends. -/
theorem exists_toFun_eq_iff (P : TorusManifold) (v : P.Field) :
    (∃ Q : P.OutwardField, Q.toFun = v) ↔ (TorusEnds.equiv P).2.IsOutwardField v ∧
      ∃ c : ℝ, ∀ i p, c ≤ p.2 → v (P.torusEnd i p) = (TorusEnds.equiv P).2.endDirection i p := by
  constructor
  · rintro ⟨Q, rfl⟩
    exact ⟨isOutwardField Q, Q.bound, fun i p hp =>
      (Q.apply_torusEnd i p hp).trans (endDirection_eq P i p).symm⟩
  · rintro ⟨h, c, hc⟩
    exact ⟨⟨v, h.contMDiff, h.ne_zero, c, fun i p hp => (hc i p hp).trans (endDirection_eq P i p)⟩,
      rfl⟩

/-- Every outward field is deformed to one of them through outward fields. -/
theorem exists_deformation {P : TorusManifold}
    {v : ∀ x : (TorusEnds.equiv P).2.carrier, TangentSpace (𝓡 3) x}
    (h : (TorusEnds.equiv P).2.IsOutwardField v) :
    ∃ v' : ∀ x : (TorusEnds.equiv P).2.carrier, TangentSpace (𝓡 3) x,
      (∃ Q : P.OutwardField, Q.toFun = v') ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (TorusEnds.equiv P).2.IsOutwardField fun x => (1 - s) • v x + s • v' x := by
  obtain ⟨v', h1, h2⟩ := TorusEndedManifold.exists_straight h
  exact ⟨v', (exists_toFun_eq_iff P v').2 ⟨by simpa using h2 1 ⟨zero_le_one, le_rfl⟩, h1⟩, h2⟩

end Published3.Links.OutwardField
