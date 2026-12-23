import Canon.Bridge.Proofs.CGP.State.Translation
import Canon.CGP.DegreeCylinder
import Canon.Lemmas.CGP.DegreeCylinderValue

/-!
# Degree cylinders: the two definitions agree

`CGP.DecoratedSurface.degreeCylinder` is the set of the decorated cobordisms that represent the
degree cylinder `Id_S^φ`, `Canon.DecoratedSurface.degreeCylinder` one decorated cobordism of the
other presentation. Classes of cobordisms change their sign between the two presentations. So the
cobordisms that represent `Id_S^φ` in the second presentation are, up to diffeomorphism, the
images of those in the first, with `-φ` in place of `φ`:
`SharedLemmasB.isDiffeomorphic_degreeCylinder_iff`.
-/

namespace SharedLemmasB

open CGP

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]

/-- **The degree cylinders.** A decorated cobordism of the other presentation is diffeomorphic to
the degree cylinder of `-φ` there exactly when it is diffeomorphic to the image of a degree
cylinder of `φ`. -/
theorem isDiffeomorphic_degreeCylinder_iff (S : DecoratedSurface r)
    (φ : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (W : Canon.DecoratedCobordism S.toOther S.toOther) :
    W.IsDiffeomorphic (S.toOther.degreeCylinder fun i => -φ i) ↔
      ∃ M ∈ S.degreeCylinder φ, W.IsDiffeomorphic M.toOther := by
  refine ⟨fun h => ?_, fun ⟨M, hM, h⟩ => h.trans (isDiffeomorphic_toOther_degreeCylinder S φ M hM)⟩
  obtain ⟨M, hM⟩ := DecoratedCobordism.exists_isDegreeCylinder S φ
  exact ⟨M, hM, h.trans (isDiffeomorphic_toOther_degreeCylinder S φ M hM).symm⟩

end SharedLemmasB
