import Canon.Bridge.Proofs.PL.Orientable
import Canon.Manifold3.SphereTheorem.Statements
import Canon.Other.Proofs.Manifold.SphereTheorem.Proofs

/-!
# The sphere theorem: proof

* `Manifold3.sphere_theorem_proved`: an orientable piecewise-linear 3-manifold with nontrivial
  second homotopy group contains an embedded piecewise-linear sphere that is not null-homotopic.
-/

open scoped Manifold

namespace Manifold3

/-- **The sphere theorem, proved.**

Route: the theorem is quoted by the sources without proof. `Canon.sphere_theorem_proved` proves it
by cuts of the universal covering, without the towers that Papakyriakopoulos and Whitehead build
over a singular sphere. An essential sphere gives a cut with two large sides, by cocycles on a
triangulation in place of the Hurewicz theorem, in
`Canon.SphereTheorem.IsCoveredPolyhedron.exists_isLargeCut`; one nested with its translates is
`Canon.SphereTheorem.IsCoveredPolyhedron.exists_nested_isLargeCut`; the closed surface that it gives
is `Canon.SphereTheorem.IsCoveredPolyhedron.exists_isSeparatingSurface`. The loop theorem,
`Canon.exists_isPLDiscIn_isEssential`, whose own proof does climb a tower of double coverings over a
disc, compresses this surface in `Canon.SphereTheorem.IsSeparatingSurface.exists_injective` until it
is injective on fundamental groups, hence a sphere by
`Canon.SphereTheorem.IsSeparatingSurface.exists_bijOn_plSphere`. The theorem is carried over by
`PL.IsPLManifold.toOther`, `PL.IsOrientableB.isOrientableManifold`, `PL.isPLMap_domRestrict` and
`Canon.plSphere_eq_sphere`; the orientation of the charts becomes local degree `1` by
`PL.isOrientationPreservingAt_of_affine_selection`. -/
theorem sphere_theorem_proved {M : Type*} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [PL.IsPLManifold (𝓡∂ 3) M] (hM : PL.IsOrientableB (𝓡∂ 3) M) (x : M)
    (hπ : Nontrivial (HomotopyGroup.Pi 2 M x)) :
    ∃ g : C(Metric.sphere (0 : Fin 3 → ℝ) 1, M),
      PL.IsPLMap (𝓡∂ 3) g ∧ Function.Injective g ∧ ¬ g.Nullhomotopic := by
  have : Canon.IsPLManifold (𝓡∂ 3) M := PL.IsPLManifold.toOther
  obtain ⟨f, ⟨hf, hfe⟩, γ, hγ, hne⟩ :=
    Canon.sphere_theorem_proved M hM.isOrientableManifold ⟨x, hπ⟩
  have hγf : ⇑γ = (Canon.plSphere 2).domRestrict f := funext hγ
  rw [← Canon.plSphere_eq_sphere]
  exact ⟨γ, hγf ▸ PL.isPLMap_domRestrict hf, hγf ▸ hfe.injective, hne⟩

end Manifold3
