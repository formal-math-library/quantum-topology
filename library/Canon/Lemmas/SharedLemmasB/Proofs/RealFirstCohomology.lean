import Canon.Bridge.Proofs.BHMV.RealCohomology
import Canon.Bridge.Proofs.Spin.ClosedCurve
import Canon.Manifold3.RealCoefficients

/-!
# First real cohomology through first homology and through the fundamental group

The first real cohomology of a space is read as the additive maps on first singular homology by
`Canon.RealFirstCohomology` and, for a path-connected space with a base point, as the
homomorphisms on the fundamental group by `Manifold3.RealFirstCohomology`.  The Hurewicz map from
loops to homology classes identifies the two.

* `SharedLemmasB.exists_realFirstCohomology_equiv`: restriction to the classes of loops is a linear
  isomorphism of the two spaces.
-/

namespace SharedLemmasB

/-- **The two forms of the first real cohomology agree.**  On a path-connected space, evaluation at
the homology classes of loops is a linear isomorphism from the additive maps on first homology to
the homomorphisms on the fundamental group. -/
theorem exists_realFirstCohomology_equiv {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    (x₀ : X) : ∃ e : Canon.RealFirstCohomology X ≃ₗ[ℝ] Manifold3.RealFirstCohomology X x₀,
      ∀ u g, e u g = u (Canon.loopClassHom x₀ g) := by
  let L : Canon.RealFirstCohomology X →ₗ[ℝ] Manifold3.RealFirstCohomology X x₀ :=
    { toFun := fun u => u.comp (Canon.loopClassHom x₀)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL : Function.Bijective L := by
    refine ⟨fun u v h => AddMonoidHom.ext fun c => ?_, fun v => ?_⟩
    · obtain ⟨a, rfl⟩ := (Canon.loopClassEquiv x₀).surjective c
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective a.toMul
      obtain rfl : Additive.ofMul (Abelianization.of g) = a := congrArg Additive.ofMul hg
      rw [Canon.loopClassEquiv_of]
      exact DFunLike.congr_fun h (Additive.ofMul g)
    · let w : Additive (Abelianization (FundamentalGroup X x₀)) →+ ℝ :=
        MonoidHom.toAdditiveLeft (Abelianization.lift (AddMonoidHom.toMultiplicativeRight v))
      refine ⟨w.comp (Canon.loopClassEquiv x₀).symm.toAddMonoidHom, AddMonoidHom.ext fun g => ?_⟩
      change w ((Canon.loopClassEquiv x₀).symm (Canon.loopClassHom x₀ (Additive.ofMul g.toMul))) = _
      rw [← Canon.loopClassEquiv_of, AddEquiv.symm_apply_apply]
      rfl
  exact ⟨LinearEquiv.ofBijective L hL, fun _ _ => rfl⟩

end SharedLemmasB
