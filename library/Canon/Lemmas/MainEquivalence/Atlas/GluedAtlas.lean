import Canon.Lemmas.MainEquivalence.Atlas.CocycleAtlas
import Canon.MainEquivalence.GluedAtlas

/-!
# Atlases of bundles glued by root elements exist

The bundles for a Borel subgroup that are glued by products of root elements over an affine space
form an atlas with a square root of any line, as lines on an affine space are trivial.

## Main results

* `LanglandsStatement.TorusFrame.nonempty_gluedAtlas`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra TensorProduct

namespace LanglandsStatement.TorusFrame

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {F : SchemeTorsor P.torusGroup X} {w : TorusFrame F} {ι Y : Type u} [AddCommGroup Y]
  {D : CellDatum k H ι Λ Y}

/-- **Bundles glued by root elements** over an affine space, with a square root of a line. -/
theorem nonempty_gluedAtlas (hG : IsReductive k H) (hD : D.torus = P.torus) {n : ℕ} {i : Fin n → ι}
    (hi : ∀ t, D.P.root (i t) ∈ P.positiveRoots) (f : Fin n → w.curve.A)
    (L : StackLine (bunStack X P.ambientGroup)) : Nonempty (w.GluedAtlas D i f L) := by
  obtain ⟨a, e, ha⟩ := exists_isGluedBy_gluing hG hD hi f
    (.of k (MvPolynomial (Fin n) k)) MvPolynomial.X
  have hx : MvPolynomial.aeval (fun t ↦ e (MvPolynomial.X t)) = e.toAlgHom :=
    MvPolynomial.algHom_ext fun t ↦ by simp
  have hx' : Function.Bijective (MvPolynomial.aeval (R := k) fun t ↦ e (MvPolynomial.X t)) :=
    hx ▸ e.bijective
  let R := (bunStack X P.ambientGroup).p.obj a.groupPoint
  let e' : MvPolynomial (Fin n) k ≃ₐ[k] R := e
  have : IsDomain R := e'.symm.toMulEquiv.isDomain _
  have : UniqueFactorizationMonoid R := e'.toMulEquiv.uniqueFactorizationMonoid inferInstance
  have := L.invertible a.groupPoint
  obtain ⟨m⟩ := Module.Invertible.free_iff_linearEquiv.1
    (inferInstance : Module.Free R (L.module a.groupPoint))
  exact ⟨⟨a, _, hx', ha, .of R R, inferInstanceAs (Module.Invertible R R),
    (LinearMap.mul R R).compr₂ m.symm.toLinearMap, fun y ↦ ⟨m y ⊗ₜ 1, by simp⟩⟩⟩

end LanglandsStatement.TorusFrame
