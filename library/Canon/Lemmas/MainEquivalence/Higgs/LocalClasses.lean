import Canon.Lemmas.MainEquivalence.Covectors.AdjointForms
import Canon.Lemmas.MainEquivalence.Higgs.Derivations

/-!
# Differences of equivariant derivations

Two equivariant derivations along a map of torsors over one derivation of the bases differ by a
section of the adjoint bundle. At a place of a curve where the two are regular this section lies in
the lattice of the bundle.

## Main results

* `SatakeTheory.CoarseFunctor.IsTorsorDerivation.exists_vertical_sub`
* `SatakeTheory.CoarseFunctor.IsTorsorDerivation.exists_mapRows_eq`
* `HopfAlgebra.AffineTorsor.Hom.mapRows_mem_generatedLattice`
-/

noncomputable section

open AlgebraicSet CurveField HopfAlgebra Module RightComodule

universe u

namespace HopfAlgebra.AffineTorsor

open ClassicalLanglands.BunG.TwoChartTorsor (isTorsorDerivation_vertical)

variable {k H B B' F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] {ψ : B →ₐ[k] B'} {P : AffineTorsor k H B} {P' : AffineTorsor k H B'}

/-- Sections near a place lie in the lattice that is generated there. -/
theorem Hom.mapRows_mem_generatedLattice {K : Type*} [Field K] [Field F] [Algebra k F] [Algebra K F]
    {ι : B' →ₐ[k] F} {Q : AffineTorsor k H F} (f : Hom ι P' Q) (g : Hom ψ P P') {x : Place K F}
    (hx : ∀ b, ι b ∈ x.ring) {n : ℕ} {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c)
    (v : P'.rows c) :
    letI := constantsModule (c := c) K Q
    f.mapRows v ∈ generatedLattice (fun u : P.rows c ↦ f.mapRows (g.mapRows u)) x := by
  let _ := constantsModule (c := c) K Q
  have := isScalarTower_constants (c := c) K Q
  rw [f.generatedLattice_mapRows_comp hc hx g, ← one_smul F (f.mapRows v)]
  exact smul_mem_generatedLattice _ (one_mem _) v

end HopfAlgebra.AffineTorsor

namespace SatakeTheory.CoarseFunctor.IsTorsorDerivation

variable {k H B B' F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] {ψ : B →ₐ[k] B'} {P : AffineTorsor k H B} {P' : AffineTorsor k H B'}
  {g : AffineTorsor.Hom ψ P P'} {D : B →ₗ[k] B'} {δ δ' : P →ₗ[k] P'}

/-- **Two equivariant derivations differ by a vertical one.** -/
theorem exists_vertical_sub (h : IsTorsorDerivation g D δ) (h' : IsTorsorDerivation g D δ') :
    ∃ w : P'.vertical, ∀ a, w.1 (g.toAlgHom a) = δ a - δ' a := by
  have h₀ := h.sub h'
  rw [sub_self] at h₀
  obtain ⟨d, hd, hg⟩ := h₀.exists_extend_along g (e := AffineTorsor.Hom.id P') (fun _ ↦ rfl)
    (fun _ ↦ rfl) (d' := 0) (by simp) (by simp)
  obtain ⟨w, hw⟩ := AffineTorsor.exists_vertical_eq (fun _ ↦ rfl) hd
  exact ⟨w, fun a ↦ (hw _).trans (hg a)⟩

variable [Algebra.FiniteType k H] {d : ℕ} (e : Basis (Fin d) k (adjointComodule k H)) [Field F]
  [Algebra k F] {ι : B' →ₐ[k] F} {Q : AffineTorsor k H F}

/-- The difference of two derivations that come from a smaller base comes from there, too. -/
theorem exists_mapRows_eq (h : IsTorsorDerivation g D δ) (h' : IsTorsorDerivation g D δ')
    (f : AffineTorsor.Hom ι P' Q) {v : Q.rows (adjointCoeff e)}
    (hv : ∀ a, (AffineTorsor.rowsEquivVertical e Q v).1 (f.toAlgHom (g.toAlgHom a)) =
      f.toAlgHom (δ a - δ' a)) : ∃ u : P'.rows (adjointCoeff e), f.mapRows u = v := by
  obtain ⟨w, hw⟩ := h.exists_vertical_sub h'
  obtain ⟨u, rfl⟩ := (AffineTorsor.rowsEquivVertical e P').surjective w
  refine ⟨u, (AffineTorsor.rowsEquivVertical e Q).injective
    ((f.comp g (χ := ι.comp ψ) fun _ ↦ rfl).vertical_ext fun a ↦ ?_)⟩
  exact (f.rowsEquivVertical_mapRows e u _).trans ((congrArg _ (hw a)).trans (hv a).symm)

end SatakeTheory.CoarseFunctor.IsTorsorDerivation

end
