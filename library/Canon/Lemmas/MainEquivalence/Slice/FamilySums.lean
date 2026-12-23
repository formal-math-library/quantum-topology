import Canon.Lemmas.MainEquivalence.Chart.InducedDerivations
import Canon.Lemmas.MainEquivalence.Connected.FamilyConnection

/-!
# Sums and induction of connections on families

A form with values in the adjoint bundle can be added to a connection on a family of torsors. A
connection on a reduction of the family to a subgroup extends to the family.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.FamilyConnection.exists_add`: sums.
* `ClassicalLanglands.BunG.TwoChartTorsor.FamilyConnection.exists_along`: induced connections.
-/

noncomputable section

open HopfAlgebra Module RightComodule TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral (FamilyAlong HomAlong)
open SatakeTheory.CoarseFunctor (existsUnique_derivation_along)

universe u

variable {k H H' B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {π : H →ₐc[k] H'} {μ : H →ₗ[k] k} [CommRing B] [Algebra k B] [CommRing B']
  [Algebra k B']

namespace HopfAlgebra.AffineTorsor

variable {P : AffineTorsor k H B} {F : AffineTorsor k H' B} {D : Derivation k B B}
  {δ : Derivation k F F} {P' : AffineTorsor k H B'} {F' : AffineTorsor k H' B'}
  {D' : Derivation k B' B'} {ε : Derivation k P P} {δ' : Derivation k F' F'}
  {ε' : Derivation k P' P'}

/-- **Connections extend** from a reduction to the torsor. -/
theorem IsConnectionOver.exists_along [Algebra.FiniteType k H] (hμ : IsNormalizedIntegral μ)
    (r : HomAlong π (AlgHom.id k B) P F) (h : F.IsConnectionOver D δ) :
    ∃ ε : Derivation k P P, P.IsConnectionOver D ε ∧ ∀ a, r.toAlgHom (ε a) = δ (r.toAlgHom a) := by
  obtain ⟨ε, ⟨hε, hr⟩, -⟩ := existsUnique_derivation_along hμ r (D := D.toLinearMap)
    (δ := δ.toLinearMap) ⟨δ.leibniz, h.isEquivariant, h.apply_algebraMap⟩
  exact ⟨.mk' ε hε.leibniz, ⟨hε.isEquivariant, hε.apply_algebraMap⟩, hr⟩

/-- Connections restrict to each other if they do so on reductions. -/
theorem Hom.IsRestriction.of_along {r : HomAlong π (AlgHom.id k B) P F}
    {r' : HomAlong π (AlgHom.id k B') P' F'} {ψ : B →ₐ[k] B'} {i : Hom ψ P P'} {j : Hom ψ F F'}
    (hij : r'.toAlgHom.comp i.toAlgHom = j.toAlgHom.comp r.toAlgHom)
    (hε : P.IsConnectionOver D ε) (hr : ∀ a, r.toAlgHom (ε a) = δ (r.toAlgHom a))
    (hε' : P'.IsConnectionOver D' ε') (hr' : ∀ a, r'.toAlgHom (ε' a) = δ' (r'.toAlgHom a)) {e : B'}
    (h : j.IsRestriction e δ δ') : i.IsRestriction e ε ε' := by
  have hc (a) : r'.toAlgHom (i.toAlgHom a) = j.toAlgHom (r.toAlgHom a) := DFunLike.congr_fun hij a
  refine LinearMap.congr_fun (r'.eq_of_apply_eq (hε'.isEquivariant.comp i.isEquivariant)
    ((P'.isAlgebraCoaction.isEquivariant_mulLeft (P'.isTorsor.isInvariantOver e)).comp
      (i.isEquivariant.comp hε.isEquivariant)) fun a ↦ ?_)
  show r'.toAlgHom (ε' (i.toAlgHom a)) = r'.toAlgHom (algebraMap B' P' e * i.toAlgHom (ε a))
  rw [hr', hc, h, map_mul, r'.map_algebraMap, hc, hr, AlgHom.id_apply]

end HopfAlgebra.AffineTorsor

namespace ClassicalLanglands.BunG.TwoChartTorsor.FamilyConnection

attribute [local instance] AffineTorsor.rowsModule

variable [Algebra.FiniteType k H] {C : TwoChartCurve k} {E : C.CoordinateFields}
  {T : TwoChartTorsor H C B}

/-- **A connection plus a form** with values in the adjoint bundle. -/
theorem exists_add {n : ℕ} {e : Basis (Fin n) k (adjointComodule k H)} (K : FamilyConnection E T)
    {v : T.P₀.rows (adjointCoeff e) × T.P₁.rows (adjointCoeff e)}
    (hv : T.scaledCech (adjointCoeff e) E.g v = 0) :
    ∃ K' : FamilyConnection E T, ∀ a, K'.conn a = K.conn a + T.P.rowDerivation
      (FDComod.coact_basis (adjointComodule k H) e) (T.ι₁.mapRows v.2) a := by
  let he := FDComod.coact_basis (adjointComodule k H) e
  have h := isRestriction_add₀ he K.isRestriction₀ v.1
  rw [scaledCech_apply, val_overlapUnit, sub_eq_zero] at hv
  rw [hv] at h
  exact ⟨⟨_, _, _, K.isConnection₀.add_row he v.1, K.isConnection₁.add_row he v.2,
    K.isConnection.add_row he _, h, isRestriction_add₁ he K.isRestriction₁ v.2⟩, fun _ ↦ rfl⟩

/-- **A connection on a reduction** to a subgroup extends to the family. -/
theorem exists_along (hμ : IsNormalizedIntegral μ) {U : TwoChartTorsor H' C B}
    (r : FamilyAlong π T U) (K : FamilyConnection E U) : ∃ K' : FamilyConnection E T,
      (∀ a, r.hom₀.toAlgHom (K'.conn₀ a) = K.conn₀ (r.hom₀.toAlgHom a)) ∧
      (∀ a, r.hom₁.toAlgHom (K'.conn₁ a) = K.conn₁ (r.hom₁.toAlgHom a)) ∧
      ∀ a, r.hom.toAlgHom (K'.conn a) = K.conn (r.hom.toAlgHom a) := by
  obtain ⟨d₀, h₀, hr₀⟩ := K.isConnection₀.exists_along hμ r.hom₀
  obtain ⟨d₁, h₁, hr₁⟩ := K.isConnection₁.exists_along hμ r.hom₁
  obtain ⟨d, h, hr⟩ := K.isConnection.exists_along hμ r.hom
  exact ⟨⟨d₀, d₁, d, h₀, h₁, h, .of_along r.comm₀ h₀ hr₀ h hr K.isRestriction₀,
    .of_along r.comm₁ h₁ hr₁ h hr K.isRestriction₁⟩, hr₀, hr₁, hr⟩

end ClassicalLanglands.BunG.TwoChartTorsor.FamilyConnection
