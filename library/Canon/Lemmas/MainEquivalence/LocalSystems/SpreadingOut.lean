import Canon.Lemmas.ClassicalLanglands.BunG.PointsDescend.Family
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.GramDet
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.Integral
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.CechModel.Fields
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.Cover
import Canon.Lemmas.MainEquivalence.Connected.FamilySolutions
import Canon.Lemmas.MainEquivalence.Separated.FamilyDictionary
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.LocalBasis

/-!
# Local systems over a field come from algebras of finite type

A bundle over a field comes from a family over an algebra of finite type. The connections on its
members are the solutions of linear equations over the parameters, so a connection on the bundle
comes from one on the family after a further extension of finite type.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.exists_familyConnection_extension`: connections on
  members of a family.
* `ClassicalLanglands.exists_cover_isDual`: a cover of the curve with étale coordinates.
* `ClassicalLanglands.LocalSystemPoint.exists_finiteType_hom`: local systems over a field.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory HopfAlgebra MainEquivalence Module
open ClassicalLanglands.BunG ClassicalLanglands.Picard
open SatakeTheory.CoarseFunctor.Presentation (exists_notMem_free restriction)

namespace ClassicalLanglands

namespace BunG.TwoChartTorsor

attribute [local instance] AffineTorsor.rowsModule

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}

/-- Over a domain the kernel of a completed Čech map is free where a function does not vanish. -/
theorem exists_basis_away {R : Type u} [CommRing R] [IsDomain R] [Algebra k R]
    (T : TwoChartTorsor H C R) {n : ℕ} {c : Fin n → Fin n → H}
    (hc : FDComod.IsComatrix (k := k) c) (g : C.Aˣ) :
    ∃ (t : R) (T' : TwoChartTorsor H C (Localization.Away t)) (a p : ℕ)
      (φ : (Fin a → Localization.Away t) →ₗ[Localization.Away t] T'.P.rows c), t ≠ 0 ∧
      Nonempty (Hom (IsScalarTower.toAlgHom k R (Localization.Away t)) T T') ∧
      Function.Surjective ((T'.scaledCech c g).coprod φ) ∧
      Nonempty (Basis (Fin p) (Localization.Away t)
        (LinearMap.ker ((T'.scaledCech c g).coprod φ))) := by
  obtain ⟨a, φ, hφ, _, _⟩ := T.exists_scaledCech_model g hc
  obtain ⟨t, ht, hfree⟩ :=
    exists_notMem_free.{u} (LinearMap.ker ((T.scaledCech c g).coprod φ)) (⊥ : Ideal R)
  have := hfree (Localization.Away t) (IsLocalization.Away.algebraMap_isUnit t)
  have : IsDomain (Localization.Away t) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors ht)
  obtain ⟨T', ⟨h⟩⟩ := T.exists_hom (IsScalarTower.toAlgHom k R (Localization.Away t))
  obtain ⟨i, -⟩ := h.exists_scaledKerEquiv hc hφ
  exact ⟨t, T', a, _, h.mapFree φ, ht, ⟨h⟩, h.surjective_scaledCech_coprod hc hφ,
    ⟨(Module.finBasis (Localization.Away t) _).map i⟩⟩

variable {E : C.CoordinateFields} [Algebra.Smooth k H] {μ : H →ₗ[k] k}

/-- **Connections on members of a family** come from extensions of finite type of the
parameters. -/
theorem exists_familyConnection_extension (hμ : RightComodule.IsNormalizedIntegral μ) {d : ℕ}
    (e : Basis (Fin d) k (adjointComodule k H)) {R L : Type u} [CommRing R] [Algebra k R]
    [Algebra.FiniteType k R] [CommRing L] [Algebra k L] {T : TwoChartTorsor H C R} {a p : ℕ}
    {φ : (Fin a → R) →ₗ[R] T.P.rows (adjointCoeff e)}
    (hφ : Function.Surjective ((T.scaledCech (adjointCoeff e) E.g).coprod φ))
    (w : Basis (Fin p) R (LinearMap.ker ((T.scaledCech (adjointCoeff e) E.g).coprod φ)))
    {z : R →ₐ[k] L} {U : TwoChartTorsor H C L} (h : Hom z T U) (K : FamilyConnection E U) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S) (_ : Algebra.FiniteType k S) (g : S →ₐ[k] L)
      (T' : TwoChartTorsor H C S) (K' : FamilyConnection E T') (m : Hom g T' U),
      m.IsHorizontal K' K := by
  obtain ⟨A⟩ := nonempty_adjustedConnections (hb := FDComod.coact_basis (adjointComodule k H) e)
    E hμ hφ
  obtain ⟨x, hx, hK⟩ := A.exists_solution hφ (w := w) h K
  let _ : Algebra R L := z.toRingHom.toAlgebra
  have : IsScalarTower k R L := .of_algebraMap_eq' z.comp_algebraMap.symm
  let S := Algebra.adjoin R (Set.range x)
  have : Algebra.FiniteType R S := .adjoin_of_finite (Set.finite_range x)
  obtain ⟨T', ⟨q⟩⟩ := T.exists_hom (IsScalarTower.toAlgHom k R S)
  obtain ⟨m, hm⟩ := q.exists_factor (χ := S.val.restrictScalars k) (χ' := z) rfl h
  obtain ⟨K', hK'⟩ := A.exists_isCombination (w := w) q
    (x := fun j => ⟨x j, Algebra.subset_adjoin ⟨j, rfl⟩⟩) fun i => Subtype.ext
      ((AddSubmonoidClass.coe_finsetSum _ _).trans (hx i))
  have h₀ : (m.comp q).map₀ = h.map₀ := congrArg (·.1) hm
  have h₁ : (m.comp q).map₁ = h.map₁ := congrArg (·.2.1) hm
  exact ⟨S, inferInstance, inferInstance, .trans (S := R) inferInstance inferInstance, _, T', K', m,
    hK'.isHorizontal m ⟨fun b => h₀ ▸ hK.apply₀ b, fun b => h₁ ▸ hK.apply₁ b⟩⟩

end BunG.TwoChartTorsor

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

variable (X) in
/-- A curve has a cover by two charts with vector fields dual to étale coordinates. -/
theorem exists_cover_isDual :
    ∃ (C : TwoChartCover X.hom) (E : C.toTwoChartCurve.CoordinateFields), E.IsDual := by
  obtain ⟨C, ⟨-, φ₀, h₀⟩, ⟨-, φ₁, h₁⟩, -⟩ := LanglandsStatement.exists_coordinateChartCover (X := X)
  obtain ⟨E, e₀, e₁⟩ := C.toTwoChartCurve.exists_coordinateFields φ₀ φ₁ h₀ h₁
  exact ⟨C, E, ⟨φ₀, h₀, e₀⟩, ⟨φ₁, h₁, e₁⟩⟩

/-- **Local systems over a field come from algebras of finite type.** -/
theorem LocalSystemPoint.exists_finiteType_hom [CharZero k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    (hH : IsReductive k H) (A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))))
    (hA : IsField A.toBunPoint.algebra) :
    ∃ C : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))),
      Algebra.FiniteType k C.toBunPoint.algebra ∧ Nonempty (C ⟶ A) := by
  have : Algebra.Smooth k H := hH.1
  have : IsDomain A.toBunPoint.algebra := hA.isDomain
  obtain ⟨μ, hμ⟩ := hH.exists_isNormalizedIntegral
  obtain ⟨N, c, σ, hc, -, -, htop⟩ := HopfAlgebra.exists_isSelfPairing_det_eq_one k H
  obtain ⟨C, E, hE⟩ := exists_cover_isDual X
  obtain ⟨K, hK⟩ := exists_isConnectionOf E (restriction C A.toBunPoint) A.connection
  -- the bundle over an algebra of finite type where the equations for connections are free
  obtain ⟨S, T, hS, ⟨h⟩⟩ := (restriction C A.toBunPoint).family.exists_descend hc hμ htop
  let e := Module.finBasis k (adjointComodule k H)
  obtain ⟨t, T', a, p, φ, ht, ⟨h'⟩, hφ, ⟨w⟩⟩ := T.exists_basis_away
    (FDComod.isComatrix_coeff (adjointComodule k H) e).transpose_antipode E.g
  have hz (s : Submonoid.powers t) : IsUnit (S.val s) := by
    obtain ⟨_, j, rfl⟩ := s
    obtain ⟨y, hy⟩ := hA.mul_inv_cancel (show S.val t ≠ 0 from fun h => ht (Subtype.ext h))
    rw [map_pow]
    exact (IsUnit.of_mul_eq_one _ hy).pow j
  obtain ⟨m, -⟩ := h'.exists_factor (χ := IsLocalization.liftAlgHom hz) (χ' := S.val)
    (AlgHom.ext fun x => (IsLocalization.lift_eq _ x).symm) h
  have : Algebra.FiniteType k S := (Subalgebra.fg_iff_finiteType S).1 hS
  have : Algebra.FiniteType k (Localization.Away t) :=
    .trans ‹Algebra.FiniteType k S› (IsLocalization.finiteType_of_monoid_fg (.powers t) _)
  -- the connection over a further extension
  obtain ⟨B, _, _, _, g, U, K', n, hn⟩ :=
    TwoChartTorsor.exists_familyConnection_extension hμ e hφ w m K
  obtain ⟨P, q, _, _, _, hK'⟩ := exists_isConnectionOf_mk hE (R := .of k B) K'
  obtain ⟨i, -⟩ := exists_hom_of_isHorizontal (σ := ⟨⟨.of k B, P⟩, q⟩) (τ := A) hK' hK hE
    (f := CommAlgCat.ofHom g) hn
  exact ⟨_, ‹_›, ⟨i⟩⟩

end ClassicalLanglands

end
