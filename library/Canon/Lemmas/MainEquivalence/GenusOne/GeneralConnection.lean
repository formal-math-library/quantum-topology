import Canon.Lemmas.AffineGroup.AdjointDeterminant.Reductive
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.Integral
import Canon.Lemmas.MainEquivalence.Connected.FamilyConnection
import Canon.Lemmas.MainEquivalence.Connected.GeneralMembers
import Canon.Lemmas.MainEquivalence.Connected.Genus
import Canon.Lemmas.MainEquivalence.CurveBundle.CanonicalTwist
import Canon.Lemmas.MainEquivalence.GenusOne.AtiyahClass
import Canon.Lemmas.MainEquivalence.GenusOne.CoordinateForm
import Canon.Lemmas.FurtherProofs.SemistableCriterion.DedekindCharts

/-!
# Connections on general torsors on a curve of genus one

A torsor under a semisimple group on a curve of genus one has a connection if all first order
deformations of its adjoint bundle come from derivations of the constants, as for the general member
of a versal family: connections on the two charts give a class of the adjoint bundle, the Atiyah
class, and this is zero.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.AdjustedConnections.exists_connection_fibre`: connections
  on the charts act on the adjoint bundle.
* `ClassicalLanglands.BunG.TwoChartTorsor.nonempty_familyConnection_of_derivationClasses`
* `ClassicalLanglands.BunG.TwoChartTorsor.IsVersalFamily.nonempty_familyConnection_of_genus_eq_one`
-/

noncomputable section

open AlgebraicSet CurveField HopfAlgebra Module TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsStatement.ProjectiveLine (baseDerivation baseDerivation_tmul)
open SatakeTheory.CoarseFunctor

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

attribute [local instance] AffineTorsor.rowsModule

variable {k H K F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k} [Field K]
  [Algebra k K] [Field F] [Algebra K F] {ψ : K ⊗[k] C.A →ₐ[K] F} [IsAlgClosed k] [CharZero k]
  [IsAlgClosed K] [IsDedekindDomain (K ⊗[k] C.A₀)] [IsDedekindDomain (K ⊗[k] C.A₁)]
  {E : C.CoordinateFields}

variable [Algebra.FiniteType k H] [Algebra k F] [IsScalarTower k K F] {d : ℕ}
  {e : Basis (Fin d) k (adjointComodule k H)} {T : TwoChartTorsor H C K} {a : ℕ}
  {φ : (Fin a → K) →ₗ[K] T.P.rows (adjointCoeff e)}

omit [CharZero k] in
/-- **Connections on the charts** act on the generic fibre of the adjoint bundle. -/
theorem AdjustedConnections.exists_connection_fibre (hψ : TwoChartCurve.IsFunctionField ψ)
    (A : AdjustedConnections E T (FDComod.coact_basis (adjointComodule k H) e) φ)
    {δ : Derivation K F F} (hδ : ∀ s, δ (ψ s) = ψ (baseDerivation K E.D s))
    (hδ' : ∀ x : Place K F, ((ψ (C.coord K))⁻¹ ∈ x.ring → ∀ z ∈ x.ring, δ z ∈ x.ring) ∧
      (ψ (C.coord K) ∈ x.ring → ∀ z ∈ x.ring, (ψ (1 ⊗ₜ E.g))⁻¹ * δ z ∈ x.ring)) :
    ∃ N : T.Fibre ψ (adjointCoeff e) →+ T.Fibre ψ (adjointCoeff e),
      (∀ (f : F) w, N (f • w) = δ f • w + f • N w) ∧ ∀ x : Place K F,
        ((ψ (C.coord K))⁻¹ ∈ x.ring → ∀ w ∈ T.lattice ψ (adjointCoeff e) x,
          N w ∈ T.lattice ψ (adjointCoeff e) x) ∧
        (ψ (C.coord K) ∈ x.ring → ∀ w ∈ T.lattice ψ (adjointCoeff e) x,
          (ψ (1 ⊗ₜ E.g))⁻¹ • (N w + ⁅T.toFibre ψ (adjointCoeff e) (φ A.shift), w⁆) ∈
            T.lattice ψ (adjointCoeff e) x) := by
  have hc := (FDComod.isComatrix_coeff (adjointComodule k H) e).transpose_antipode
  have hg : ψ (1 ⊗ₜ E.g) ≠ 0 := ((E.g.isUnit.map
    (Algebra.TensorProduct.includeRight : C.A →ₐ[k] K ⊗[k] C.A)).map ψ).ne_zero
  have h : IsTorsorDerivation (AffineTorsor.Hom.id T.P) (baseDerivation K E.D)
      (A.res₁ : T.P →ₗ[k] T.P) :=
    ⟨fun a b ↦ A.res₁.leibniz a b, A.isConnection_res₁.isEquivariant,
      A.isConnection_res₁.apply_algebraMap⟩
  obtain ⟨N, hN, hN'⟩ := IsTorsorDerivation.exists_extend (i' := AffineTorsor.Hom.id (T.generic ψ))
    (fun _ ↦ rfl) (fun _ ↦ rfl) (T.genericHom ψ) (d := baseDerivation K E.D)
    (d' := δ.restrictScalars k) hδ h
  let N' : T.Fibre ψ (adjointCoeff e) →+ T.Fibre ψ (adjointCoeff e) := hN.mapRows.toAddMonoidHom
  have hN'' (f : F) (w : T.Fibre ψ (adjointCoeff e)) : N' (f • w) = δ f • w + f • N' w :=
    (hN.mapRows_smul f w).trans (add_comm _ _)
  have h₀ : IsTorsorDerivation (AffineTorsor.Hom.id T.P₀) (baseDerivation K E.D₀)
      (A.conn₀ : T.P₀ →ₗ[k] T.P₀) :=
    ⟨fun a b ↦ A.conn₀.leibniz a b, A.isConnection₀.isEquivariant, A.isConnection₀.apply_algebraMap⟩
  have h₁ : IsTorsorDerivation (AffineTorsor.Hom.id T.P₁) (baseDerivation K E.D₁)
      (A.conn₁ : T.P₁ →ₗ[k] T.P₁) :=
    ⟨fun a b ↦ A.conn₁.leibniz a b, A.isConnection₁.isEquivariant, A.isConnection₁.apply_algebraMap⟩
  have hrow₁ (w : T.P₁.rows (adjointCoeff e)) :
      N' (T.toFibre₁ ψ (adjointCoeff e) w) = T.toFibre₁ ψ (adjointCoeff e) (h₁.mapRows w) :=
    Subtype.ext (funext fun j ↦ (hN' _).trans (congrArg (T.genericHom ψ).toAlgHom
      ((A.isRestriction₁ _).trans (by rw [map_one, one_mul]; rfl))))
  have hrow₀ (w : T.P₀.rows (adjointCoeff e)) : N' (T.toFibre₀ ψ (adjointCoeff e) w) +
      adjointAction e T ψ hc (T.toFibre ψ _ (φ A.shift)) (T.toFibre₀ ψ (adjointCoeff e) w) =
        ψ (1 ⊗ₜ E.g) • T.toFibre₀ ψ (adjointCoeff e) (h₀.mapRows w) := by
    have h := (T.genericHom ψ).mapRows_adjointAction e hc (φ A.shift) (T.ι₀.mapRows w)
    refine (congrArg (N' (T.toFibre₀ ψ _ w) + ·) h.symm).trans (Subtype.ext (funext fun j ↦ ?_))
    have h' := congrArg (T.genericHom ψ).toAlgHom ((DFunLike.congr_fun A.res₀_eq _).symm.trans
      (A.isRestriction₀ ((w : Fin d → T.P₀) j)))
    rw [Derivation.add_apply, map_add, map_mul, (T.genericHom ψ).map_algebraMap] at h'
    exact (congrArg₂ (· + ·) (hN' _) (congrArg (T.genericHom ψ).toAlgHom
      (Lambda.adjointAction_eq e hc _ (T.ι₀.mapRows w) j))).trans
        (h'.trans (Algebra.smul_def _ _).symm)
  refine ⟨N', hN'', fun x ↦ ⟨fun hx w hw ↦ ?_, fun hx w hw ↦ ?_⟩⟩
  · rw [T.lattice_eq₁ hψ hc hx] at hw ⊢
    refine derivation_mem_generatedLattice (δ := δ.restrictScalars ℤ) ((hδ' x).1 hx) hN''
      (fun i ↦ ?_) hw
    rw [hrow₁, ← one_smul F (T.toFibre₁ ψ _ _)]
    exact smul_mem_generatedLattice _ (one_mem _) _
  · rw [T.lattice_eq₀ hx] at hw ⊢
    rw [← adjointAction_eq_lie hc]
    refine derivation_mem_generatedLattice (δ := ((ψ (1 ⊗ₜ E.g))⁻¹ • δ).restrictScalars ℤ)
      (E := (DistribSMul.toAddMonoidHom _ (ψ (1 ⊗ₜ E.g))⁻¹).comp
        (N' + (adjointAction e T ψ hc (T.toFibre ψ _ (φ A.shift))).toAddMonoidHom))
      ((hδ' x).2 hx) (fun f w ↦ ?_) (fun i ↦ ?_) hw
    · change (ψ (1 ⊗ₜ E.g))⁻¹ • (N' (f • w) + adjointAction e T ψ hc _ (f • w)) =
        ((ψ (1 ⊗ₜ E.g))⁻¹ • δ f) • w + f • (ψ (1 ⊗ₜ E.g))⁻¹ • (N' w + adjointAction e T ψ hc _ w)
      rw [hN'', map_smul, add_assoc, ← smul_add, smul_add, smul_assoc, smul_comm f]
    · refine Set.mem_of_eq_of_mem ((congrArg ((ψ (1 ⊗ₜ E.g))⁻¹ • ·) (hrow₀ i)).trans
        (inv_smul_smul₀ hg _)) ?_
      rw [← one_smul F (T.toFibre₀ ψ _ _)]
      exact smul_mem_generatedLattice _ (one_mem _) _

/-- **A torsor on a curve of genus one has a connection** if all classes of its adjoint bundle are
classes of derivations. -/
theorem nonempty_familyConnection_of_derivationClasses [Algebra.Smooth k H] {μ : H →ₗ[k] k}
    (hμ : RightComodule.IsNormalizedIntegral μ) [LieAlgebra.IsKilling k (PointDerivation k H)]
    (hψ : TwoChartCurve.IsFunctionField ψ)
    (hdet : (Matrix.of (FDComod.coeff (adjointComodule k H) e)).det = 1) (hg : genus K F = 1)
    {y₀ : C.A₀} {y₁ : C.A₁} (hy₀ : E.D₀ y₀ = 1) (hy₁ : E.D₁ y₁ = 1)
    (h : derivationClasses (T.lattice ψ (adjointCoeff e)) = ⊤) :
    Nonempty (FamilyConnection E T) := by
  have := hψ.isCurveField
  have := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hc := (FDComod.isComatrix_coeff (adjointComodule k H) e).transpose_antipode
  have hL := T.isLatticeFamily_lattice hψ hc
  have := isKilling_fibre (T := T) (ψ := ψ) (e := e)
  have : FiniteDimensional F (T.Fibre ψ (adjointCoeff e)) := .of_basis hL.exists_generic.choose
  have hlie (x : Place K F) (v) (hv : v ∈ T.lattice ψ (adjointCoeff e) x) (w)
      (hw : w ∈ T.lattice ψ (adjointCoeff e) x) : ⁅v, w⁆ ∈ T.lattice ψ (adjointCoeff e) x :=
    lie_mem_lattice hv hw
  -- sections act by zero on the forms
  obtain ⟨D, hDL, hD, h1, -⟩ := exists_orthogonal_derivationClasses hL hlie
    fun x v hv w hw ↦ killingForm_mem_ring hL (hlie x) hv hw
  have hD0 : D = ⊥ := by
    have := finiteDimensional_dualForms hL
    have := Submodule.finiteDimensional_of_le hDL
    refine Submodule.finrank_eq_zero.1 (hD.trans ?_)
    rw [h]
    exact finrank_zero_of_subsingleton
  have hcomm (ω) (hω : ω ∈ dualForms (T.lattice ψ (adjointCoeff e))) (s)
      (hs : s ∈ H0 (T.lattice ψ (adjointCoeff e))) :
      ω ∘ₗ LieAlgebra.ad F (T.Fibre ψ (adjointCoeff e)) s = 0 :=
    (Submodule.mem_bot _).1 (hD0 ▸ h1 s hs ω hω)
  -- the ratio `r` of the coordinate form and the form without zeros
  obtain ⟨δ, hδ, hδ'⟩ := hψ.exists_derivation E
  have hg' : ψ (1 ⊗ₜ E.g) ≠ 0 := ((E.g.isUnit.map
    (Algebra.TensorProduct.includeRight : C.A →ₐ[k] K ⊗[k] C.A)).map ψ).ne_zero
  obtain ⟨η, r, hη0, hη, hr0, hδη, hr⟩ := hψ.exists_ratio_of_genus_eq_one hg hy₀ hy₁ hδ hδ'
  -- the Atiyah class
  obtain ⟨a, φ, hφ, -, -⟩ := T.exists_scaledCech_model E.g hc
  obtain ⟨A⟩ := nonempty_adjustedConnections (hb := FDComod.coact_basis (adjointComodule k H) e) E
    hμ hφ
  obtain ⟨N, hN, hNL⟩ := A.exists_connection_fibre hψ hδ hδ'
  let κ := T.toFibre ψ (adjointCoeff e) (φ A.shift)
  have hN' (f : F) (w : T.Fibre ψ (adjointCoeff e)) :
      r • N (f • w) = (r • δ) f • w + f • r • N w := by
    rw [hN, smul_add, smul_comm r f]
    exact congrArg (· + _) (smul_assoc r (δ f) w).symm
  have ha (x : Place K F) (v) (hv : v ∈ T.lattice ψ (adjointCoeff e) x) : r • N v +
      ⁅(poleAdele (T.lattice ψ (adjointCoeff e)) (ψ (C.coord K))⁻¹ (r • κ)).1 x, v⁆ ∈
        T.lattice ψ (adjointCoeff e) x := by
    by_cases hx : (ψ (C.coord K))⁻¹ ∈ x.ring
    · rw [poleAdele_of_mem _ _ _ hx, zero_lie, add_zero]
      exact hL.smul_mem (by simpa using ((hr x 1).1 hx).2 (one_mem _)) ((hNL x).1 hx v hv)
    · have hx' := (x.ring.mem_or_inv_mem (ψ (C.coord K))).resolve_right hx
      have h2 := hL.smul_mem (((hr x 1).2 hx').2 (one_mem _)) ((hNL x).2 hx' v hv)
      rw [smul_smul, one_mul, mul_right_comm, mul_inv_cancel₀ hg', one_mul, smul_add] at h2
      rwa [poleAdele_of_notMem _ _ _ hx, smul_lie]
  obtain ⟨b, hb⟩ := exists_sub_mem_of_derivation hL (isSelfDual_lattice hψ hdet) hlie hg
    (D := (DistribSMul.toAddMonoidHom _ r).comp N) hN' ha hδη hη0 hη hcomm
  -- its vanishing corrects the connections
  have hb₁ (x : Place K F) (hx : (ψ (C.coord K))⁻¹ ∈ x.ring) :
      r⁻¹ • b ∈ T.lattice ψ (adjointCoeff e) x := by
    have h2 := hb x
    rw [poleAdele_of_mem _ _ _ hx, zero_sub, neg_mem_iff] at h2
    exact hL.smul_mem (((hr x _).1 hx).1 (by rw [inv_mul_cancel₀ hr0]; exact one_mem _)) h2
  obtain ⟨v₁, hv₁⟩ := (T.mem_range_toFibre₁_iff hψ hc _).2 hb₁
  obtain ⟨v₀, hv₀⟩ := (T.mem_range_toFibre₀_iff hψ hc ((ψ (1 ⊗ₜ E.g))⁻¹ • (κ - r⁻¹ • b))).2
    fun x hx ↦ by
      by_cases hx' : (ψ (C.coord K))⁻¹ ∈ x.ring
      · refine hL.smul_mem (((hr x _).2 hx).1 ?_) (sub_mem ?_ (hb₁ x hx'))
        · rw [inv_mul_cancel₀ hg']
          exact ((hr x 1).1 hx').2 (one_mem _)
        · exact (T.mem_range_toFibre_iff hψ hc κ).1 ⟨_, rfl⟩ x hx hx'
      · have h2 := hb x
        rw [poleAdele_of_notMem _ _ _ hx'] at h2
        have h3 := hL.smul_mem (((hr x (ψ (1 ⊗ₜ E.g) * r)⁻¹).2 hx).1 (by
          rw [mul_assoc, inv_mul_cancel₀ (mul_ne_zero hg' hr0)]
          exact one_mem _)) h2
        rwa [mul_inv, mul_smul, smul_sub r⁻¹, inv_smul_smul₀ hr0] at h3
  have hv : T.scaledCech (adjointCoeff e) E.g (-v₀, v₁) + φ A.shift = 0 := by
    refine T.toFibre_injective hψ hc ?_
    rw [map_add, scaledCech_apply, map_sub, toFibre_smul]
    change ψ (1 ⊗ₜ E.g) • T.toFibre₀ ψ _ (-v₀) - T.toFibre₁ ψ _ v₁ + κ = T.toFibre ψ _ 0
    rw [map_neg, hv₀, hv₁, smul_neg, smul_inv_smul₀ hg', map_zero]
    abel
  obtain ⟨δ', hδ', s₀, s₁⟩ := A.exists_isRestriction hv
  exact ⟨⟨_, _, δ', A.isConnection₀.add_row _ _, A.isConnection₁.add_row _ _, hδ', s₀, s₁⟩⟩

end ClassicalLanglands.BunG.TwoChartTorsor

namespace ClassicalLanglands.BunG.TwoChartTorsor

open AlgebraicGeometry CategoryTheory ClassicalLanglands.Picard

variable {k H R K F₀ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [LieAlgebra.IsKilling k (PointDerivation k H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {E : C.toTwoChartCurve.CoordinateFields}
  {y₀ : C.toTwoChartCurve.A₀} {y₁ : C.toTwoChartCurve.A₁} [CommRing R] [IsDomain R] [Algebra k R]
  [Algebra.Smooth k R] {T₀ : TwoChartTorsor H C.toTwoChartCurve R} [Field F₀] [Algebra k F₀]
  [Algebra C.toTwoChartCurve.A F₀] [IsScalarTower k C.toTwoChartCurve.A F₀]
  [IsFractionRing C.toTwoChartCurve.A F₀] [Field K] [IsAlgClosed K] [Algebra k K]

/-- **The general member of a versal family has a connection**, for a semisimple group and a curve
of genus one. -/
theorem IsVersalFamily.nonempty_familyConnection_of_genus_eq_one (hG : HopfAlgebra.IsReductive k H)
    (hg : genus k F₀ = 1) (hy₀ : E.D₀ y₀ = 1) (hy₁ : E.D₁ y₁ = 1) (hT₀ : T₀.IsVersalFamily)
    {f : R →ₐ[k] K} (hf : Function.Injective f) {T : TwoChartTorsor H C.toTwoChartCurve K}
    (h : Hom f T₀ T) : Nonempty (FamilyConnection E T) := by
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  have : Algebra.Smooth k H := hG.1
  have := C.isDedekindDomain₀ K
  have := C.isDedekindDomain₁ K
  have := C.toTwoChartCurve.isDomain (K := K)
  obtain ⟨F, _, _, _, _, ψ, hψ⟩ : ∃ (F : Type u) (_ : Field F) (_ : Algebra K F) (_ : Algebra k F)
      (_ : IsScalarTower k K F) (ψ : K ⊗[k] C.toTwoChartCurve.A →ₐ[K] F),
      TwoChartCurve.IsFunctionField ψ :=
    ⟨FractionRing (K ⊗[k] C.toTwoChartCurve.A), inferInstance, inferInstance, inferInstance,
      inferInstance, IsScalarTower.toAlgHom K _ _, IsFractionRing.injective _ _, fun z ↦ by
        obtain ⟨a, b, -, h⟩ := IsFractionRing.div_surjective (K ⊗[k] C.toTwoChartCurve.A) z
        exact ⟨a, b, h.symm⟩⟩
  have := hψ.isCurveField
  obtain ⟨e⟩ : Nonempty (Basis (Fin _) k (adjointComodule k H)) := ⟨Module.finBasis k _⟩
  have hL := T.isLatticeFamily_lattice hψ
    (FDComod.isComatrix_coeff (adjointComodule k H) e).transpose_antipode
  have := hL.isFiniteFamily.2
  refine nonempty_familyConnection_of_derivationClasses (e := e) hμ hψ
    (hG.det_coeff_adjointComodule e) ((hψ.genus_eq F₀).trans hg) hy₀ hy₁ ?_
  have h1 := hT₀.finrank_le (e := e) h hψ
  rw [(RingHom.injective_iff_ker_eq_bot _).1 hf, Ideal.height_bot, nonpos_iff_eq_zero,
    Nat.cast_eq_zero, Module.finrank_zero_iff, Submodule.Quotient.subsingleton_iff] at h1
  exact h1

end ClassicalLanglands.BunG.TwoChartTorsor
