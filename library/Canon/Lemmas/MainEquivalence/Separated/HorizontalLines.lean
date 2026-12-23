import Canon.Lemmas.MainEquivalence.Separated.CosetReduction
import Canon.Lemmas.MainEquivalence.Separated.FamilyDictionary
import Canon.Lemmas.MainEquivalence.Separated.LineReduction
import Canon.Lemmas.FurtherProofs.SemistableCriterion.DedekindCharts
import Canon.Lemmas.FurtherProofs.SemistableCriterion.ExtendedCurve
import Canon.MainEquivalence.IrreducibleLocalSystem

/-!
# Horizontal lines of an irreducible local system

A section of the adjoint bundle of a local system that spans a horizontal line has constant
invariants, so it determines a parabolic subgroup and a horizontal reduction to it.  An irreducible
local system has no such reduction, so the section is zero.

## Main results

* `TwoChartCurve.IsFunctionField.exists_eq_tmul_one`: functions on both charts are constants.
* `MainEquivalence.eq_zero_of_horizontal_line`: an irreducible local system has no horizontal lines.
-/

noncomputable section

universe u

open AlgebraicGeometry AlgebraicSet CategoryTheory HopfAlgebra TensorProduct WithConv
open LanglandsSpectral ClassicalLanglands ClassicalLanglands.BunG MainEquivalence
open ClassicalLanglands.BunG.TwoChartTorsor (FamilyConnection)
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Krichever (restriction₀)
open SatakeTheory.CoarseFunctor.Presentation (Restriction)

/-- **Functions on both charts of a curve** are constants. -/
theorem ClassicalLanglands.Picard.TwoChartCurve.IsFunctionField.exists_eq_tmul_one {k K F : Type u}
    [Field k] [IsAlgClosed k] {C : TwoChartCurve k} [Field K] [IsAlgClosed K] [Algebra k K]
    [Field F] [Algebra K F] [IsDedekindDomain (K ⊗[k] C.A₀)] [IsDedekindDomain (K ⊗[k] C.A₁)]
    {ψ : K ⊗[k] C.A →ₐ[K] F} (hψ : TwoChartCurve.IsFunctionField ψ) {f₀ : K ⊗[k] C.A₀}
    {f₁ : K ⊗[k] C.A₁} (h : C.res₀ K f₀ = C.res₁ K f₁) : ∃ c : K, f₀ = c ⊗ₜ 1 := by
  have := hψ.isCurveField
  obtain ⟨c, hc⟩ := CurveField.exists_eq_algebraMap_of_forall_mem (k := K)
    (f := ψ (C.res₀ K f₀)) fun x ↦ by
      rcases x.ring.mem_or_inv_mem (ψ (C.coord K)) with hx | hx
      · exact (hψ.mem_range_iff₀ _).1 ⟨_, rfl⟩ x hx
      · exact h ▸ (hψ.mem_range_iff₁ _).1 ⟨_, rfl⟩ x hx
  exact ⟨c, hψ.injective.comp (C.res₀_injective K)
    (hc.trans ((ψ.comp (C.res₀ K)).commutes c).symm)⟩

attribute [local instance] AffineTorsor.rowsModule

namespace ClassicalLanglands.BunG.TwoChartTorsor

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] FDComod.lieActionLieRingModule FDComod.lieActionLieModule

variable {k H K F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k} [Field K]
  [Algebra k K] {T : TwoChartTorsor H C K}

/-- Sections that vanish on the first chart vanish. -/
theorem eq_zero_of_fst_eq_zero {n : ℕ} {c : Fin n → Fin n → H} {g : C.Aˣ}
    {s : T.P₀.rows c × T.P₁.rows c} (hs : T.scaledCech c g s = 0) (h : s.1 = 0) : s = 0 := by
  rw [scaledCech_apply, h, map_zero, smul_zero, zero_sub, neg_eq_zero] at hs
  exact Prod.ext h (Subtype.ext (funext fun i ↦ T.ι₁.injective (C.res₁_injective K)
    ((congrFun (congrArg Subtype.val hs) i).trans (map_zero _).symm)))

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [IsAlgClosed K] [Field F]
  [Algebra K F] [IsDedekindDomain (K ⊗[k] C.A₀)] [IsDedekindDomain (K ⊗[k] C.A₁)]
  {ψ : K ⊗[k] C.A →ₐ[K] F} {d : ℕ} (e : Module.Basis (Fin d) k (PointDerivation k H))
  (M : FDComod k H)

/-- **Invariants of a section of the adjoint bundle** are constants. -/
theorem exists_eq_lift_coadjointOfRow (hψ : TwoChartCurve.IsFunctionField ψ)
    {s : T.P₀.rows (adjointCoeff (k := k) e) × T.P₁.rows (adjointCoeff (k := k) e)}
    (hs : T.scaledCech (adjointCoeff (k := k) e) 1 s = 0)
    {p : SymmetricAlgebra k (PointDerivation k H)}
    (hp : ∀ g : WithConv (H →ₐ[k] k), adjointOnPolynomials g p = p) :
    ∃ c : K, algebraMap (K ⊗[k] C.A₀) T.P₀ (c ⊗ₜ 1) =
      SymmetricAlgebra.lift (coadjointOfRow e M T.P₀ s.1) p := by
  obtain ⟨f₀, hf₀⟩ := T.P₀.isTorsor.mem_range_algebraMap
    (lift_mem_invariants T.P₀.isAlgebraCoaction (coact_coadjointOfRow e M T.P₀ s.1) hp)
  obtain ⟨f₁, hf₁⟩ := T.P₁.isTorsor.mem_range_algebraMap
    (lift_mem_invariants T.P₁.isAlgebraCoaction (coact_coadjointOfRow e M T.P₁ s.2) hp)
  suffices h : C.res₀ K f₀ = C.res₁ K f₁ by
    obtain ⟨c, rfl⟩ := hψ.exists_eq_tmul_one h
    exact ⟨c, hf₀⟩
  have h : T.ι₀.mapRows s.1 = T.ι₁.mapRows s.2 := by
    rw [scaledCech_apply, sub_eq_zero] at hs
    refine Eq.trans ?_ hs
    rw [overlapUnit, map_one, Units.val_one, one_smul]
  have hlift {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']
      {φ : B →ₐ[k] B'} {P : AffineTorsor k H B} {P' : AffineTorsor k H B'}
      (f : AffineTorsor.Hom φ P P') (v : P.rows (adjointCoeff (k := k) e)) :
      f.toAlgHom (SymmetricAlgebra.lift (coadjointOfRow e M P v) p) =
        SymmetricAlgebra.lift (coadjointOfRow e M P' (f.mapRows v)) p := by
    refine DFunLike.congr_fun (f := f.toAlgHom.comp (SymmetricAlgebra.lift _))
      (SymmetricAlgebra.algHom_ext (LinearMap.ext fun ξ ↦ ?_)) p
    simp [coadjointOfRow]
    rfl
  have := T.P.isTorsor.faithfullyFlat
  refine FaithfulSMul.algebraMap_injective (K ⊗[k] C.A) T.P ?_
  refine (T.ι₀.map_algebraMap f₀).symm.trans (Eq.trans ?_ (T.ι₁.map_algebraMap f₁))
  rw [hf₀, hf₁, hlift, hlift, h]

end ClassicalLanglands.BunG.TwoChartTorsor

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **An irreducible local system has no horizontal lines** in the sections of its adjoint
bundle. -/
theorem eq_zero_of_horizontal_line [LieAlgebra.IsKilling k (PointDerivation k H)]
    (hH : IsReductive k H)
    {A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}
    (hA : Function.Bijective (algebraMap k A.toBunPoint.algebra)) (h : A.IsIrreducible)
    {C : TwoChartCover X.hom} {E : C.toTwoChartCurve.CoordinateFields}
    {y : C.toTwoChartCurve.A₀} (hy : E.D₀ y = 1)
    {W : Restriction C A.toBunPoint} {N : FamilyConnection E W.family}
    (hN : IsConnectionOf N A.connection) {d : ℕ}
    {e : Module.Basis (Fin d) k (adjointComodule k H)}
    {s : W.family.P₀.rows (adjointCoeff e) × W.family.P₁.rows (adjointCoeff e)}
    (hs : W.family.scaledCech (adjointCoeff e) 1 s = 0)
    {a : A.toBunPoint.algebra ⊗[k] C.toTwoChartCurve.A₀}
    (ha : ∀ i, N.conn₀ (s.1.1 i) = a • s.1.1 i) : s = 0 := by
  by_contra hs0
  have hf : IsField A.toBunPoint.algebra :=
    (RingEquiv.ofBijective _ hA).symm.toMulEquiv.isField (Field.toIsField k)
  let _ := hf.toField
  have : IsAlgClosed A.toBunPoint.algebra :=
    IsAlgClosed.of_ringEquiv k _ (RingEquiv.ofBijective _ hA)
  have : CharZero A.toBunPoint.algebra := charZero_of_injective_algebraMap hA.1
  have := C.isDedekindDomain₀ A.toBunPoint.algebra
  have := C.isDedekindDomain₁ A.toBunPoint.algebra
  have := C.toTwoChartCurve.isDomain (K := A.toBunPoint.algebra)
  have := C.toTwoChartCurve.finiteType₀
  let S := A.toBunPoint.algebra ⊗[k] C.toTwoChartCurve.A₀
  let ψ := IsScalarTower.toAlgHom A.toBunPoint.algebra
    (A.toBunPoint.algebra ⊗[k] C.toTwoChartCurve.A)
    (FractionRing (A.toBunPoint.algebra ⊗[k] C.toTwoChartCurve.A))
  have hψ : TwoChartCurve.IsFunctionField ψ := ⟨IsFractionRing.injective _ _, fun z ↦ by
    obtain ⟨a, b, -, h⟩ :=
      IsFractionRing.div_surjective (A.toBunPoint.algebra ⊗[k] C.toTwoChartCurve.A) z
    exact ⟨a, b, h.symm⟩⟩
  -- the section of the coadjoint bundle
  obtain ⟨X₀, _, _, φ, ι₀, _, R, _, F, M, hnd⟩ := exists_orbit_data hH
  let c := coadjointOfRow e M W.family.P₀ s.1
  have hc0 : c ≠ 0 := fun h0 ↦ hs0 (TwoChartTorsor.eq_zero_of_fst_eq_zero hs
    (Subtype.ext (eq_zero_of_coadjointOfRow _ _ _ hnd h0)))
  have hδc (ξ) : N.conn₀ (c ξ) = algebraMap S W.family.P₀ a * c ξ :=
    derivation_coadjointOfRow e M W.family.P₀ (fun i ↦ (ha i).trans (Algebra.smul_def _ _)) ξ
  have hconst (p) (hp : ∀ g : WithConv (H →ₐ[k] k), adjointOnPolynomials g p = p) :
      ∃ κ : k, algebraMap k W.family.P₀ κ = SymmetricAlgebra.lift c p := by
    obtain ⟨κ, hκ⟩ := TwoChartTorsor.exists_eq_lift_coadjointOfRow e M hψ hs hp
    obtain ⟨κ, rfl⟩ := hA.2 κ
    exact ⟨κ, (IsScalarTower.algebraMap_apply k S _ κ).trans hκ⟩
  have : Algebra.FiniteType k A.toBunPoint.algebra :=
    .of_surjective (Algebra.ofId k A.toBunPoint.algebra) hA.2
  have : Algebra.FiniteType k S := .trans (S := A.toBunPoint.algebra) inferInstance inferInstance
  have := W.family.P₀.isTorsor.finitePresentation
  have : Algebra.FiniteType S W.family.P₀ := inferInstance
  let Ω := AlgebraicClosure (FractionRing S)
  have hΩ : Function.Injective (IsScalarTower.toAlgHom k S Ω) :=
    (algebraMap (FractionRing S) Ω).injective.comp (IsFractionRing.injective S _)
  obtain ⟨H', _, _, π, hπ, hinj, I, x, hI, hx, h'⟩ := hH.exists_parabolic_ideal_of_line
    (coact_coadjointOfRow e M W.family.P₀ s.1) W.family.P₀.isTorsor hδc
    (fun I ↦ eq_top_of_derivation_stable fun m hm ↦ exists_mem_baseDerivation_notMem _ hy hm)
    N.isConnection₀.apply_algebraMap hconst hΩ hc0
  have hD : E.D₀ ≠ 0 := by
    rintro h0
    have h1 : (1 : S) = 0 := by
      rw [Algebra.TensorProduct.one_def, ← hy, h0, Derivation.zero_apply, tmul_zero]
    exact one_ne_zero h1
  have := C.isOpenPair_ι.left
  obtain ⟨Q, c', w, hw⟩ := exists_reduction_of_coset hf (r := restriction₀ (model W)) hD
    N.isConnection₀ hN.hasDerivation₀ hπ.1 hI (x := x)
    (fun a b hab ↦ hΩ ((hx a).symm.trans (hab.trans (hx b)))) h'
  exact hinj (h A hf (𝟙 A) H' _ _ π hπ Q c' w hw)

end MainEquivalence
