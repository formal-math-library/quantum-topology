import Canon.Lemmas.ClassicalLanglands.CurveField.Descent.Halves
import Canon.Lemmas.MainEquivalence.GenusOne.ChartGenus
import Canon.Lemmas.MainEquivalence.Reduced.TriangularLattice
import Canon.Lemmas.FurtherProofs.SemistableCriterion.AdjointSemistable
import Canon.Lemmas.FurtherProofs.SemistableCriterion.Sections

/-!
# The sections of a line of large degree

The Euler characteristic of a vector bundle associated with a torsor is `d + r (1 - g)`, for its
degree `d` and its rank `r`. So a line of degree `d > 2g - 2` has no first cohomology, and the space
of its sections has the dimension `d + 1 - g`. This is put in terms of two charts.

## Main results

* `ClassicalLanglands.BunG.IsRealisation.exists_chi_lattice`: the Euler characteristic.
* `ClassicalLanglands.BunG.IsRealisation.surjective_cech_of_hasLineDegree`: lines of large degree.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace Module
open AlgebraicGeometry AlgebraicSet BeilinsonDrinfeldGrassmannian
open ClassicalLanglands.BunG.Chart ClassicalLanglands.CurveBridge
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)
open CurveField (chi chi_twist_eq degree genus poleDivisor poleDivisor_spec twist)
open SatakeTheory.MainEquivalence (curveGenus genus_eq_curveGenus)
open scoped TensorProduct

namespace AlgebraicGeometry.Scheme.Modules

local instance (X : Scheme.{u}) (U : (Opens X)ᵒᵖ) : CommRing (X.ringCatSheaf.obj.obj U) :=
  inferInstanceAs (CommRing Γ(X, U.unop))

/-- The determinant of a line bundle is the line bundle. -/
theorem exists_det_one_iso {X : Scheme.{u}} (M : X.Modules) : Nonempty (det M 1 ≅ M) := by
  let e : _root_.PresheafOfModules.exteriorPower (R := X.presheaf) M.val 1 ≅ M.val :=
    _root_.PresheafOfModules.isoMk (fun U ↦ ModuleCat.exteriorPower.iso₁ (M.val.obj U))
      fun U V i ↦ ModuleCat.exteriorPower.hom_ext (M := M.val.obj U) <|
        ModuleCat.AlternatingMap.ext fun m ↦ by
          refine (congrArg (ModuleCat.exteriorPower.iso₁ (M.val.obj V)).hom
            (_root_.PresheafOfModules.exteriorPower_map_ιMulti (R := X.presheaf) M.val 1 i m)).trans
              ((ModuleCat.exteriorPower.iso₁_hom_apply _).trans ?_)
          exact (congrArg (M.val.map i) (ModuleCat.exteriorPower.iso₁_hom_apply m)).symm
  exact ⟨(_root_.PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso e ≪≫
    (asIso (_root_.PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).counit).app M⟩

end AlgebraicGeometry.Scheme.Modules

namespace CurveField

variable {k F V : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F]
  [IsCurveField k F] [AddCommGroup V] [Module k V] [Module F V] [IsScalarTower k F V]
  {L : Place k F → Submodule k V}

/-- A line bundle with a large Euler characteristic has no first cohomology. -/
theorem IsLatticeFamily.subsingleton_H1 (hL : IsLatticeFamily L) (h1 : finrank F V = 1)
    (h : (genus k F : ℤ) - 1 < chi L) : Subsingleton (H1 L) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := F) (by omega)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨D, hD⟩ := exists_divisor_of_isLatticeFamily h1 hL hv
  let φ := LinearMap.toSpanSingleton F V v
  have hφ : Function.Surjective φ := exists_smul_eq_of_finrank_eq_one h1 hv
  let e := LinearEquiv.ofBijective φ ⟨smul_left_injective F hv, hφ⟩
  have hfin := (isLatticeFamily_divisorLattice D).isFiniteFamily
  have hc : chi L = chi (divisorLattice D) := chi_congr hfin (e.restrictScalars k) hD
  have hd : 2 * (genus k F : ℤ) - 2 < degree D := by
    have := chi_divisorLattice D
    omega
  have h0 := Descent.finrank_H0_of_lt_degree hd
  have h2 := chi_divisorLattice D
  rw [chi] at h2
  have := hfin.2
  have : Subsingleton (H1 (divisorLattice D)) := (finrank_zero_iff (R := k)).1 (by omega)
  exact (mapH1_surjective (fun x ↦ SatakeTheory.CoarseFunctor.Lambda.mem_homLattice.2
    fun f hf ↦ (hD x f).2 hf) hφ).subsingleton

end CurveField

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k K H F : Type u} [Field k] [IsAlgClosed k] [Field K] [IsAlgClosed K] [CharZero K]
  [Algebra k K] [CommRing H] [HopfAlgebra k H] [Field F] [Algebra k F] [Algebra K F]
  [IsScalarTower k K F] {C : TwoChartCurve k} [IsDedekindDomain (K ⊗[k] C.A₀)]
  [IsDedekindDomain (K ⊗[k] C.A₁)] (T : TwoChartTorsor H C K) {ψ : K ⊗[k] C.A →ₐ[K] F}
  {c : Fin 1 → Fin 1 → H}

/-- Bundles of rank one with a large Euler characteristic have no first cohomology, and their Euler
characteristic is the number of their sections. -/
theorem surjective_cech_of_chi (hψ : TwoChartCurve.IsFunctionField ψ)
    (hc : FDComod.IsComatrix (k := k) c) (h : (genus K F : ℤ) - 1 < chi (T.lattice ψ c)) :
    Function.Surjective (T.cech c 0) ∧ ∀ {n : ℕ} {v : Fin n → _}, T.IsFrame c 0 v →
      chi (T.lattice ψ c) = n := by
  have := hψ.isCurveField
  obtain ⟨hP₀, hP₁, -⟩ := poleDivisor_spec (k := K) hψ.transcendental
  have hL := T.isLatticeFamily_lattice hψ hc
  have h0 : chi (twist (T.lattice ψ c) ((0 : ℤ) • poleDivisor (ψ (C.coord K)))) =
      chi (T.lattice ψ c) := by
    rw [chi_twist_eq hL, zero_smul, degree, Finsupp.sum_zero_index, mul_zero, add_zero]
  have h2 := (hL.twist _).subsingleton_H1 (T.finrank_fibre ψ hc) (h0 ▸ h)
  refine ⟨(T.surjective_cech_iff hψ hc hP₀ hP₁ 0).2 h2, fun {n v} hv ↦ ?_⟩
  obtain ⟨hli, hspan⟩ := (T.isFrame_iff_linearIndependent hψ hc hP₀ hP₁ 0 hv.mem).1 hv
  rw [← h0, chi, ← hspan, finrank_span_eq_card hli, Fintype.card_fin,
    finrank_zero_of_subsingleton, Nat.cast_zero, sub_zero]

end ClassicalLanglands.BunG.TwoChartTorsor

namespace ClassicalLanglands.BunG

section Charts

variable {k K H : Type u} [Field k] [IsAlgClosed k] [Field K] [IsAlgClosed K] [Algebra k K]
  [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H] {C : TwoChartCurve k}
  {T : TwoChartTorsor H C K} {Y : Over (Spec (CommRingCat.of k))}
  [AlgebraicGeometry.IsIntegral Y.left] [AlgebraicGeometry.IsNoetherian Y.left]
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y}
  {j₀ : (Spec (.of (K ⊗[k] C.A₀))).asOver (Spec (.of k)) ⟶ Y}
  {j₁ : (Spec (.of (K ⊗[k] C.A₁))).asOver (Spec (.of k)) ⟶ Y}
  (hj : IsOpenPair j₀ j₁) (hpb : IsPullback (algHomEquivSpec ((C.res₀ K).restrictScalars k))
    (algHomEquivSpec ((C.res₁ K).restrictScalars k)) j₀ j₁)
  {q₀ : T.P₀.torsor.tot ⟶ P.tot} {q₁ : T.P₁.torsor.tot ⟶ P.tot}
  (h₀ : IsBaseChange T.P₀.torsor P j₀ q₀) (h₁ : IsBaseChange T.P₁.torsor P j₁ q₁)
  (hw : T.ι₀.specMap ≫ q₀ = T.ι₁.specMap ≫ q₁) [IsDedekindDomain (K ⊗[k] C.A₀)]
  [IsDedekindDomain (K ⊗[k] C.A₁)] [Nonempty (openLeft hj)] [Nonempty (openRight hj)]
  (s : Y ⟶ (Spec (.of K)).asOver (Spec (.of k))) [IsSmoothProjectiveCurve (k := K) s.left]
  (hs : j₀ ≫ s = algHomEquivSpec Algebra.TensorProduct.includeLeft)

include hj hpb h₀ h₁ hw hs in
/-- The Euler characteristic of an associated bundle through its degree, for two charts. -/
theorem exists_chi_lattice_of_charts {V : FDComod.{u, u} k H} {r n : ℕ} (e : Basis (Fin n) k V)
    (hM : Scheme.Modules.IsLocallyFreeOfRank r (P.associatedBundle V)) {d : ℤ}
    (hd : (Scheme.Modules.det (P.associatedBundle V) r).HasLineDegree (K := K) s.left d) :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra K F) (_ : Algebra k F) (_ : IsScalarTower k K F)
      (ψ : K ⊗[k] C.A →ₐ[K] F), TwoChartCurve.IsFunctionField ψ ∧
        CurveField.chi (T.lattice ψ fun i l ↦ HopfAlgebra.antipode k (FDComod.coeff V e l i)) =
          d + r * (1 - CurveField.genus K F : ℤ) := by
  let _ := functionFieldAlgebra (k := K) s.left
  let _ := fibreModule (k := K) s.left (P.associatedBundle V)
  have := fibreModule_isScalarTower (k := K) s.left (P.associatedBundle V)
  let _ : Algebra k Y.left.functionField := .compHom _ (algebraMap k K)
  have : IsScalarTower k K Y.left.functionField := .of_algebraMap_eq fun _ ↦ rfl
  have hM' := hasFrames_of_isLocallyFreeOfRank hM
  obtain ⟨ψ, Φ, hψ, hΦ⟩ := TwoChartTorsor.exists_fibreEquiv hj hpb h₀ h₁ hw e s hs hM'
  refine ⟨Y.left.functionField, inferInstance, inferInstance, inferInstance, inferInstance, ψ, hψ,
    ?_⟩
  have := hψ.isCurveField
  rw [eq_of_hasLineDegree_det (k := K) s.left hM hd]
  refine (CurveField.chi_congr (isLatticeFamily_lattice (k := K) s.left hM').isFiniteFamily
    (Φ.restrictScalars K) hΦ).trans ?_
  ring

end Charts

end ClassicalLanglands.BunG

namespace ClassicalLanglands.BunG.IsRealisation

variable {k K H : Type u} [Field k] [IsAlgClosed k] [Field K] [IsAlgClosed K] [Algebra k K]
  [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of K)).asOver (Spec (.of k)))}
  {T : TwoChartTorsor H C.toTwoChartCurve K} {q₀ : T.P₀.torsor.tot ⟶ E.tot}
  {q₁ : T.P₁.torsor.tot ⟶ E.tot}

/-- The Euler characteristic of an associated bundle through its degree. -/
theorem exists_chi_lattice (h : IsRealisation E T q₀ q₁) {V : FDComod.{u, u} k H} {r n : ℕ}
    (e : Basis (Fin n) k V) (hM : Scheme.Modules.IsLocallyFreeOfRank r (E.associatedBundle V))
    {d : ℤ} (hd : (Scheme.Modules.det (E.associatedBundle V) r).HasLineDegree
      (snd X ((Spec (.of K)).asOver (Spec (.of k)))).left d) :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra K F) (_ : Algebra k F) (_ : IsScalarTower k K F)
      (ψ : K ⊗[k] C.toTwoChartCurve.A →ₐ[K] F), TwoChartCurve.IsFunctionField ψ ∧
        CurveField.chi (T.lattice ψ fun i l ↦ HopfAlgebra.antipode k (FDComod.coeff V e l i)) =
          d + r * (1 - CurveField.genus K F : ℤ) := by
  let Y := X ⊗ (Spec (.of K)).asOver (Spec (.of k))
  let f : Y.left ⟶ Spec (.of K) := (snd X ((Spec (.of K)).asOver (Spec (.of k)))).left
  have : AlgebraicGeometry.IsIntegral Y.left := (C.model K).isIntegral
  have : IsSmoothProjectiveCurve f := C.isSmoothProjectiveCurve_snd K
  have : AlgebraicGeometry.IsNoetherian Y.left :=
    have := SmoothOfRelativeDimension.smooth (n := 1) f
    have := LocallyOfFiniteType.isLocallyNoetherian f
    have : CompactSpace Y.left := QuasiCompact.compactSpace_of_compactSpace f
    {}
  have := C.isDedekindDomain₀ K
  have := C.isDedekindDomain₁ K
  have : Nonempty (openLeft (C.isOpenPair_chart K)) :=
    (inferInstance : Nonempty (Spec (.of (K ⊗[k] C.toTwoChartCurve.A₀)))).map fun x ↦ ⟨_, x, rfl⟩
  have : Nonempty (openRight (C.isOpenPair_chart K)) :=
    (inferInstance : Nonempty (Spec (.of (K ⊗[k] C.toTwoChartCurve.A₁)))).map fun x ↦ ⟨_, x, rfl⟩
  exact exists_chi_lattice_of_charts (C.isOpenPair_chart K) (C.isPullback_chart K) h.isBaseChange₀
    h.isBaseChange₁ h.comm (snd X ((Spec (.of K)).asOver (Spec (.of k)))) (prodChart_snd C.ι₀ K) e
    hM hd

/-- **A line of large degree** has no first cohomology, and the number of its sections. -/
theorem surjective_cech_of_hasLineDegree [CharZero K] (h : IsRealisation E T q₀ q₁)
    {V : FDComod.{u, u} k H} (e : Basis (Fin 1) k V) {d : ℕ}
    (hd : (E.associatedBundle V).HasLineDegree
      (snd X ((Spec (.of K)).asOver (Spec (.of k)))).left d) (hg : 2 * curveGenus X < d + 2)
    {c : Fin 1 → Fin 1 → H} (hc : ∀ i l, HopfAlgebra.antipode k (FDComod.coeff V e l i) = c i l) :
    Function.Surjective (T.cech c 0) ∧ ∀ {n : ℕ} {v : Fin n → _}, T.IsFrame c 0 v →
      d + 1 = n + curveGenus X := by
  obtain rfl : (fun i l ↦ HopfAlgebra.antipode k (FDComod.coeff V e l i)) = c := funext₂ hc
  have hM := E.isTorsorAction.isLocallyFreeOfRank_associatedBundle V
  rw [finrank_eq_card_basis e, Fintype.card_fin] at hM
  have := C.isDedekindDomain₀ K
  have := C.isDedekindDomain₁ K
  obtain ⟨F, _, _, _, _, ψ, hψ, hchi⟩ := h.exists_chi_lattice e hM
    (hd.of_iso (Scheme.Modules.exists_det_one_iso _).some.symm)
  rw [hψ.genus_eq (FractionRing C.toTwoChartCurve.A), genus_eq_curveGenus C] at hchi
  have hF : genus K F = curveGenus X :=
    (hψ.genus_eq (FractionRing C.toTwoChartCurve.A)).trans (genus_eq_curveGenus C _)
  obtain ⟨h₁, h₂⟩ := T.surjective_cech_of_chi hψ
    (FDComod.isComatrix_coeff V e).transpose_antipode (by rw [hchi, hF]; omega)
  refine ⟨h₁, fun {n v} hv ↦ ?_⟩
  have := h₂ hv
  omega

end ClassicalLanglands.BunG.IsRealisation
