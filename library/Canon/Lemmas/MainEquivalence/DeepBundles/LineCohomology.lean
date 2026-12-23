import Canon.ClassicalLanglands.Representation.Character
import Canon.Lemmas.ClassicalLanglands.CurveBridge.LineClass
import Canon.Lemmas.MainEquivalence.GenusOne.ChartGenus
import Canon.Lemmas.MainEquivalence.Reduced.LineDegree
import Canon.Lemmas.FurtherProofs.SemistableCriterion.AdjointSemistable
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.Families

/-!
# The first cohomology of a line of given degree

A character associates a line with a torsor of a split torus on a curve of genus `g`. The first
cohomology of a line of degree `e` has dimension at most `g` for `e ≥ 0` and at most `g - e`
otherwise.

## Main results

* `ClassicalLanglands.CurveBridge.IsDivisorOf.degree_eq`: degrees of line bundles and divisors.
* `MainEquivalence.exists_divisorLattice_equiv`: the line of a character is that of a divisor.
* `MainEquivalence.finrank_coker_cechBase_le`: the bound, for the Čech complex on two charts.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry AlgebraicSet
open ClassicalLanglands ClassicalLanglands.CurveBridge HopfAlgebra SatakeTheory.MainEquivalence
open ClassicalLanglands.BunG ClassicalLanglands.BunG.Chart SatakeTheory.CoarseFunctor TensorProduct
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open Presentation (Restriction)

/-- **The degree of a line bundle** is that of the divisor of a rational section. -/
theorem ClassicalLanglands.CurveBridge.IsDivisorOf.degree_eq {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] {f : X ⟶ Spec (.of k)}
    [IsSmoothProjectiveCurve f] {M : X.Modules} (hM : HasLineFrames M) {v : GenericFibre M}
    (hv : v ≠ 0) {D : letI := functionFieldAlgebra f; Place k X.functionField →₀ ℤ}
    (hD : IsDivisorOf f M v D) {d : ℤ} (hd : M.HasLineDegree f d) :
    letI := functionFieldAlgebra f
    CurveField.degree D = d := by
  let _ := functionFieldAlgebra f
  obtain ⟨_, _, -, hd⟩ := hd
  obtain ⟨U, hU, s, rfl⟩ := exists_toFibre_eq_of_fibre v
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  rw [← hd U s fun h ↦ hv (h ▸ map_zero _), sectionDegree_eq_finsum_place f,
    CurveField.degree_eq_finsum]
  refine finsum_congr fun P ↦ ?_
  obtain ⟨y, rfl⟩ := (placeEquiv f).surjective P
  obtain ⟨V, hy, t, ht⟩ := hM y.1
  have : Nonempty V := ⟨⟨_, hy⟩⟩
  obtain ⟨a, ha, h⟩ := exists_eq_smul_toFibre ht hv
  rw [Equiv.symm_apply_apply, orderAt_eq_ord hM.hasFrames
    (Scheme.Modules.isGenerator_iff_isFrame.2 ht) hy ha h, ord_toPlace f y]
  exact (hD.ord_eq ht y hy ha h).symm

namespace CurveField

variable {k F V : Type*} [Field k] [Field F] [Algebra k F] {D P : Place k F →₀ ℤ}

/-- The twist of the line of a divisor. -/
theorem mem_twist_divisorLattice {x : Place k F} {a : F} :
    a ∈ twist (divisorLattice D) P x ↔ a ∈ divisorLattice (D + P) x := by
  constructor
  · intro ha
    obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
    have h : ord x (π ^ P x) = P x := by rw [ord_zpow, hπ, mul_one]
    have h1 : a * π ^ P x ∈ ordGE x (-D x) := mul_comm (π ^ P x) a ▸ ha _ (.inr h.ge)
    rwa [mul_mem_ordGE_iff (zpow_ne_zero _ hπ0), h, ← neg_add'] at h1
  · intro ha f hf
    have h := mul_mem_ordGE hf ha
    rwa [Finsupp.add_apply, neg_add', add_sub_cancel] at h

variable [IsAlgClosed k] [IsCurveField k F] [AddCommGroup V] [Module k V] [Module F V]
  [IsScalarTower k F V] {L : Place k F → Submodule k V} {Φ : F ≃ₗ[F] V}
  (hΦ : ∀ x a, Φ a ∈ L x ↔ a ∈ divisorLattice D x)

include hΦ in
/-- **The first cohomology of a twist** of the line of a divisor. -/
theorem finrank_H1_twist :
    Module.finrank k (H1 (twist L P)) = Module.finrank k (H1 (divisorLattice (D + P))) := by
  have hP (x) (a : F) : Φ a ∈ twist L P x ↔ a ∈ divisorLattice (D + P) x := by
    rw [← mem_twist_divisorLattice]
    refine forall₂_congr fun f _ ↦ ?_
    rw [← map_smul, hΦ]
  have := (isLatticeFamily_divisorLattice (D + P)).isFiniteFamily.2
  have h1 := mapH1_surjective (L := divisorLattice (D + P)) (M := twist L P) (φ := Φ.toLinearMap)
    (fun x ↦ Lambda.mem_homLattice.2 fun a ha ↦ (hP x a).2 ha) Φ.surjective
  have h2 := mapH1_surjective (L := twist L P) (M := divisorLattice (D + P))
    (φ := Φ.symm.toLinearMap) (fun x ↦ Lambda.mem_homLattice.2 fun v hv ↦
      (hP x _).1 ((Φ.apply_symm_apply v).symm ▸ hv)) Φ.symm.surjective
  have := Module.Finite.of_surjective _ h1
  exact (LinearMap.finrank_le_finrank_of_surjective h1).antisymm
    (LinearMap.finrank_le_finrank_of_surjective h2)

end CurveField

namespace MainEquivalence

attribute [local instance] AffineTorsor.rowsModule

variable {k Λ : Type u} [Field k] [IsAlgClosed k] [AddCommGroup Λ]
  [Algebra.FinitePresentation k (AddMonoidAlgebra k Λ)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {T₀ : TwoChartTorsor (AddMonoidAlgebra k Λ) C.toTwoChartCurve k}
  {c : Fin 1 → Fin 1 → AddMonoidAlgebra k Λ}

/-- The line of a character of a torsor on a curve is that of a divisor of the same degree. -/
theorem exists_divisorLattice_equiv_of_isRealisation
    {E : SchemeTorsor ((Spec (.of (AddMonoidAlgebra k Λ))).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of k)).asOver (Spec (.of k)))}
    {q₀ : T₀.P₀.torsor.tot ⟶ E.tot} {q₁ : T₀.P₁.torsor.tot ⟶ E.tot}
    (hE : IsRealisation E T₀ q₀ q₁) {χ : Λ} {e : ℤ}
    (he : (E.associatedBundle (FDComod.character k χ)).HasLineDegree
      (snd X ((Spec (.of k)).asOver (Spec (.of k)))).left e)
    (hc : ∀ i j, c i j = .single (-χ) 1) :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra k F) (_ : CurveField.IsCurveField k F)
      (ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F) (D : Place k F →₀ ℤ) (Φ : F ≃ₗ[F] T₀.Fibre ψ c),
      TwoChartCurve.IsFunctionField ψ ∧ CurveField.degree D = e ∧
        ∀ x a, Φ a ∈ T₀.lattice ψ c x ↔ a ∈ CurveField.divisorLattice D x := by
  let Y := X ⊗ (Spec (.of k)).asOver (Spec (.of k))
  let f : Y.left ⟶ Spec (.of k) := (snd X ((Spec (.of k)).asOver (Spec (.of k)))).left
  let M : Y.left.Modules := E.associatedBundle (FDComod.character k χ)
  have : AlgebraicGeometry.IsIntegral Y.left := (C.model k).isIntegral
  have : IsSmoothProjectiveCurve f := C.isSmoothProjectiveCurve_snd k
  have := C.isDedekindDomain₀ k
  have := C.isDedekindDomain₁ k
  have : Nonempty (openLeft (C.isOpenPair_chart k)) :=
    (inferInstance : Nonempty (Spec (.of (k ⊗[k] C.toTwoChartCurve.A₀)))).map fun x ↦ ⟨_, x, rfl⟩
  have : Nonempty (openRight (C.isOpenPair_chart k)) :=
    (inferInstance : Nonempty (Spec (.of (k ⊗[k] C.toTwoChartCurve.A₁)))).map fun x ↦ ⟨_, x, rfl⟩
  have hM : HasLineFrames M := hasLineFrames_of_isLocallyFreeOfRank
    (Module.finrank_self k ▸ E.isTorsorAction.isLocallyFreeOfRank_associatedBundle _)
  let _ := functionFieldAlgebra f
  let _ := fibreModule f M
  have := fibreModule_isScalarTower f M
  -- the lattices of the line are those of the rows
  let b : Module.Basis (Fin 1) k (FDComod.character k χ) := Module.Basis.singleton (Fin 1) k
  obtain ⟨ψ, Φ, hψ, hΦ⟩ := TwoChartTorsor.exists_fibreEquiv (C.isOpenPair_chart k)
    (C.isPullback_chart k) hE.isBaseChange₀ hE.isBaseChange₁ hE.comm b
    (snd X ((Spec (.of k)).asOver (Spec (.of k)))) (prodChart_snd C.ι₀ k) hM.hasFrames
  obtain rfl : (fun i l ↦ antipode k (FDComod.coeff (FDComod.character k χ) b l i)) = c := by
    funext i l
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim l 0
    have h := FDComod.coordTensor_basis_tmul b 0 0 (.single χ 1 : AddMonoidAlgebra k Λ)
    rw [hc, FDComod.coeff]
    refine (congrArg (antipode k) (h.trans (if_pos rfl))).trans ?_
    simp
  -- a rational section of the line makes it the sheaf of a divisor
  obtain ⟨v, hv⟩ : ∃ v : GenericFibre M, v ≠ 0 :=
    have := Module.nontrivial_of_finrank_pos (hM.finrank_eq_one.symm ▸ one_pos)
    exists_ne 0
  obtain ⟨D, hD⟩ := exists_isDivisorOf f hM hv
  let θ : Y.left.functionField ≃ₗ[Y.left.functionField] GenericFibre M :=
    .ofBijective (LinearMap.toSpanSingleton _ _ v) ⟨LinearMap.ker_eq_bot.1
      (LinearMap.ker_toSpanSingleton _ hv), fun w ↦
        exists_smul_eq_of_finrank_eq_one hM.finrank_eq_one hv w⟩
  exact ⟨_, _, _, hψ.isCurveField, ψ, D, θ ≪≫ₗ Φ, hψ, hD.degree_eq hM hv he,
    fun x a ↦ (hΦ x _).trans (hD x a)⟩

variable {V : BunPoint X ((Spec (.of (AddMonoidAlgebra k Λ))).asOver (Spec (.of k)))}
  (A : Restriction C V) {f₀ : V.algebra →ₐ[k] k} (h₀ : TwoChartTorsor.Hom f₀ A.family T₀)
  (χ : Λ) {e : ℤ} (he : HasFibreDegree (V.torsor.associatedBundle (FDComod.character k χ)) e)
  (hc : ∀ i j, c i j = .single (-χ) 1)

include h₀ he hc

/-- **The line of a character is that of a divisor** of the same degree. -/
theorem exists_divisorLattice_equiv :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra k F) (_ : CurveField.IsCurveField k F)
      (ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F) (D : Place k F →₀ ℤ) (Φ : F ≃ₗ[F] T₀.Fibre ψ c),
      TwoChartCurve.IsFunctionField ψ ∧ CurveField.degree D = e ∧
        ∀ x a, Φ a ∈ T₀.lattice ψ c x ↔ a ∈ CurveField.divisorLattice D x := by
  obtain ⟨E, q₀, q₁, hE⟩ := exists_isRealisation_torsor T₀
  obtain ⟨u, ⟨hu, -, -⟩, -⟩ := A.isRealisation.existsUnique_map hE h₀
  let t : SchemeTorsor.MapOver (X ◁ algHomEquivSpec f₀) E V.torsor := ⟨u, hu.isPullback, hu.act⟩
  have := LanglandsSpectral.isIso_pullbackComparison t (FDComod.character k χ)
  let φ := asIso (LanglandsSpectral.pullbackComparison t (FDComod.character k χ))
  exact exists_divisorLattice_equiv_of_isRealisation hE ((he k _ (algHomEquivSpec f₀)).of_iso φ) hc

/-- **The first cohomology of a line of given degree.** -/
theorem finrank_coker_cechBase_le :
    Module.finrank k (T₀.P.rows c ⧸ LinearMap.range (T₀.cechBase c 0)) ≤
      curveGenus X + (-e).toNat := by
  have := C.isDedekindDomain₀ k
  have := C.isDedekindDomain₁ k
  obtain ⟨F, _, _, _, ψ, D, Φ, hψ, rfl, hΦ⟩ := exists_divisorLattice_equiv A h₀ χ he hc
  have hc' : FDComod.IsComatrix (k := k) c :=
    ⟨fun i j ↦ by simp [hc], fun i j ↦ by simp [hc, Subsingleton.elim i j]⟩
  obtain ⟨ε⟩ := T₀.nonempty_coker_cechBase_equiv_H1 hψ hc' 0
  rw [ε.finrank_eq, CurveField.finrank_H1_twist hΦ, zero_smul, add_zero, ← genus_eq_curveGenus C
    (FractionRing C.toTwoChartCurve.A), ← hψ.genus_eq]
  exact CurveField.finrank_H1_divisorLattice_le (by omega)

end MainEquivalence
