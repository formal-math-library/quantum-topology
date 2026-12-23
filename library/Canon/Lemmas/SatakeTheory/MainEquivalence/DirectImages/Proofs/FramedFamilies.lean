import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.Existence
import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.OrbitCoaction
import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.SmoothCover
import Canon.Lemmas.SatakeTheory.MainEquivalence.DirectImages.Proofs.OrbitFamily
import Canon.Lemmas.SatakeTheory.MainEquivalence.Finiteness.Proofs.LocalSystemRows
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.ChartSystems
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.FamilyEdges
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.AffineDetermined

/-!
# Orbits of framed families of local systems

A framed family of local systems with parameters in an algebra `R` has a closed orbit under the
group. It is an equivariant family over the product of the parameters with the stack of local
systems, and its rows are coherent on smooth charts.

## Main result

* `SatakeTheory.MainEquivalence.exists_equivariantFamily`
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet AlgebraicGeometry TensorProduct HopfAlgebra
  InfinityCat InfinityFoundations DerivedGeometry DerivedGeometry.Prestack ClassicalLanglands
  LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne
open ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.BunG (TwoChartTorsor)

namespace SatakeTheory.MainEquivalence

open CoarseFunctor

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {BG : Prestack k}

/-- **The closure of the orbit** of a framed family of local systems. -/
theorem exists_equivariantFamily [Quasicategory (DGAlgebra k)]
    {hm : IsCoCartesianFamily (moduleFamilyProj k)} (hH : IsReductive k H)
    {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η) {φ : SystemMap H X BG}
    (hφ : IsSystemMap η φ) {C : Picard.TwoChartCover X.hom}
    {F : C.toTwoChartCurve.CoordinateFields} (hF : F.IsDual)
    {A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    (hA : IsNoetherianRing A.toBunPoint.algebra)
    {T : TwoChartTorsor H C.toTwoChartCurve A.toBunPoint.algebra} {D : T.Connection F}
    (hD : A.IsGivenBy D) {w : C.toTwoChartCurve.A →ₐ[k] k} (ψ : T.FrameAt w)
    {F₀ : AffineFamily (localSystems X BG) A.toBunPoint.algebra} (hF₀ : F₀.IsGivenBy φ A)
    {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra k B) (_ : Algebra A.toBunPoint.algebra B)
      (_ : IsScalarTower k A.toBunPoint.algebra B) (_ : Algebra.FiniteType A.toBunPoint.algebra B)
      (ρ : B →ₐ[k] B ⊗[k] H) (σ : RightComodule k H B)
      (Z : EquivariantFamily F₀.base (localSystems X BG) ρ)
      (s : B →ₐ[A.toBunPoint.algebra] A.toBunPoint.algebra)
      (ν : B →ₗ[A.toBunPoint.algebra] A.toBunPoint.algebra),
      σ.coact = ρ.toLinearMap ∧
      (∀ b, ρ b = b ⊗ₜ 1 ↔ b ∈ Set.range (algebraMap A.toBunPoint.algebra B)) ∧
      (∀ b, algebraMap A.toBunPoint.algebra B (ν b) =
        TensorProduct.rid k B (μ.lTensor B (ρ b))) ∧
      (∀ r, pullFunction (Z.toProd ≫ prod.fst _ _) (F₀.functions r) =
        Z.family.functions (algebraMap A.toBunPoint.algebra B r)) ∧
      (letI := s.toAlgebra; Z.family.IsBaseChange F₀) ∧ Z.HasCoherentRows hm μ := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base (localSystems X BG)
  obtain ⟨Φ, hΦ₁, hΦ₂, hΦ, hΦ'⟩ := exists_chartSystemMap hφ hF
  obtain ⟨P, _, _, _, U, DU, hU⟩ := exists_isSmoothCover hH hF
  obtain ⟨E, hE⟩ := hF₀
  obtain ⟨E', hE'⟩ := hΦ' A hD
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (edgeClass E ≫ edgeClass E')
  have he : IsInvertibleEdge e := by
    rw [isInvertibleEdge_iff_isIso_class] at hE hE' ⊢
    rw [he]
    infer_instance
  obtain ⟨x, hx, hR, e₁, he₁⟩ := F₀.exists_point_over (z := objectPoint Φ (TwoChartSystem.of D))
    (proj_objectPoint _ _) he
  have : Algebra.Smooth k H := hH.1
  have hY := LanglandsSpectral.isPerfectArtinStack_localSystems (X := X) hH hη
  obtain ⟨y, hy, -⟩ := Tori.exists_dgPoint_of_isStronglyInitial hx hR
  have hZ := isPerfectArtinStack_prod (isPerfectArtinStack_of_isStronglyInitial hy) hY
  obtain ⟨B, σ, N, DN, φN, e₀, hσ, hN₁, hN₂, he₀, -⟩ := exists_orbitClosure hF hμ hU D ψ
  have := hN₂.finiteType hU
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A.toBunPoint.algebra B
  let R := A.toBunPoint.algebra
  let j : B →ₐ[k] R ⊗[k] H := B.val.restrictScalars k
  have hj : Function.Injective j := Subtype.val_injective
  let ρ : B →ₐ[k] B ⊗[k] H := σ.restrictScalars k
  obtain ⟨Z, hZ₁, hZ₂, hZ₃, ε, hε⟩ := exists_orbitFamily (ρ := ρ) (hm := hm) hF hμ hU hΦ hY
    (isQuasiSmoothStack_and_atlas_localSystems X hH BG η hη).1 hZ hx hR hN₁ hN₂
    (map_coaction hj hσ) (valueAtOne_coaction hj hσ) fun r => σ.commutes r
  obtain ⟨σ', hσ'⟩ := exists_orbitCoaction (ρ := ρ) hj hσ
  let θ : R ≃ₐ[k] R := F₀.functions.trans (.ofBijective _ (bijective_ordinaryValue hR hx))
  let f : R →ₐ[k] B := IsScalarTower.toAlgHom k R B
  let s₀ : B →ₐ[k] R := ((valueAtOne (k := k) H R).restrictScalars k).comp j
  have hf (b : B) : ρ b = b ⊗ₜ 1 ↔ b ∈ Set.range f := (coaction_eq_iff hj hσ).trans
    ⟨fun ⟨r, hr⟩ => ⟨r, hj hr.symm⟩, fun ⟨r, hr⟩ => ⟨r, congrArg j hr.symm⟩⟩
  obtain ⟨i₁, i₂, i₃, s, ν, h₁, h₂, h₃⟩ := exists_parameters hσ' (f := f)
    (RingHom.finiteType_algebraMap.2 inferInstance) hf (s₀ := s₀)
      (fun r => (valueAtOne (k := k) H R).commutes r) θ hμ
  refine ⟨B, inferInstance, inferInstance, i₁, i₂, i₃, ρ, σ', Z, s, ν, hσ', fun b => ?_,
    h₃, fun r => ?_, ?_, hZ₁⟩
  · exact (hf b).trans ⟨fun ⟨r, hr⟩ => ⟨θ.symm r, (h₁ _).trans
      ((congrArg f (θ.apply_symm_apply r)).trans hr)⟩, fun ⟨r, hr⟩ => ⟨θ r, (h₁ r).symm.trans hr⟩⟩
  · refine (bijective_ordinaryValue Z.family.proj_point Z.family.isStronglyInitial_point).1 ?_
    exact (ordinaryValue_pullFunction hR Z.family.proj_point (Z.toProd ≫ prod.fst _ _) hε _).trans
      ((h₁ r).symm.trans (hZ₃ _).symm)
  · let F₁ : AffineFamily (localSystems X BG) R :=
      { F₀ with point := x, isStronglyInitial_point := hx, proj_point := hR }
    let m := TwoChartSystem.ofHom e₀ he₀
    obtain ⟨τ⟩ := (nerve.nonempty_compStruct_iff ((TwoChartSystem.algebra H F).map m) (𝟙 _) _).2
      (Category.comp_id _)
    have := (localSystems X BG).property.innerFibration
    obtain ⟨e₂, he₂⟩ := exists_edge_comp_over (localSystems X BG).proj
      ((nerve.edgeMk m).map Φ.left) e₁ (τ.map (animatedAlgebras.ofAlgebraFunctor k))
      (proj_edgeMk Φ m) he₁
    let := s.toAlgebra
    exact Z.family.isBaseChange_of_edge F₁ (e := e₂.ofEq hZ₂.symm rfl) (f := s₀) he₂ fun b =>
      (h₂ b).trans (congrArg s₀ (hZ₃ b).symm)

end SatakeTheory.MainEquivalence
