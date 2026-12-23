import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.Integral
import Canon.Lemmas.MainEquivalence.Higgs.LoopResidues
import Canon.Lemmas.MainEquivalence.Regular.RegularForm

/-!
# Values of a covector in a rational frame

A covector of a bundle on a curve, over any algebraically closed field, is given in a rational frame
by a tangent vector of the group over the field of rational functions: its values in the frames on
discs are residues of this vector.

## Main results

* `SatakeTheory.MainEquivalence.exists_forall_loopForm_eq_coeff`
-/

noncomputable section

universe u

open AlgebraicGeometry AlgebraicSet CategoryTheory ClassicalLanglands CurveField DerivedGeometry
  DerivedGeometry.ClassicalPrestack HopfAlgebra LanglandsStatement LaurentSeries MonoidalCategory
  Opposite TensorProduct
open ClassicalLanglands.FunctionField (expansion ofOverlap)
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (Restriction)
open scoped KaehlerDifferential LaurentSeries PowerSeries

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.Smooth k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {L F : Type u} [Field L] [IsAlgClosed L]
  [CharZero L] [Algebra k L] [Field F] [Algebra L F] [Algebra k F] [IsScalarTower k L F]
  [IsCurveField L F] {ψ : L ⊗[k] C.toTwoChartCurve.A →ₐ[L] F}
  {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k L)))}
  {B : Restriction C ⟨.of k L, T⟩} {ι Λ Y : Type u} [Fintype ι] [AddCommGroup Λ] [AddCommGroup Y]
  [Module.Finite ℤ Λ] {D : CellDatum k H ι Λ Y} {n : ℕ} {V : WeightRep D.torus n}
  [ConnectedSpace (PrimeSpectrum H)]

/-- **Values of a covector in a rational frame** are residues. -/
theorem exists_forall_loopForm_eq_coeff (hG : IsReductive k H)
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ V.c p.1 p.2) = ⊤)
    (hψ : TwoChartCurve.IsFunctionField ψ)
    (ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k L, T⟩ : BunPoint X (hopfGroup k H)))
    {p : B.family.generic ψ →ₐ[k] F} (hp : ∀ a, p (algebraMap F _ a) = a) {η : Ω[F⁄L]}
    (hη : η ≠ 0) :
    ∃ w : tangentSpace k H F, ∀ {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
      {t : X.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t}
      (r : DiscFrame ht ⟨.of k L, T⟩) {ε : F →ₐ[L] L⸨X⸩} (_ : ∀ a, ε (ψ (1 ⊗ₜ a)) =
        mapCoeffAlgHom (Algebra.ofId k L) (expansion ht (ofOverlap C (1 ⊗ₜ a))))
      {ε' : F →ₐ[k] L⸨X⸩} (_ : ∀ a, ε' a = ε a) {ρ : B.family.generic ψ →ₐ[k] L⸨X⸩}
      (_ : ∀ a, ρ (algebraMap F _ a) = ε a)
      (_ : B.family.P.pointEquiv (ρ.comp (B.family.genericHom ψ).toAlgHom) ≫
        B.family.ι₀.specMap ≫ B.map₀ = puncturedDiscInclusion k L ≫ r.hom)
      {g : LoopGroup k H L} (_ : (B.family.generic ψ).act (ε'.comp p) g = ρ) {π : F}
      (_ : ε π = HahnSeries.single 1 1) {f : F} (_ : f • KaehlerDifferential.D L F π = η)
      (u : tangentSpace k H L⸨X⸩), loopForm r ξ u = (ε f * Matrix.trace (V.tangentMat
        (tangentBaseChange ε' w) * V.tangentMat (tangentAdjoint g u))).coeff (-1) := by
  have := C.isDedekindDomain₀ L
  have := C.isDedekindDomain₁ L
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  obtain ⟨l, hl⟩ := B.exists_adjointForm hμ ξ
  let e := Module.finBasis k (adjointComodule k H)
  have hL := B.family.isLatticeFamily_lattice hψ
    (FDComod.isComatrix_coeff (adjointComodule k H) e).transpose_antipode
  obtain ⟨φ, hφ, hφl⟩ := l.exists_dualForms_eq e hψ hL
  let W₀ : B.family.Fibre ψ (adjointCoeff e) →ₗ[F] tangentSpace k H F :=
    { toFun := AffineTorsor.adjointValue e p
      map_add' := map_add _
      map_smul' := fun a r ↦ (AffineTorsor.adjointValue_smul e p a r).trans
        (congrArg (· • AffineTorsor.adjointValue e p r) (hp a)) }
  let W := LinearEquiv.ofBijective W₀ (AffineTorsor.bijective_adjointValue e hp)
  let U := LinearEquiv.ofBijective (LinearMap.toSpanSingleton F _ η)
    ⟨smul_left_injective F hη, exists_smul_eq_of_ne_zero hη⟩
  obtain ⟨w, hw⟩ := hG.exists_forall_eq_trace_mul hV (U.symm.toLinearMap ∘ₗ φ ∘ₗ W.symm.toLinearMap)
  refine ⟨w, fun r ε hε ε' hε' ρ hρ hρr g hg π hπ f hf u ↦ ?_⟩
  refine loopForm_eq_coeff e hμ hψ (fun {_} W g D κ ↦ hl W g D κ) hL hφ hφl r hε hρ hρr hπ
    (Φ := (ε f) • Matrix.traceLinearMap _ _ _ ∘ₗ LinearMap.mulLeft _
      (V.tangentMat (tangentBaseChange ε' w)) ∘ₗ V.tangentMat ∘ₗ tangentAdjoint g)
      (fun b c hc ↦ ?_) u
  have h₁ : tangentAdjoint g (AffineTorsor.adjointValue e ρ b) =
      tangentBaseChange ε' (AffineTorsor.adjointValue e p b) := by
    rw [← hg]
    exact AffineTorsor.adjointValue_act e (ε'.comp p) g b
  have h₂ : U.symm (φ b) * f = c := by
    refine smul_left_injective F (fun h ↦ hη (by rw [← hf, h, smul_zero]) :
      KaehlerDifferential.D L F π ≠ 0) ?_
    simp only [mul_smul, hf, hc]
    exact U.apply_symm_apply (φ b)
  have h₃ : U.symm (φ b) = Matrix.trace (V.tangentMat w *
      V.tangentMat (AffineTorsor.adjointValue e p b)) := by
    rw [← hw]
    exact congrArg (fun z ↦ U.symm (φ z)) (W.symm_apply_apply b).symm
  show ε f * Matrix.trace (V.tangentMat (tangentBaseChange ε' w) * V.tangentMat (tangentAdjoint g
    (AffineTorsor.adjointValue e ρ b))) = _
  rw [h₁, V.trace_tangentBaseChange_mul, ← h₃, hε', ← map_mul, mul_comm, h₂]

end SatakeTheory.MainEquivalence

end
