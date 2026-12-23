import Canon.Lemmas.MainEquivalence.Covectors.Isomorphisms
import Canon.Lemmas.MainEquivalence.Higgs.FrameMatrices
import Canon.Lemmas.MainEquivalence.Higgs.LoopResidues
import Canon.Lemmas.MainEquivalence.Higgs.TraceForm
import Canon.Lemmas.MainEquivalence.Regular.DifferentialExpansion

/-!
# Higgs fields at a point where a covector is nilpotent

A covector of the stack of bundles is given by a section of the adjoint bundle over the function
field and a differential.  At a point of the curve its nilpotency is that of its values on the loops
in a frame.  If the differential is regular and nonzero there, the coefficients of the
characteristic polynomial of the section vanish at the point.

## Main results

* `HopfAlgebra.IsReductive.exists_isNilpotent_map`: linear forms on loops.
* `SatakeTheory.MainEquivalence.coeff_charpoly_of_isNilpotentAt`: the characteristic polynomial.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry AlgebraicSet
open ClassicalLanglands CurveField HopfAlgebra KaehlerDifferential LanglandsStatement LaurentSeries
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.BunG.TwoChartTorsor (IsLiftDifference traceForm)
open ClassicalLanglands.FunctionField (expansion ofOverlap)
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (Restriction)
open DerivedGeometry.ClassicalPrestack Opposite TensorProduct
open scoped LaurentSeries PowerSeries

namespace HopfAlgebra

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {ι Y : Type*} {X : Type u}
  [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {n : ℕ} {V : WeightRep D.torus n}
  [Finite ι] [Module.Finite ℤ X] {L : Type u} [Field L] [Algebra k L]

/-- **Linear forms on loops with a nilpotent value**: they are residues of the trace form with an
integral tangent vector that is nilpotent at the origin. -/
theorem IsReductive.exists_isNilpotent_map (hG : IsReductive k H)
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
    {u : tangentSpace k H L⸨X⸩} {θ : tangentSpace k H L⸨X⸩ →+ L}
    (hθ : ∀ v, θ v = (V.tangentMat u * V.tangentMat v).trace.coeff (-1))
    (h₀ : ∀ v, θ (integral v) = 0)
    (h : ∀ s : L ⊗[k] Module.Dual k (PointDerivation k H), (∀ v, coadjointValue s v =
      θ (pole (tangentBaseChange (Algebra.ofId k L) (toTangent v)))) → IsNilpotentCoadjoint s) :
    ∃ v : tangentSpace k H L⟦X⟧, integral v = u ∧
      IsNilpotent ((V.tangentMat v).map PowerSeries.constantCoeff) := by
  obtain ⟨v, rfl⟩ := hG.exists_integral_eq (D := D) hV fun w ↦ (hθ _).symm.trans (h₀ w)
  let c : L⟦X⟧ →ₐ[k] L := { PowerSeries.constantCoeff with
    commutes' := fun a ↦ (congrArg PowerSeries.constantCoeff PowerSeries.algebraMap_apply).trans
      (PowerSeries.constantCoeff_C _) }
  have hv : V.tangentMat (tangentBaseChange c v) =
    (V.tangentMat v).map PowerSeries.constantCoeff := V.map_tangentMat c v
  have hp (w : tangentSpace k H L) : θ (pole w) =
      (V.tangentMat (tangentBaseChange c v) * V.tangentMat w).trace := by
    rw [hθ, V.tangentMat_pole w, hv]
    exact coeff_neg_one_trace_mul (V.tangentMat v) (V.tangentMat w)
  obtain ⟨s, hs⟩ := exists_coadjointValue_eq (T := L)
    { toFun := fun ξ ↦ (V.tangentMat (tangentBaseChange c v) *
        V.tangentMat (tangentBaseChange (Algebra.ofId k L) (toTangent ξ))).trace
      map_add' := fun ξ η ↦ by
        rw [map_add, tangentBaseChange_add, map_add, mul_add, Matrix.trace_add]
      map_smul' := fun a ξ ↦ by
        rw [map_smul, tangentBaseChange_smul, map_smul, Matrix.mul_smul, Matrix.trace_smul]
        exact (Algebra.smul_def _ _).symm }
  refine ⟨v, rfl, hv ▸ (hG.isNilpotentCoadjoint_iff_isNilpotent (D := D) hV (s := s)
    fun ξ ↦ ?_).1 (h s fun ξ ↦ ?_)⟩
  · rw [hs]
    rfl
  · rw [hs, hp]
    rfl

end HopfAlgebra

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t}
  {L F : Type u} [Field L] [IsAlgClosed L] [CharZero L] [Algebra k L] [Field F] [Algebra L F]
  [Algebra k F] [IsScalarTower k L F] [IsCurveField L F]
  {ψ : L ⊗[k] C.toTwoChartCurve.A →ₐ[L] F}
  {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k L)))}
  {B : Restriction C ⟨.of k L, T⟩} {d n : ℕ} (e : Module.Basis (Fin d) k (adjointComodule k H))
  {ι Y : Type*} {Λ : Type u} [AddCommGroup Λ] [AddCommGroup Y] [Finite ι] [Module.Finite ℤ Λ]
  {D : CellDatum k H ι Λ Y} {V : WeightRep D.torus n}

/-- **Invariants of a Higgs field vanish** at a point where it is nilpotent. -/
theorem coeff_charpoly_of_isNilpotentAt (hG : HopfAlgebra.IsReductive k H)
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
    {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ)
    (hψ : TwoChartCurve.IsFunctionField ψ)
    {ξ : Covector (X := bunStack X (hopfGroup k H)) ⟨.of k L, T⟩} {l : B.family.AdjointForm}
    (hl : ∀ {w : BunPoint X (hopfGroup k H)} (W : Restriction C w)
      (g : w ⟶ (⟨.of k L, T⟩ : BunPoint X (hopfGroup k H))) (D) (κ : B.family.P.vertical),
        IsLiftDifference (W.hom B g) D.1 κ → ξ.toFun g D = l.toFun κ)
    (hL : IsLatticeFamily (B.family.lattice ψ (adjointCoeff e)))
    {φ : B.family.Fibre ψ (adjointCoeff e) →ₗ[F] Ω[F⁄L]}
    (hφ : φ ∈ dualForms (B.family.lattice ψ (adjointCoeff e)))
    (hφl : ∀ v : B.family.P.rows (adjointCoeff e),
      l.toFun (AffineTorsor.rowsEquivVertical e B.family.P v) =
        formPairing hL φ (poleAdele _ (ψ (C.toTwoChartCurve.coord L)) (B.family.toFibre ψ _ v)))
    {s : B.family.Fibre ψ (adjointCoeff e)} {η : Ω[F⁄L]} (hη : η ≠ 0)
    (hs : ∀ v, traceForm e B.family ψ V.isComatrix s v • η = φ v)
    (r : DiscFrame ht ⟨.of k L, T⟩) (hξ : IsNilpotentAt ht ξ) {ε : F →ₐ[L] L⸨X⸩}
    (hε : ∀ a, ε (ψ (1 ⊗ₜ a)) =
      mapCoeffAlgHom (Algebra.ofId k L) (expansion ht (ofOverlap C (1 ⊗ₜ a))))
    {ρ : B.family.generic ψ →ₐ[k] L⸨X⸩} (hρ : ∀ a, ρ (algebraMap F _ a) = ε a)
    (hρr : B.family.P.pointEquiv (ρ.comp (B.family.genericHom ψ).toAlgHom) ≫
      B.family.ι₀.specMap ≫ B.map₀ = puncturedDiscInclusion k L ≫ r.hom)
    {π : F} (hπ : ε π = HahnSeries.single 1 1) {P : Place L F} (hPπ : ord P π = 1)
    (hP : ∀ f, f ∈ P.ring ↔ ∃ g : L⟦X⟧, (g : L⸨X⸩) = ε f) (hPη : formOrder P η = 0)
    [FiniteDimensional F ((B.family.generic ψ).rows V.c)] {j : ℕ} (hj : j < n) :
    ∃ g : L⟦X⟧, PowerSeries.constantCoeff g = 0 ∧ (g : L⸨X⸩) =
      ε (((B.family.generic ψ).adjointAction e V.isComatrix s).charpoly.coeff j) := by
  obtain ⟨h, hh⟩ := exists_smul_eq_of_ne_zero (D_ne_zero_of_ord_eq_one P hPπ) η
  have hh₀ : h ≠ 0 := by
    rintro rfl
    exact hη (by rw [← hh, zero_smul])
  have hu : h⁻¹ ∈ P.ring := by
    have h₁ : h⁻¹ • η ∈ regularForms P := by
      rw [← hh, inv_smul_smul₀ hh₀]
      exact D_mem_regularForms (mem_ring_of_ord_nonneg P (by omega))
    rwa [smul_mem_regularForms_iff P hη, hPη, neg_zero, ordGE_zero, mem_regular] at h₁
  obtain ⟨q, hq⟩ := (hP _).1 hu
  let _ : Algebra F L⸨X⸩ := (ε : F →+* L⸨X⸩).toAlgebra
  let w := AffineTorsor.adjointValue e ρ s
  let Φ : tangentSpace k H L⸨X⸩ →ₗ[L⸨X⸩] L⸨X⸩ :=
    Matrix.traceLinearMap _ _ _ ∘ₗ LinearMap.mulLeft _ (V.tangentMat (ε h • w)) ∘ₗ V.tangentMat
  have hΦ (b f) (hb : f • KaehlerDifferential.D L F π = φ b) :
      Φ (AffineTorsor.adjointValue e ρ b) = ε f := by
    have h₁ : f = traceForm e B.family ψ V.isComatrix s b * h :=
      smul_left_injective F (D_ne_zero_of_ord_eq_one P hPπ) (by
        show f • _ = (_ * h) • _
        rw [mul_smul, hh, hs, hb])
    have h₂ := AffineTorsor.algebraMap_trace_adjointAction_mul (V := V) e hρ s b
    rw [h₁, map_mul, mul_comm]
    refine Eq.trans ?_ (congrArg (ε h * ·) h₂.symm)
    show (V.tangentMat (ε h • w) * _).trace = _
    rw [map_smul, Matrix.smul_mul, Matrix.trace_smul]
    rfl
  have hξ' := hG.exists_isNilpotent_map (D := D) hV (u := ε h • w) (θ := loopForm r ξ)
    (loopForm_eq_coeff e hμ hψ hl hL hφ hφl r hε hρ hρr hπ hΦ) (loopForm_integral r ξ)
    (hξ (𝟙 _) ξ ξ.isMap_id r)
  obtain ⟨v, hv, hnil⟩ := hξ'
  have hw : V.tangentMat w = (q • V.tangentMat v).map (HahnSeries.ofPowerSeries ℤ L) := by
    have h₁ : w = (q : L⸨X⸩) • integral v := by
      rw [hv, hq, smul_smul, ← map_mul, inv_mul_cancel₀ hh₀, map_one, one_smul]
    rw [h₁, map_smul]
    refine (congrArg ((q : L⸨X⸩) • ·) (V.map_tangentMat (ofPowerSeriesAlgHom k L) v)).trans ?_
    exact Matrix.ext fun i j ↦ (PowerSeries.coe_mul _ _).symm
  refine ⟨(q • V.tangentMat v).charpoly.coeff j, ?_, ?_⟩
  · have h₁ : (q • V.tangentMat v).map PowerSeries.constantCoeff =
        PowerSeries.constantCoeff q • (V.tangentMat v).map PowerSeries.constantCoeff :=
      Matrix.ext fun i j ↦ map_mul PowerSeries.constantCoeff q (V.tangentMat v i j)
    have h₂ := (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent
      (h₁ ▸ hnil.smul (PowerSeries.constantCoeff q))).eq_zero
    rw [← Polynomial.coeff_map, ← Matrix.charpoly_map, sub_eq_zero.1 h₂, Polynomial.coeff_X_pow,
      Fintype.card_fin, if_neg hj.ne]
  · have h₁ := congrArg (Polynomial.coeff · j)
      (AffineTorsor.map_charpoly_adjointAction (V := V) e hρ s)
    refine Eq.trans ?_ (h₁.symm.trans (Polynomial.coeff_map _ _))
    show _ = (V.tangentMat w).charpoly.coeff j
    rw [hw, Matrix.charpoly_map, Polynomial.coeff_map]

end SatakeTheory.MainEquivalence
