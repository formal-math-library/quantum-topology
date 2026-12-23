import Canon.Lemmas.MainEquivalence.Covectors.BundleForms
import Canon.Lemmas.MainEquivalence.Higgs.ExpansionPlaces
import Canon.Lemmas.MainEquivalence.Higgs.Forms
import Canon.Lemmas.MainEquivalence.Higgs.FrameResidues
import Canon.Lemmas.MainEquivalence.Higgs.OnePlace
import Canon.Lemmas.MainEquivalence.Higgs.PointPlaces
import Canon.Lemmas.FurtherProofs.SemistableCriterion.DedekindCharts
import Canon.MainEquivalence.FramePoint
import Canon.MainEquivalence.PointValues

/-!
# Values of covectors on loops are residues

A covector of a bundle is a form `φ` on the adjoint bundle with values in the differentials.  In a
frame on the disc at a point it becomes a linear form `Φ` on the Lie algebra over the Laurent
series, and the value of the covector on the loop `1 + ε u` is the residue of `Φ u`.

## Main results

* `SatakeTheory.MainEquivalence.loopForm_eq_coeff`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry AlgebraicSet
open ClassicalLanglands CurveField HopfAlgebra KaehlerDifferential LanglandsStatement LaurentSeries
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.BunG.TwoChartTorsor (IsLiftDifference)
open ClassicalLanglands.FunctionField (expansion ofOverlap)
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (Restriction)
open DerivedGeometry.ClassicalPrestack Opposite TensorProduct
open scoped LaurentSeries PowerSeries

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H K F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Field K] [Algebra k K]
  [Field F] [Algebra k F] [Algebra K F] [IsScalarTower k K F] {C : TwoChartCurve k}
  (T : TwoChartTorsor H C K) {ψ : K ⊗[k] C.A →ₐ[K] F} {n : ℕ} {c : Fin n → Fin n → H}
  {x : Place K F}

/-- The sections over the first chart are regular there. -/
theorem toFibre₀_mem_lattice (hx : ψ (C.coord K) ∈ x.ring) (q : T.P₀.rows c) :
    T.toFibre₀ ψ c q ∈ T.lattice ψ c x := by
  rw [T.lattice_eq₀ hx, ← one_smul F (T.toFibre₀ ψ c q)]
  exact smul_mem_generatedLattice _ (one_mem x.ring) q

/-- The sections over the second chart are regular there. -/
theorem toFibre₁_mem_lattice [IsAlgClosed k] [IsAlgClosed K] [IsDedekindDomain (K ⊗[k] C.A₀)]
    [IsDedekindDomain (K ⊗[k] C.A₁)] (hψ : TwoChartCurve.IsFunctionField ψ)
    (hc : FDComod.IsComatrix (k := k) c) (hx : (ψ (C.coord K))⁻¹ ∈ x.ring) (q : T.P₁.rows c) :
    T.toFibre₁ ψ c q ∈ T.lattice ψ c x := by
  rw [T.lattice_eq₁ hψ hc hx, ← one_smul F (T.toFibre₁ ψ c q)]
  exact smul_mem_generatedLattice _ (one_mem x.ring) q

end ClassicalLanglands.BunG.TwoChartTorsor

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.Smooth k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t}
  {L F : Type u} [Field L] [IsAlgClosed L] [CharZero L] [Algebra k L] [Field F] [Algebra L F]
  [Algebra k F] [IsScalarTower k L F] [IsCurveField L F]
  {ψ : L ⊗[k] C.toTwoChartCurve.A →ₐ[L] F}
  {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k L)))}
  {B : Restriction C ⟨.of k L, T⟩} {d : ℕ} (e : Module.Basis (Fin d) k (adjointComodule k H))

/-- **The value of a covector on a loop** is a residue. -/
theorem loopForm_eq_coeff {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ)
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
    (r : DiscFrame ht ⟨.of k L, T⟩) {ε : F →ₐ[L] L⸨X⸩}
    (hε : ∀ a, ε (ψ (1 ⊗ₜ a)) =
      mapCoeffAlgHom (Algebra.ofId k L) (expansion ht (ofOverlap C (1 ⊗ₜ a))))
    {ρ : B.family.generic ψ →ₐ[k] L⸨X⸩} (hρ : ∀ a, ρ (algebraMap F _ a) = ε a)
    (hρr : B.family.P.pointEquiv (ρ.comp (B.family.genericHom ψ).toAlgHom) ≫
      B.family.ι₀.specMap ≫ B.map₀ = puncturedDiscInclusion k L ≫ r.hom)
    {π : F} (hπ : ε π = HahnSeries.single 1 1)
    {Φ : tangentSpace k H L⸨X⸩ →ₗ[L⸨X⸩] L⸨X⸩}
    (hΦ : ∀ b f, f • D L F π = φ b → Φ (AffineTorsor.adjointValue e ρ b) = ε f)
    (u : tangentSpace k H L⸨X⸩) :
    loopForm r ξ u = (Φ u).coeff (-1) := by
  have := C.isDedekindDomain₀ L
  have := C.isDedekindDomain₁ L
  have he (c : L) : (ε : F →+* L⸨X⸩) (algebraMap L F c) = HahnSeries.C c :=
    (ε.commutes c).trans
      ((HahnSeries.algebraMap_apply' _ _).trans (HahnSeries.ofPowerSeries_C c))
  obtain ⟨P, hPπ, hP⟩ := exists_place_of_expansion (e := (ε : F →+* L⸨X⸩)) he hπ
  have h := Glueing.exists_isLoopClass
    (E := Glueing.ofFrame (C := pointCover ht) ⟨.of k L, T⟩ r.hom r.hom_proj) (B := B)
    (B.family.genericHom ψ) (χ₀ := (ψ.comp (C.toTwoChartCurve.res₀ L)).restrictScalars k)
    (fun _ ↦ rfl) (χ₁ := (ψ.comp (C.toTwoChartCurve.res₁ L)).restrictScalars k) (fun _ ↦ rfl) e
    (comap_ne_ratPointImage_generic hψ hε hP) hμ u
  refine h.elim fun κ hκ ↦ hκ.2.elim fun v₀ hv ↦ hv.elim fun v₁ hv ↦ ?_
  have h₁ := hκ.1 ξ l hl
  have hc : FDComod.IsComatrix (k := k) (adjointCoeff e) :=
    (FDComod.isComatrix_coeff (adjointComodule k H) e).transpose_antipode
  have h₀ (z : Place L F) (hz : z ≠ P) (hx : ψ (C.toTwoChartCurve.coord L) ∈ z.ring) :
      v₀ ∈ B.family.lattice ψ (adjointCoeff e) z := by
    have hm (b) : ψ (C.toTwoChartCurve.res₀ L b) ∈ z.ring := (hψ.mem_range_iff₀ _).1 ⟨b, rfl⟩ z hx
    rw [B.family.lattice_eq₀ hx]
    exact hv.2.1.mem_generatedLattice B.isRealisation.isBaseChange₀
      (χ' := (ψ.comp (C.toTwoChartCurve.res₀ L)).toRingHom.codRestrict z.ring.toSubring hm)
      (fun _ ↦ rfl) (comap_ne_ratPointImage₀ hψ hε hP hz fun _ ↦ rfl)
  have h₂ (z : Place L F) (hz : z ≠ P) (hx : ψ (C.toTwoChartCurve.coord L) ∉ z.ring) :
      v₁ ∈ B.family.lattice ψ (adjointCoeff e) z := by
    have hx' := (z.ring.mem_or_inv_mem _).resolve_left hx
    have hm (b) : ψ (C.toTwoChartCurve.res₁ L b) ∈ z.ring := (hψ.mem_range_iff₁ _).1 ⟨b, rfl⟩ z hx'
    rw [B.family.lattice_eq₁ hψ hc hx']
    exact hv.2.2.mem_generatedLattice B.isRealisation.isBaseChange₁
      (χ' := (ψ.comp (C.toTwoChartCurve.res₁ L)).toRingHom.codRestrict z.ring.toSubring hm)
      (fun _ ↦ rfl) (comap_ne_ratPointImage₁ hψ hε hP hz fun _ ↦ rfl)
  have hres (b : B.family.Fibre ψ (adjointCoeff e)) :
      placeResidue P (φ b) = (Φ (AffineTorsor.adjointValue e ρ b)).coeff (-1) := by
    obtain ⟨f, hf, h, -⟩ := exists_smul_D_eq_of_expansion he hπ hPπ hP (φ b)
    rw [hΦ b f hf]
    exact h
  have hreg {b : B.family.Fibre ψ (adjointCoeff e)}
      (hb : b ∈ B.family.lattice ψ (adjointCoeff e) P) :
      ∃ g : L⟦X⟧, (g : L⸨X⸩) = Φ (AffineTorsor.adjointValue e ρ b) := by
    obtain ⟨f, hf, -, h⟩ := exists_smul_D_eq_of_expansion he hπ hPπ hP (φ b)
    rw [hΦ b f hf]
    exact h (hφ P b hb)
  refine (h₁.trans (hφl κ)).trans ?_
  by_cases hx : ψ (C.toTwoChartCurve.coord L) ∈ P.ring
  · have h := exists_chartExpansion₀ ht ((coord_mem_ring_iff_of_fieldExpansion hε hP).1.1 hx)
    obtain ⟨ε₀, hj, hε₀⟩ := h
    have h₃ : (Φ u).coeff (-1) = (Φ (AffineTorsor.adjointValue e ρ v₀)).coeff (-1) := by
      refine hv.2.1.coeff_eq hj B.isRealisation.isBaseChange₀ ?_
        (fun b ↦ (hρ _).trans (fieldExpansion_map hε hε₀ (fun _ _ ↦ rfl) b)) fun q ↦ ?_
      · exact (congrArg (· ≫ B.map₀) (AffineTorsor.pointEquiv_specMap
          B.family.ι₀ (ρ.comp (B.family.genericHom ψ).toAlgHom)).symm).trans
            ((Category.assoc _ _ _).trans hρr)
      · exact hreg (B.family.toFibre₀_mem_lattice hx q)
    exact (hL.formPairing_poleAdele hφ hv.1 h₀ h₂ (w := v₀) (fun _ ↦ rfl) fun h ↦
      (h hx).elim).trans ((hres v₀).trans h₃.symm)
  · have hx' := (P.ring.mem_or_inv_mem _).resolve_left hx
    have h := exists_chartExpansion₁ ht ((coord_mem_ring_iff_of_fieldExpansion hε hP).2.1 hx')
    obtain ⟨ε₁, hj, hε₁⟩ := h
    have h₃ : (Φ u).coeff (-1) = (Φ (AffineTorsor.adjointValue e ρ v₁)).coeff (-1) := by
      refine hv.2.2.coeff_eq hj B.isRealisation.isBaseChange₁ ?_
        (fun b ↦ (hρ _).trans (fieldExpansion_map hε hε₁ (fun _ _ ↦ rfl) b)) fun q ↦ ?_
      · exact (congrArg (· ≫ B.map₁) (AffineTorsor.pointEquiv_specMap
          B.family.ι₁ (ρ.comp (B.family.genericHom ψ).toAlgHom)).symm).trans
            ((Category.assoc _ _ _).trans ((congrArg _ B.isRealisation.comm.symm).trans hρr))
      · exact hreg (B.family.toFibre₁_mem_lattice hψ hc hx' q)
    exact (hL.formPairing_poleAdele hφ hv.1 h₀ h₂ (w := v₁) (fun h ↦ (hx h).elim) fun _ ↦
      rfl).trans ((hres v₁).trans h₃.symm)

end SatakeTheory.MainEquivalence
