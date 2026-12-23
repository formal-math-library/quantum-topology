import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Curve
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.Integral
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.ExistsPinning
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.RootDatum
import Canon.Lemmas.MainEquivalence.Higgs.DiscFrames
import Canon.Lemmas.MainEquivalence.Higgs.GenericFrames
import Canon.Lemmas.MainEquivalence.Higgs.InfinitePlaces
import Canon.Lemmas.MainEquivalence.Higgs.NilpotentPlaces
import Canon.Lemmas.FurtherProofs.SemistableCriterion.DedekindCharts

/-!
# Nilpotent Higgs fields

A covector of the stack of bundles over an algebraically closed field is given by a section of the
adjoint bundle over the function field and a differential.  If the covector is nilpotent at every
point over the ground field, the section is nilpotent.  So the covector vanishes on the derivations
of the constants.

## Main results

* `SatakeTheory.MainEquivalence.isNilpotent_adjointAction`: the section.
* `SatakeTheory.MainEquivalence.toFun_id_eq_zero_of_isAlgClosed`: derivations of the constants.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry AlgebraicSet
open ClassicalLanglands CurveField HopfAlgebra KaehlerDifferential LanglandsStatement LaurentSeries
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.BunG.TwoChartTorsor (IsLiftDifference adjointAction traceForm)
open ClassicalLanglands.FunctionField (expansion ofOverlap)
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (Restriction restriction)
open DerivedGeometry.ClassicalPrestack Opposite TensorProduct
open scoped PowerSeries

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.Smooth k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {L F : Type u} [Field L] [IsAlgClosed L] [CharZero L] [Algebra k L] [Field F] [Algebra L F]
  [Algebra k F] [IsScalarTower k L F] [IsCurveField L F]
  {ψ : L ⊗[k] C.toTwoChartCurve.A →ₐ[L] F}
  {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k L)))}
  {B : Restriction C ⟨.of k L, T⟩} [ConnectedSpace (PrimeSpectrum H)] {d n : ℕ}
  (e : Module.Basis (Fin d) k (adjointComodule k H)) {ι Y : Type*} {Λ : Type u} [AddCommGroup Λ]
  [AddCommGroup Y] [Finite ι] [Module.Finite ℤ Λ] {D : CellDatum k H ι Λ Y}
  {V : WeightRep D.torus n}

/-- **A Higgs field is nilpotent** if it is nilpotent at every point over the ground field. -/
theorem isNilpotent_adjointAction (hG : HopfAlgebra.IsReductive k H)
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
    (hξ : ∀ {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
      {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t),
        IsNilpotentAt ht ξ) :
    IsNilpotent (adjointAction e B.family ψ V.isComatrix s) := by
  have hQ : FiniteDimensional F ((B.family.generic ψ).rows V.c) :=
    (B.family.generic ψ).isTorsor.finite_equivariantRows V.isComatrix
  have h (j : ℕ) (hj : j < n) :
      ((B.family.generic ψ).adjointAction e V.isComatrix s).charpoly.coeff j = 0 := by
    by_contra hc
    obtain ⟨P, ⟨x, t, ht, ε, π, hε, hπ, hPπ, hP⟩, hP'⟩ :=
      ((infinite_setOf_fieldExpansion hψ).sdiff ((finite_setOf_formOrder_ne_zero η).union
        (finite_setOf_notMem (k := L)
          (((B.family.generic ψ).adjointAction e V.isComatrix s).charpoly.coeff j)⁻¹))).nonempty
    obtain ⟨hPη, hPc⟩ := not_or.1 hP'
    obtain ⟨r⟩ := nonempty_discFrame_field ht T
    obtain ⟨ρ, hρ, hρr⟩ := exists_genericFrame (B := B) r hε
    obtain ⟨g, hg₀, hg⟩ := coeff_charpoly_of_isNilpotentAt (D := D) e hG hV hμ hψ hl hL hφ hφl hη hs
      r (hξ ht) hε hρ hρr hπ hPπ hP (not_not.1 hPη) hj
    obtain ⟨g', hg'⟩ := (hP _).1 (not_not.1 hPc)
    have h₁ : g * g' = 1 := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (by
      rw [map_mul, map_one]
      refine (congrArg₂ (· * ·) hg hg').trans ?_
      show _ * _ = _
      rw [← map_mul, mul_inv_cancel₀ hc, map_one])
    have h₂ := congrArg PowerSeries.constantCoeff h₁
    rw [map_mul, hg₀, zero_mul, map_one] at h₂
    exact zero_ne_one h₂
  let N := (B.family.generic ψ).adjointAction e V.isComatrix s
  have hn : N.charpoly.natDegree = n :=
    N.charpoly_natDegree.trans ((B.family.generic ψ).finrank_rows V.isComatrix)
  refine (LinearMap.isNilpotent_iff_charpoly N).2 ?_
  rw [(B.family.generic ψ).finrank_rows V.isComatrix]
  refine Polynomial.ext fun j ↦ ?_
  rw [Polynomial.coeff_X_pow]
  rcases lt_trichotomy j n with hj | rfl | hj
  · rw [h j hj, if_neg hj.ne]
  · rw [if_pos rfl, ← N.charpoly_monic.coeff_natDegree, hn]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hn.trans_lt hj), if_neg hj.ne']

/-- **Nilpotent covectors vanish on the derivations of the constants**, for a bundle over an
algebraically closed field. -/
theorem toFun_id_eq_zero_of_isAlgClosed (hG : HopfAlgebra.IsReductive k H)
    {L : Type u} [Field L] [IsAlgClosed L] [Algebra k L]
    {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k L)))}
    {ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k L, T⟩ : BunPoint X (hopfGroup k H))}
    (hξ : ∀ {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
      {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t),
        IsNilpotentAt ht ξ) (E) :
    ξ.toFun (𝟙 (⟨.of k L, T⟩ : BunPoint X (hopfGroup k H))) E = 0 := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨C⟩ := AlgebraicGeometry.DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨B⟩ : Nonempty (Restriction C (⟨.of k L, T⟩ : BunPoint X (hopfGroup k H))) :=
    ⟨restriction C _⟩
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  have := C.isDedekindDomain₀ L
  have := C.isDedekindDomain₁ L
  have := C.toTwoChartCurve.isDomain (K := L)
  obtain ⟨F, _, _, _, _, ψ, hψ⟩ : ∃ (F : Type u) (_ : Field F) (_ : Algebra L F) (_ : Algebra k F)
      (_ : IsScalarTower k L F) (ψ : L ⊗[k] C.toTwoChartCurve.A →ₐ[L] F),
      TwoChartCurve.IsFunctionField ψ :=
    ⟨FractionRing (L ⊗[k] C.toTwoChartCurve.A), inferInstance, inferInstance, inferInstance,
      inferInstance, IsScalarTower.toAlgHom L _ _, IsFractionRing.injective _ _, fun z ↦ by
        obtain ⟨a, b, -, h⟩ := IsFractionRing.div_surjective (L ⊗[k] C.toTwoChartCurve.A) z
        exact ⟨a, b, h.symm⟩⟩
  have := hψ.isCurveField
  obtain ⟨e⟩ : Nonempty (Module.Basis (Fin _) k (adjointComodule k H)) := ⟨Module.finBasis k _⟩
  have hL := B.family.isLatticeFamily_lattice hψ
    (FDComod.isComatrix_coeff (adjointComodule k H) e).transpose_antipode
  obtain ⟨Λ, _, _, _, ⟨P⟩⟩ := hG.exists_pinning
  have hD := P.toBorelTorus.exists_cellDatum hG
  obtain ⟨ι, _, D, -⟩ := hD
  obtain ⟨n, -, V, hV⟩ := exists_weightRep D.torus
  have hl := B.exists_adjointForm hμ ξ
  obtain ⟨l, hl⟩ := hl
  have hφ := l.exists_dualForms_eq e hψ hL
  obtain ⟨φ, hφ, hφl⟩ := hφ
  have := infinite_place (k := L) (K := F)
  obtain ⟨π, -, hπ⟩ := exists_ord_eq_one (Classical.arbitrary (Place L F))
  have hη := D_ne_zero_of_ord_eq_one _ hπ
  have hs := TwoChartTorsor.exists_traceForm_eq (D := D) e hψ hG hV hφ hη
  obtain ⟨s, hs, hs'⟩ := hs
  have hN := isNilpotent_adjointAction (D := D) e hG hV hμ hψ @hl hL hφ hφl hη hs hξ
  have hκ := TwoChartTorsor.exists_isLiftDifference hμ (B.hom B (𝟙 _)) E.2
  obtain ⟨κ, hκ⟩ := hκ
  obtain ⟨v, rfl⟩ := (AffineTorsor.rowsEquivVertical e B.family.P).surjective κ
  rw [hl B (𝟙 _) E _ hκ, hφl, formPairing_apply]
  rw [B.hom_id] at hκ
  refine Eq.trans (finsum_congr fun x ↦ ?_) (hκ.finsum_traceForm_eq_zero e hψ hs' hN)
  rw [hs]

end SatakeTheory.MainEquivalence
