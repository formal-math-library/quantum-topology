import Canon.Lemmas.AffineGroup.Smooth
import Canon.Lemmas.LanglandsSpectral.ICN.CoordinateDual
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.LocalSystemLifts
import Canon.Lemmas.MainEquivalence.Connected.ConstantReduction
import Canon.Lemmas.MainEquivalence.Connected.Genus
import Canon.Lemmas.MainEquivalence.Connected.HorizontalFamily
import Canon.Lemmas.MainEquivalence.Connected.HorizontalSection
import Canon.Lemmas.MainEquivalence.Separated.FamilyDictionary
import Canon.Lemmas.FurtherProofs.SemistableCriterion.DedekindCharts

/-!
# The irreducible local systems of a family form an open set

A local system over a field is reducible when, over the algebraic closure, one of finitely many
associated bundles has a horizontal line with values in a closed cone.  Such lines are sections of a
twist that is the same for all members of a family, and the members that have one are closed.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.FamilyConnection.exists_opens_row_eq_zero`: the members
  of a family without horizontal lines.
* `ClassicalLanglands.LocalSystemPoint.exists_opens_isIrreducible`: the irreducible members.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite CurveField
  HopfAlgebra TensorProduct
open ClassicalLanglands.BunG.TwoChartTorsor (FamilyConnection)
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)
open MainEquivalence (IsConnectionOf IsHorizontalLine exists_isConnectionOf isHorizontal_hom)
open SatakeTheory.CoarseFunctor.Presentation (restriction)

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H R : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {C : TwoChartCover X.hom} {E : C.toTwoChartCurve.CoordinateFields} [CommRing R] [Algebra k R]
  {T : TwoChartTorsor H C.toTwoChartCurve R} {n : ℕ} {c : Fin n → Fin n → H}

/-- **The members of a family without horizontal lines form an open set.** -/
theorem FamilyConnection.exists_opens_row_eq_zero (hE : E.IsDual) (κ : FamilyConnection E T)
    (hc : FDComod.IsComatrix (k := k) c) {A : Type*} [CommRing A] [Algebra k A] (a : Fin n → A) :
    ∃ U : TopologicalSpace.Opens (PrimeSpectrum R), ∀ (K : Type u) [Field K] [IsAlgClosed K]
      [Algebra k K] (f : R →ₐ[k] K) (T' : TwoChartTorsor H C.toTwoChartCurve K)
      (κ' : FamilyConnection E T') (h : Hom f T T'), h.IsHorizontal κ κ' →
        (PrimeSpectrum.comap f.toRingHom ⊥ ∈ U ↔ ∀ u : T'.P₀.rows c,
          IsHorizontalLine k a κ'.conn₀ (u : Fin n → T'.P₀.A) → u = 0) := by
  obtain ⟨φ₀, hφ₀, hy₀⟩ := hE.exists₀
  obtain ⟨φ₁, hφ₁, hy₁⟩ := hE.exists₁
  have : Algebra.Smooth k C.toTwoChartCurve.A₀ := by
    let := φ₀.toRingHom.toAlgebra
    have : IsScalarTower k (Polynomial k) C.toTwoChartCurve.A₀ := .of_algHom φ₀
    have : Algebra.Etale (Polynomial k) C.toTwoChartCurve.A₀ := hφ₀
    have : Algebra.Smooth k (Polynomial k) := { }
    exact .comp k (Polynomial k) C.toTwoChartCurve.A₀
  obtain ⟨m₀, hm₀⟩ := T.exists_surjective_cech hc
  let F₀ := FractionRing C.toTwoChartCurve.A
  obtain ⟨U, hU⟩ :=
    κ.exists_opens_isHorizontalLine hc (hm₀ (max m₀ (genus k F₀)) (le_max_left _ _)) a
  refine ⟨U, fun K _ _ _ f T' κ' h hh ↦ (hU K f T' κ' h hh).trans ⟨fun h0 u hu ↦ ?_,
    fun h0 w hw hl ↦ ?_⟩⟩
  · by_contra hu0
    have := C.isDedekindDomain₀ K
    have := C.isDedekindDomain₁ K
    have := C.toTwoChartCurve.isDomain (K := K)
    let F := FractionRing (K ⊗[k] C.toTwoChartCurve.A)
    let ψ : K ⊗[k] C.toTwoChartCurve.A →ₐ[K] F := IsScalarTower.toAlgHom K _ F
    have hψ : TwoChartCurve.IsFunctionField ψ := ⟨IsFractionRing.injective _ _, fun z ↦ by
      obtain ⟨a, b, -, h⟩ := IsFractionRing.div_surjective (K ⊗[k] C.toTwoChartCurve.A) z
      exact ⟨a, b, h.symm⟩⟩
    have := hψ.isCurveField
    obtain ⟨w, hw, hw0, hl⟩ := κ'.exists_section_of_isHorizontalLine hψ hc hy₀ hy₁ hu0 hu
      ((Nat.cast_le.2 (hψ.genus_eq F₀).le).trans (le_max_right m₀ _))
    exact hw0 (by rw [h0 w hw hl]; rfl)
  · have h₀ : w.1 = 0 := h0 w.1 hl
    have h₁ := LinearMap.mem_ker.1 hw
    simp only [cech, LinearMap.coe_mk, AddHom.coe_mk, h₀, map_zero, zero_sub, neg_eq_zero] at h₁
    have h₂ := (IsUnit.smul_eq_zero (C.toTwoChartCurve.coord K ^ _).isUnit).1 h₁
    exact Prod.ext h₀ (Subtype.ext (funext fun j ↦
      T'.ι₁.injective (C.toTwoChartCurve.res₁_injective K)
        ((congrFun (congrArg Subtype.val h₂) j).trans (map_zero _).symm)))

end ClassicalLanglands.BunG.TwoChartTorsor

namespace ClassicalLanglands.LocalSystemPoint

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {H : Type u} [CommRing H]
  [HopfAlgebra k H]

/-- A local system over a field extends to the algebraic closure. -/
theorem exists_hom_isAlgClosed [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
    {A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    (hA : IsField A.toBunPoint.algebra) : ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K)
      (_ : Algebra k K) (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
        (X ⊗ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K))))
      (d : P.ConnectionAlongFst), Nonempty (A ⟶ ⟨⟨CommAlgCat.of k K, P⟩, d⟩) := by
  let := hA.toField
  let K := AlgebraicClosure A.toBunPoint.algebra
  let f : A.toBunPoint.algebra ⟶ CommAlgCat.of k K :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k A.toBunPoint.algebra K)
  obtain ⟨⟨⟨R, P⟩, d⟩, m, hm⟩ := A.exists_lift f
  obtain rfl : R = CommAlgCat.of k K := IsHomLift.codomain_eq (toAlgebra X _) f m
  exact ⟨K, inferInstance, inferInstance, inferInstance, P, d, ⟨m⟩⟩

variable [IsAlgClosed k] [CharZero k] [IsSmoothProjectiveCurve X.hom]
  [ConnectedSpace (PrimeSpectrum H)]

/-- **The irreducible members of a family of local systems form an open set.** -/
theorem exists_opens_isIrreducible (hH : IsReductive k H)
    (A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))) :
    ∃ U : TopologicalSpace.Opens (PrimeSpectrum A.toBunPoint.algebra), ∀ B (m : A ⟶ B),
      ((∀ p, PrimeSpectrum.comap m.toBunHom.map.hom.toRingHom p ∈ U) → B.IsIrreducible) ∧
      (IsField B.toBunPoint.algebra → B.IsIrreducible →
        ∀ p, PrimeSpectrum.comap m.toBunHom.map.hom.toRingHom p ∈ U) := by
  have := hH.1
  have := smooth_of_finiteType_of_charZero k H
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨C, ⟨_, φ₀, hφ₀⟩, ⟨_, φ₁, hφ₁⟩, -⟩ :=
    LanglandsStatement.exists_coordinateChartCover (X := X)
  obtain ⟨E, hy₀, hy₁⟩ := LanglandsSpectral.exists_dualFields C.toTwoChartCurve φ₀ φ₁ hφ₀ hφ₁
  have hE : E.IsDual := ⟨⟨φ₀, hφ₀, hy₀⟩, ⟨φ₁, hφ₁, hy₁⟩⟩
  obtain ⟨S, _, n, c, o, hc, ho, hJ, hpar⟩ := hH.exists_row_of_isParabolic
  obtain ⟨κ, hκ⟩ := exists_isConnectionOf E (W := restriction C A.toBunPoint) A.connection
  choose U hU using fun s ↦ κ.exists_opens_row_eq_zero hE (hc s) (c s (o s))
  have key {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K]
      {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
        (X ⊗ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)))}
      {d : P.ConnectionAlongFst} (m : A ⟶ ⟨⟨CommAlgCat.of k K, P⟩, d⟩)
      {κ' : FamilyConnection E (restriction C ⟨CommAlgCat.of k K, P⟩).family}
      (hκ' : IsConnectionOf κ' d) (s : S) :=
    hU s K m.toBunHom.map.hom _ κ' ((restriction C A.toBunPoint).hom (restriction C _) m.toBunHom)
      (isHorizontal_hom hκ hκ' m)
  refine ⟨⟨⋂ s, U s, isOpen_iInter_of_finite fun s ↦ (U s).isOpen⟩, fun B m ↦
    ⟨fun hB D hD g H' _ _ π hπ Q c' w hw ↦ ?_, fun hB hirr p ↦ ?_⟩⟩
  · by_contra hinj
    obtain ⟨s, g', χ, h⟩ := hpar H' π hπ hinj
    obtain ⟨κ₁, hκ₁⟩ := exists_isConnectionOf E (W := restriction C D.toBunPoint) D.connection
    have := hD.nontrivial
    obtain ⟨u, hu, hu0, hl⟩ := MainEquivalence.exists_isHorizontalLine_of_isCompatible
      κ₁.isConnection₀ hκ₁.hasDerivation₀ hw (hc s) h
    obtain ⟨K, _, _, _, P, d, ⟨m'⟩⟩ := exists_hom_isAlgClosed hD
    obtain ⟨κ₂, hκ₂⟩ := exists_isConnectionOf E (W := restriction C ⟨CommAlgCat.of k K, P⟩) d
    let φ := (restriction C D.toBunPoint).hom (restriction C ⟨CommAlgCat.of k K, P⟩) m'.toBunHom
    have hφ := isHorizontal_hom hκ₁ hκ₂ m'
    have h0 := (key (m ≫ g ≫ m') hκ₂ s).1
      (Set.mem_iInter.1 (hB (PrimeSpectrum.comap (g ≫ m').toBunHom.map.hom.toRingHom ⊥)) s)
      (φ.hom₀.mapRows ⟨u, hu⟩) (hl.comp hφ.isRestriction₀)
    refine hu0 (funext fun j ↦ φ.hom₀.injective ?_ ((congrFun (congrArg Subtype.val h0) j).trans
      (map_zero _).symm))
    let := hD.toField
    exact Module.Flat.rTensor_preserves_injective_linearMap m'.toBunHom.map.hom.toLinearMap
      m'.toBunHom.map.hom.toRingHom.injective
  · obtain ⟨K, _, _, _, P, d, ⟨m'⟩⟩ := exists_hom_isAlgClosed hB
    obtain ⟨κ₂, hκ₂⟩ := exists_isConnectionOf E (W := restriction C ⟨CommAlgCat.of k K, P⟩) d
    obtain rfl : p = PrimeSpectrum.comap m'.toBunHom.map.hom.toRingHom ⊥ := by
      let := hB.toField
      exact Subsingleton.elim _ _
    refine Set.mem_iInter.2 fun s ↦ (key (m ≫ m') hκ₂ s).2 fun u hu ↦ ?_
    by_contra hu0
    have := isHopfIdeal_rowIdeal (hc s) (o s)
    have : IsDomain (K ⊗[k] C.toTwoChartCurve.A₀) := C.toTwoChartCurve.isDomain₀
    let π := Bialgebra.Quotient.mkBialgHom (R := k) (rowIdeal (c s) (o s))
    have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
    have hker : RingHom.ker (π : H →ₐ[k] H ⧸ rowIdeal (c s) (o s)) = rowIdeal (c s) (o s) :=
      Ideal.mk_ker
    obtain ⟨Q, c', w, hw⟩ := MainEquivalence.exists_reduction_of_isHorizontalLine
      (A := ⟨⟨CommAlgCat.of k K, P⟩, d⟩) (Field.toIsField K) (fun h ↦ one_ne_zero (hy₀.symm.trans
        (DFunLike.congr_fun h _))) κ₂.isConnection₀ hκ₂.hasDerivation₀ (hc s) (ho s)
      u.2 (fun h ↦ hu0 (Subtype.ext h)) hu hπ hker
    obtain ⟨hne, J, hJ, hle⟩ := hJ s
    exact hne (hker.symm.trans ((RingHom.injective_iff_ker_eq_bot _).1
      (hirr _ (Field.toIsField K) m' _ _ _ π ⟨hπ, J, hJ, hker.trans_le hle⟩ Q c' w hw)))

end ClassicalLanglands.LocalSystemPoint
