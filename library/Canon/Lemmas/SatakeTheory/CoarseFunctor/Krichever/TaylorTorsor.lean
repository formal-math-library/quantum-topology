import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.SectionTorsor
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.TaylorValues

/-!
# Taylor expansions of the torsors of a local system

A local system on a curve that comes from expansions at a point is trivial at the point.
Transported to an infinitesimal neighbourhood of the point, the functions on its torsor over a chart
have their Taylor expansions as coordinates.

## Main results

* `SatakeTheory.CoarseFunctor.IsTorsorExpansion.exists_pointRestriction`: expansions over a chart are
  expansions at its classical point.
* `SatakeTheory.CoarseFunctor.exists_localSystem_expansion`: the local system of a torsor on the curve
  without the point, with its expansions on two charts.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory LaurentSeries ClassicalLanglands DerivedGeometry
open HopfAlgebra MonoidalCategory TensorProduct RightComodule LanglandsStatement
open CartesianMonoidalCategory (toUnit)
open AlgebraicGeometry.SchemeTorsor (AffineRestriction ConnectionAlongFst)
open ClassicalLanglands.Picard (TwoChartCover)
open Coalgebra (counit)
open DeRhamCrystal (parameters)
open LanglandsSpectral (chartRestriction exists_chartDerivation)
open LanglandsStatement.ProjectiveLine (baseDerivation)

attribute [local instance 2000] HahnSeries.instAlgebra

namespace SatakeTheory.CoarseFunctor

section Iso

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {R : Type u}
  [CommRing R] [Algebra k R] {A : Type u} [CommRing A] [Algebra k A] {e : A →ₐ[k] k⸨X⸩} {h : k⸨X⸩}
  {T T' : AffineTorsor k H (R ⊗[k] A)} {δ : Derivation k T.A T.A} {δ' : Derivation k T'.A T'.A}
  {ε : T.A →ₐ[k] R⸨X⸩ ⊗[k] H}

/-- Expansions of isomorphic torsors. -/
theorem IsTorsorExpansion.comp (hε : IsTorsorExpansion e h δ ε)
    (φ : AffineTorsor.Hom (AlgHom.id k _) T' T) (hφ : ∀ a, δ (φ.toAlgHom a) = φ.toAlgHom (δ' a)) :
    IsTorsorExpansion e h δ' (ε.comp φ.toAlgHom) where
  injective := hε.injective.comp (φ.bijective fun _ => rfl).1
  isEquivariant := (hε.isEquivariant.comp φ.isEquivariant).congr fun _ => rfl
  map_algebraMap b := (congrArg ε (φ.map_algebraMap b)).trans (hε.map_algebraMap b)
  map_derivation a := (congrArg ε (hφ a).symm).trans (hε.map_derivation _)

/-- The value at the identity over the point of functions on the chart. -/
theorem IsTorsorExpansion.value_algebraMap (hε : IsTorsorExpansion e h δ ε) {w : T.A →ₐ[k] R}
    (hw : ∀ a, w a = (legContract (counit (R := k)) (ε a)).coeff 0) (b : R ⊗[k] A) :
    w (algebraMap _ _ b) = (expandOver R e b).coeff 0 := by
  rw [hw, hε.map_algebraMap, legContract_tmul, Bialgebra.counit_one, one_smul]

end Iso

section Chart

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
  {q : ReductionPoint X} {j : parameters q.1.obj ⟶ X}

omit [CharZero k] in
/-- **Expansions over a chart** are expansions at its classical point. -/
theorem IsTorsorExpansion.exists_pointRestriction (hj : pointLift q = j)
    {r : AffineRestriction A.toBunPoint.torsor (prodChart j A.toBunPoint.algebra)}
    {D : Derivation k q.1.obj q.1.obj} {e : q.1.obj →ₐ[k] k⸨X⸩} {h : k⸨X⸩}
    {δ : Derivation k r.torsor.A r.torsor.A}
    {ε : r.torsor.A →ₐ[k] A.toBunPoint.algebra⸨X⸩ ⊗[k] H}
    (hε : IsTorsorExpansion (P := r.torsor) e h δ ε)
    (hδ : r.torsor.IsConnectionOver (baseDerivation A.toBunPoint.algebra D) δ)
    (hC : A.connection.HasDerivation r δ) :
    ∃ (φ : AffineTorsor.Hom (AlgHom.id k _) (chartRestriction q A).torsor r.torsor)
      (δ' : Derivation k (chartRestriction q A).torsor.A (chartRestriction q A).torsor.A),
      algHomEquivSpec φ.toAlgHom ≫ (chartRestriction q A).point = r.point ∧
      IsTorsorExpansion (P := (chartRestriction q A).torsor) e h δ' (ε.comp φ.toAlgHom) ∧
      (chartRestriction q A).torsor.IsConnectionOver (baseDerivation A.toBunPoint.algebra D) δ' ∧
      A.connection.HasDerivation (chartRestriction q A) δ' := by
  subst hj
  obtain ⟨φ, hφ⟩ := (chartRestriction q A).exists_hom r
    (SchemeTorsor.MapOver.idMap A.toBunPoint.torsor rfl)
    (ψ := AlgHom.id k (A.toBunPoint.algebra ⊗[k] q.1.obj)) (f := 𝟙 _)
    ((congrArg (· ≫ prodChart _ _) algHomEquivSpec_id).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm))
  obtain ⟨δ', hδ', hC'⟩ := exists_chartDerivation A D
  refine ⟨φ, δ', hφ.trans (Category.comp_id _), hε.comp φ fun a => ?_, hδ', hC'⟩
  have h := ConnectionAlongFst.HasDerivation.map_eq
    (SchemeTorsor.MapOver.idMap A.toBunPoint.torsor rfl)
    (SchemeTorsor.MapOver.commutes_idMap A.toBunPoint.torsor (g := 𝟙 _) rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm) A.connection.iso)
    φ.toAlgHom hφ (AlgHom.id k _) φ.map_algebraMap hδ'.apply_algebraMap (fun s => by simp)
    hδ.apply_algebraMap 1 (fun b => (one_mul _).symm) hC' hC a
  rwa [map_one, one_mul] at h

end Chart

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [AlgebraicGeometry.IsIntegral X.left]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  [IsDiscreteValuationRing (X.left.presheaf.stalk (ratPointImage x))]
  {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)
  {H : Type u} [CommRing H] [HopfAlgebra k H]
  {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ) [Algebra.FinitePresentation k H]

include hμ

/-- **The local system of a torsor** on a curve without one point, with its expansions on two
charts: on infinitesimal neighbourhoods of the point they are the transport of the bundle. -/
theorem exists_localSystem_expansion {C : TwoChartCover X.hom}
    (hx₀ : ratPointImage x ∈ C.U₀) (hx₁ : ratPointImage x ∈ C.U₁)
    {F : C.toTwoChartCurve.CoordinateFields} {φ₀ : Polynomial k →ₐ[k] C.toTwoChartCurve.A₀}
    {φ₁ : Polynomial k →ₐ[k] C.toTwoChartCurve.A₁} (hφ₀ : φ₀.toRingHom.Etale)
    (hφ₁ : φ₁.toRingHom.Etale) (hF₀ : F.D₀ (φ₀ Polynomial.X) = 1)
    (hF₁ : F.D₁ (φ₁ Polynomial.X) = 1) {n : ℕ} {c : Fin n → Fin n → H}
    (hc : FDComod.IsComatrix (k := k) c)
    (hgen : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => c p.1 p.2) = ⊤) {R : Type u}
    [CommRing R] [Algebra k R]
    {T : Subalgebra (functionsOver R (regularExpansions ht {ratPointImage x}ᶜ)) (R⸨X⸩ ⊗[k] H)}
    (hT : IsTorsorOrder T)
    (hTθ : ∀ θ : k⸨X⸩, (∀ b ∈ regularExpansions ht {ratPointImage x}ᶜ,
      θ * derivative k b ∈ regularExpansions ht {ratPointImage x}ᶜ) → ∀ z ∈ T,
        ((seriesField (mapSeries (Algebra.ofId k R) θ)).restrictScalars k :
          R⸨X⸩ →ₗ[k] R⸨X⸩).rTensor H z ∈ T)
    [Algebra.FiniteType k C.toTwoChartCurve.A₀] [Algebra.FiniteType k C.toTwoChartCurve.A₁] :
    ∃ (E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ parameters (CommAlgCat.of k R)))
      (c : E.ConnectionAlongFst),
      let A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))) :=
        ⟨⟨CommAlgCat.of k R, E⟩, c⟩
      let P (q : ReductionPoint X) := (pointRestriction A q).torsor
      let q₀ := chartPoint C.toTwoChartCurve.A₀ C.ι₀
      let q₁ := chartPoint C.toTwoChartCurve.A₁ C.ι₁
      ∃ (t₀ : AffineTorsor.Hom (Algebra.ofId k _) (AffineTorsor.unit k H)
          (P (chartPoint k (toUnit _ ≫ x))))
        (δ₀ : Derivation k (P q₀).A (P q₀).A) (δ₁ : Derivation k (P q₁).A (P q₁).A)
        (h₀ h₁ : k⸨X⸩) (ε₀ : (P q₀).A →ₐ[k] R⸨X⸩ ⊗[k] H) (ε₁ : (P q₁).A →ₐ[k] R⸨X⸩ ⊗[k] H),
        IsTorsorExpansion (P := P q₀) ((overlapExpansion ht C).comp C.toTwoChartCurve.i₀) h₀ δ₀ ε₀ ∧
        IsTorsorExpansion (P := P q₁) ((overlapExpansion ht C).comp C.toTwoChartCurve.i₁) h₁ δ₁ ε₁ ∧
        Set.range ε₀ = chartFunctions (regularExpansions ht (C.U₀ \ {ratPointImage x})) T ∧
        Set.range ε₁ = chartFunctions (regularExpansions ht (C.U₁ \ {ratPointImage x})) T ∧
        HasTaylorExpansion A t₀ (q := q₀)
          ((overlapExpansion ht C).comp C.toTwoChartCurve.i₀) ε₀ ∧
        HasTaylorExpansion A t₀ (q := q₁)
          ((overlapExpansion ht C).comp C.toTwoChartCurve.i₁) ε₁ := by
  obtain ⟨P, M, cn, δ₀, δ₁, h₀, h₁, ε, ε₀, ε₁, he₀, he₁, hε, hreg, hC₀, hC₁, hδ₀, hδ₁, hc₀, hc₁,
    hε₀, hε₁, hr₀, hr₁⟩ := exists_model ht hμ hx₀ hx₁ hφ₀ hφ₁ hF₀ hF₁ hc hgen hT hTθ
  let A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))) :=
    ⟨⟨CommAlgCat.of k R, M.E⟩, cn⟩
  obtain ⟨ψ₀, δ₀', hψ₀, hε₀', hδ₀', hc₀'⟩ := IsTorsorExpansion.exists_pointRestriction (A := A)
    (q := chartPoint C.toTwoChartCurve.A₀ C.ι₀) (pointLift_chartPoint C.ι₀)
    (r := Krichever.restriction₀ M) hε₀ hδ₀ hc₀
  obtain ⟨ψ₁, δ₁', hψ₁, hε₁', hδ₁', hc₁'⟩ := IsTorsorExpansion.exists_pointRestriction (A := A)
    (q := chartPoint C.toTwoChartCurve.A₁ C.ι₁) (pointLift_chartPoint C.ι₁)
    (r := Krichever.restriction₁ M) hε₁ hδ₁ hc₁
  obtain ⟨w, hw⟩ := exists_value hε hreg
  obtain ⟨χ₀, hχ₀⟩ := hC₀.exists_value
  obtain ⟨χ₁, hχ₁⟩ := hC₁.exists_value
  have hχx₀ := algHomEquivSpec_comp_ι₀ ht hx₀ hχ₀
  have hχx₁ := algHomEquivSpec_comp_ι₁ ht hx₁ hχ₁
  obtain ⟨ν₀, hν₀⟩ := exists_hom_of_comp_eq (x := chartPoint C.toTwoChartCurve.A₀ C.ι₀)
    (x' := chartPoint k (toUnit _ ≫ x)) rfl rfl χ₀ hχx₀
  obtain ⟨ν₁, hν₁⟩ := exists_hom_of_comp_eq (x := chartPoint C.toTwoChartCurve.A₁ C.ι₁)
    (x' := chartPoint k (toUnit _ ≫ x)) rfl rfl χ₁ hχx₁
  let w₀ := (w.comp P.ι₀.toAlgHom).comp ψ₀.toAlgHom
  let w₁ := (w.comp P.ι₁.toAlgHom).comp ψ₁.toAlgHom
  have hw₀ (a) : w₀ a = (legContract (counit (R := k)) (ε₀.comp ψ₀.toAlgHom a)).coeff 0 :=
    (hw _).trans (congrArg (fun z => (legContract (counit (R := k)) z).coeff 0) (he₀ _))
  have hw₁ (a) : w₁ a = (legContract (counit (R := k)) (ε₁.comp ψ₁.toAlgHom a)).coeff 0 :=
    (hw _).trans (congrArg (fun z => (legContract (counit (R := k)) z).coeff 0) (he₁ _))
  have hpt : algHomEquivSpec w₀ ≫ (pointRestriction A (chartPoint _ C.ι₀)).point =
      algHomEquivSpec w₁ ≫ (pointRestriction A (chartPoint _ C.ι₁)).point := by
    have e₀ : algHomEquivSpec w₀ ≫ (pointRestriction A (chartPoint _ C.ι₀)).point =
        algHomEquivSpec w ≫ P.ι₀.specMap ≫ M.q₀ :=
      (algHomEquivSpec_comp_assoc _ _ _).trans ((congrArg (_ ≫ ·) (hψ₀.trans
        (Krichever.restrictionOfMapOver_point P.P₀ _))).trans (algHomEquivSpec_comp_assoc _ _ _))
    have e₁ : algHomEquivSpec w₁ ≫ (pointRestriction A (chartPoint _ C.ι₁)).point =
        algHomEquivSpec w ≫ P.ι₁.specMap ≫ M.q₁ :=
      (algHomEquivSpec_comp_assoc _ _ _).trans ((congrArg (_ ≫ ·) (hψ₁.trans
        (Krichever.restrictionOfMapOver_point P.P₁ _))).trans (algHomEquivSpec_comp_assoc _ _ _))
    exact e₀.trans ((congrArg (_ ≫ ·) M.isRealisation.comm).trans e₁.symm)
  obtain ⟨s, t₀, ht₀, hs₀, hs₁⟩ := exists_frame (A := A) ν₀ ν₁
    (e := (overlapExpansion ht C).comp C.toTwoChartCurve.i₀)
    (e' := (overlapExpansion ht C).comp C.toTwoChartCurve.i₁)
    (by rw [hν₀, pointLift_chartPoint, pointLift_chartPoint]; exact hχx₀)
    (by rw [hν₁, pointLift_chartPoint, pointLift_chartPoint]; exact hχx₁)
    (fun f => (DFunLike.congr_fun hν₀ f).trans (hχ₀ f))
    (fun f => (DFunLike.congr_fun hν₁ f).trans (hχ₁ f))
    (hε₀'.value_algebraMap hw₀) (hε₁'.value_algebraMap hw₁) hpt
  obtain ⟨u₀, hu₀, hu₀'⟩ := hC₀.exists_mul_eq_one hF₀
  obtain ⟨u₁, hu₁, hu₁'⟩ := hC₁.exists_mul_eq_one hF₁
  refine ⟨M.E, cn, t₀, δ₀', δ₁', h₀, h₁, ε₀.comp ψ₀.toAlgHom, ε₁.comp ψ₁.toAlgHom, hε₀', hε₁',
    ((ψ₀.bijective fun _ => rfl).2.range_comp ε₀).trans hr₀,
    ((ψ₁.bijective fun _ => rfl).2.range_comp ε₁).trans hr₁, ?_, ?_⟩
  · exact hasTaylorExpansion_of_section hε₀' (fun a => he₀ (ψ₀.toAlgHom a) ▸ hreg _) hδ₀' hc₀' hu₀
      hu₀' ht₀ fun a => (hs₀ a).trans (congrArg (· ⊗ₜ _) (hw₀ a))
  · exact hasTaylorExpansion_of_section hε₁' (fun a => he₁ (ψ₁.toAlgHom a) ▸ hreg _) hδ₁' hc₁' hu₁
      hu₁' ht₀ fun a => (hs₁ a).trans (congrArg (· ⊗ₜ _) (hw₁ a))

end SatakeTheory.CoarseFunctor

end
