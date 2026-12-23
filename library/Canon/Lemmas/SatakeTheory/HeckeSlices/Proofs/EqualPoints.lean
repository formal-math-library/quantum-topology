import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.CovectorExtensions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.FramedOnProducts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SchemeCharts
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.EqualPullbacks
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.IsolatedPoints
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.TypedSources

/-!
# Equal points of isolated modifications

A covector of the parameters of a bundle may be that of a modification by a general loop which is
singled out by its Higgs field.  Then it has, over larger fields, the same pullback to the
modifications with a lattice as a characteristic covector at the source.

## Main results

* `SatakeTheory.HeckeSlices.exists_isExtension_parameters`: covectors of the parameters extend.
* `SatakeTheory.HeckeSlices.HasExtendedValues.isEqualPoint`: the equal pullbacks.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands LanglandsStatement
open LanglandsStatement.PuncturedDiscData DerivedGeometry
open DerivedGeometry.ClassicalPrestack SatakeTheory.OneLabel SatakeTheory.CoarseFunctor
open SatakeTheory.Transforms SatakeTheory.OpenWindow
open scoped LaurentSeries PowerSeries

namespace SatakeTheory.HeckeSlices

section

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V}
  {hs : IsCoordinate X.hom s} {R : CommAlgCat.{u} k} {x : specOver R ⟶ X}
  {hx : ⊤ ≤ x.left ⁻¹ᵁ V} {P : SchemeTorsor (hopfGroup k H) (X ⊗ specOver R)}
  {σ : DiscFrame hV hs hx P}

omit [Algebra.FinitePresentation k H] in
/-- A covector with the values over all larger algebras has the values. -/
theorem HasExtendedValues.hasModifiedValues {y : (schemePoints (testScheme R)).obj}
    {ξ : Covector y} {M : Modification y.1 (oneTuple x) P}
    {η : Covector (X := bunStack X (hopfGroup k H)) (bunPoint y.1 M.source)}
    (h : HasExtendedValues σ ξ η) : HasModifiedValues σ ξ η := by
  exact h (𝟙 y) (Covector.isExtension_id ξ) (M' := M) (AlgHom.id_comp _)
    (BunPoint.Hom.torsor (𝟙 (bunPoint y.1 M.source))) ((Category.comp_id _).trans
      ((congrArg (· ≫ _) (Modification.offMap_id _)).trans (Category.id_comp _)).symm)
        (Covector.isExtension_id η)

end

/-- Covectors of the parameters extend to larger algebras. -/
theorem exists_isExtension_parameters {k : Type u} [Field k] {R : CommAlgCat.{u} k}
    [hR : Algebra.Smooth k R] {y z : (schemePoints (testScheme R)).obj} (hy : IsField y.1)
    (e : y ⟶ z) (ξ : Covector y) : ∃ ξ', ξ.IsExtension e ξ' :=
  have : Algebra.Smooth k ((affinePoints R).p.obj (Transforms.universalPoint R)) := hR
  Covector.exists_isExtension (hasFibreProducts_schemePoints (testScheme R))
    (hasInfinitesimalLifting_universalPoint R) (universalHom y) hy e ξ

/-- A point of the spectrum of an algebra. -/
abbrev specPoint {k : Type u} [Field k] {R A : CommAlgCat.{u} k} (f : R ⟶ A) :
    (schemePoints (testScheme R)).obj := ⟨A, testHom f⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V}
  {hs : IsCoordinate X.hom s} {b : BunPoint X (hopfGroup k H)} {x : specOver b.algebra ⟶ X}
  {hx : ⊤ ≤ x.left ⁻¹ᵁ V} {σ : DiscFrame hV hs hx b.torsor} {ρ : MatrixRealisation k H} {N : ℕ}
  {Γ : Over (Spec (CommRingCat.of k))} {i : Γ ⟶ ρ.latticeAmbient N k} [IsClosedImmersion i.left]
  {U : Γ.left.Opens} {L : StackLine (bunStack X (hopfGroup k H))} {T : BorelTorus k H Λ}
  {l : Λ →+ ℤ} {A : Type u} [CommRing A] [Algebra k A] {F : Crystals (squareRootGerbe L)}
  {α : A →ₐ[k] End F}

/-- **Equal points of an isolated modification.** -/
theorem HasExtendedValues.isEqualPoint [Algebra.Smooth k b.algebra] (hH : IsReductive k H)
    {z : (squareRootGerbe L).obj} (hz : IsField (BunPoint.algebra z.point))
    (hz' : letI := hz.toField; IsAlgClosed (BunPoint.algebra z.point))
    {φ : (b.algebra : Type u) →ₐ[k] BunPoint.algebra z.point}
    {off : MapOver (graphsComplementι (paramTuple (oneTuple x) φ))
      (b.torsor.pullback (offToBase (oneTuple x) φ)) (BunPoint.torsor z.point)}
    {ξ : Covector (specPoint (CommAlgCat.ofHom φ))}
    {η : Covector (X := bunStack X (hopfGroup k H)) z.point}
    (hξ : HasExtendedValues σ ξ (M := ⟨φ, BunPoint.torsor z.point, off⟩) η) {ζ : Covector z}
    (hη : ∀ ⦃w : (squareRootGerbe L).obj⦄ (g : w ⟶ z)
      (D : tangentVectors ((bunStack X (hopfGroup k H)).p.map g.point).hom),
        η.toFun g.point D = ζ.toFun g D)
    {χ : A →ₐ[k] BunPoint.algebra z.point} [IsDomain ((squareRootGerbe L).p.obj z)]
    (hζ : Crystals.IsCharacteristic (x := z) α χ ζ)
    {g₀ : LoopGroup k H k}
    {τ : discOver k (BunPoint.algebra z.point) ⟶ (BunPoint.torsor z.point).tot}
    (hτ : IsLoopFrame σ ⟨φ, BunPoint.torsor z.point, off⟩
      (pointsMap k H (LaurentSeries.mapCoeffAlgHom (Algebra.ofId k _)) g₀) τ)
    (hθ : T.SinglesOut l (pointForm hV hs (le_preimage_paramTuple hx φ) hτ.comp_proj η)
      (pointsMap k H (LaurentSeries.mapCoeffAlgHom (Algebra.ofId k _)) g₀))
    {h₀ : IsLoopClass ρ N (loopTorsorClass k H (.of k k) g₀)} {y₀ : testScheme (.of k k) ⟶ Γ}
    (hy₀ : y₀ ≫ i = classWindow h₀)
    (hT : ∀ (K : CommAlgCat.{u} k) (_ : IsField K) (y : testScheme (dual K) ⟶ Γ),
      testHom (dualπ K) ≫ y = testHom (CommAlgCat.ofHom (Algebra.ofId k K)) ≫ y₀ →
      ∃ (a : ArcGroup k H (dual K)) (_ : pointsMap k H (PowerSeries.mapAlgHom (dualπ K).hom) a = 1)
        (h₁ : IsLoopClass ρ N (loopTorsorClass k H (dual K) (ArcGroup.toLoopGroup k H _ a *
          pointsMap k H (LaurentSeries.mapCoeffAlgHom (Algebra.ofId k (dual K))) g₀))),
        y ≫ i = classWindow h₁)
    {v : (typedRoots σ i U L).obj} (hv : IsField (Hecke.heckePt v.point.obj).algebra)
    (hv' : letI := hv.toField; IsAlgClosed (Hecke.heckePt v.point.obj).algebra)
    (e : specPoint (CommAlgCat.ofHom φ) ⟶ (typedBase σ i U L).obj v)
    (h : latticePoint σ i U v.point ≫ openPartι U =
      testHom (CommAlgCat.ofHom (Algebra.ofId k _)) ≫ y₀) :
    IsEqualPoint (x := specPoint (CommAlgCat.ofHom φ)) (typedBase σ i U L) (typedResult σ i U L) α χ
      ξ e := by
  obtain ⟨q, hq⟩ := e
  have h₁ := (congrArg ((torsorGrassmannian (hopfGroup k H)).map q) ((exists_isLoopFrame_iff σ
    (⟨φ, BunPoint.torsor z.point, off⟩ : Modification (BunPoint.algebra z.point) _ _)).1
      ⟨τ, hτ⟩)).trans ((map_loopTorsorClass_ofId q g₀).trans ((latticePoint_eq_iff hy₀).1 h).symm)
  have hj : q.hom.comp φ = (Hecke.modification v.point.obj).map :=
    congrArg CommAlgCat.Hom.hom (testHom_injective ((testHom_comp (CommAlgCat.ofHom φ) q).trans
      (hq.trans (testHom_modification_map v).symm)))
  have h₂ := exists_hom_typedResult hv hv' hj h₁
  obtain ⟨e', rfl, h₃⟩ := h₂
  obtain ⟨η', hη'⟩ := exists_isExtension_bunPoint hH hz hz' η e'.point
  let e : specPoint (CommAlgCat.ofHom φ) ⟶ (typedBase σ i U L).obj v :=
    ⟨BunPoint.Hom.map e'.point, hq⟩
  obtain ⟨ξ', hξ'⟩ := exists_isExtension_parameters (R := b.algebra) hz e ξ
  have h₄ := hξ e hξ' (M' := Hecke.modification v.point.obj) hj (BunPoint.Hom.torsor e'.point) h₃
    hη'
  have h₅ := hτ.exists_map (M' := Hecke.modification v.point.obj) hj
    (BunPoint.Hom.torsor e'.point) h₃
  obtain ⟨τ', hτ', h₆⟩ := h₅
  have h₇ := pointForm_of_isExtension hV hs (le_preimage_paramTuple hx φ)
    (le_preimage_paramTuple hx (Hecke.modification v.point.obj).map) (BunPoint.Hom.torsor e'.point)
    hτ.comp_proj (testHom_paramTuple _ hj) hτ'.comp_proj h₆ hη'
  have h₈ := hθ.eq_zero_of_baseChange hH (isHiggsForm_pointForm hV hs _ hτ.comp_proj η) hz hv
    (BunPoint.Hom.map e'.point).hom (isHiggsForm_pointForm hV hs _ hτ'.comp_proj η') h₇
  let ν : Covector ((typedResult σ i U L).obj v) :=
    Covector.pullback (x := (typedResult σ i U L).obj v) (squareRootGerbeProj L) η'
  have hν ⦃w : (squareRootGerbe L).obj⦄ (g : w ⟶ (typedResult σ i U L).obj v)
      (D : tangentVectors ((bunStack X (hopfGroup k H)).p.map g.point).hom) :
      η'.toFun g.point D = ν.toFun g D := rfl
  have hl := (congrArg (pointsMap k H (LaurentSeries.mapCoeffAlgHom
    (dualι (Hecke.heckePt v.point.obj).algebra).hom)) (pointsMap_ofId (BunPoint.Hom.map e'.point)
      g₀)).trans (pointsMap_ofId (dualι _) g₀)
  have h₉ := h₄.pullback_eq (ν := ν) hν hτ' (fun y hy ↦ by
    have h' := hT _ hv y (hy.trans h)
    rw [← hl] at h'
    exact h') h₈
  have hd : IsDomain ((squareRootGerbe L).p.obj ((typedResult σ i U L).obj v)) := hv.isDomain
  refine ⟨hv, hv', hd, ν, ξ', hξ', h₉, ?_⟩
  have hζ' : ζ = η.pullback (squareRootGerbeProj L) :=
    Covector.toFun_injective (funext fun w ↦ funext fun g ↦ LinearMap.ext fun D ↦ (hη g D).symm)
  have hν' : ζ.IsExtension e' ν := by
    rw [hζ']
    exact Covector.IsExtension.pullback (squareRootGerbeProj L) hη'
  exact hζ.of_isExtension (y := (typedResult σ i U L).obj v) hz hν'

end SatakeTheory.HeckeSlices

end
