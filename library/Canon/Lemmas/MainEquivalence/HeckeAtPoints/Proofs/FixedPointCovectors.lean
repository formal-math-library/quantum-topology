import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.ChartCovectors
import Canon.Lemmas.MainEquivalence.Eigenobjects.Proofs.Linear
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LoopKernel
import Canon.Lemmas.MainEquivalence.Hecke.UniformiserGerms
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.FixedPointValues
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.VersalCovectors
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.ExteriorClasses
import Canon.Lemmas.SatakeTheory.PointWindow.LevelExhaustion

/-!
# Covectors of the values of representations at a fixed point of the curve

Let a translation be the only loop in the closure of its orbit that changes a bundle with a covector
into one with a covector of a half-twisted crystal.  Then the covector belongs to the value of a
representation at this crystal.

## Main results

* `SatakeTheory.MainEquivalence.isCovectorFor_of_isSchemeCovector`: covectors on a versal chart.
* `SatakeTheory.MainEquivalence.exists_isCovectorFor_actionAtPoint`: covectors of the value of a
  representation.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial DerivedGeometry DerivedGeometry.ClassicalPrestack
  DerivedGeometry.Prestack InfinityCat LanglandsStatement SSet ClassicalLanglands LanglandsTheory
  LanglandsSpectral MonoidalCategory CartesianMonoidalCategory SatakeTheory.CoarseFunctor
  SatakeTheory.OneLabel HopfAlgebra Opposite
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

/-- Multiples of the value of a functor are multiples of that of an isomorphic one. -/
theorem IsMultipleBy.of_natIso {ι 𝒱 𝒞 𝒞' 𝒜 𝒜' ℬ 𝒟 : Type*} [Category* 𝒱] [Category* 𝒞]
    [Category* 𝒞'] [Category* 𝒜] [Category* 𝒜'] [Category* ℬ] [Category* 𝒟] [MonoidalCategory 𝒟]
    {Φ : 𝒱 ⥤ 𝒟} {Y : 𝒟} {y : ι → (Y ⟶ Y)} {S : 𝒞 ⥤ 𝒞'} {T : 𝒞' ⥤ 𝒜} {R : 𝒜 ⥤ ℬ} {S' : 𝒞 ⥤ 𝒜'}
    {R' : 𝒜' ⥤ ℬ} {t : ℬ ⥤ 𝒟} {F : 𝒞} {a : ι → (T.obj (S.obj F) ⟶ T.obj (S.obj F))}
    {a' : ι → (S'.obj F ⟶ S'.obj F)} (h : IsMultipleBy Φ y fun r => t.map (R'.map (a' r)))
    (i : S ⋙ T ⋙ R ≅ S' ⋙ R') (ha : ∀ r, ∃ f, a r = T.map (S.map f) ∧ a' r = S'.map f) :
    IsMultipleBy Φ y fun r => t.map (R.map (a r)) :=
  h.of_iso_right (t.mapIso (i.app F)).symm fun r => by
    obtain ⟨f, h, h'⟩ := ha r
    rw [h, h']
    simp only [Iso.symm_hom, Functor.mapIso_inv, ← Functor.map_comp]
    exact congrArg t.map (i.inv.naturality f)

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {L : StackLine (bunStack X (hopfGroup k H))}
  {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A]
  {F : StableHomotopy (isStableCategory_halfTwisted L)} {α : A →ₐ[k] End ((ofHalfTwisted L).obj F)}
  {BG : Prestack k} {v : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  {p : testScheme (.of k k) ⟶ X}

section Chart

variable {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
  {β : A →ₐ[k] End ((ofHalfTwisted L).obj ((StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_halfTwisted L) (actionAtPoint v (fun _ => p) O)).obj F))}
  {β' : A →ₐ[k] End ((valuesAlong v O).obj F)}

/-- **Covectors on a versal chart of the value of a colour at a fixed point.** -/
theorem isCovectorFor_of_isSchemeCovector [Algebra.FinitePresentation k H]
    (hβ : ∀ (a : A) (f : F ⟶ F), (ofHalfTwisted L).map f = α a → β a = (ofHalfTwisted L).map
      ((StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted L)
        (actionAtPoint v (fun _ => p) O)).map f))
    (hβ' : ∀ (a : A) (f : F ⟶ F), (ofHalfTwisted L).map f = α a → β' a = (valuesAlong v O).map f)
    {Q w : SquareRootPoint L} [IsDomain w.point.algebra] (hw : IsField w.point.algebra)
    [Algebra.Smooth k Q.point.algebra] (hQ : (squareRootGerbe L).HasInfinitesimalLifting Q)
    (m : Q ⟶ w) {f : CommAlgCat.of k k ⟶ Q.point.algebra}
    {M : SchemeCrystals (testScheme Q.point.algebra)} {β₁ : A →ₐ[k] End M}
    (h : IsMultipleBy (ObjectProperty.ι fun N => IsUnit (toSkeleton N))
      (fun r => (toSheafColours _).map (β₁ r)) (fun r => (toSheafColours _).map
        ((Joint.chartRestriction (rootWithPoint Q (pointUnder p (Under.mk f)))).map (β' r))))
    {χ : A →ₐ[k] w.point.algebra} {ξ : Covector (X := bunStack X (hopfGroup k H)) w.point}
    {θ : FunctorCovector (F := (Scheme.schemePoints (.of k)).obj (testScheme Q.point.algebra))
      (testHom m.point.map)} (hθ : ∀ D, θ.toFun (toPoint m.point.map) D = ξ.toFun m.point D)
    (hθ' : IsSchemeCovector β₁ χ θ) : IsCovectorFor (x := w.point) β χ ξ := by
  obtain ⟨i⟩ := nonempty_actionAtPoint_chartRestriction_iso v O p Q f
  have hd : IsDomain ((squareRootGerbe L).p.obj w) := ‹IsDomain w.point.algebra›
  have hs : Algebra.Smooth k ((squareRootGerbe L).p.obj Q) := ‹Algebra.Smooth k Q.point.algebra›
  have h₁ : IsMultipleBy (ObjectProperty.ι fun N => IsUnit (toSkeleton N))
      (fun r => (toSheafColours _).map (β₁ r)) (fun r => (toSheafColours _).map
        ((Joint.chartRestriction (X := squareRootGerbe L) Q).map (β r))) :=
    h.of_natIso i fun r =>
      let ⟨g, hg⟩ := (ofHalfTwisted L).map_surjective (α r)
      ⟨g, hβ r g hg, hβ' r g hg⟩
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_covector_of_isMultipleBy (k := k) (W := squareRootGerbe L)
    (exists_coproduct_squareRootGerbe_bunStack L) hQ hw (u := m) (α := β) h₁ rfl hθ'
  obtain rfl : Φ = rootCovector ξ := Covector.ext_of_chart hQ (exists_gerbeCoproduct L Q) m
    (LinearMap.ext fun D => (hΦ' D D fun _ => rfl).trans (hθ D))
  exact ⟨w, 𝟙 _, ξ, hd, hw, ξ.isMap_id, hΦ⟩

end Chart

variable [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {η : classifyingPoints k Hd ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hG : HopfAlgebra.IsReductive k H) {P : Pinning k H Λ} (hGd : HopfAlgebra.IsReductive k Hd)
  {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd) (hη : IsClassifyingStack k Hd η)
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  {ι : Type u} [Finite ι] {D : CellDatum k H ι Λ (Λ →+ ℤ)} {b : D.P.Base}
  (hD : D.torus = P.torus) (hev : ∀ x l, D.P.toLinearMap x l = l x)
  (hb : P.HasBasedRootDatum D.P b) {l : Λ →+ ℤ} (hl : b.IsDominantCoweight l)
  {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K] {χ : A →ₐ[k] K}
  {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k K)))}
  {χL : RatioFamily.{u, u + 1} L} {hχL : IsDetRatio χL}
  {hS' : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S} {hl' : leftFibrations (nerveMap (HeckeChain.toBase χL hχL))}
  (hv : IsColourValue hS' hl' v)

include hG hGd hdual hη hS hD hev hb hl hv in
/-- **Covectors of the value of a representation at a point.**  A covector of a bundle belongs to
the value of a representation at a half-twisted crystal, if a translation is the only loop in the
closure of its orbit that changes the bundle into one with a covector of the crystal. -/
theorem exists_isCovectorFor_actionAtPoint
    {t : X.left.presheaf.stalk (ratPointImage (PointFibre.ratPoint p))}
    {ht : IsUniformizerAt (PointFibre.ratPoint p) t} (r : DiscFrame ht ⟨.of k K, T⟩)
    {ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k K, T⟩ : BunPoint X (hopfGroup k H))}
    (h : D.power l ∈ modifyingLoopsFor α χ r ξ)
    (h' : ∀ g ∈ modifyingLoopsFor α χ r ξ, g ∈ D.boundedLoops b l →
      (D.power l)⁻¹ * g ∈ (ArcGroup.toLoopGroup k H K).range) :
    ∃ (V : FDComod.{u, u} k Hd) (c : SheafClasses BG), Nontrivial V ∧
      IsRepresentationClass η (degreeZero V) c ∧
      ∀ {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌},
        sheafClass O = pullbackClass (Tori.entryValue X BG ⟨0⟩) c →
        ∀ β : A →ₐ[k] End ((ofHalfTwisted L).obj ((StableHomotopy.map
            (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted L)
              (actionAtPoint v (fun _ => p) O)).obj F)),
          (∀ (a : A) (f : F ⟶ F), (ofHalfTwisted L).map f = α a → β a = (ofHalfTwisted L).map
            ((StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted L)
              (actionAtPoint v (fun _ => p) O)).map f)) →
          IsCovectorFor (x := (⟨.of k K, T⟩ : BunPoint X (hopfGroup k H))) β χ ξ := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨V₀, hy, s, hV, hs, hst⟩ := exists_isCoordinate_germ ht
  obtain ⟨ρ, hρ⟩ := exists_loopKernel hG hGd hdual hη hS
  obtain ⟨V, N₀, hV₀, hJ⟩ := hρ l
  obtain ⟨c, hc, -⟩ := exists_representationClass hη
  refine ⟨V, c V, hV₀, hc V, fun {O} hO β hβ => ?_⟩
  obtain ⟨N₁, hN₁⟩ := exists_hasLevel ρ (D.power l : LoopGroup k H K)
  obtain ⟨J, hJ, hJ'⟩ := hJ (max N₀ N₁) (le_max_left _ _)
  obtain ⟨⟨E, N, hN, q, hq⟩, hw⟩ := exists_squareRootPoint_of_isField L
    (b := (⟨.of k K, T⟩ : BunPoint X (hopfGroup k H))) (Field.toIsField K)
  obtain rfl : E = ⟨.of k K, T⟩ := hw
  let w : SquareRootPoint L := ⟨⟨.of k K, T⟩, N, hN, q, hq⟩
  have hp : ⊤ ≤ p.left ⁻¹ᵁ V₀ := fun x _ => by
    obtain rfl : x = IsLocalRing.closedPoint k := Subsingleton.elim (α := PrimeSpectrum k) _ _
    exact hy
  obtain ⟨Q, m, σ, _, hQ, hσ⟩ := exists_fixedChart hV hs hG (m := 2 * max N₀ N₁ + 1)
    (Nat.succ_ne_zero _) (w₀ := w) (Iso.refl _) hp
  obtain ⟨β', hβ'⟩ := exists_valuesAction hG hv O α
  obtain ⟨M, β₁, E, γ, ε, h₁, h₂, h₃, h₄, h₅⟩ := hJ' (hc V) hO hv α β' hβ' Q (pointUnder p
    (Under.mk (CommAlgCat.ofHom (Algebra.ofId k Q.point.algebra)))) hV hs (fun _ _ => hp trivial) σ
  obtain ⟨θ, hθ, hθ'⟩ := exists_isSchemeCovector_of_isVersal hG hD hev hb hl hst m.point r hσ
    (Nat.le_succ _) h₂ h₃ h₄ hJ h₅ (hN₁ _ (le_max_right _ _)) h h'
  exact isCovectorFor_of_isSchemeCovector hβ hβ' (w := w) (Field.toIsField K) hQ m h₁ hθ hθ'

end SatakeTheory.MainEquivalence

end
