import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ColourCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.SystemCoefficients
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.SystemForms
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PureRows

/-!
# The family of local systems of a torsor

A torsor on the complement of a point of a curve, with an action of vector fields, gives a family of
local systems with a frame at the point.  A module over the ring of the torsor gives a crystal on
every power of the curve, whose sections over products of two charts are spanned by products of
coefficients of the torsor.

## Main result

* `SatakeTheory.CoarseFunctor.exists_torsorSystem`: the family and its crystals.
-/

universe w u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  InfinityCat Simplicial SSet LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne
  SatakeTheory.Tori HopfAlgebra LaurentSeries TensorProduct
open ClassicalLanglands.Picard (TwoChartCover)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)
open LanglandsTheory.RanTuples (Labels)

noncomputable section

attribute [local instance 2000] HahnSeries.instAlgebra

namespace SatakeTheory.CoarseFunctor

attribute [local instance] preadditiveColours linearColours smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H] {B : Prestack k}
  {x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {hX : smoothSeparatedFiniteType k X}

/-- **The local system of a torsor and the crystals of its modules**: their sections over charts of
the powers of the curve. -/
theorem exists_torsorSystem {x : (Prestack.algebraPoints X).sections}
    {η : classifyingPoints k H ⟶ B.obj} [Algebra.FinitePresentation k H]
    [AlgebraicGeometry.IsIntegral X.left] [X.left.IsSeparated] [Smooth X.hom]
    [IsDiscreteValuationRing (X.left.presheaf.stalk (ratPointImage x₀))]
    -- the crystal of differential operators
    [∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)]
    {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
      StableHomotopy (isStableCategory_qcoh (schemePrestack X.obj).deRham)}
    (hE : ExtendsReductionPoints E)
    (hL : ∀ X K (c : k), (E X).map (c • 𝟙 K) = sectionScalar ((E X).obj K) c)
    (hx : toPoint _ ≫ curvePoint x = (schemeDeRham k).map x₀)
    {W₁ : X.left.Opens} (h₁ : IsAffineOpen W₁) {hx₁ : ratPointImage x₀ ∈ W₁} {s : Γ(X.left, W₁)}
    (hs : IsUniformizerAt x₀ (X.left.presheaf.germ W₁ _ hx₁ s))
    (D : PoleVectors (pullbackColourMap hm (curvePoint x)))
    (hD : ∃ e : (toColours hm _).obj ((crystalOf E ⟨X, hX⟩).obj (operatorModule X)) ≅ D.obj 0,
      IsPowerBasis h₁ (crystalOf E ⟨X, hX⟩ ⋙ hoPull (curvePoint x)) (seriesAt hs) s fun j =>
        pointVector hm e (D.coef 0 j) ≫ (hoPull (curvePoint x)).map
          ((crystalOf E ⟨X, hX⟩).map (extendUnit h₁ (operatorModule X))))
    -- the bundles of the representations
    (hη : IsClassifyingStack k H η) (V : RepresentationVectors (pullbackColourMap hm (frame η)) k H)
    (hV : HasFrameColumns V) {d : ℕ} {V₀ : FDComod.{u, u} k H} (β : Module.Basis (Fin d) k V₀)
    (hV₀ : toSkeleton (V.obj V₀) ∈ bundleClasses B) {c₀ : SheafClasses B}
    (θ : ∀ b, spreadFunctor X (fun _ : Labels.{u} b => c₀) ⋙ toColours hm _ ≅
      (sheafPullback (spreadProj X B (Labels.{u} b)) ⋙ toColours hm _) ⋙
        tensorLeft (exteriorPower (colourPullbacks hm) (entryValue X B) (V.obj V₀)
          ((List.finRange (b + 1)).map ULift.up)))
    (u : point k ⟶ (framedBundles x η).obj (𝟙_ (FramedFamily x)))
    {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ)
    (hgen : Algebra.adjoin k (Set.range fun p : Fin d × Fin d => V₀.coeff β p.1 p.2) = ⊤)
    -- two charts at the point with étale coordinates
    {C : TwoChartCover X.hom} (hC₀ : ratPointImage x₀ ∈ C.U₀) (hC₁ : ratPointImage x₀ ∈ C.U₁)
    {F : C.toTwoChartCurve.CoordinateFields} {φ₀ : Polynomial k →ₐ[k] C.toTwoChartCurve.A₀}
    {φ₁ : Polynomial k →ₐ[k] C.toTwoChartCurve.A₁} (hφ₀ : φ₀.toRingHom.Etale)
    (hφ₁ : φ₁.toRingHom.Etale) (hF₀ : F.D₀ (φ₀ Polynomial.X) = 1)
    (hF₁ : F.D₁ (φ₁ Polynomial.X) = 1)
    -- the torsor
    {R : Type u} [CommRing R] [Algebra k R]
    {T : Subalgebra (functionsOver R (regularExpansions hs {ratPointImage x₀}ᶜ)) (R⸨X⸩ ⊗[k] H)}
    (hT : IsTorsorOrder T) (hTθ : ∀ θ : k⸨X⸩, (∀ b ∈ regularExpansions hs {ratPointImage x₀}ᶜ,
      θ * derivative k b ∈ regularExpansions hs {ratPointImage x₀}ᶜ) → ∀ z ∈ T,
        ((seriesField (mapSeries (Algebra.ofId k R) θ)).restrictScalars k :
          R⸨X⸩ →ₗ[k] R⸨X⸩).rTensor H z ∈ T) :
    ∃ (S : Prestack k) (w : (dgPoints S : SSet.{u + 1}) _⦋0⦌) (φ : R ≃ₐ[k] End (unitObject S))
      (f : S ⟶ localSystems X B), IsStronglyInitial w ∧
      f ≫ atPoint _ (FramedFamily.constantPoint (Labels.{u} 0) x) ≫
        restrictToTuple X B (Labels.{u} 0) = toPoint S ≫ framedTuple u ∧
      ∀ {N₀ : StableHomotopy (isStableCategory_qcoh (point k))} (α : R →ₐ[k] End N₀)
        {N : StableHomotopy (isStableCategory_qcoh S)}
        (_ : ∀ a, ∀ m : ℤ, m ≠ 0 →
          ((valueTuple S N.as.as w).obj a).toDGModule.HomologyVanishes m)
        {ε : (hoPull (toPoint S)).obj N₀ ⟶ N}
        (_ : ∀ Z, Function.Bijective fun g : Z ⟶ N₀ => (hoPull (toPoint S)).map g ≫ ε)
        (_ : ∀ (r : R) (g : unitObject (point k) ⟶ N₀),
          eqToHom (hoPull_obj_unitObject (toPoint S)).symm ≫
            (hoPull (toPoint S)).map (g ≫ α r) ≫ ε =
              φ r ≫ eqToHom (hoPull_obj_unitObject (toPoint S)).symm ≫
                (hoPull (toPoint S)).map g ≫ ε)
        (b : ℕ) {A : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} b)))}
        {e : (sheafPullback (prod.map f (𝟙 _))).obj
          ((sheafPullback (restrictToTuple X B (Labels.{u} b))).obj
            ((spreadFunctor X fun _ => c₀).obj A)) ⟶ (sheafPullback (prod.fst S _)).obj N}
        {ρ : (hoPull (framedTuple u ≫ spreadDiagonal X B fun _ : Labels.{u} b => default)).obj
          ((spreadFunctor X fun _ => c₀).obj A) ⟶ N₀}
        (_ : ∀ Z, Function.Bijective fun g : Z ⟶ A => (sheafPullback (prod.map f (𝟙 _))).map
          ((sheafPullback (restrictToTuple X B (Labels.{u} b))).map
            ((spreadFunctor X fun _ => c₀).map g)) ≫ e)
        (_ : Arrow.mk ((sheafPullback (atPoint S (FramedFamily.constantPoint (Labels.{u} 0) x ≫
              tuplesDiagonal X fun _ : Labels.{u} b => default))).map e) =
          Arrow.mk ((sheafPullback (toPoint S)).map ρ ≫ ε))
        (i : Fin (b + 1) → Fin 2) (y : point k ⟶ _)
        (hy : y ≫ powerChart (fun a => ![C.U₀, C.U₁] (i a)) =
          FramedFamily.constantPoint (Labels.{u} 0) x ≫
            tuplesDiagonal X fun _ : Labels.{u} b => default),
        HasChartValues hy (operatorVector D 0 (diagonal_tupleEntry b))
          (fun v => (bundleVector (framedTuple_spreadProj u) (framedTuple_entryValue u) (θ b)
            (fun i => frameVector V (framedPoint u) (β.coord i)) v).app A ≫ ρ)
          (productValues α.toRingHom fun a => chartRows hs C (V₀.coeff β) T (i a)) := by
  obtain ⟨S, w, φ, f, hf, hw, hf₀, hE'⟩ := exists_systemForms hE hL hx h₁ hs D hD hη V hV β hV₀ u hμ
    hgen hC₀ hC₁ hφ₀ hφ₁ hF₀ hF₁ hT hTθ
  have := C.toTwoChartCurve.finiteType₀
  have := C.toTwoChartCurve.finiteType₁
  have hU (j : Fin 2) : IsAffineOpen (![C.U₀, C.U₁] j) := by
    fin_cases j
    exacts [C.isAffineOpen₀, C.isAffineOpen₁]
  exact ⟨S, w, φ, f, hw, hf₀, fun α _ hN _ hε hα b _ _ _ he hρ i y hy =>
    hasChartValues_of_hasFormValues (framedTuple_spreadProj u) (framedTuple_entryValue u) hV₀ (θ b)
      D (diagonal_tupleEntry b) (fun a => exists_colourChart hE ⟨X, hX⟩ (hU (i a))
        (hD.elim fun e _ => ⟨e.symm⟩)) hy hw hf₀ hf φ (fun a => hE' (i a))
      (fun a => injective_tensorFamily_chartRows hμ (FDComod.isComatrix_coeff _ β) hgen hs hC₀ hC₁
        hφ₀ hφ₁ hF₀ hF₁ hT hTθ (i a)) α hN hε hα he hρ⟩

end SatakeTheory.CoarseFunctor

end
