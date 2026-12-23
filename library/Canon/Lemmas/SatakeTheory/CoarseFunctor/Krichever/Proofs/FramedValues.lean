import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.ChartFractions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.BundleVectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.FramedTuple
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.OperatorValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.SectionsOverFrames

/-!
# Sections over frames on two charts of a curve

Let `M` be the sections over frames at a point `x` of a curve of a framed sheaf `N`, and let the
maps to `N` from powers of the colours with poles at `x` be spanned by products of coefficients of a
torsor.  On the products of two charts of the curve, the sections of all direct images of `M` are
spanned by products of the coefficients of the torsor on the charts.

## Main results

* `SatakeTheory.CoarseFunctor.exists_frameValue`: sections over frames have values at a frame.
* `SatakeTheory.CoarseFunctor.exists_framedValues`: the coefficients of the sections on the charts.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
  LanglandsSpectral LanglandsStatement LanglandsSpectral.RankOne LaurentSeries MonoidalCategory
  SatakeTheory.Tori TensorProduct PowerSeries SatakeTheory.CoarseFunctor.FramedFamily
open ClassicalLanglands.Picard (TwoChartCover)
open LanglandsTheory.RanTuples (Labels)

noncomputable section

attribute [local instance 2000] HahnSeries.instAlgebra

namespace SatakeTheory.CoarseFunctor

attribute [local instance] preadditiveColours monoidalPreadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours commShiftPullback
  isTriangulated_pullbackColourMap linearColours monoidalLinearColours linear_pullbackColourMap
  Hom.monoid Hom.commMonoid

/-- Maps between equal objects. -/
theorem exists_arrowMk_eq {C : Type*} [Category* C] {X Y X' Y' : C} (f : X ⟶ Y) (h : X' = X)
    (h' : Y' = Y) : ∃ g : X' ⟶ Y', Arrow.mk g = Arrow.mk f := by
  subst h h'
  exact ⟨f, rfl⟩

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {x : (Prestack.algebraPoints X).sections} {H : Type u} [CommRing H] [HopfAlgebra k H]
  {B : Prestack k} {η : classifyingPoints k H ⟶ B.obj}
  (u : Prestack.point k ⟶ (framedBundles x η).obj (𝟙_ (FramedFamily x)))
  {u' : Prestack.point k ⟶ (framedBundles x η).obj (all x)}
  (hu' : u ≫ (framedBundles x η).map (toAll _) = u')
  {N : StableHomotopy (isStableCategory_qcoh ((framedBundles x η).obj (all x)))}
  {M : StableHomotopy (isStableCategory_qcoh (ranSpread X B))}

include hu' in
/-- **Sections over frames have values** at every frame. -/
theorem exists_frameValue (ε : (sheafPullback (extensionToRan x η)).obj M ⟶
      (sheafPullback ((framedBundles x η).map (toAll _))).obj N) :
    ∃ ρ : (hoPull (framedTuple u ≫ spreadRange X B (Labels.{u} 0))).obj M ⟶ (hoPull u').obj N,
      Arrow.mk ρ = Arrow.mk ((hoPull (u ≫ (framedBundles x η).map (pointSubset x))).map ε) := by
  let J := Labels.{u} 0
  let G := framedBundles x η
  have h₁ : (u ≫ G.map (pointSubset x)) ≫ extensionToRan x η =
      framedTuple u ≫ spreadRange X B J := by
    rw [← constantTuple_comp_toSubsets x J, G.map_comp]
    simp only [Category.assoc]
    exact congrArg (fun f => u ≫ G.map (constantTuple x J) ≫ f)
      (map_withPointMap_forgetTuples x (frame η) (pointSlice.leftFibrations_points B _) J)
  have h₂ : (u ≫ G.map (pointSubset x)) ≫ G.map (toAll _) = u' :=
    (Category.assoc _ _ _).trans ((congrArg (u ≫ ·) ((G.map_comp _ _).symm.trans (congrArg G.map
      ((Category.assoc _ _ _).trans (constantTuple_comp_toAll x PUnit))))).trans hu')
  exact exists_arrowMk_eq _ (Functor.congr_obj (hoPull_comp h₁) M).symm
    (Functor.congr_obj (hoPull_comp h₂) N).symm

variable [SSet.Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  [IsProper X.hom] (hη : IsClassifyingStack k H η)
  (D : PoleVectors (pullbackColourMap hm (curvePoint x)))
  (V : RepresentationVectors (pullbackColourMap hm (frame η)) k H) {d : ℕ} {V₀ : FDComod.{u, u} k H}
  (β : Module.Basis (Fin d) k V₀) {c₀ : SheafClasses B}
  (θ : ∀ b, spreadFunctor X (fun _ : Labels.{u} b => c₀) ⋙ toColours hm _ ≅
    (sheafPullback (spreadProj X B (Labels.{u} b)) ⋙ toColours hm _) ⋙
      tensorLeft (exteriorPower (colourPullbacks hm) (entryValue X B) (V.obj V₀)
        ((List.finRange (b + 1)).map ULift.up)))
  {R : Type u} [CommRing R] [Algebra k R] {A : Subalgebra k k⸨X⸩}
  {T : Subalgebra (functionsOver R A) (R⸨X⸩ ⊗[k] H)} (α : R →ₐ[k] End N)
  (α' : R →ₐ[k] End ((hoPull u').obj N)) (hα : ∀ r, α' r = (hoPull u').map (α r))

include hη hu' hα in
/-- **The coefficients of the sections on the charts** of a curve. -/
theorem exists_framedValues (hM : IsSectionsOverFrames x η N M) {M₀ : ℕ}
    (hN : ∀ n ≥ M₀, ∀ l, letI := Module.compHom (𝟙_ _ ⟶ N) α.toRingHom
      let P := framedPolar (x := x) (frame η) (pointSlice.leftFibrations_points B _)
        (r := tupleEntry (0 : Fin 1)) (z := curvePoint x) rfl (default : Labels.{u} 0) V D
      Function.Injective (P.powCoeffs β n l N) ∧ (P.powCoeffs β n l N).range =
        (tupleSpan (𝟙_ _ ⟶ N) fun _ : Fin l => sectionCoeffs (V₀.coeff β) T n).toAddSubgroup)
    {ι : Type} {O : ι → X.left.Opens} {m : ℕ} (hm' : 0 < m) {v : ι → k⟦X⟧ˣ}
    (hv : ∀ i, HasFractions D (O i) m (v i)) {E : ι → Submodule R (Fin d × ℕ → R)}
    (hE : ∀ i (n : ℕ), Monotone (fun j => (stageCoeffs (V₀.coeff β) T (m * (n + j))).map
        (rowMap R (seriesRow (map (algebraMap k R) (v i ^ (n + j) : k⟦X⟧ˣ))))) ∧
      ⨆ j, (stageCoeffs (V₀.coeff β) T (m * (n + j))).map
        (rowMap R (seriesRow (map (algebraMap k R) (v i ^ (n + j) : k⟦X⟧ˣ)))) = E i) :
    ∃ ρ : (hoPull (framedTuple u ≫ spreadRange X B (Labels.{u} 0))).obj M ⟶ (hoPull u').obj N,
      ∀ (b : ℕ) (κ : (hoPull (framedTuple u ≫ spreadDiagonal X B fun _ : Labels.{u} b =>
          default)).obj ((hoPull (spreadRange X B (Labels.{u} b))).obj M) ⟶ (hoPull u').obj N)
        (_ : Arrow.mk κ = Arrow.mk ρ)
        (K : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} b))))
        (a : (spreadFunctor X fun _ => c₀).obj K ⟶ (hoPull (spreadRange X B (Labels.{u} b))).obj M)
        (_ : ∀ Z, Function.Bijective fun g : Z ⟶ K => (spreadFunctor X fun _ => c₀).map g ≫ a)
        (i : Fin (b + 1) → ι) (y : Prestack.point k ⟶ _) (hy : y ≫ powerChart (fun a => O (i a)) =
          constantPoint (Labels.{u} 0) x ≫ tuplesDiagonal X fun _ : Labels.{u} b => default),
        HasChartValues hy (operatorVector D 0 (diagonal_tupleEntry b))
          (fun v => (bundleVector (framedTuple_spreadProj u) (framedTuple_entryValue u) (θ b)
            (fun i => frameVector V (framedPoint u) (β.coord i)) v).app K ≫
            (hoPull (framedTuple u ≫ spreadDiagonal X B fun _ : Labels.{u} b => default)).map a ≫ κ)
          (productValues α'.toRingHom fun a => E (i a)) := by
  obtain ⟨ε, hε⟩ := hM
  obtain ⟨ρ, hρ⟩ := exists_frameValue u hu' ε
  have := isEquivalence_pullbackColourMap_point (hm := hm)
    (isPointwiseEquivalence_toPoint_bundles x hη) u
  have hz (b : ℕ) : u ≫ constantSpread (Labels.{u} b) (frame η)
      (pointSlice.leftFibrations_points B _) =
        framedTuple u ≫ spreadDiagonal X B fun _ : Labels.{u} b => default :=
    ((Category.assoc _ _ _).trans (congrArg (u ≫ ·) (constantSpread_spreadDiagonal _ _ _))).symm
  exact ⟨ρ, fun b κ hκ K a ha i y hy => hasChartValues_operators V D rfl (hz b)
    (diagonal_proj b (framedTuple_spreadProj u)) (v₀ := framedPoint u) rfl
    (diagonal_entryValue b (framedTuple_entryValue u)) (diagonal_tupleEntry b) hu' β (θ b) ha hε
    (hκ.trans hρ) (q := bundleVector (framedTuple_spreadProj u) (framedTuple_entryValue u) (θ b)
      fun i => frameVector V (framedPoint u) (β.coord i)) (fun _ => rfl) α α' hα hN hm'
    (fun a => hv (i a)) (fun a => hE (i a)) hy⟩

end SatakeTheory.CoarseFunctor

end
