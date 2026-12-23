import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ChartOperators
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.FractionValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.OperatorMaps

/-!
# Coefficients of the sections of a framed sheaf over charts

Let `x` be a point of a proper curve and `M` the sections over frames at `x` of a framed sheaf `N`.
Suppose that the maps to `N` from powers of the colours with poles at `x` are spanned by products of
coefficients of a torsor.  Then so are the sections over a chart of a direct image of `M` to a power
of the curve.

## Main results

* `SatakeTheory.CoarseFunctor.exists_unitMapEquiv`: maps from the unit as vectors in a fibre.
* `SatakeTheory.CoarseFunctor.hasChartValues_operators`: the coefficients of the sections.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsSpectral LanglandsStatement
  SatakeTheory.Tori MonoidalCategory InfinityCat LanglandsSpectral.RankOne LaurentSeries TensorProduct
  PowerSeries SatakeTheory.CoarseFunctor.FramedFamily
open DerivedGeometry.Prestack (isStableCategory_qcoh pullbackColourMap algebraPoints sheafPullback
  toPoint toPoint_ext IsPointwiseEquivalence)
open LanglandsTheory.RanTuples (Labels)
open LanglandsTheory.CrystalPoint (schemePrestack)

noncomputable section

attribute [local instance 2000] HahnSeries.instAlgebra

namespace SatakeTheory.CoarseFunctor

attribute [local instance] uniqueLabels

attribute [local instance] preadditiveColours monoidalPreadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours commShiftPullback
  isTriangulated_pullbackColourMap linearColours monoidalLinearColours linear_pullbackColourMap
  Hom.monoid Hom.commMonoid

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- Pullback to a point of a contractible prestack is an equivalence. -/
theorem isEquivalence_pullbackColourMap_point {P : Prestack k}
    (hP : IsPointwiseEquivalence (toPoint P)) (u : Prestack.point k ⟶ P) :
    (pullbackColourMap hm u).IsEquivalence := by
  have := isEquivalence_pullbackColourMap hm _
    (LanglandsSpectral.isEquivalence_points_of_isPointwiseEquivalence hP)
  have h : (pullbackColourMap hm (u ≫ toPoint P)).IsEquivalence := by
    rw [toPoint_ext (u ≫ toPoint P) (𝟙 _)]
    exact isEquivalence_pullbackColourMap_of_isIso hm _
  have := Functor.isEquivalence_of_iso (pullbackColourMapComp hm u (toPoint P)).symm
  exact Functor.isEquivalence_of_comp_left (pullbackColourMap hm (toPoint P)) _

variable {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {x : (algebraPoints X).sections}
  {W E : Prestack k} {e : E ⟶ W} {he : SSet.leftFibrations (Prestack.Hom.points e)}

/-- **Maps from the unit of convolution** are vectors in the fibre at a framed bundle. -/
theorem exists_unitMapEquiv {u : Prestack.point k ⟶ (framedSpreads x e he).obj (𝟙_ _)}
    [(pullbackColourMap hm u).IsEquivalence]
    {u' : Prestack.point k ⟶ (framedSpreads x e he).obj (all x)}
    (hu' : u ≫ (framedSpreads x e he).map (toAll _) = u')
    (N : StableHomotopy (isStableCategory_qcoh ((framedSpreads x e he).obj (all x)))) :
    ∃ t : (𝟙_ (StableHomotopy (isStableCategory_qcoh ((framedSpreads x e he).obj (all x)))) ⟶ N) ≃+
        (unitObject (Prestack.point k) ⟶ (hoPull u').obj N),
      (∀ m, t m = unitMapValue hu' (nonempty_toColours_unitObject_iso hm (Prestack.point k)).some
          ((toColoursPull hm u').inv.app N) m) ∧
        ∀ m (f : N ⟶ N), t (m ≫ f) = t m ≫ (hoPull u').map f := by
  let F := colourPullbacks hm
  let G := framedSpreads x e he
  have : (F.map u).Full := inferInstanceAs (pullbackColourMap hm u).Full
  have : (F.map u).Faithful := inferInstanceAs (pullbackColourMap hm u).Faithful
  have {A B : Prestack k} (f : A ⟶ B) : (F.map f).Additive :=
    inferInstanceAs (pullbackColourMap hm f).Additive
  let i := (nonempty_toColours_unitObject_iso hm (Prestack.point k)).some
  let r : (F.map u').obj ((toColours hm _).obj N) ⟶ (toColours hm _).obj ((hoPull u').obj N) :=
    (toColoursPull hm u').inv.app N
  have : IsIso r := inferInstanceAs (IsIso ((toColoursPull hm u').inv.app N))
  exact ⟨{ Equiv.ofBijective _ (bijective_unitMapValue (F := F) (G := G) hu' i r) with
      map_add' := unitMapValue_add (F := F) (G := G) hu' i r }, fun _ => rfl,
    fun m f => unitMapValue_comp (F := F) (G := G) hu' i r r f _
      ((toColoursPull hm u').inv.naturality f) m⟩

variable {H : Type u} [CommRing H] [HopfAlgebra k H]
  (V : RepresentationVectors (pullbackColourMap hm e) k H)
  {x₁ : Prestack.point k ⟶ (schemePrestack X).deRham} (D : PoleVectors (pullbackColourMap hm x₁))
  (hx₁ : constantPoint (Labels.{u} 0) x ≫ tupleEntry 0 = x₁)

/-- **The coefficients of the sections over a chart** of a direct image of the sections over frames
of a sheaf. -/
theorem hasChartValues_operators {u : Prestack.point k ⟶ (framedSpreads x e he).obj (𝟙_ _)}
    [(pullbackColourMap hm u).IsEquivalence] {b : ℕ}
    {z : Prestack.point k ⟶ spreadPrestack X W (Labels.{u} b)}
    (hz : u ≫ constantSpread (Labels.{u} b) e he = z)
    {y : Prestack.point k ⟶ tuplesDeRham X (Labels.{u} b)} (hy : z ≫ spreadProj X W _ = y)
    {v₀ : Prestack.point k ⟶ E} (hv₀ : u ≫ framePoint e he = v₀)
    (hg : ∀ j, z ≫ entryValue X W j = v₀ ≫ e) (hx : ∀ a : Fin (b + 1), y ≫ tupleEntry a = x₁)
    {u' : Prestack.point k ⟶ (framedSpreads x e he).obj (all x)}
    (hu' : u ≫ (framedSpreads x e he).map (toAll _) = u') {V₀ : FDComod.{u, u} k H} {d : ℕ}
    (β : Module.Basis (Fin d) k V₀)
    {Φ : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} b))) ⥤
      StableHomotopy (isStableCategory_qcoh (spreadPrestack X W (Labels.{u} b)))}
    (θ : Φ ⋙ toColours hm _ ≅ (hoPull (spreadProj X W _) ⋙ toColours hm _) ⋙
      tensorLeft (exteriorPower (colourPullbacks hm) (entryValue X W) (V.obj V₀)
        ((List.finRange (b + 1)).map ULift.up)))
    {A : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} b)))}
    {M : StableHomotopy (isStableCategory_qcoh (ranSpread X W))}
    {N : StableHomotopy (isStableCategory_qcoh ((framedSpreads x e he).obj (all x)))}
    {a : Φ.obj A ⟶ (hoPull (spreadRange X W _)).obj M}
    (ha : ∀ B, Function.Bijective fun φ : B ⟶ A => Φ.map φ ≫ a)
    {ε : (sheafPullback (forgetPoint x e he (.ofKind ⊤) ≫ (allSpreadIso X W).hom)).obj M ⟶
      (sheafPullback ((framedSpreads x e he).map (toAll _))).obj N}
    (hε : ∀ Z, Function.Bijective fun φ : Z ⟶ M =>
      (sheafPullback (forgetPoint x e he (.ofKind ⊤) ≫ (allSpreadIso X W).hom)).map φ ≫ ε)
    {r : (hoPull z).obj ((hoPull (spreadRange X W _)).obj M) ⟶ (hoPull u').obj N}
    (hr : Arrow.mk r = Arrow.mk ((hoPull (u ≫ (framedSpreads x e he).map (pointSubset x))).map ε))
    {q : (Fin (b + 1) → Fin d) → (hoPull y ⟶ Φ ⋙ hoPull z)}
    (hq : ∀ v, tensorVector (hoPullComp hy) (toColoursPull hm z) θ
      (exteriorPowerVector (colourPullbacks hm) hg fun j =>
        frameVector V v₀ (β.coord (v j.down))) = q v)
    {R : Type u} [CommRing R] [Algebra k R] (α : R →ₐ[k] End N)
    (α' : R →ₐ[k] End ((hoPull u').obj N)) (hα : ∀ r, α' r = (hoPull u').map (α r))
    {B : Subalgebra k k⸨X⸩} {T : Subalgebra (functionsOver R B) (R⸨X⸩ ⊗[k] H)} {M₀ : ℕ}
    (hN : ∀ n ≥ M₀, ∀ l, letI := Module.compHom (𝟙_ _ ⟶ N) α.toRingHom
      Function.Injective ((framedPolar e he hx₁ default V D).powCoeffs β n l N) ∧
        ((framedPolar e he hx₁ default V D).powCoeffs β n l N).range =
          (tupleSpan (𝟙_ _ ⟶ N) fun _ : Fin l => sectionCoeffs (V₀.coeff β) T n).toAddSubgroup)
    {O : Fin (b + 1) → X.left.Opens} {m : ℕ} (hm' : 0 < m) {v : Fin (b + 1) → k⟦X⟧ˣ}
    (hv : ∀ i, HasFractions D (O i) m (v i)) {E' : Fin (b + 1) → Submodule R (Fin d × ℕ → R)}
    (hE : ∀ i (n : ℕ), Monotone (fun j => (stageCoeffs (V₀.coeff β) T (m * (n + j))).map
        (rowMap R (seriesRow (map (algebraMap k R) (v i ^ (n + j) : k⟦X⟧ˣ))))) ∧
      ⨆ j, (stageCoeffs (V₀.coeff β) T (m * (n + j))).map
        (rowMap R (seriesRow (map (algebraMap k R) (v i ^ (n + j) : k⟦X⟧ˣ)))) = E' i)
    {y' : Prestack.point k ⟶ _} (hy' : y' ≫ powerChart O = y) :
    HasChartValues hy' (operatorVector D 0 hx) (fun v => (q v).app A ≫ (hoPull z).map a ≫ r)
      (productValues α'.toRingHom E') := by
  obtain ⟨t, ht, htα⟩ := exists_unitMapEquiv (hm := hm) hu' N
  obtain ⟨σ, hσ, hA, hc⟩ := exists_chartOperators hv hx
  choose f hf using fun j : ℕ =>
    exists_operatorEquiv V D hx₁ hz hy hv₀ hg hx hu' V₀ (m * (M₀ + j)) θ a ha hε hr
  let τ : Fin ((List.finRange (b + 1)).map ULift.up.{u}).length ≃ Fin (b + 1) :=
    (((List.nodup_finRange _).map ULift.up_injective).getEquivOfForallMemList _ fun j =>
      List.mem_map.2 ⟨j.down, List.mem_finRange _, rfl⟩).trans Equiv.ulift
  refine hasChartValues_of_powers (P := framedPolar _ _ hx₁ default V D)
    (n := fun j => m * (M₀ + j)) hy' τ (fun j => hN _ ((Nat.le_add_right _ _).trans
      (Nat.le_mul_of_pos_left _ hm')) _) (fun j => hσ (M₀ + j)) (hA M₀) (fun j => hc (M₀ + j)) t
    (fun r g => ?_) f (fun j g p => ?_) fun i => hE i M₀
  · rw [hα]
    exact htα g (α r)
  · rw [← hq]
    exact (hf j g (fun i => β.coord (p i).1) fun i => (p i).2).trans (ht _).symm

end SatakeTheory.CoarseFunctor

end
