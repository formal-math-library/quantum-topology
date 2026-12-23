import Canon.Lemmas.LanglandsTheory.PuncturedDiscSeries
import Canon.Lemmas.SatakeTheory.OpenWindow.Ambient
import Canon.Lemmas.SatakeTheory.OpenWindow.LandedClasses
import Canon.Lemmas.SatakeTheory.PointWindow.LiftedPoints
import Canon.Lemmas.SatakeTheory.Unique.Values.JetArcs

/-!
# Arcs keep the closed part of a level

The closure of the points of level `N` of the affine Grassmannian in the lattice ambient is stable
under arcs, hence under the action of the jets.

## Main results

* `SatakeTheory.range_act_jet_subset_iff`: the closed part is stable under arcs.
* `SatakeTheory.preimage_openCompl`: its inverse images under the action of the jets and under the
  projection agree, also over an open of a curve.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry HopfAlgebra LanglandsStatement Opposite
  ClassicalLanglands
open SatakeTheory.OneLabel SatakeTheory.OpenWindow
open SatakeTheory.PointFibre (ratPoint)
open scoped PowerSeries

namespace SatakeTheory

/-- The points of a scheme over a field are the images of points over fields. -/
theorem exists_range_eq_singleton {k : Type u} [Field k] (W : Over (Spec (CommRingCat.of k)))
    (y : W.left) : ∃ (R : CommAlgCat.{u} k) (_ : _root_.IsReduced R) (x : testScheme R ⟶ W),
      Set.range x.left = {y} := by
  let φ : CommRingCat.of k ⟶ W.left.residueField y :=
    Spec.preimage (W.left.fromSpecResidueField y ≫ W.hom)
  let := φ.hom.toAlgebra
  refine ⟨.of k (W.left.residueField y), inferInstanceAs (_root_.IsReduced (W.left.residueField y)),
    Over.homMk (W.left.fromSpecResidueField y) (Spec.map_preimage _).symm,
    W.left.range_fromSpecResidueField y⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [Algebra.FinitePresentation k H]
  (hH : IsReductive k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : BorelTorus k H Λ) (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
  {ρ : MatrixRealisation k H} {N : ℕ} {R : CommAlgCat.{u} k}

include hH P X

/-- **Arcs keep the closed part of the level.** -/
theorem range_act_jet_subset (hR : _root_.IsReduced R) (a : ArcGroup k H R)
    (z : testScheme R ⟶ ρ.latticeAmbient N k)
    (hz : Set.range z.left ⊆ closure (ρ.levelPoints N Set.univ)) :
    Set.range ((ρ.discJetPoints N).act R ((DiscChange.id R).jet (2 * N) a) z :
      testScheme R ⟶ ρ.latticeAmbient N k).left ⊆ closure (ρ.levelPoints N Set.univ) := by
  obtain ⟨x⟩ := LanglandsTheory.nonempty_rationalPoint X
  obtain ⟨t, ht⟩ := LanglandsTheory.LoopFamilies.exists_uniformizer (ratPoint x)
  rintro _ ⟨p, rfl⟩
  obtain ⟨f, hf, g, hg, e⟩ := exists_loop_of_point hH P (Over.w z) hz p
  let S := CommAlgCat.of k (Localization.Away f)
  let i : R ⟶ S := CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away f))
  obtain ⟨q, rfl⟩ : p ∈ Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away f))) := by
    rw [PrimeSpectrum.localization_away_comap_range _ f]
    exact hf
  let b : ArcGroup k H S := pointsMap k H (PowerSeries.mapAlgHom i.hom) a
  have hz' : testHom i ≫ z = loopPointOver hg := Over.OverMorphism.ext e.symm
  have hg' := hg.mul_loops_mul (DiscChange.id S) b 1
  have h₁ : testHom i ≫ (ρ.discJetPoints N).act R ((DiscChange.id R).jet (2 * N) a) z =
      loopPointOver hg' :=
    ((ρ.discJetPoints N).natural i _ z).trans
      ((congrArg₂ (fun γ y => (ρ.discJetPoints N).act S γ y) (map_jet_id i a) hz').trans
        (act_jet_loopPointOver hg b))
  have hc : IsLoopClass ρ N (loopTorsorClass k H S _) := ⟨_, hg', rfl⟩
  refine OpenWindow.range_classWindow_subset hH ht hc ⟨q, ?_⟩
  exact (congrArg (fun f => f q) (classWindow_left hc hg' rfl)).trans
    (congrArg (fun f : testScheme S ⟶ ρ.latticeAmbient N k => f.left q) h₁).symm

/-- **A point lies in the closed part of the level** when its image under an arc does. -/
theorem range_act_jet_subset_iff (hR : _root_.IsReduced R) (a : ArcGroup k H R)
    (z : testScheme R ⟶ ρ.latticeAmbient N k) :
    Set.range ((ρ.discJetPoints N).act R ((DiscChange.id R).jet (2 * N) a) z :
      testScheme R ⟶ ρ.latticeAmbient N k).left ⊆ closure (ρ.levelPoints N Set.univ) ↔
      Set.range z.left ⊆ closure (ρ.levelPoints N Set.univ) := by
  refine ⟨fun h => ?_, range_act_jet_subset hH P X hR a z⟩
  have h₁ : (DiscChange.id R).jet (2 * N) a⁻¹ * (DiscChange.id R).jet (2 * N) a = 1 :=
    (jet_id_mul a⁻¹ a).symm.trans
      ((congrArg _ (inv_mul_cancel a)).trans DiscChange.jet_id)
  have e : (ρ.discJetPoints N).act R ((DiscChange.id R).jet (2 * N) a⁻¹)
      ((ρ.discJetPoints N).act R ((DiscChange.id R).jet (2 * N) a) z) = z :=
    (congrFun (map_mul ((ρ.discJetPoints N).act R) _ _) z).symm.trans
      ((congrArg (fun γ => (ρ.discJetPoints N).act R γ z) h₁).trans
        (congrFun (map_one ((ρ.discJetPoints N).act R)) z))
  exact e ▸ range_act_jet_subset hH P X hR a⁻¹ _ h

/-- **Jets keep the closed part of the level.** -/
theorem ambientAction_mem_iff (y : (ambientFamily ρ N (.of k (JetAlgebra k H (2 * N)))).left) :
    (ρ.ambientAction N).left y ∈ closure (ρ.levelPoints N Set.univ) ↔
      (ρ.ambientProjection N (JetAlgebra k H (2 * N))).left y ∈
        closure (ρ.levelPoints N Set.univ) := by
  have := hH.1
  obtain ⟨R, hR, x, hx⟩ := exists_range_eq_singleton _ y
  obtain ⟨z, φ, rfl⟩ := exists_familyPoint ρ x
  have key (f : ambientFamily ρ N (.of k (JetAlgebra k H (2 * N))) ⟶ ρ.latticeAmbient N k) :
      Set.range (familyPoint ρ N z φ ≫ f).left ⊆ closure (ρ.levelPoints N Set.univ) ↔
        f.left y ∈ closure (ρ.levelPoints N Set.univ) := by
    rw [Over.comp_left, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, hx,
      Set.image_singleton, Set.singleton_subset_iff]
  rw [← key, ← key, familyPoint_projection, familyPoint_ambientAction]
  exact range_act_jet_subset_iff hH P X hR _ z

omit hH P X [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Algebra.FinitePresentation k H] in
/-- Maps that agree on the closed part of the level do so on its product with an open. -/
theorem preimage_openCompl_congr {X : Over (Spec (CommRingCat.of k))} (V : X.left.Opens)
    {Z : Over (Spec (CommRingCat.of k))} {f g : Z ⟶ ρ.latticeAmbient N k}
    (h : ∀ y, f.left y ∈ closure (ρ.levelPoints N Set.univ) ↔
      g.left y ∈ closure (ρ.levelPoints N Set.univ)) :
    (prod.map (𝟙 (openCurve V)) f).left ⁻¹ᵁ openCompl V ρ N =
      (prod.map (𝟙 (openCurve V)) g).left ⁻¹ᵁ openCompl V ρ N := by
  have key (f : Z ⟶ ρ.latticeAmbient N k) (y : (openCurve V ⨯ Z).left) :
      y ∈ (prod.map (𝟙 (openCurve V)) f).left ⁻¹ᵁ openCompl V ρ N ↔
        f.left ((prod.snd : openCurve V ⨯ Z ⟶ Z).left y) ∉ closure (ρ.levelPoints N Set.univ) := by
    have e : (prod.snd : openCurve V ⨯ ρ.latticeAmbient N k ⟶ _).left
        ((prod.map (𝟙 (openCurve V)) f).left y) =
          f.left ((prod.snd : openCurve V ⨯ Z ⟶ Z).left y) :=
      congrArg (fun g : openCurve V ⨯ Z ⟶ _ => g.left y) (prod.map_snd (𝟙 (openCurve V)) f)
    rw [Scheme.Hom.mem_preimage, mem_openCompl, e]
  ext y
  exact (key f y).trans ((not_congr (h _)).trans (key g y).symm)

/-- **Jets keep the closed part of the level over an open of the curve.** -/
theorem preimage_openCompl (V : X.left.Opens) :
    (prod.map (𝟙 (openCurve V)) (ρ.ambientAction N)).left ⁻¹ᵁ openCompl V ρ N =
      (prod.map (𝟙 (openCurve V)) (ρ.ambientProjection N (JetAlgebra k H (2 * N)))).left ⁻¹ᵁ
        openCompl V ρ N :=
  preimage_openCompl_congr V (ambientAction_mem_iff hH P X)

end SatakeTheory

end
