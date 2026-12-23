import Canon.HeegaardFloer.IntegralHomology
import Canon.Lemmas.FloerApplications.Signs.PathCongr
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.OpenEmbedding

/-!
# Floer data of sutured and of closed diagrams

Coherent systems of orientations and generic paths of almost complex structures are defined for the
diagrams of sutured manifolds, `Sutured.SurfaceFloerData`, and for those of closed manifolds,
`HeegaardFloer.AnalyticDiagram`. The first use the paths that are continued by their end values, the
second all paths. Both are cases of one notion for data on a surface, as a path matters on `[0, 1]`
only.

## Main definitions and results

* `SharedLemmasB.ContinuedPaths.surfaceData`: the data of a closed diagram, as data on its surface.
* `SharedLemmasB.ContinuedPaths.holdsForGenericPath_iff`: generic paths.
* `SharedLemmasB.ContinuedPaths.exists_orientations`: systems of orientations.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer

noncomputable section

namespace SharedLemmasB.ContinuedPaths

section Paths

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The path on `[0, 1]`, continued by its end values. -/
def continued (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X :=
  fun s => J (projIcc 0 1 zero_le_one s : ℝ)

/-- The continued path agrees with the path on `[0, 1]`. -/
theorem eqOn_continued (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) :
    EqOn (continued J) J (Icc 0 1) := fun s hs => by
  show J (projIcc 0 1 zero_le_one s : ℝ) = J s
  rw [projIcc_of_mem zero_le_one hs]

/-- Continuing a path is continuous. -/
theorem continuous_continued :
    Continuous (continued : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X → _) := by
  refine continuous_iInf_rng.2 fun x₀ => continuous_iInf_rng.2 fun k => continuous_induced_rng.2 ?_
  refine continuous_iff_continuousAt.2 fun J₀ =>
    UniformOnFun.tendsto_iff_tendstoUniformlyOn.2 fun K hK => ?_
  have he (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) :
      EqOn (iteratedFDerivWithin ℝ k (pathInChart 𝓘(ℝ, Fin d → ℂ) J x₀)
          (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target))
        (iteratedFDerivWithin ℝ k (pathInChart 𝓘(ℝ, Fin d → ℂ) (continued J) x₀)
          (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)) K := fun q hq =>
    iteratedFDerivWithin_congr (𝕜 := ℝ) (fun p hp => by
      simp only [pathInChart, eqOn_continued J hp.1]
      rfl) (hK.2 hq) k
  have hid : Continuous fun J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X => UniformOnFun.ofFun
      {K | IsCompact K ∧ K ⊆ Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target}
      (iteratedFDerivWithin ℝ k (pathInChart 𝓘(ℝ, Fin d → ℂ) J x₀)
        (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)) :=
    continuous_iInf_dom (i := x₀) (continuous_iInf_dom (i := k) continuous_induced_dom)
  exact ((UniformOnFun.tendsto_iff_tendstoUniformlyOn.1 (hid.tendsto J₀) K hK).congr
    (Eventually.of_forall he)).congr_right (he J₀)

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {𝒥 𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {Tα Tβ : Set X}

/-- A system of orientations for the continued paths is one for all paths that continue to them. -/
def extend (o : CoherentOrientation 𝒥 Tα Tβ) (h : ∀ J ∈ 𝒥', continued J ∈ 𝒥) :
    CoherentOrientation 𝒥' Tα Tβ where
  sign _ _ φ J r b := o.sign φ (continued J) r b
  sign_eq_one_or _ _ φ J r b hJ hr hb := o.sign_eq_one_or φ (continued J) r b (h J hJ) hr
    ((FarFloer.Signs.operator_congr_path (eqOn_continued J) r).symm ▸ hb)
  sign_mul_relSign _ _ φ J r b b' hJ hr hb hb' := by
    have e := FarFloer.Signs.operator_congr_path (eqOn_continued J) r
    rw [← e] at hb hb' ⊢
    exact o.sign_mul_relSign φ (continued J) r b b' (h J hJ) hr hb hb'
  sign_transport _ _ φ J r b b' σ hJ hc hr hb hb' hσ := by
    have e (τ : ℝ) := FarFloer.Signs.operator_congr_path (eqOn_continued (J τ)) (r τ)
    exact o.sign_transport φ (fun τ => continued (J τ)) r b b' σ
      (fun τ hτ => ⟨h _ (hJ τ hτ).1, (hJ τ hτ).2⟩) (continuous_continued.comp_continuousOn hc) hr
      ((e 0).symm ▸ hb) ((e 1).symm ▸ hb')
      (FloerAnalysis.Orientation.transportSign_congr
        (fun τ _ ξ _ => congrFun (e τ).symm ξ) hσ)
  sign_reframe _ _ φ J r q b hJ hr hq hmap hop hb := by
    have e (r : StripRep d X) := FarFloer.Signs.operator_congr_path (eqOn_continued J) r
    rw [← e] at hb
    simp only [← e] at hop
    exact o.sign_reframe φ (continued J) r q b (h J hJ) hr hq hmap hop hb
  sign_glue _ _ _ φ φ' J r r' b b' R hJ hr hr' hst hst' hseam hb hb' := by
    have e (r : StripRep d X) := FarFloer.Signs.operator_congr_path (eqOn_continued J) r
    rw [← e] at hb hb'
    exact o.sign_glue φ φ' (continued J) r r' b b' R (h J hJ) hr hr' hst hst' hseam hb hb'
  sign_sphereSum _ _ φ φ' J r r' b n M p v Q hJ hr hr' hS hQ hb hb' := by
    have e (r : StripRep d X) := FarFloer.Signs.operator_congr_path (eqOn_continued J) r
    rw [← e] at hb hb'
    exact o.sign_sphereSum φ φ' (continued J) r r' b n M p v Q (h J hJ) hr hr'
      (SeidelSmith.isSphereSum_congr_path (eqOn_continued J) hS) hQ hb hb'

end Paths

section Data

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} (T : Sutured.SurfaceFloerData a b)

/-- For data on a surface the property `P` holds for a generic path of nearly symmetric structures
in a neighbourhood of the complex structure. -/
def HoldsGenerically
    (P : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) → Prop) : Prop :=
  ∃ U : Set (EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)),
    IsOpen U ∧ complexStructure (SymmetricProductSpace S d) ∈ U ∧
      HoldsForGenericPath.model SymmetricProductSpace.mk T.nearDiagonal T.metric
        (T.structures ∩ U) P

/-- A nearly symmetric path, continued by its end values, is a path of the data. -/
theorem mem_paths_continued {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk T.nearDiagonal T.metric J) :
    continued J ∈ T.paths := by
  refine ⟨⟨hJ.congr (eqOn_continued J), fun s hs => ⟨T.exists_isNearlySymmetric.choose_spec.1,
    ⟨⟨fun _ _ => ?_, ?_⟩, fun _ _ => ?_, fun _ _ => ?_⟩⟩⟩, fun s => ?_⟩
  · rw [eqOn_continued J hs]
    exact hJ.1.1 s hs
  · rw [eqOn_continued J hs]
    exact hJ.1.2.comp (contMDiff_const.prodMk contMDiff_snd).contMDiffOn fun _ _ => ⟨hs, mem_univ _⟩
  · rw [eqOn_continued J hs]
    exact hJ.2.1 s hs
  · rw [eqOn_continued J hs]
    exact hJ.2.2 s hs
  · show J _ = J _
    rw [projIcc_val]

/-- The coherent systems of orientations for all nearly symmetric paths of data on a surface. -/
abbrev System : Type _ :=
  CoherentOrientation
    {J | IsNearlySymmetricPathFor SymmetricProductSpace.mk T.nearDiagonal T.metric J}
    (torus a) (torus b)

end Data

section Closed

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o)

/-- The surface of a diagram of a closed manifold is compact. -/
theorem compactSpace_surface : CompactSpace D.Surface := by
  have hι := D.isDiagram.complexStructure.isEmbedding
  have hs := D.isDiagram.complexStructure.isHeegaardSplitting
  refine ⟨hι.isCompact_iff.2 ?_⟩
  rw [image_univ, D.isDiagram.complexStructure.range_eq]
  exact hs.isCompact_fst.inter hs.isCompact_snd

/-- The data of a diagram of a closed manifold, as data on its surface. -/
def surfaceData : Sutured.SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper) where
  marked := D.marked
  nearDiagonal := D.nearDiagonal
  metric := D.metric
  exists_isNearlySymmetric := D.exists_isNearlySymmetric
  meetsEveryRegion := D.meetsEveryRegion
  exists_compact := ⟨univ, (compactSpace_surface D).isCompact_univ,
    fun _ ⟨_, hk⟩ => absurd (mem_univ _) hk⟩
  disjoint_closure := D.disjoint_closure

end Closed

section Comparison

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o)
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] [CompactSpace N] [T2Space N] {o' : Manifold.Orientation (𝓡∂ 3) N}
  {γ : Sutured.SuturedManifold o'} {E : Sutured.BalancedDiagram γ} [Nonempty E.Surface]
  (T : Sutured.SurfaceFloerData (range ∘ E.lower) (range ∘ E.upper))

/-- Properties of a generic path, for a diagram of a closed manifold and for one of a sutured
manifold, are the same notion for the data on the two surfaces, when the property depends on the
path on `[0, 1]` only. -/
theorem holdsForGenericPath_iff (P : D.StructurePath → Prop)
    {Q : EndomorphismPath 𝓘(ℝ, Fin E.size → ℂ) E.SymProduct → Prop}
    (hQ : ∀ J J', EqOn J J' (Icc 0 1) → Q J → Q J') :
    (D.HoldsForGenericPath P ↔ HoldsGenerically (surfaceData D) P) ∧
      (T.HoldsForGenericPath (fun J => Q J.1) ↔ HoldsGenerically T Q) := by
  refine ⟨Iff.rfl, exists_congr fun U => and_congr_right fun _ => and_congr_right fun _ =>
    exists_congr fun G => and_congr_right fun _ => and_congr_right fun _ =>
      forall₂_congr fun J _ => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨p, hp, hQp⟩
    exact hQ _ _ hp hQp
  · obtain ⟨p, hp, -⟩ := T.existsUnique_path_eqOn ⟨J.2.1, fun s hs => (J.2.2 s hs).1⟩
    exact ⟨p, hp, hQ _ _ hp.symm h⟩

/-- The systems of orientations of a diagram of a closed manifold and those of a diagram of a
sutured manifold are the systems for all nearly symmetric paths of the data on the two surfaces:
for the second, every system for the paths that are continued by their end values is the
restriction of one for all. -/
theorem exists_orientations : D.Orientations = System (surfaceData D) ∧
    (∀ O : System T, ∃ O' : T.Orientations, O'.sign = O.sign) ∧
      ∀ O' : T.Orientations, ∃ O : System T, ∀ ⦃x y⦄ (φ) (J) (r) (b), J ∈ T.paths →
        O.sign (x := x) (y := y) φ J r b = O'.sign φ J r b := by
  refine ⟨rfl, fun O => ⟨FarFloer.Signs.restrictPaths O fun J hJ => hJ.1.1, rfl⟩, fun O' =>
    ⟨extend O' fun J hJ => mem_paths_continued T hJ, fun x y φ J r b hJ => ?_⟩⟩
  exact congrArg (fun J => O'.sign φ J r b) (funext fun s => (hJ.2 s).symm)

end Comparison

end SharedLemmasB.ContinuedPaths
