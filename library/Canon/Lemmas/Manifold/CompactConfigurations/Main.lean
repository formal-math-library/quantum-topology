/-
Forms that extend to the compactification are restrictions of forms on the compactified space.
-/
import Canon.Lemmas.Manifold.CompactConfigurations.CompactSpace
import Canon.Lemmas.Manifold.CompactConfigurations.Forms
import Canon.Lemmas.Manifold.DifferentialForm.ChartPullback
import Canon.Lemmas.Manifold.DifferentialForm.DenseExtension

/-!
# Forms that extend to the compactification

The forms on the configurations of distinct points that extend smoothly in the coordinates near the
strata are the restrictions of the smooth forms on the compactified space of configurations.

## Main results

* `Manifold.extendsToCompactification_iff_exists_isSmoothForm`
-/

open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

universe u

/-- The coordinates of the points of a piece of a glued manifold are smooth. -/
theorem GluingPieces.contMDiffAt_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] [T2Space H] {I : ModelWithCorners ℝ E H} {U : Type*}
    {P : GluingPieces.{u} H U} {i : P.Index} [Nonempty (P.dom i)] (w : P.dom i) :
    ContMDiffAt I 𝓘(ℝ, E) ∞ (fun x => I (P.chart I i x)) (P.incl I i w) := by
  refine I.contMDiff.contMDiffAt.comp _ ((contMDiffOn_of_mem_maximalAtlas
    (chart_mem_maximalAtlas (I := I) i)).contMDiffAt ((P.chart I i).open_source.mem_nhds ?_))
  rw [chart_source]
  exact mem_range_self w

/-- Maps that agree near a point have the same derivative there. -/
theorem mfderiv_apply_eq_of_eventuallyEq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace H' Y] {f g : X → Y} {x : X} (h : f =ᶠ[𝓝 x] g) (v : E) :
    (mfderiv I J f x v : E') = mfderiv I J g x v :=
  DFunLike.congr_fun h.mfderiv_eq v

variable {m k : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {F : (x : Fin m → M) → (Fin k → (i : Fin m) → TangentSpace (𝓡 3) (x i)) → ℝ}

namespace CompactConfigurations

section Coordinates

variable (P : ConfigurationPiece m M) (w : (configurationPieces m M).dom P)

theorem eventually_mem_range_ofPiece : ∀ᶠ c in 𝓝 (ofPiece P w), c ∈ range (ofPiece P) :=
  (GluingPieces.isOpenMap_incl (P := configurationPieces m M) P).isOpen_range.mem_nhds
    (mem_range_self w)

variable [Nonempty ((configurationPieces m M).dom P)]

/-- The coordinates of the points of a piece. -/
def coordinates (c : CompactConfigurations m M) : EuclideanSpace ℝ (Fin (3 * m)) :=
  configurationModel m ((configurationPieces m M).chart (configurationModel m) P c)

theorem coordinates_ofPiece : coordinates P (ofPiece P w) = w.1.1 :=
  congrArg (configurationModel m) (GluingPieces.chart_incl (P := configurationPieces m M) P w)

theorem contMDiffAt_coordinates : ContMDiffAt (configurationModel m)
    𝓘(ℝ, EuclideanSpace ℝ (Fin (3 * m))) ∞ (coordinates P) (ofPiece P w) :=
  GluingPieces.contMDiffAt_chart (P := configurationPieces m M) w

/-- The point with given coordinates in a piece, if they belong to it. -/
def atCoordinates (x : EuclideanQuadrant (3 * m)) : CompactConfigurations m M :=
  ((configurationPieces m M).chart (configurationModel m) P).symm x

theorem atCoordinates_coe : atCoordinates P w = ofPiece P w :=
  GluingPieces.chart_symm (P := configurationPieces m M) P w

theorem contMDiffAt_atCoordinates :
    ContMDiffAt (configurationModel m) (configurationModel m) ∞ (atCoordinates P) w :=
  GluingPieces.contMDiffAt_chart_symm (P := configurationPieces m M) w.2

/-- The derivatives of the points of a configuration with given coordinates. -/
theorem mfderiv_points_atCoordinates (i : Fin m) (v : EuclideanSpace ℝ (Fin (3 * m))) :
    (mfderiv (configurationModel m) (𝓡 3) (fun c => points c i) (atCoordinates P w)
        (mfderiv (configurationModel m) (configurationModel m) (atCoordinates P) w v) :
          EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (3 * m))) (𝓡 3) (P.points · i) w.1.1 v := by
  have h1 : (fun c => points c i) ∘ atCoordinates P =ᶠ[𝓝 w.1]
      (P.points · i) ∘ configurationModel m := by
    filter_upwards [((configurationPieces m M).dom P).isOpen.mem_nhds w.2] with y hy
    exact congrFun (congrArg points (atCoordinates_coe P ⟨y, hy⟩)) i
  have h2 := (((ConfigurationPiece.contMDiffAt_points (w.2.2.1 i)).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp w.1 (configurationModel m).hasMFDerivAt).mfderiv
  exact Eq.trans (α := EuclideanSpace ℝ (Fin 3)) (mfderiv_comp_apply w.1
    ((contMDiff_points i).mdifferentiableAt (by simp))
      ((contMDiffAt_atCoordinates P w).mdifferentiableAt (by simp)) v).symm
        (Eq.trans (α := EuclideanSpace ℝ (Fin 3)) (mfderiv_apply_eq_of_eventuallyEq h1 v)
          (DFunLike.congr_fun h2 v))

/-- The derivatives of the points of a configuration, in coordinates. -/
theorem mfderiv_points_ofPiece (i : Fin m) (v : TangentSpace (configurationModel m) (ofPiece P w)) :
    (mfderiv (configurationModel m) (𝓡 3) (fun c => points c i) (ofPiece P w) v :
        EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (3 * m))) (𝓡 3) (P.points · i) w.1.1
        (mfderiv (configurationModel m) 𝓘(ℝ, EuclideanSpace ℝ (Fin (3 * m))) (coordinates P)
          (ofPiece P w) v) := by
  have h1 : (fun c => points c i) =ᶠ[𝓝 (ofPiece P w)] (P.points · i) ∘ coordinates P := by
    filter_upwards [eventually_mem_range_ofPiece P w] with c ⟨w', hw'⟩
    rw [← hw', Function.comp_apply, coordinates_ofPiece]
    rfl
  exact Eq.trans (α := EuclideanSpace ℝ (Fin 3))
    (mfderiv_apply_eq_of_eventuallyEq (E := EuclideanSpace ℝ (Fin (3 * m))) h1 v)
      (mfderiv_comp_apply_of_eq _ ((ConfigurationPiece.contMDiffAt_points
        (w.2.2.1 i)).mdifferentiableAt (by simp))
          ((contMDiffAt_coordinates P w).mdifferentiableAt (by simp)) (coordinates_ofPiece P w) v)

end Coordinates

/-- A form that extends to the compactification is near every point of the compactified space the
restriction of a smooth form. -/
theorem exists_isSmoothFormOn (hF : ExtendsToCompactification F) (c : CompactConfigurations m M) :
    ∃ (U : Set (CompactConfigurations m M))
      (θ : (c : CompactConfigurations m M) →
        TangentSpace (configurationModel m) c [⋀^Fin k]→L[ℝ] ℝ),
      IsOpen U ∧ c ∈ U ∧ IsSmoothFormOn (configurationModel m) U θ ∧
        ∀ y ∈ U, Function.Injective (points y) → ∀ v, θ y v = F (points y) fun j i =>
          mfderiv (configurationModel m) (𝓡 3) (fun c => points c i) y (v j) := by
  obtain ⟨𝒮, u, h, χ, w, hχ, hw⟩ := exists_incl_eq c
  obtain ⟨N, hN, hext⟩ := hF.2 𝒮 (points c) u h (points c) (fun i => mem_chart_source _ _)
    fun i j e => e
  obtain ⟨A, U, hU, hwU, hA, hAF⟩ := h.exists_alternating (fun i j e => e) χ w.2 hχ hF.1 hN hext
  let P : ConfigurationPiece m M := h.piece (c := points c) (fun i j e => e) χ
  have : Nonempty ((configurationPieces m M).dom P) := ⟨w⟩
  have hO : IsOpen (ofPiece P '' {w | w.1.1 ∈ U}) :=
    GluingPieces.isOpenMap_incl (P := configurationPieces m M) P _
      (hU.preimage (continuous_subtype_val.comp continuous_subtype_val))
  refine ⟨ofPiece P '' {w | w.1.1 ∈ U}, pullback (configurationModel m)
    𝓘(ℝ, EuclideanSpace ℝ (Fin (3 * m))) (coordinates P) A, hO, ⟨w, hwU, hw⟩,
    isSmoothFormOn_pullback_of_contDiffOn hO ?_ ?_ hA, ?_⟩
  · rintro _ ⟨w', -, rfl⟩
    exact contMDiffAt_coordinates P w'
  · rintro _ ⟨w', hw', rfl⟩
    exact mem_of_eq_of_mem (coordinates_ofPiece P w') hw'
  · rintro _ ⟨w', hw', rfl⟩ hinj v
    let v' : Fin k → EuclideanSpace ℝ (Fin (3 * m)) := fun j => mfderiv (configurationModel m)
      𝓘(ℝ, EuclideanSpace ℝ (Fin (3 * m))) (coordinates P) (ofPiece P w') (v j)
    refine (congrArg (A · v') (coordinates_ofPiece P w')).trans ((hAF w'.1.1 hw'
      ((ConfigurationPiece.injective_points_iff w'.2 w'.1.2).1 hinj) v').trans ?_)
    exact congrArg (F (points (ofPiece P w'))) (funext₂ fun j i =>
      (mfderiv_points_ofPiece P w' i (v j)).symm)

/-- Over a configuration of distinct points every motion of the points is one of a point of the
compactified space. -/
theorem exists_lift {x : Fin m → M} (hx : Function.Injective x) :
    ∃ (c : CompactConfigurations m M)
      (L : (Fin m → EuclideanSpace ℝ (Fin 3)) →L[ℝ] TangentSpace (configurationModel m) c),
      points c = x ∧ ∀ w i,
        mfderiv (configurationModel m) (𝓡 3) (fun c => points c i) c (L w) = w i := by
  obtain ⟨σ, hσ⟩ := exists_section hx
  set y : Fin m → EuclideanSpace ℝ (Fin 3) := fun i => extChartAt (𝓡 3) (x i) (x i)
  refine ⟨σ y, mfderiv 𝓘(ℝ, Fin m → EuclideanSpace ℝ (Fin 3)) (configurationModel m) σ y,
    hσ.self_of_nhds.2.trans (funext fun i => extChartAt_to_inv (x i)), fun w i => ?_⟩
  have h1 : (fun c => points c i) ∘ σ =ᶠ[𝓝 y]
      (extChartAt (𝓡 3) (x i)).symm ∘ fun y => y i := hσ.mono fun y hy => congrFun hy.2 i
  have h2 := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 3)
    (mem_chart_source (EuclideanSpace ℝ (Fin 3)) (x i))
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h2
  have h3 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (extChartAt (𝓡 3) (x i)).symm
      (y i) := ((contMDiffOn_extChartAt_symm (n := ∞) (x i)).contMDiffAt
        ((isOpen_extChartAt_target _).mem_nhds
          (mem_extChartAt_target _))).mdifferentiableAt (by simp)
  have h4 : HasMFDerivAt 𝓘(ℝ, Fin m → EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun y => y i) y (ContinuousLinearMap.proj i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => EuclideanSpace ℝ (Fin 3))
      i).hasFDerivAt.hasMFDerivAt
  have h5 := (h3.hasMFDerivAt.comp y h4).mfderiv
  rw [← h1.mfderiv_eq, mfderiv_comp y ((contMDiff_points i).mdifferentiableAt (by simp))
    (hσ.self_of_nhds.1.mdifferentiableAt (by simp)), h2] at h5
  exact (DFunLike.congr_fun h5 w).trans
    (tangentCoordChange_self (I := 𝓡 3) (mem_extChartAt_source (x i)))

/-- A smooth form on the compactified space in the coordinates of a piece. -/
theorem exists_contDiffOn_domain
    {θ : (c : CompactConfigurations m M) → TangentSpace (configurationModel m) c [⋀^Fin k]→L[ℝ] ℝ}
    (hθ : IsSmoothForm (configurationModel m) θ)
    (hF : ∀ c, Function.Injective (points c) → ∀ v, θ c v = F (points c) fun j i =>
      mfderiv (configurationModel m) (𝓡 3) (fun c => points c i) c (v j))
    (P : ConfigurationPiece m M) [Nonempty ((configurationPieces m M).dom P)] :
    ∃ A : EuclideanSpace ℝ (Fin (3 * m)) → EuclideanSpace ℝ (Fin (3 * m)) [⋀^Fin k]→L[ℝ] ℝ,
      ContDiffOn ℝ ∞ A (P.domain ∩ {z | ∀ l, 0 ≤ z l}) ∧
        ∀ z ∈ P.domain, (∀ l, 0 < z l) → ∀ w, A z w = formAlong F P.points z w := by
  let A : EuclideanQuadrant (3 * m) → EuclideanSpace ℝ (Fin (3 * m)) [⋀^Fin k]→L[ℝ] ℝ :=
    pullback (configurationModel m) (configurationModel m) (atCoordinates P) θ
  have h1 : IsSmoothFormOn (configurationModel m) ↑((configurationPieces m M).dom P) A :=
    (hθ.isSmoothFormOn univ).pullback ((configurationPieces m M).dom P).isOpen
      (fun x hx => contMDiffAt_atCoordinates P ⟨x, hx⟩) (mapsTo_univ _ _)
  refine ⟨fun z => A ((configurationModel m).symm z), fun z hz => ?_, fun z hz hpos w => ?_⟩
  · have h2 := h1 ⟨z, hz.2⟩ hz.1
    rw [formInChart_modelSpace] at h2
    exact h2.mono fun y hy => ⟨⟨y, hy.2⟩, rfl⟩
  · let z' : (configurationPieces m M).dom P := ⟨⟨z, fun k => (hpos k).le⟩, hz⟩
    have hp : points (atCoordinates P z'.1) = P.points z := congrArg points (atCoordinates_coe P z')
    let F' : (Fin m → M) → (Fin k → Fin m → EuclideanSpace ℝ (Fin 3)) → ℝ := F
    exact (congrArg (A · w) ((configurationModel m).left_inv z'.1)).trans ((hF _ (hp ▸
      (ConfigurationPiece.injective_points_iff hz z'.1.2).2 hpos) _).trans (congrArg₂ F' hp
        (funext₂ fun j i => mfderiv_points_atCoordinates P z' i (w j))))

end CompactConfigurations

open CompactConfigurations

/-- The arguments of a form that extends to the compactification may be indexed anew. -/
theorem ExtendsToCompactification.reindex {ι κ : Type*} [Finite ι] [Finite κ] (e : ι ≃ κ)
    {F : (x : Fin m → M) → (ι → (i : Fin m) → TangentSpace (𝓡 3) (x i)) → ℝ}
    (hF : ExtendsToCompactification F) :
    ExtendsToCompactification fun (x : Fin m → M)
      (w : κ → (i : Fin m) → TangentSpace (𝓡 3) (x i)) => F x fun j => w (e j) := by
  refine ⟨fun x hx => ?_, fun 𝒮 x u h c hx hc => ?_⟩
  · obtain ⟨η, hη⟩ := hF.1 x hx
    exact ⟨η.domDomCongr e, fun w => hη _⟩
  · obtain ⟨N, hN, hext⟩ := hF.2 𝒮 x u h c hx hc
    exact ⟨N, hN, fun a => hext fun j => a (e j)⟩

/-- For forms with arguments indexed by numbers. -/
theorem extendsToCompactification_iff_exists_isSmoothForm_fin : ExtendsToCompactification F ↔
    ∃ θ : (c : CompactConfigurations m M) → TangentSpace (configurationModel m) c [⋀^Fin k]→L[ℝ] ℝ,
      IsSmoothForm (configurationModel m) θ ∧ ∀ c, Function.Injective (points c) → ∀ v,
        θ c v = F (points c) fun j i =>
          mfderiv (configurationModel m) (𝓡 3) (fun c => points c i) c (v j) := by
  constructor
  · intro hF
    choose U θ hU hc hθ hF' using exists_isSmoothFormOn hF
    obtain ⟨η, hη, h⟩ := exists_isSmoothForm_of_local dense_injective (η := fun c => θ c c) fun c =>
      ⟨U c, θ c, hU c, hc c, hθ c, fun y hy => ContinuousAlternatingMap.ext fun v =>
        (hF' c y hy.1 hy.2 v).trans (hF' y y (hc y) hy.2 v).symm⟩
    exact ⟨η, hη, fun c hinj v => (DFunLike.congr_fun (h c hinj) v).trans (hF' c c (hc c) hinj v)⟩
  · rintro ⟨θ, hθ, hF⟩
    refine ⟨fun x hx => ?_, fun 𝒮 x u h c hx hc => ?_⟩
    · obtain ⟨c, L, rfl, hL⟩ := exists_lift hx
      refine ⟨(θ c).toAlternatingMap.compLinearMap L.toLinearMap, fun w => ?_⟩
      refine Eq.trans ?_ (hF c hx fun j => L (w j)).symm
      exact congrArg (F (points c)) (funext₂ fun j i => (hL (w j) i).symm)
    · obtain ⟨χ, z, hz, hχ, -⟩ := h.exists_mem_domain_piece hc hx
      have h0 : ∀ l, 0 ≤ z l := fun l => by
        by_cases hl : l ∈ range χ.face
        · obtain ⟨S, rfl⟩ := hl
          rw [← χ.scale_toFun, hχ]
          exact le_rfl
        · exact (hz.1 l hl).le
      have : Nonempty ((configurationPieces m M).dom (h.piece hc χ)) := ⟨⟨⟨z, h0⟩, hz⟩⟩
      obtain ⟨A, hA, hAF⟩ := exists_contDiffOn_domain hθ hF (h.piece hc χ)
      exact h.exists_contDiffOn_of_alternating hc χ hz (fun i j e => by rw [hc i j e, e]) hχ
        (h.piece hc χ).isOpen_domain hz hA hAF

/-- **The forms that extend to the compactification** are the forms on the configurations of
distinct points that are restrictions of smooth forms on the compactified space of configurations
`M[V]`. -/
theorem extendsToCompactification_iff_exists_isSmoothForm {ι : Type*} [Finite ι] (e : ι ≃ Fin k)
    {F : (x : Fin m → M) → (ι → (i : Fin m) → TangentSpace (𝓡 3) (x i)) → ℝ} :
    ExtendsToCompactification F ↔
      ∃ θ : (c : CompactConfigurations m M) →
          TangentSpace (configurationModel m) c [⋀^Fin k]→L[ℝ] ℝ,
        IsSmoothForm (configurationModel m) θ ∧ ∀ c, Function.Injective (points c) → ∀ v,
          θ c v = F (points c) fun j i =>
            mfderiv (configurationModel m) (𝓡 3) (fun c => points c i) c (v (e j)) :=
  ⟨fun h => extendsToCompactification_iff_exists_isSmoothForm_fin.1 (h.reindex e), fun h => by
    have h1 := (extendsToCompactification_iff_exists_isSmoothForm_fin
      (F := fun x w => F x fun j => w (e j)).2 h).reindex e.symm
    simpa using h1⟩

end Manifold

end
