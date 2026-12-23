/-
Smooth forms on compactified configurations of a three-manifold.
-/
import Canon.Lemmas.Manifold.CompactConfigurations.Main
import Canon.Lemmas.QuantisationTheory.BVBFV.AxelrodSinger.Blowup
import Canon.Lemmas.QuantisationTheory.BVBFV.AxelrodSinger.Coordinates

/-!
# Smooth forms on the compactified configurations of a three-manifold

The configurations of distinct points of a closed three-manifold are compactified in two ways: as
the closure of the configurations with their normalised clusters in a Euclidean space, and with the
coordinates by positions, screens and scales near the strata of Axelrod and Singer.  The same forms
are smooth on both, namely the restrictions of the smooth forms on the manifold with corners that is
glued from these coordinates.

## Main results

* `QuantisationTheory.BVBFV.isSmoothOnCompactification_iff_extendsToCompactification`
* `QuantisationTheory.BVBFV.isSmoothOnCompactification_iff_exists_isSmoothForm`
-/

open Function Set Filter
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV _root_.BVBFV _root_.Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {m d D : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {ε : N → EuclideanSpace ℝ (Fin D)}
  {κ : (Fin m → N) → PowerVector 3 m [⋀^Fin d]→L[ℝ] ℝ}

omit [IsManifold (𝓡 3) ∞ N] in
/-- The derivative of a map to a manifold is that in the chart at the value. -/
theorem mfderiv_apply_eq_fderiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → N}
    {a : V} (hf : MDifferentiableAt 𝓘(ℝ, V) (𝓡 3) f a) {p : N} (hp : f a = p) (v : V) :
    (mfderiv 𝓘(ℝ, V) (𝓡 3) f a v : EuclideanSpace ℝ (Fin 3)) =
      fderiv ℝ (fun q => extChartAt (𝓡 3) p (f q)) a v := by
  subst hp
  have h : writtenInExtChartAt 𝓘(ℝ, V) (𝓡 3) a f = fun q => extChartAt (𝓡 3) (f a) (f q) := by
    rw [writtenInExtChartAt, extChartAt_model_space_eq_id]
    rfl
  rw [hf.mfderiv, h, ModelWithCorners.range_eq_univ, fderivWithin_univ,
    extChartAt_model_space_eq_id]
  rfl

variable [T2Space N]

/-- **Smooth forms extend near the strata.** A form on configurations that is pulled back from a
smooth form on the space of the blown-up configurations extends smoothly to vanishing scales. -/
theorem extendsToCompactification_of_blowupPullback
    (h₁ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε)
    (h₂ : Injective ε) (h₃ : ∀ y, Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y))
    {Θ : BlowupSpace D m → BlowupSpace D m [⋀^Fin d]→L[ℝ] ℝ} (hΘ : ContDiff ℝ ∞ Θ)
    (hκ : ∀ y, Injective y → ∀ w, κ y w = blowupPullback ε Θ y w) :
    ExtendsToCompactification fun (y : Fin m → N)
      (w : Fin d → (i : Fin m) → TangentSpace (𝓡 3) (y i)) => κ y w := by
  refine ⟨fun y _ => ⟨(κ y).toAlternatingMap, fun _ => rfl⟩, fun 𝒮 x u h c hx hc => ?_⟩
  obtain ⟨χ, z, hz, hχ, -⟩ := h.exists_mem_domain_piece hc hx
  obtain ⟨B, V, hV, hzV, hB, hBv⟩ := exists_blowup_placement h₁ h₂ h₃ h hc
    (fun i => by rw [extChartAt_source]; exact hx i) χ.contDiff_toFun χ.isCoordinates hχ
  refine h.exists_contDiffOn_of_alternating (F := fun (y : Fin m → N)
    (w : Fin d → (i : Fin m) → TangentSpace (𝓡 3) (y i)) => κ y w) hc χ hz
    (fun i j hij => by rw [hij, hc i j hij]) hχ
    (A := fun z => (Θ (B z)).compContinuousLinearMap (fderiv ℝ B z))
    (hV.inter ((h.piece hc χ).isOpen_domain)) ⟨hzV, hz⟩ ?_ fun z' hz' hpos w => ?_
  · exact (contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
      ((hΘ.comp_contDiffOn hB).prodMk (hB.fderiv_of_isOpen hV le_rfl))).mono fun _ h => h.1.1
  · set P := h.piece hc χ
    have hinj : Injective (P.points z') :=
      (ConfigurationPiece.injective_points_iff hz'.2 fun k => (hpos k).le).2 hpos
    let G : EuclideanSpace ℝ (Fin (3 * m)) → Fin m → EuclideanSpace ℝ (Fin D) := fun z i =>
      ε (P.points z i)
    have hG : HasFDerivAt G (ContinuousLinearMap.pi fun i =>
        (show EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin D) from
          mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε (P.points z' i)).comp
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (3 * m))) (𝓡 3) (P.points · i) z')) z' := by
      refine hasFDerivAt_pi.2 fun i => ?_
      exact hasMFDerivAt_iff_hasFDerivAt.1 (HasMFDerivAt.comp z'
        (h₁.mdifferentiableAt (by simp)).hasMFDerivAt
        ((ConfigurationPiece.contMDiffAt_points (hz'.2.2.1 i)).mdifferentiableAt
          (by simp)).hasMFDerivAt)
    have hBG : B =ᶠ[𝓝 z'] blowupMap ∘ G := by
      filter_upwards [hV.mem_nhds hz'.1, eventually_all.2 fun l : Fin (3 * m) =>
        ((EuclideanSpace.proj (𝕜 := ℝ) l).continuous.tendsto z').eventually
          (lt_mem_nhds (hpos l))] with z'' h1 h2
      exact hBv z'' h1 fun S => (h2 (χ.face S)).trans_eq (χ.scale_toFun z'' S).symm
    rw [hBG.eq_of_nhds, (((contDiffAt_blowupMap (h₂.comp hinj)).differentiableAt
      (by simp)).hasFDerivAt.comp z' hG |>.congr_of_eventuallyEq hBG).fderiv]
    exact (hκ _ hinj _).symm

variable [CompactSpace N]

/-- **Forms that extend near the strata are smooth** on the space of the blown-up configurations. -/
theorem isSmoothOnCompactification_of_extendsToCompactification
    (hκ : ExtendsToCompactification fun (y : Fin m → N)
      (w : Fin d → (i : Fin m) → TangentSpace (𝓡 3) (y i)) => κ y w) :
    IsSmoothOnCompactification κ := by
  intro D ε h₁ h₂ h₃
  refine exists_blowupPullback_of_local (γ := fun y w => κ y w) fun z₀ hz₀ => ?_
  obtain ⟨𝒮, x, u, h, O, Q, hO, hzO, hQ, hQz, hQy⟩ := exists_coordinates_blowup h₁ h₂ h₃ hz₀
  have hx : ∀ i, x i ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) (x i)).source := fun i =>
    mem_chart_source _ _
  obtain ⟨V, hV, hVκ⟩ := hκ.2 𝒮 x u h x hx fun _ _ e => e
  obtain ⟨χ, ζ, hζ, hχ, -⟩ := h.exists_mem_domain_piece (c := x) (fun _ _ e => e) hx
  obtain ⟨A, U, hU, hζU, hA, hAκ⟩ := h.exists_alternating (fun _ _ e => e) χ hζ hχ hκ.1 hV hVκ
  set P := h.piece (c := x) (fun _ _ e => e) χ
  -- the coordinates of the piece as functions of the blown-up configuration
  let Z : BlowupSpace D m → EuclideanSpace ℝ (Fin (3 * m)) := χ.invFun ∘ Q
  have hZ : ContDiffOn ℝ ∞ Z O := χ.contDiff_invFun.comp_contDiffOn hQ
  have hZz : Z z₀ = ζ := (congrArg χ.invFun (hQz.trans hχ.symm)).trans (χ.left_inv ζ)
  have hO' : IsOpen (O ∩ Z ⁻¹' (U ∩ P.domain)) :=
    hZ.continuousOn.isOpen_inter_preimage hO (hU.inter P.isOpen_domain)
  have hpts : ∀ y : Fin m → N, Injective y → blowupMap (ε ∘ y) ∈ O →
      P.points (Z (blowupMap (ε ∘ y))) = y := fun y hy hyO => funext fun i => by
    obtain ⟨h1, h2, -⟩ := hQy y hy hyO
    refine (congrArg (fun q : StratumParameters 𝒮 => (extChartAt (𝓡 3) (x i)).symm (placement q i))
      (χ.right_inv _ h1)).trans ?_
    rw [(h2 i).2, (extChartAt (𝓡 3) (x i)).left_inv (h2 i).1]
  refine ⟨_, hO'.mem_nhds ⟨hzO, by rw [mem_preimage, hZz]; exact ⟨hζU, hζ⟩⟩,
    fun z => (A (Z z)).compContinuousLinearMap (fderiv ℝ Z z), ?_, fun y hy hyO w => ?_⟩
  · exact contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
      ((hA.comp (hZ.mono inter_subset_left) fun z hz => hz.2.1).prodMk
        ((hZ.fderiv_of_isOpen hO le_rfl).mono inter_subset_left))
  · obtain ⟨h1, h2, h3⟩ := hQy y hy hyO.1
    have hpos : ∀ l, 0 < Z (blowupMap (ε ∘ y)) l := fun l => by
      by_cases hl : l ∈ range χ.face
      · obtain ⟨S, rfl⟩ := hl
        exact (h3 S).trans_eq ((congrArg (fun q : StratumParameters 𝒮 => q.2.2 S)
          (χ.right_inv _ h1)).symm.trans (χ.scale_toFun _ S))
      · exact hyO.2.2.1 l hl
    show κ y w = A (Z (blowupMap (ε ∘ y))) fun j => fderiv ℝ Z (blowupMap (ε ∘ y))
      (blowupTangent ε y (w j))
    rw [hAκ _ hyO.2.1 hpos]
    refine congrArg₂ (fun (y : Fin m → N) (w : Fin d → PowerVector 3 m) => κ y w)
      (hpts y hy hyO.1).symm (funext₂ fun j i => ?_)
    have hP : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (3 * m))) (𝓡 3) (P.points · i)
        (Z (blowupMap (ε ∘ y))) :=
      (ConfigurationPiece.contMDiffAt_points (hyO.2.2.2.1 i)).mdifferentiableAt (by simp)
    refine Eq.trans ?_ (mfderiv_apply_eq_fderiv hP (congrFun (hpts y hy hyO.1) i) _).symm
    set v₀ : PowerVector 3 m := fun i => extChartAt (𝓡 3) (y i) (y i)
    have hv₀ : (fun i => chartImmersion ε (y i) (v₀ i)) = ε ∘ y := funext fun i => by
      simp [chartImmersion, v₀]
    have hG : HasFDerivAt (fun v : PowerVector 3 m =>
        blowupMap fun i => chartImmersion ε (y i) (v i)) (blowupTangent ε y) v₀ := by
      refine HasFDerivAt.comp (g := blowupMap) v₀ ?_ (hasFDerivAt_chartImmersion h₁ y)
      rw [hv₀]
      exact ((contDiffAt_blowupMap (h₂.injective.comp hy)).differentiableAt (by simp)).hasFDerivAt
    have hE : DifferentiableAt ℝ (fun q => extChartAt (𝓡 3) (y i) (P.points q i))
        (Z (blowupMap (ε ∘ y))) :=
      (ConfigurationPiece.contDiffAt_extChartAt_points (hyO.2.2.2.1 i) (by
        rw [congrFun (hpts y hy hyO.1) i]
        exact mem_chart_source _ _)).differentiableAt (by simp)
    have hZd : DifferentiableAt ℝ Z (blowupMap (ε ∘ y)) :=
      (hZ.contDiffAt (hO.mem_nhds hyO.1)).differentiableAt (by simp)
    rw [← hv₀] at hE hZd ⊢
    have hcomp := hE.hasFDerivAt.comp v₀ (hZd.hasFDerivAt.comp v₀ hG)
    have hev : (fun v : PowerVector 3 m => v i) =ᶠ[𝓝 v₀] (fun q => extChartAt (𝓡 3) (y i)
        (P.points q i)) ∘ Z ∘ fun v => blowupMap fun i => chartImmersion ε (y i) (v i) := by
      have hd : v₀ ∈ distinctCoordinates (n := 3) y := ⟨fun i => mem_extChartAt_target _, by
        simpa [v₀] using hy⟩
      filter_upwards [(isOpen_distinctCoordinates y).mem_nhds hd, hG.continuousAt.preimage_mem_nhds
        (hO.mem_nhds (by rw [hv₀]; exact hyO.1))] with v hv hvO
      exact ((congrArg (extChartAt (𝓡 3) (y i)) (congrFun (hpts _ hv.2 hvO) i)).trans
        ((extChartAt (𝓡 3) (y i)).right_inv (hv.1 i))).symm
    exact (congrArg (fun L : PowerVector 3 m →L[ℝ] EuclideanSpace ℝ (Fin 3) => L (w j))
      ((hasFDerivAt_apply i v₀).unique (hcomp.congr_of_eventuallyEq hev)))

/-- **The two compactifications have the same smooth forms**: a form on the configurations of
distinct points of a closed three-manifold is smooth on the closure of the blown-up configurations
exactly when it extends smoothly near the strata of the compactification of Axelrod and Singer. -/
theorem isSmoothOnCompactification_iff_extendsToCompactification :
    IsSmoothOnCompactification κ ↔ ExtendsToCompactification fun (y : Fin m → N)
      (w : Fin d → (i : Fin m) → TangentSpace (𝓡 3) (y i)) => κ y w := by
  refine ⟨fun hκ => ?_, isSmoothOnCompactification_of_extendsToCompactification⟩
  obtain ⟨D, ε, h₁, h₂, h₃⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 3) (M := N)
  obtain ⟨Θ, hΘ, hκΘ⟩ := hκ D ε h₁ h₂.isEmbedding h₃
  exact extendsToCompactification_of_blowupPullback h₁ h₂.injective h₃ hΘ hκΘ

/-- **The smooth forms on the compactified configurations** of a closed three-manifold are the
restrictions of the smooth forms on the compactified space of configurations, a manifold with
corners. -/
theorem isSmoothOnCompactification_iff_exists_isSmoothForm :
    IsSmoothOnCompactification κ ↔ ∃ θ : (c : CompactConfigurations m N) →
        TangentSpace (configurationModel m) c [⋀^Fin d]→L[ℝ] ℝ,
      IsSmoothForm (configurationModel m) θ ∧
        ∀ c, Injective (CompactConfigurations.points c) → ∀ v,
          θ c v = κ (CompactConfigurations.points c) fun j i =>
            (mfderiv (configurationModel m) (𝓡 3) (fun c => CompactConfigurations.points c i) c
              (v j) : EuclideanSpace ℝ (Fin 3)) :=
  isSmoothOnCompactification_iff_extendsToCompactification.trans
    extendsToCompactification_iff_exists_isSmoothForm_fin

end QuantisationTheory.BVBFV

end
