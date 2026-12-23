/-
The factors of a graph which are not propagators, at a seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.BaseReadings
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.GraphFamily
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.SeamFamilies

/-!
# Fixed forms at a seam

A smooth form at a point which does not see the width, and a smooth form at a boundary point, are
continuous in the coordinates at a seam near every stratum, so they have seam families of base
parts, and so have multiples of forms with seam families.  Hence a graph has seam families as soon
as its propagator and its representatives have them.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.hasSeamFamily_fixedPoint`, `hasSeamFamily_boundary`
* `QuantisationTheory.BVBFV.ClusterLimit.SeamCentring.HasSeamFamily.smul`
* `QuantisationTheory.BVBFV.ClusterLimit.hasSeamFamily_graphSeamFactors`
-/

open Set Filter Function BVBFV
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

/-- A map which on a compact set is continuous after a continuous map is continuous on the
image. -/
theorem continuousOn_image_of_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [TopologicalSpace Z] {s : Set X} (hs : IsCompact s) {f : X → Y}
    (hf : ContinuousOn f s) {g : Y → Z} (h : ContinuousOn (g ∘ f) s) :
    ContinuousOn g (f '' s) := by
  refine continuousOn_iff_isClosed.2 fun C hC => ?_
  obtain ⟨A, hA, heq⟩ := continuousOn_iff_isClosed.1 h C hC
  refine ⟨f '' (A ∩ s),
    ((hs.inter_left hA).image_of_continuousOn (hf.mono inter_subset_right)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, x, hx, rfl⟩
    exact ⟨mem_image_of_mem _ (heq ▸ ⟨hy, hx⟩), mem_image_of_mem _ hx⟩
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    rw [← heq] at hx
    exact ⟨hx.1, hy⟩

variable {n k m N : ℕ} {P : PolarisedManifold (n + 1)} {seam W : Set P.M} {t : P.M → ℝ}
  {c : Fin k → P.M} {e : Fin m → P.N} {s : Set (ConfigurationVector (n + 1) k m)}
  (K : SeamCentring P seam W t c e s) (es : P.M → Coord N) (ν : Coord N)

/-- **A smooth form at a point which does not see the width has seam families.** -/
theorem hasSeamFamily_fixedPoint (hW : IsSeamHeight P seam W t) (hs : IsCompact s)
    (p : Fin k ⊕ Fin m) {q : ℕ}
    {f : (x : P.M) → TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hf : Manifold.IsSmoothForm (𝓡∂ (n + 2)) f) (ends : Fin k × Fin k) :
    K.HasSeamFamily es ν (SeamFactor.point p q fun _ => f) ends := by
  refine ⟨fun h w => (K.factorForm h w (SeamFactor.point p q fun _ => f)).compContinuousLinearMap
      (ContinuousLinearMap.fst ℝ (ConfigurationVector (n + 1) k m) ℝ),
    Eventually.of_forall fun _ _ _ _ => rfl, fun z hz _ =>
      K.hasFlatParts_of_continuousOn hW hs hz univ_mem one_pos ?_⟩
  have hmem : MapsTo Prod.snd
      (Icc (0 : ℝ) 1 ×ˢ (univ ∩ K.coordsDomain)) K.coordsDomain := fun x hx => hx.2.2
  exact (ContinuousAlternatingMap.compContinuousLinearMapCLM
    (ContinuousLinearMap.fst ℝ (ConfigurationVector (n + 1) k m) ℝ)).continuous.comp_continuousOn
      ((ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM.comp_continuousOn
        ((K.continuousOn_patchVelocity p).comp continuousOn_snd hmem)).clm_apply
          ((hf (K.centre p)).continuousOn.comp
            ((K.continuousOn_symm_patchPosition p).comp continuousOn_snd hmem)
              fun x hx => (hx.2.2 p).2))

/-- The coordinates determine a boundary point by its own coordinate. -/
theorem SeamCentring.boundary_eq_of_coords_eq {u u' : ConfigurationVector (n + 1) k m}
    (hu : u ∈ s) (hu' : u' ∈ s) {b : Fin m} (h : (K.coords u).2 b = (K.coords u').2 b) :
    u.2 b = u'.2 b := by
  have hp : patchPosition (Sum.inr b) (K.coords u) = patchPosition (Sum.inr b) (K.coords u') := by
    simp [patchPosition, configurationPosition_inr, h]
  rw [SeamCentring.patchPosition_coords hu, SeamCentring.patchPosition_coords hu'] at hp
  have hc := (extChartAt (𝓡∂ (n + 2)) (K.centre (Sum.inr b))).injOn (K.source_mem u hu _)
    (K.source_mem u' hu' _) ((K.patch _).injOn (K.mem_patch u hu _) (K.mem_patch u' hu' _) hp)
  exact (extChartAt (𝓡 (n + 1)) (e b)).symm.injOn (K.boundary_mem u hu b)
    (K.boundary_mem u' hu' b) (P.isBoundary.2.1.injective hc)

/-- **A smooth form at a boundary point has seam families.** -/
theorem hasSeamFamily_boundary (hs : IsCompact s) (b : Fin m) {q : ℕ}
    {f : (y : P.N) → TangentSpace (𝓡 (n + 1)) y [⋀^Fin q]→L[ℝ] ℝ}
    (hf : Manifold.IsSmoothForm (𝓡 (n + 1)) f) (ends : Fin k × Fin k) :
    K.HasSeamFamily es ν (SeamFactor.boundary b q f) ends := by
  set g : ConfigurationVector (n + 1) k m → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun u => (K.coords u).2 b
  set G : EuclideanSpace ℝ (Fin (n + 1)) →
      (ConfigurationVector (n + 1) k m × ℝ) [⋀^Fin q]→L[ℝ] ℝ := fun d =>
    ((Manifold.formInChartB (𝓡 (n + 1)) (e b) f
      ((invFunOn g s d).2 b)).compContinuousLinearMap
        ((K.invDeriv b ((invFunOn g s d).2 b)).comp
          ((ContinuousLinearMap.proj b).comp (ContinuousLinearMap.snd ℝ _ _)))
      ).compContinuousLinearMap (ContinuousLinearMap.fst ℝ (ConfigurationVector (n + 1) k m) ℝ)
  have hg : ContinuousOn g s :=
    ((continuous_apply b).comp continuous_snd).comp_continuousOn K.continuousOn_coords
  have hinv : ∀ u ∈ s, (invFunOn g s (g u)).2 b = u.2 b := fun u hu =>
    K.boundary_eq_of_coords_eq (invFunOn_mem ⟨u, hu, rfl⟩) hu
      (invFunOn_eq (f := g) ⟨u, hu, rfl⟩)
  have hG : ContinuousOn G (g '' s) := by
    refine continuousOn_image_of_comp hs hg ?_
    refine ContinuousOn.congr ?_ fun u hu => by
      show G (g u) = _
      simp only [G, hinv u hu]
      rfl
    exact (ContinuousAlternatingMap.compContinuousLinearMapCLM
      (ContinuousLinearMap.fst ℝ (ConfigurationVector (n + 1) k m) ℝ)).continuous.comp_continuousOn
        ((ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM.comp_continuousOn
          ((K.continuousOn_invDeriv b).clm_comp continuousOn_const)).clm_apply
            ((hf (e b)).continuousOn.comp
              ((continuous_apply b).comp continuous_snd).continuousOn
                fun u hu => K.boundary_mem u hu b))
  refine ⟨fun _ w => G (w.2 b), Eventually.of_forall fun h w hw x => ?_, fun z _ _ => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := hw
    show G (g u) (fun l => (x l, 0)) = _
    simp only [G, hinv u hu, SeamCentring.factorForm, SeamCentring.coordsInv_coords hu]
    rfl
  set T := {w : ConfigurationVector (n + 1) k m | w.2 b ∈ g '' s}
  obtain ⟨B, hB⟩ := (hs.image_of_continuousOn hg).exists_bound_of_continuousOn hG
  have hmove : ∀ x ∈ univ ∩ K.coords '' s, ∀ y, stratumRel (coordsHeight n)
      (EuclideanSpace.single 0 1) (fun v => K.base (Sum.inl v)) z y = y → ‖y‖ ≤ (1 : ℝ) →
        x + y ∈ T := by
    rintro _ ⟨-, u, hu, rfl⟩ y hy -
    have hy2 : y.2 = 0 := by rw [← hy, stratumRel_snd]
    exact ⟨u, hu, by simp [g, hy2]⟩
  exact ⟨univ, univ_mem, hasFlatParts_of_slice (coordsHeight_single n)
    (by simpa using hs.image_of_continuousOn K.continuousOn_coords) one_pos one_pos hmove
    ((ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM.comp
      continuous_const).continuousOn.clm_apply (hG.comp
        (((continuous_apply b).comp continuous_snd).comp continuous_snd).continuousOn
          fun x hx => hx.2))
    fun h _ w hw => hB _ hw⟩

variable {K es ν}

/-- **Multiples of forms with seam families.** -/
theorem SeamCentring.HasSeamFamily.smul (a : ℝ) {p : Fin k ⊕ Fin m} {q : ℕ}
    {f : ℝ → (x : P.M) → TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin q]→L[ℝ] ℝ} {ends : Fin k × Fin k}
    (h : K.HasSeamFamily es ν (SeamFactor.point p q f) ends) :
    K.HasSeamFamily es ν (SeamFactor.point p q fun w x => a • f w x) ends := by
  obtain ⟨ρ, hρ, hparts⟩ := h
  refine ⟨a • ρ, hρ.mono fun h hh w hw x => ?_, fun z hz hz' => ?_⟩
  · exact (congrArg (a * ·) (hh w hw x)).trans rfl
  · obtain ⟨S, hS, hflat⟩ := hparts z hz hz'
    exact ⟨S, hS, hflat.smul a⟩

variable {ι : Type} {V : Interaction (n + 1) P.M ι} {G : GaugeData (n + 1) P.M P.N}
  {τ : Fin k → V.Monomial} {l : List (G.variables ι).Point}
  {c' : Fin k → P.M} {e' : Fin (boundaryCount G l) → P.N}
  {s' : Set (ConfigurationVector (n + 1) k (boundaryCount G l))}

variable (es ν) in
/-- **A graph has seam families** as soon as its propagator and its representatives have them. -/
theorem hasSeamFamily_graphSeamFactors (K' : SeamCentring P seam W t c' e' s')
    (hW : IsSeamHeight P seam W t) (hs : IsCompact s') (D : GaugeWidth G)
    {Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    (hΓ : IsGraph V G τ l Γ) (v₀ : Fin k)
    (heta : ∀ p p' : Fin k ⊕ Fin (boundaryCount G l), p ≠ p' →
      K'.HasSeamFamily es ν (SeamFactor.pair p p' (n + 1) D.eta)
        (seamEnds v₀ (SeamFactor.pair p p' (n + 1) D.eta)))
    (hchi : ∀ r p, K'.HasSeamFamily es ν
      (SeamFactor.point p (G.deg r) fun h => D.chi h r) (v₀, v₀))
    (hchiDual : ∀ r p, K'.HasSeamFamily es ν
      (SeamFactor.point p (n + 1 + 1 - G.deg r) fun h => D.chiDual h r) (v₀, v₀)) :
    ∀ j ∈ graphSeamFactors D Γ, K'.HasSeamFamily es ν j (seamEnds v₀ j) := by
  intro j hj
  obtain ⟨o, -, rfl⟩ := List.mem_map.1 hj
  rcases o with (v | b) | g
  · exact hasSeamFamily_fixedPoint K' es ν hW hs _ (V.isSmooth (τ v)) _
  · exact hasSeamFamily_boundary K' es ν hs b (isSmoothForm_boundaryFieldForm b) _
  simp only [slotSeamFactor]
  rcases e : Γ g with g' | a
  · exact heta _ _ (hΓ.1 g g' e).2.vertex_ne
  show K'.HasSeamFamily es ν (SeamFactor.point g.vertex _ fun h => leafForm D h (l.get a)) (v₀, v₀)
  have hb := block_eq_none_of_isGraph hΓ g a e
  generalize l.get a = o at hb ⊢
  rcases o with ⟨(⟨_ | _, _, r⟩ | _), x⟩
  · exact (hchiDual r g.vertex).smul x
  · exact (hchi r g.vertex).smul x
  · simp [CompositeIndex.block?] at hb

end QuantisationTheory.BVBFV.ClusterLimit

end
