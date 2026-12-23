/-
The signs of the linear equation of a current with the equation that is given by the translation.
-/
import Canon.Lemmas.FloerApplications.Taubes.Systems.KernelSigns
import Canon.Lemmas.FloerApplications.Taubes.Systems.PartSystems
import Canon.Lemmas.SeibergWitten.VortexSurface.ComplexSystem
import Canon.Lemmas.SeibergWitten.VortexSurface.PathSigns
import Canon.Lemmas.SeibergWitten.VortexSurface.TranslationField

/-!
# The equation of the translation

The solutions of the linearised equation of a current are the multiples of the translation of its
curve. So one further equation makes it uniquely solvable if it is not zero on the translation. A
nonnegative multiple of the vector field `v` gives such an equation.

## Main result

* `SeibergWitten.VortexSurface.exists_isRegular_translationBorder`: **the sign** of this system.
-/

open EmbeddedContact FarFloer.Taubes Manifold3 MeasureTheory SeibergWitten.VortexLine Set
open FurtherProofs.MonopoleKnot (DataPath)
open scoped ComplexConjugate ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

attribute [local instance] NormalGraph.compactSpace NormalGraph.t2Space NormalGraph.isManifold

section Extension

variable {M : Type*} {v v₁ v₂ : Parametrisation M} [CompactSpace v.Domain] [T2Space v.Domain]
  [IsManifold 𝓘(ℂ) ω v.Domain] [CompactSpace v₁.Domain] [T2Space v₁.Domain]
  [IsManifold 𝓘(ℂ) ω v₁.Domain] [CompactSpace v₂.Domain] [T2Space v₂.Domain]
  [IsManifold 𝓘(ℂ) ω v₂.Domain] {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} {Y : v.Domain → ℂ}
  {j₁ : v₁.Domain → v.Domain} {j₂ : v₂.Domain → v.Domain}

/-- Solutions on one part of a surface are extended by zero. -/
private theorem exists_extension (hY : IsSurfaceField v σ l Y)
    (hY₁ : IsSurfaceField v₁ (fun z => σ (j₁ z)) (fun z => l (j₁ z)) fun z => Y (j₁ z))
    (hY₂ : IsSurfaceField v₂ (fun z => σ (j₂ z)) (fun z => l (j₂ z)) fun z => Y (j₂ z))
    (h₁ : IsSubsurface v₁ v j₁) (h₂ : IsSubsurface v₂ v j₂) (hj : range j₂ = (range j₁)ᶜ)
    {B : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ} (hB : IsBoundedTerm v B)
    {B₁ : v₁.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ} (hB₁ : (fun z => B (j₁ z)) = B₁) :
    ∃ h : IsBoundedTerm v₁ B₁, ∀ K, termOperator hY₁ h K = 0 →
      ∃ K' : SobolevField hY, termOperator hY hB K' = 0 ∧
        ∀ f, MemLp (fun z : surface v => f z) 2 (surfaceMetric hY).volume →
          squareForm hY f K' = squareForm hY₁ (fun z => f (j₁ z)) K := by
  subst hB₁
  obtain ⟨a, b, h1, h2⟩ := exists_unionEquiv hY hY₁ hY₂ h₁ h₂ hj
  refine ⟨h₁.isBoundedTerm hB, fun K hK => ⟨a.symm (K, 0), b.injective ?_, fun f hf => ?_⟩⟩
  · rw [h2 hB (h₁.isBoundedTerm hB) (h₂.isBoundedTerm hB), a.apply_symm_apply, hK, map_zero,
      map_zero]
    rfl
  · rw [(h1 f hf).2, a.apply_symm_apply, map_zero, add_zero]

end Extension

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {P : DataPath Y}
  {o : Manifold.Orientation (𝓡 3) Y} {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {L L₁ : ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {ι : Type*}
  {T : ι → LinearTube (P.frame 0)} {d : FarFloer.Taubes.OrientationData α J}

section Graphs

variable {X : Y → ℝ × Space →L[ℝ] ℝ × Space} {E : TangentBundle (𝓡 3) Y → Y} {n : ℕ}

omit [CompactSpace Y] [T2Space Y] in
private theorem isSubsurface_graphs (G : Fin n → NormalGraph α J X E) (k : Fin n) :
    IsSubsurface (G k).curve (graphsCurve G) (toSum (.refl _) (fun j => (G j).curve) k) :=
  ⟨isOpenEmbedding_toSum, fun _ => toSum_mem_punctures,
    chartAt_toSum (e := .refl _) (u := fun j => (G j).curve)⟩

/-- The equations that are given by test functions are square integrable. -/
private theorem memLp_graphEquation (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
    (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
    (G : Fin n → NormalGraph α J (leftMul (P.isLocalFrameOn 0) v) E) {H : ℝ → Y → ℍ[ℝ]}
    (hH : IsTestField univ H) : MemLp (fun z : surface (graphsCurve G) =>
      onSum (.refl _) (fun k => graphEquation (G k) H) z.1) 2
        (surfaceMetric (isSurfaceField_graphs G)).volume := by
  obtain ⟨⟨Q, hQ, hQc, hQ0⟩, -, h1, -⟩ := exists_memLp_graphUnknown hv hv1 G hH
  have h2 := h1.comp_continuous continuous_subtype_val fun z : surface (graphsCurve G) => z.2
  refine h2.memLp_of_hasCompactSupport (.intro (K := Subtype.val ⁻¹' Q)
    (Subtype.isCompact_iff.2 ?_) fun z hz => (hQ0 z z.2 hz).2)
  rwa [image_preimage_eq_of_subset fun z hz => ⟨⟨z, hQ hz⟩, rfl⟩]

end Graphs

set_option maxHeartbeats 4000000 in
/-- The translation of the curve is a solution on the union. -/
private theorem exists_graphsTranslation (hP : IsFlatPath P o α α' v L₁ T)
    (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hX : IsInvariantStructure (leftMul (P.isLocalFrameOn 0) v))
    {R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T} (k : Fin R.card) {n : ℕ}
    (G : Fin n → NormalGraph α J (leftMul (P.isLocalFrameOn 0) v) R.addition) {t}
    (ht : (R.current k).IsTranslation R.addition (R.current k).function t) (δ : ℝ) :
    let G' : Fin (n + 1) → NormalGraph α J (leftMul (P.isLocalFrameOn 0) v) R.addition :=
      Fin.cons ((R.current k).toNormalGraph hα hJ hX) G
    ∀ hB : IsBoundedTerm (graphsCurve G') (graphsTerm G' δ 0),
    ∃ (K₀ : SobolevField (R.current k).isFramedCurve.isSurfaceField) (K : GraphsSobolev G'),
      (∀ᵐ z ∂(surfaceMetric (R.current k).isFramedCurve.isSurfaceField).volume,
        (weakJet (R.current k).isFramedCurve.isSurfaceField K₀ z).1 = t z) ∧
      termOperator (isSurfaceField_graphs G') hB K = 0 ∧
      ∀ f : (graphsCurve G').Domain → ℂ, MemLp (fun z : surface (graphsCurve G') => f z) 2
        (surfaceMetric (isSurfaceField_graphs G')).volume →
          squareForm (isSurfaceField_graphs G') f K =
            squareForm (R.current k).isFramedCurve.isSurfaceField
              (fun z => f (toSum (.refl _) (fun j => (G' j).curve) 0 z)) K₀ := by
  intro G' hB
  have h₁ : IsSubsurface (R.current k).curve (graphsCurve G')
      (toSum (.refl _) (fun j => (G' j).curve) 0) := isSubsurface_graphs G' 0
  have h₂ : IsSubsurface (graphsCurve fun j : Fin n => G' j.succ) (graphsCurve G')
      fun z => ⟨z.1.succ, z.2⟩ :=
    isSubsurface_sum (u := fun j => (G' j).curve) (Fin.succ_injective n)
  have hj : range (fun z : (graphsCurve fun j : Fin n => G' j.succ).Domain =>
      (⟨z.1.succ, z.2⟩ : (graphsCurve G').Domain)) =
        (range (toSum (.refl _) (fun j => (G' j).curve) 0))ᶜ := by
    refine Set.ext fun ⟨j, z⟩ => ⟨?_, fun h => ?_⟩
    · rintro ⟨w, hw⟩ ⟨w', hw'⟩
      exact Fin.succ_ne_zero _ (congrArg Sigma.fst (hw.trans hw'.symm))
    · induction j using Fin.cases with
      | zero => exact (h ⟨z, rfl⟩).elim
      | succ j => exact ⟨⟨j, z⟩, rfl⟩
  have hB₁ : (fun z : (R.current k).curve.Domain =>
      graphsTerm G' δ 0 (toSum (.refl _) (fun j => (G' j).curve) 0 z)) =
        fun z => fderiv ℝ (graphTerm α J (leftMul (P.isLocalFrameOn 0) v) R.addition
          (R.current k).curve (R.current k).frame (R.current k).field z)
            (fieldJet (R.current k).field (R.current k).function z) := by
    refine funext fun z : (R.current k).curve.Domain => ?_
    have h3 : graphsTerm G' δ 0 (toSum (.refl _) (fun j => (G' j).curve) 0 z) =
        deformedTerm α J (leftMul (P.isLocalFrameOn 0) v) R.addition (G' 0).curve (G' 0).frame
          (G' 0).field (G' 0).function δ 0 z := by
      dsimp only [graphsTerm, onSum, toSum, Equiv.refl_apply]
    have h4 : deformedTerm α J (leftMul (P.isLocalFrameOn 0) v) R.addition (G' 0).curve
        (G' 0).frame (G' 0).field (G' 0).function δ 0 = deformedTerm α J
          (leftMul (P.isLocalFrameOn 0) v) R.addition (R.current k).curve (R.current k).frame
            (R.current k).field (R.current k).function δ 0 := rfl
    refine h3.trans ((congrFun h4 z).trans ?_)
    rw [deformedTerm, Pi.zero_apply, zero_smul ℝ (_ : ℂ × ℂ × ℂ →L[ℝ] ℂ), add_zero]
  obtain ⟨h, h1⟩ := exists_extension (isSurfaceField_graphs G')
    (R.current k).isFramedCurve.isSurfaceField (isSurfaceField_graphs fun j : Fin n => G' j.succ)
      h₁ h₂ hj hB hB₁
  refine Exists.elim (exists_translationField hP k ht h) fun K₀ hK₀ => ?_
  refine Exists.elim (h1 K₀ hK₀.1) fun K hK => ?_
  exact ⟨K₀, K, hK₀.2, hK.1, hK.2⟩

/-- **The sign of the equation of the translation.** The linearised equation of a current becomes
uniquely solvable if the equation that is given by a nonnegative multiple of `v` is added. The sign
of this system is that of the system with the weight of the curve, up to the sign of the weight on
the translation. -/
theorem exists_isRegular_translationBorder (hP : IsFlatPath P o α α' v L₁ T)
    (hα : IsContactForm o α) (hn : IsNondegenerateReeb α) (hJ : IsRegularStructure α J)
    (hX : IsInvariantStructure (leftMul (P.isLocalFrameOn 0) v))
    {R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T} (k : Fin R.card)
    {n : ℕ} {G : Fin n → NormalGraph α J (leftMul (P.isLocalFrameOn 0) v) R.addition}
    {i : Fin n → ι} (hG : ∀ j, ∃ p q, IsOrbitGraph (G j) (T (i j))
      (framedLoop (T (i j)).period 0 1 fun t => R.flow (i j) (1, t)) p q)
    (N : OrbitEnds (Fin.cons ((R.current k).toNormalGraph hα hJ.1 hX) G :
      Fin (n + 1) → NormalGraph α J (leftMul (P.isLocalFrameOn 0) v) R.addition) T)
    (hNo : N.orbit = onSum (.refl _) (Fin.cases (R.current k).orbit fun j _ => i j))
    (hNc : N.cover = onSum (.refl _) (Fin.cases (R.current k).cover fun _ _ => 1))
    (hNp : N.phase = onSum (.refl _) (Fin.cases (R.current k).phase fun _ _ => 0))
    (hNt : N.twist = onSum (.refl _) (Fin.cases (R.current k).twist fun _ _ => 1))
    {σ₀ dg} (hσ : AreLoopSigns σ₀ dg) {t}
    (ht : (R.current k).IsTranslation R.addition (R.current k).function t) {χ : ℝ → Y → ℝ}
    (hχ : IsTestField univ χ) (hχ0 : ∀ t y, 0 ≤ χ t y) (δ : ℝ) :
    let C := (R.current k).toNormalGraph hα hJ.1 hX
    let G' : Fin (n + 1) → NormalGraph α J (leftMul (P.isLocalFrameOn 0) v) R.addition :=
      Fin.cons C G
    (∃ z ∈ C.curve.interior, 0 < χ (C.map z).1 (C.map z).2 ∧ ∀ b, curveDeriv (moved R.addition
      C.curve (frameSection α J C.curve C.frame C.function ())) z b ≠ (1, 0)) →
    let A p := N.limit p fun i t => R.flow i (1, t)
    let S : SurfaceSystem (graphsCurve G') :=
      ⟨graphsTerm G' δ 0, A, 0, 1, Fin.elim0, fun _ => onSum (.refl _)
        (Fin.cases (fun z => conj ((R.current k).weight z)) fun _ _ => 0)⟩
    let s : ℤ := SignType.sign (∫ z : surface (R.current k).curve,
      ((R.current k).weight z * t z).re
        ∂(surfaceMetric (R.current k).isFramedCurve.isSurfaceField).volume)
    ∀ {O : Type} [LinearOrder O] {rk : (graphsCurve G').Domain → O} {ν},
      AreSurfaceSigns σ₀ dg (isSurfaceField_graphs G') rk ν →
        let S' := graphsSystem G' δ 0 A (translationBorder v χ)
        ∃ κ, S'.IsRegular (isSurfaceField_graphs G') κ ∧ ν S' = s * ν S := by
  intro C G' hz A S s O _ rk ν hν S'
  have hR := hP.isReebFrame
  -- the system with the weight
  have hE (p) (hp : p ∈ (R.current k).curve.punctures) : ∃ E, AreSlowSigns σ₀
      (Icc (0 : ℝ) (R.steps.length + 1)) (limitPath R k p) E :=
    hσ.exists_areSlowSigns isCompact_Icc (convex_Icc _ _) (continuous_limitPath hp).continuousOn
      fun x _ => isNondegeneratePotential_limitPath hP hα hn hJ hX k hp x
  choose! E hE using hE
  obtain ⟨κ, -, h, -⟩ :=
    exists_isRegular_weight hP hα hn hJ hX k hG hσ δ N hNo hNc hNp hNt hν hE
  obtain ⟨K₀, K, hK₀, hK, h1⟩ := exists_graphsTranslation hP hα hJ.1 hX k G ht δ h.isBoundedTerm
  have hC := (R.current k).isFramedCurve.isSurfaceField
  have hKt : squareForm (isSurfaceField_graphs G') (S.border.equation 0) K =
      ∫ z : surface (R.current k).curve, ((R.current k).weight z * t z).re
        ∂(surfaceMetric hC).volume := by
    refine (h1 _ ?_).trans ((squareForm_conj (R.current k).continuous_weight
      (R.current k).tsupport_subset K₀).trans (integral_congr_ae ?_))
    · have h₁ : IsSubsurface (R.current k).curve (graphsCurve G')
          (toSum (.refl _) (fun j => (G' j).curve) 0) := isSubsurface_graphs G' 0
      refine (h₁.memLp_iff (isSurfaceField_graphs G') hC fun z _ h => ?_).1
        (memLp_of_tsupport_subset hC (R.current k).continuous_weight (R.current k).tsupport_subset
          2).star
      obtain ⟨j, z⟩ := z
      induction j using Fin.cases with
      | zero => exact (h ⟨z, rfl⟩).elim
      | succ j => rfl
    · filter_upwards [hK₀] with z hz
      rw [hz]
  have hKw : 0 < squareForm (isSurfaceField_graphs G') (onSum (.refl _) fun j =>
      graphEquation (G' j) fun t y => χ t y • imQ (v y)) K := by
    refine (squareForm_translation_pos hP k ht hα hJ.1 hX hK₀ hχ hχ0 hz).trans_eq
      (Eq.trans ?_ (h1 _ (memLp_graphEquation hR.contMDiff hR.dotProduct_self G' (hχ.bilin
        (.lsmul ℝ ℝ) (imQCLM.contMDiff.comp (hR.contMDiff.comp contMDiff_snd))))).symm)
    exact congrArg (fun f => squareForm hC f K₀) (funext fun z => rfl)
  obtain ⟨κ', h', hν'⟩ := hν.of_kernel h hK hKw.ne'
  have hS' : S' = ⟨graphsTerm G' δ 0, A, 0, 1, Fin.elim0, fun _ => onSum (.refl _) fun j =>
      graphEquation (G' j) fun t y => χ t y • imQ (v y)⟩ :=
    congrArg (fun f => (⟨graphsTerm G' δ 0, A, 0, 1, f, _⟩ : SurfaceSystem (graphsCurve G')))
      (funext fun i => i.elim0)
  refine hS' ▸ ⟨κ', h', hν'.trans ?_⟩
  rw [sign_pos hKw, SignType.coe_one, mul_one]
  exact congrArg (fun x : ℝ => (SignType.sign x : ℤ) * ν S) hKt

end SeibergWitten.VortexSurface
