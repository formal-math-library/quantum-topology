/-
Isotopy extension with parameters.
-/
import Canon.Lemmas.StableMappingClass.EarleEells.Move
import Canon.Lemmas.Manifold.SlideAlongArc
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Isotopy extension with parameters

Let `e` be a family over `ℝ × Q` of maps of an open subset of a manifold `N` into a manifold `Y`,
such that the graph map `(w, z) ↦ (w, e (w, z))` is an injective local diffeomorphism. On a
compact set of its domain the isotopy in the time variable is the restriction of a move of `Y`,
which fixes each point through which the isotopy passes only at rest.

## Main results

* `StableMappingClass.EarleEells.exists_graphField`: the velocities, cut off, as a field on the
  product.
* `StableMappingClass.EarleEells.exists_move_extending`: the move.
-/

open Set Filter Topology Function Manifold
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.EarleEells

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold J ∞ N]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E' H'} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y]
  [IsManifold I ∞ Y]

omit [IsManifold I ∞ Y] in
/-- A smooth map into a vector space gives, along any smooth map, a smooth family of tangent
vectors. -/
theorem contMDiff_tangent_vectorSpace {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Y → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) (hg : ContMDiff I 𝓘(ℝ, F) ∞ g) :
    ContMDiff I (𝓘(ℝ, F).tangent) ∞ (fun x => (⟨f x, g x⟩ : TangentBundle 𝓘(ℝ, F) F)) := by
  intro x
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨hf x, ?_⟩
  simpa using hg x

variable [FiniteDimensional ℝ Q] [FiniteDimensional ℝ E] [J.Boundaryless] [T2Space N]
  [LocallyCompactSpace N] [SigmaCompactSpace N] [FiniteDimensional ℝ E'] [T2Space Y]

omit [FiniteDimensional ℝ Q] [FiniteDimensional ℝ E] [J.Boundaryless] [T2Space N]
  [LocallyCompactSpace N] [SigmaCompactSpace N] [FiniteDimensional ℝ E'] [T2Space Y] in
/-- The velocities in the time variable, scaled by a smooth function, depend smoothly on the
point. -/
theorem contMDiffOn_velocity {e : ((ℝ × Q) × N) → Y} {U : Set ((ℝ × Q) × N)} (hU : IsOpen U)
    (he : ContMDiffOn (𝓘(ℝ, ℝ × Q).prod J) I ∞ e U) {χ : (ℝ × Q) × N → ℝ}
    (hχ : ContMDiff (𝓘(ℝ, ℝ × Q).prod J) 𝓘(ℝ, ℝ) ∞ χ) :
    ContMDiffOn (𝓘(ℝ, ℝ × Q).prod J) I.tangent ∞ (fun w => (⟨e w,
      mfderiv (𝓘(ℝ, ℝ × Q).prod J) I e w ((χ w, (0 : Q)), (0 : E))⟩ : TangentBundle I Y)) U := by
  set K := 𝓘(ℝ, ℝ × Q).prod J
  have hsrc : ContMDiff K K.tangent ∞ (fun w =>
      (⟨w, ((χ w, (0 : Q)), (0 : E))⟩ : TangentBundle K ((ℝ × Q) × N))) :=
    contMDiff_equivTangentBundleProd_symm.comp
      ((contMDiff_tangent_vectorSpace contMDiff_fst
          (((contDiff_id.prodMk contDiff_const).contMDiff).comp hχ)).prodMk
        ((Bundle.contMDiff_zeroSection ℝ (TangentSpace J)).comp contMDiff_snd))
  have h1 := (he.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn).comp
    (hsrc.contMDiffOn (s := U)) fun v hv => hv
  refine h1.congr fun v hv => ?_
  simp only [comp_apply, tangentMapWithin, mfderivWithin_of_isOpen hU hv]

omit [FiniteDimensional ℝ E'] in
/-- The cut-off velocities of an isotopy form a smooth compactly supported family of fields. -/
theorem exists_graphField {e : ((ℝ × Q) × N) → Y} {U C : Set ((ℝ × Q) × N)} (hU : IsOpen U)
    (he : ContMDiffOn (𝓘(ℝ, ℝ × Q).prod J) I ∞ e U) (hinj : InjOn (fun w => (w.1, e w)) U)
    (hd : ∀ w ∈ U, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ × Q).prod J) (𝓘(ℝ, ℝ × Q).prod I) ∞
      (fun w => (w.1, e w)) w)
    (hC : IsCompact C) (hCU : C ⊆ U) :
    ∃ (V : (ℝ × Q) × Y → E') (L : Set ((ℝ × Q) × Y)) (O : Set ((ℝ × Q) × N)),
      ContMDiff (𝓘(ℝ, ℝ × Q).prod I) I.tangent ∞
        (fun x => (⟨x.2, V x⟩ : TangentBundle I Y)) ∧
      IsCompact L ∧ (∀ x, x ∉ L → V x = 0) ∧ IsOpen O ∧ C ⊆ O ∧ O ⊆ U ∧
      (∀ w ∈ O, (w.1, e w) ∈ L ∧
        V (w.1, e w) = mfderiv (𝓘(ℝ, ℝ × Q).prod J) I e w (((1 : ℝ), (0 : Q)), (0 : E))) ∧
      ∀ x, V x ≠ 0 → ∃ z, (x.1, z) ∈ U ∧ e (x.1, z) = x.2 ∧
        mfderiv (𝓘(ℝ, ℝ × Q).prod J) I e (x.1, z) (((1 : ℝ), (0 : Q)), (0 : E)) ≠ 0 := by
  rcases isEmpty_or_nonempty ((ℝ × Q) × N) with hN | hN
  · exact ⟨fun _ => 0, ∅, ∅, (Bundle.contMDiff_zeroSection ℝ (TangentSpace I)).comp contMDiff_snd,
      isCompact_empty, fun _ _ => rfl, isOpen_empty, fun w => isEmptyElim w, empty_subset _,
      fun w => isEmptyElim w, fun x hx => absurd rfl hx⟩
  set K := 𝓘(ℝ, ℝ × Q).prod J
  set K' := 𝓘(ℝ, ℝ × Q).prod I
  set G : (ℝ × Q) × N → (ℝ × Q) × Y := fun w => (w.1, e w) with hG
  have hKb : K.Boundaryless := inferInstance
  obtain ⟨L₁, hL₁, hCL₁, hL₁U⟩ := exists_compact_between hC hU hCU
  obtain ⟨L₂, hL₂, hL₁L₂, hL₂U⟩ := exists_compact_between hL₁ hU hL₁U
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed K (n := ⊤)
    isOpen_interior.isClosed_compl hL₁.isClosed
    (disjoint_left.2 fun w h h' => h (hL₁L₂ h'))
  have hχ : ∀ w ∉ L₂, χ w = 0 := fun w hw => hχ0 fun h => hw (interior_subset h)
  set ψ : (ℝ × Q) × Y → (ℝ × Q) × N := invFunOn G U with hψdef
  have hψ : ∀ w ∈ U, ψ (G w) = w := fun w hw => hinj.leftInvOn_invFunOn hw
  have hψd : ∀ w ∈ U, IsLocalDiffeomorphAt K' K ∞ ψ (G w) := fun w hw =>
    Manifold.isLocalDiffeomorphAt_invFunOn hU hinj hw (hd w hw)
  have hGc : ContinuousOn G U := continuousOn_fst.prodMk he.continuousOn
  set L := G '' L₂ with hL
  have hLc : IsCompact L := hL₂.image_of_continuousOn (hGc.mono hL₂U)
  let vel : (ℝ × Q) × N → E' := fun w =>
    mfderiv K I e w (((χ w : ℝ), (0 : Q)), (0 : E))
  classical
  let V : (ℝ × Q) × Y → E' := fun x => if x ∈ L then vel (ψ x) else 0
  have hVG : ∀ w ∈ U, V (G w) = vel w := by
    intro w hw
    by_cases h : G w ∈ L
    · simp only [V, if_pos h, hψ w hw]
    · have h0 : χ w = 0 := hχ w fun h' => h (mem_image_of_mem _ h')
      change (if G w ∈ L then vel (ψ (G w)) else 0) = _
      rw [if_neg h]
      simp only [vel, h0]
      exact ((mfderiv K I e w).map_zero).symm
  have hV0 : ∀ x, x ∉ L → V x = 0 := fun x hx => if_neg hx
  refine ⟨V, L, interior L₁, ?_, hLc, hV0, isOpen_interior, hCL₁,
    interior_subset.trans hL₁U, fun w hw => ?_, fun x hx => ?_⟩
  · intro x
    by_cases hx : x ∈ L
    · obtain ⟨w, hw, rfl⟩ := hx
      have hwU := hL₂U hw
      have hnhds : G '' U ∈ 𝓝 (G w) := by
        obtain ⟨Φ, hΦs, hΦ⟩ := hd w hwU
        have ho : IsOpen (Φ '' (Φ.source ∩ U)) :=
          Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source (Φ.open_source.inter hU)
            inter_subset_left
        refine mem_of_superset (ho.mem_nhds ⟨w, ⟨hΦs, hwU⟩, (hΦ hΦs).symm⟩) ?_
        rintro _ ⟨v, ⟨hv, hvU⟩, rfl⟩
        exact ⟨v, hvU, hΦ hv⟩
      have htan := (contMDiffOn_velocity hU he χ.contMDiff).contMDiffAt (hU.mem_nhds hwU)
      refine (htan.comp_of_eq
        (hψd w hwU).contMDiffAt (hψ w hwU)).congr_of_eventuallyEq ?_
      filter_upwards [hnhds] with x hx
      obtain ⟨v, hv, rfl⟩ := hx
      change _ = (⟨e (ψ (G v)), vel (ψ (G v))⟩ : TangentBundle I Y)
      rw [hψ v hv, hVG v hv]
    · refine ((Bundle.contMDiff_zeroSection ℝ (TangentSpace I)).comp
        contMDiff_snd).contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hLc.isClosed.isOpen_compl.mem_nhds hx] with y hy
      simp only [comp_apply, Bundle.zeroSection, hV0 y hy]
      rfl
  · have hw1 : χ w = 1 := hχ1 (interior_subset hw)
    have hwL₂ : w ∈ L₂ := interior_subset (hL₁L₂ (interior_subset hw))
    refine ⟨mem_image_of_mem G hwL₂, ?_⟩
    rw [show V (w.1, e w) = vel w from hVG w (hL₂U hwL₂)]
    simp only [vel, hw1]
    rfl
  · have hxL : x ∈ L := by_contra fun h => hx (hV0 x h)
    obtain ⟨w, hw, rfl⟩ := hxL
    refine ⟨w.2, hL₂U hw, rfl, fun h0 => hx ?_⟩
    rw [hVG w (hL₂U hw)]
    have hlin := (mfderiv K I e w).map_smul (χ w : ℝ) ((((1 : ℝ), (0 : Q)), (0 : E)))
    change mfderiv K I e w (((χ w : ℝ), (0 : Q)), (0 : E)) = 0
    rw [show (((χ w : ℝ), (0 : Q)), (0 : E)) = (χ w : ℝ) • (((1 : ℝ), (0 : Q)), (0 : E)) by simp]
    exact hlin.trans ((congrArg _ h0).trans (smul_zero _))

variable [I.Boundaryless] [LocallyCompactSpace Y] [SigmaCompactSpace Y]

/-- Isotopy extension: on a compact set the isotopy is the trace of a move, which fixes the
points through which the isotopy passes only at rest. -/
theorem exists_move_extending {e : ((ℝ × Q) × N) → Y} {U C : Set ((ℝ × Q) × N)} (hU : IsOpen U)
    (he : ContMDiffOn (𝓘(ℝ, ℝ × Q).prod J) I ∞ e U) (hinj : InjOn (fun w => (w.1, e w)) U)
    (hd : ∀ w ∈ U, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ × Q).prod J) (𝓘(ℝ, ℝ × Q).prod I) ∞
      (fun w => (w.1, e w)) w)
    (hC : IsCompact C) (hCU : C ⊆ U) :
    ∃ Ξ : Move I (ℝ × Q) Y, (∀ q y, Ξ.toFun ((0, q), y) = y) ∧
      (∀ q z, (∀ s ∈ Icc (0 : ℝ) 1, ((s, q), z) ∈ C) → ∀ u,
        Ξ.toFun ((u, q), e ((0, q), z)) = e ((Real.smoothTransition u, q), z)) ∧
      ∀ q y, (∀ s z, ((s, q), z) ∈ U → e ((s, q), z) = y →
          ∀ᶠ s' in 𝓝 s, e ((s', q), z) = e ((s, q), z)) →
        ∀ u, Ξ.toFun ((u, q), y) = y := by
  obtain ⟨V, L, O, hV, hL, hVL, hO, hCO, hOU, hVO, hVne⟩ := exists_graphField hU he hinj hd hC hCU
  set K' := 𝓘(ℝ, ℝ × Q).prod I
  -- a cut-off of the time which is one over the support
  set pr : (ℝ × Q) × Y → Q × Y := fun x => (x.1.2, x.2)
  have hpr : ContMDiff K' (𝓘(ℝ, Q).prod I) ∞ pr :=
    ((contDiff_snd.contMDiff).comp contMDiff_fst).prodMk contMDiff_snd
  obtain ⟨L', hL', hLL', -⟩ := exists_compact_between (hL.image hpr.continuous) isOpen_univ
    (subset_univ _)
  obtain ⟨c, hc0, hc1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓘(ℝ, Q).prod I) (n := ⊤)
    isOpen_interior.isClosed_compl (hL.image hpr.continuous).isClosed
    (disjoint_left.2 fun w h h' => h (hLL' h'))
  let v : (x : (ℝ × Q) × Y) → TangentSpace K' x := fun x =>
    (((SlideAlongArc.cutoff x.1.1 * c (pr x), (0 : Q)) : ℝ × Q), V x)
  have hv : ContMDiff K' K'.tangent ∞
      (fun x => (⟨x, v x⟩ : TangentBundle K' ((ℝ × Q) × Y))) := by
    have hcut : ContDiff ℝ ∞ SlideAlongArc.cutoff :=
      (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
        (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
    exact contMDiff_equivTangentBundleProd_symm.comp
      ((contMDiff_tangent_vectorSpace contMDiff_fst
          ((contDiff_id.prodMk contDiff_const).contMDiff.comp
            (((hcut.comp contDiff_fst).contMDiff.comp contMDiff_fst).mul
              (c.contMDiff.comp hpr)))).prodMk hV)
  set S : Set ((ℝ × Q) × Y) :=
    L ∪ (fun p : ℝ × (Q × Y) => ((p.1, p.2.1), p.2.2)) '' (Icc (-2) 3 ×ˢ L')
  have hSc : IsCompact S := hL.union ((isCompact_Icc.prod hL').image (by fun_prop))
  have hsupp : ∀ x, x ∉ S → v x = 0 := by
    intro x hx
    rw [mem_union, not_or] at hx
    have h1 : SlideAlongArc.cutoff x.1.1 * c (pr x) = 0 := by
      by_cases hq : pr x ∈ L'
      · have hs : x.1.1 < -2 ∨ 3 < x.1.1 := by
          by_contra h
          push Not at h
          exact hx.2 ⟨(x.1.1, pr x), ⟨⟨h.1, h.2⟩, hq⟩, rfl⟩
        rcases hs with h | h
        · rw [SlideAlongArc.cutoff, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul,
            zero_mul]
        · rw [SlideAlongArc.cutoff, Real.smoothTransition.zero_of_nonpos (x := 3 - x.1.1)
            (by linarith), mul_zero, zero_mul]
      · rw [show c (pr x) = 0 from hc0 fun h => hq (interior_subset h), mul_zero]
    change (((SlideAlongArc.cutoff x.1.1 * c (pr x), (0 : Q)) : ℝ × Q), V x) = 0
    rw [h1, hVL x hx.1]
    rfl
  obtain ⟨Θ, hΘ, h0, hint, hadd, -, -, horbit⟩ := exists_contMDiff_flow hv hSc
    (fun x _ => BoundarylessManifold.isInteriorPoint) hsupp
  -- the components of an orbit
  have hcomp : ∀ x t, HasDerivAt (fun t => (Θ t x).1)
      (SlideAlongArc.cutoff (Θ t x).1.1 * c (pr (Θ t x)), (0 : Q)) t := by
    intro x t
    have h := (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ × Q)) (I' := I) (Θ t x)).comp t (hint x t)
    have h' : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Q) (fun t => (Θ t x).1) t
        (ContinuousLinearMap.toSpanSingleton ℝ
          ((SlideAlongArc.cutoff (Θ t x).1.1 * c (pr (Θ t x)), (0 : Q)) : ℝ × Q)) :=
      h.congr_mfderiv (ContinuousLinearMap.ext fun _ => rfl)
    have h'' : HasFDerivAt (fun t => (Θ t x).1) (ContinuousLinearMap.toSpanSingleton ℝ
        ((SlideAlongArc.cutoff (Θ t x).1.1 * c (pr (Θ t x)), (0 : Q)) : ℝ × Q)) t :=
      hasMFDerivAt_iff_hasFDerivAt.1 h'
    exact h''.hasDerivAt.congr_deriv (by simp)
  have hq : ∀ x t, (Θ t x).1.2 = x.1.2 := by
    intro x t
    have hd' : ∀ t, HasDerivAt (fun t => (Θ t x).1.2) 0 t := fun t =>
      (ContinuousLinearMap.snd ℝ ℝ Q).hasFDerivAt.comp_hasDerivAt t (hcomp x t)
    have := is_const_of_deriv_eq_zero (fun t => (hd' t).differentiableAt)
      (fun t => (hd' t).deriv) t 0
    rw [this, h0]
  -- orbits over a point without velocity
  have hrest : ∀ x, (∀ s, V ((s, x.1.2), x.2) = 0) → ∀ t, (Θ t x).2 = x.2 := by
    intro x hx t
    set a := c (pr x)
    obtain ⟨σ, -, hσ0, hσ, -, -⟩ := SmoothFlow.exists_contDiff_flow
      (v := fun s => SlideAlongArc.cutoff s * a)
      (((Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
        (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).mul
          contDiff_const)
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2 : ℝ)) (b := 3))
        fun s hs => by
          by_contra h
          rw [mem_Icc, not_and_or, not_le, not_le] at h
          refine hs ?_
          change SlideAlongArc.cutoff s * a = 0
          rcases h with h | h
          · rw [SlideAlongArc.cutoff, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul,
              zero_mul]
          · rw [SlideAlongArc.cutoff, Real.smoothTransition.zero_of_nonpos (x := 3 - s)
              (by linarith), mul_zero, zero_mul])
    let γ : ℝ → (ℝ × Q) × Y := fun u => ((σ u x.1.1, x.1.2), x.2)
    have hγ : IsMIntegralCurveOn γ v (Ioo (-|t| - 1) (|t| + 1)) := by
      intro u _
      refine HasMFDerivAt.hasMFDerivWithinAt ?_
      refine ((((hσ u x.1.1).prodMk (hasDerivAt_const u x.1.2)).hasFDerivAt.hasMFDerivAt).prodMk
        (hasMFDerivAt_const x.2 u)).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
      refine Prod.ext ?_ ?_
      · change (1 : ℝ) • ((SlideAlongArc.cutoff (σ u x.1.1) * a, (0 : Q)) : ℝ × Q) =
          (1 : ℝ) • ((SlideAlongArc.cutoff (σ u x.1.1) * c (pr (γ u)), 0) : ℝ × Q)
        rfl
      · change (0 : E') = (1 : ℝ) • V (γ u)
        rw [show V (γ u) = 0 from hx _, smul_zero]
    have h := horbit γ _ _ ⟨by linarith [abs_nonneg t], by positivity⟩ hγ t
      ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
    have hγ0 : γ 0 = x := by simp only [γ, hσ0]
    rw [hγ0] at h
    rw [← h]
  -- orbits over moving points keep unit speed
  have hmove : ∀ x, (∃ s, V ((s, x.1.2), x.2) ≠ 0) → x.1.1 ∈ Icc (0 : ℝ) 1 → ∀ t,
      x.1.1 + t ∈ Icc (0 : ℝ) 1 → (Θ t x).1 = (x.1.1 + t, x.1.2) := by
    intro x hx hx1 t ht
    have hstay : ∀ u, c (pr (Θ u x)) = 1 := by
      intro u
      obtain ⟨s, hs⟩ : ∃ s, V ((s, (Θ u x).1.2), (Θ u x).2) ≠ 0 := by
        by_contra h
        push Not at h
        have h2 := hrest (Θ u x) h (-u)
        rw [← hadd, neg_add_cancel, h0] at h2
        obtain ⟨s, hs⟩ := hx
        exact hs (by rw [h2, ← hq x u]; exact h s)
      exact hc1 ⟨((s, (Θ u x).1.2), (Θ u x).2), by_contra fun h => hs (hVL _ h), rfl⟩
    have hy : ∀ u, HasDerivAt (fun u => (Θ u x).1.1) (SlideAlongArc.cutoff (Θ u x).1.1) u := by
      intro u
      have h := (ContinuousLinearMap.fst ℝ ℝ Q).hasFDerivAt.comp_hasDerivAt u (hcomp x u)
      simp only [ContinuousLinearMap.coe_fst', hstay, mul_one] at h
      exact h
    have h := SlideAlongArc.eq_add_of_hasDerivAt_cutoff hy (t := t) (by simpa [h0] using hx1)
      (by simpa [h0] using ht)
    refine Prod.ext ?_ (hq x t)
    simpa [h0] using h
  -- the move
  set τ := Real.smoothTransition
  have hτ : ∀ u, τ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  let f : (ℝ × Q) × Y → Y := fun a => (Θ (τ a.1.1) ((0, a.1.2), a.2)).2
  let g : (ℝ × Q) × Y → Y := fun a => (Θ (-τ a.1.1) ((τ a.1.1, a.1.2), a.2)).2
  have hτs : ContMDiff K' 𝓘(ℝ, ℝ) ∞ fun a : (ℝ × Q) × Y => τ a.1.1 :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).contMDiff.comp contMDiff_fst
  have hrest' : ∀ q y, (∀ s, V ((s, q), y) = 0) →
      ∀ u, f ((u, q), y) = y ∧ g ((u, q), y) = y :=
    fun q y h u => ⟨hrest ((0, q), y) h _, hrest ((τ u, q), y) h _⟩
  refine ⟨⟨f, g, ?_, ?_, ?_, ?_, pr '' S |>.image Prod.snd, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact contMDiff_snd.comp (hΘ.comp (hτs.prodMk
      (((contDiff_const.prodMk contDiff_snd).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)))
  · exact contMDiff_snd.comp (hΘ.comp (hτs.neg.prodMk
      ((((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd).contMDiff.comp
        contMDiff_fst).prodMk contMDiff_snd)))
  · rintro ⟨u, q⟩ y
    by_cases h : ∀ s, V ((s, q), y) = 0
    · rw [(hrest' q y h u).1, (hrest' q y h u).2]
    · push Not at h
      have h1 := hmove ((0, q), y) h ⟨le_rfl, zero_le_one⟩ (τ u) (by simpa using hτ u)
      simp only [zero_add] at h1
      change (Θ (-τ u) ((τ u, q), (Θ (τ u) ((0, q), y)).2)).2 = y
      rw [← h1, Prod.mk.eta, ← hadd, neg_add_cancel, h0]
  · rintro ⟨u, q⟩ y
    by_cases h : ∀ s, V ((s, q), y) = 0
    · rw [(hrest' q y h u).2, (hrest' q y h u).1]
    · push Not at h
      have h1 := hmove ((τ u, q), y) h (hτ u) (-τ u) (by simp)
      simp only [add_neg_cancel] at h1
      change (Θ (τ u) ((0, q), (Θ (-τ u) ((τ u, q), y)).2)).2 = y
      rw [← h1, Prod.mk.eta, ← hadd, add_neg_cancel, h0]
  · exact (hSc.image hpr.continuous).image continuous_snd
  · rintro ⟨u, q⟩ y hy
    refine (hrest' q y (fun s => by_contra fun h => hy ?_) u).1
    exact ⟨(q, y), ⟨((s, q), y), Or.inl (by_contra fun h' => h (hVL _ h')), rfl⟩, rfl⟩
  · intro q y
    change (Θ (τ 0) ((0, q), y)).2 = y
    rw [show τ 0 = 0 from Real.smoothTransition.zero, h0]
  · intro q z hz u
    let ℓ : ℝ → (ℝ × Q) × N := fun s => ((s, q), z)
    have hℓ : Continuous ℓ := by fun_prop
    obtain ⟨ε, hε, hε'⟩ : ∃ ε > 0, ∀ s ∈ Ioo (-ε) (1 + ε), ℓ s ∈ O ∧ s ∈ Icc (-1 : ℝ) 2 := by
      obtain ⟨δ, hδ, hδ'⟩ := isCompact_Icc.exists_thickening_subset_open
        (hO.preimage hℓ) (fun s hs => hCO (hz s hs))
      refine ⟨min δ 1, lt_min hδ one_pos, fun s hs => ⟨hδ' ?_,
        by linarith [hs.1, min_le_right δ 1], by linarith [hs.2, min_le_right δ 1]⟩⟩
      rw [Metric.mem_thickening_iff]
      refine ⟨max 0 (min 1 s), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, ?_⟩
      rw [Real.dist_eq, abs_lt]
      rcases le_total s 0 with h | h
      · rw [min_eq_right (by linarith), max_eq_left h]
        constructor <;> linarith [hs.1, min_le_left δ 1]
      rcases le_total s 1 with h' | h'
      · rw [min_eq_right h', max_eq_right h]
        constructor <;> linarith
      · rw [min_eq_left h', max_eq_right zero_le_one]
        constructor <;> linarith [hs.2, min_le_left δ 1]
    let γ : ℝ → (ℝ × Q) × Y := fun s => ((s, q), e (ℓ s))
    have hγ : IsMIntegralCurveOn γ v (Ioo (-ε) (1 + ε)) := by
      intro s hs
      obtain ⟨hsO, hsI⟩ := hε' s hs
      refine HasMFDerivAt.hasMFDerivWithinAt ?_
      have h1 := ((hasDerivAt_id s).prodMk (hasDerivAt_const s q)).hasFDerivAt.hasMFDerivAt
      have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => e (ℓ s)) s _ :=
        (((he.contMDiffAt (hU.mem_nhds (hOU hsO))).mdifferentiableAt (by simp)).hasMFDerivAt).comp s
          (h1.prodMk (hasMFDerivAt_const z s))
      refine (h1.prodMk h2).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
      obtain ⟨hmem, hval⟩ := hVO (ℓ s) hsO
      refine Prod.ext ?_ ?_
      · change (1 : ℝ) • (((1 : ℝ), (0 : Q)) : ℝ × Q) =
          (1 : ℝ) • ((SlideAlongArc.cutoff s * c (q, e (ℓ s)), 0) : ℝ × Q)
        rw [SlideAlongArc.cutoff_eq_one hsI, show c (q, e (ℓ s)) = 1 from hc1 ⟨_, hmem, rfl⟩]
        simp
      · change mfderiv (𝓘(ℝ, ℝ × Q).prod J) I e (ℓ s)
          ((1 : ℝ) • (((1 : ℝ), (0 : Q)) : ℝ × Q), (0 : E)) = (1 : ℝ) • V (γ s)
        simp only [one_smul]
        exact hval.symm
    have h := horbit γ _ _ ⟨by linarith, by linarith⟩ hγ (τ u)
      ⟨by linarith [(hτ u).1], by linarith [(hτ u).2]⟩
    change (Θ (τ u) ((0, q), e ((0, q), z))).2 = _
    rw [← h]
  · intro q y h u
    refine (hrest' q y (fun s => by_contra fun hs => ?_) u).1
    obtain ⟨z, hzU, hzy, hne⟩ := hVne _ hs
    refine hne ?_
    set w : (ℝ × Q) × N := ((s, q), z)
    have hℓ : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ × Q).prod J) (fun s' : ℝ => ((s', q), z)) s _ :=
      (((hasDerivAt_id s).prodMk (hasDerivAt_const s q)).hasFDerivAt.hasMFDerivAt).prodMk
        (hasMFDerivAt_const z s)
    have h1 := (((he.contMDiffAt (hU.mem_nhds hzU)).mdifferentiableAt (by simp)).hasMFDerivAt).comp
      s hℓ
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s' : ℝ => e ((s', q), z)) s 0 :=
      (hasMFDerivAt_const (e w) s).congr_of_eventuallyEq (h s z hzU hzy)
    have h3 := ContinuousLinearMap.ext_iff.1 (hasMFDerivAt_unique h1 h2) (1 : ℝ)
    have h4 : mfderiv (𝓘(ℝ, ℝ × Q).prod J) I e w
        ((1 : ℝ) • (((1 : ℝ), (0 : Q)) : ℝ × Q), (0 : E)) = 0 := h3
    rwa [one_smul] at h4

end StableMappingClass.EarleEells
