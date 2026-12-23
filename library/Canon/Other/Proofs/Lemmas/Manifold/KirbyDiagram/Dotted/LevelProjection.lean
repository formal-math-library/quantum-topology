import Canon.Other.Proofs.Lemmas.Manifold.InjectiveLocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Equivariant
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.LevelTime

/-!
# Reading a regular level along the orbits

In dimension four a parametrised regular level of a function with a gradient-like field, followed
by the flow, is a product chart of the points whose orbits reach it. So sections of the flow
reaching the level are carried along the orbits diffeomorphically into the parameter manifold.

## Main definitions

* `Canon.levelCrossing f φ c ι`: the parameter of the crossing of an orbit with the level.

## Main results

* `Canon.IsLevelParametrisation.isLocalDiffeomorph_flow`, `injective_flow`,
  `isLocalDiffeomorphAt_levelCrossing_comp`.
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold ContDiff Topology

namespace Canon

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

omit [T2Space M] [IsManifold (𝓡 3) ∞ N] in
/-- The orbits through a smooth section are smooth in time and point. -/
theorem contMDiffAt_flowSection {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M}
    (hφ : IsFlowOf φ X) {g : N → M} {q : N} (hg : ContMDiffAt (𝓡 3) (𝓡 4) ∞ g q) (t : ℝ) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ (fun z : ℝ × N => φ z.1 (g z.2)) (t, q) :=
  hφ.contMDiff.contMDiffAt.comp (t, q)
    (contMDiffAt_fst.prodMk (hg.comp (t, q) contMDiffAt_snd))

omit [T2Space M] [IsManifold (𝓡 3) ∞ N] in
/-- The differential of the orbits through a section, at time zero. -/
theorem differential_flowSection {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M}
    (hφ : IsFlowOf φ X) {g : N → M} {q : N} (hg : ContMDiffAt (𝓡 3) (𝓡 4) ∞ g q) (a : ℝ)
    (w : EuclideanSpace ℝ (Fin 3)) :
    differential (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) (fun z : ℝ × N => φ z.1 (g z.2)) (0, q) (a, w) =
      a • X (g q) + differential (𝓡 3) (𝓡 4) g q w := by
  refine (mfderiv_prod_eq_add_apply (p := ((0 : ℝ), q)) (v := (a, w))
    ((contMDiffAt_flowSection hφ hg 0).mdifferentiableAt (by simp))).trans ?_
  have h1 := (hφ.isIntegralCurve (g q) 0).mfderiv
  simp only [h1, hφ.map_zero]
  congr 1
  exact congrArg (fun k => mfderiv (𝓡 3) (𝓡 4) k q w) (funext fun z => hφ.map_zero (g z))

/-- A parametrisation `ι` of the regular level `c` of a smooth function with a gradient-like field
and its flow. -/
structure IsLevelParametrisation (f : M → ℝ) (X : M → EuclideanSpace ℝ (Fin 4))
    (φ : ℝ → M → M) (c : ℝ) (ι : N → M) : Prop where
  /-- The field is gradient-like. -/
  isGradientLike : IsGradientLike f X
  /-- The flow of the field. -/
  isFlow : IsFlowOf φ X
  /-- The function is smooth. -/
  contMDiff_height : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f
  /-- The level is regular. -/
  ne_level : ∀ p, IsCriticalPoint (𝓡 4) f p → f p ≠ c
  /-- The parametrisation is smooth. -/
  contMDiff : ContMDiff (𝓡 3) (𝓡 4) ∞ ι
  /-- It is injective. -/
  injective : Injective ι
  /-- It is an immersion. -/
  injective_differential : ∀ y, Injective (differential (𝓡 3) (𝓡 4) ι y)
  /-- It fills the level. -/
  range_eq : range ι = f ⁻¹' {c}

/-- The parameter of the point where the orbit of `x` crosses the level. -/
def levelCrossing [Nonempty N] (f : M → ℝ) (φ : ℝ → M → M) (c : ℝ) (ι : N → M) (x : M) : N :=
  invFun ι (φ (levelTime f φ c x) x)

namespace IsLevelParametrisation

variable {f : M → ℝ} {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {c : ℝ} {ι : N → M}
  (h : IsLevelParametrisation f X φ c ι)
include h

omit [T2Space M] [IsManifold (𝓡 3) ∞ N] in
/-- The parameters lie on the level. -/
theorem apply_eq (y : N) : f (ι y) = c :=
  (h.range_eq ▸ mem_range_self y : ι y ∈ f ⁻¹' {c})

omit [IsManifold (𝓡 3) ∞ N] in
/-- The crossing time of the point a time `t` after the level. -/
theorem levelTime_flow (t : ℝ) (y : N) : levelTime f φ c (φ t (ι y)) = -t :=
  h.isGradientLike.levelTime_eq h.isFlow h.contMDiff_height h.ne_level
    (by rw [h.isFlow.neg_apply, h.apply_eq])

omit [T2Space M] [IsManifold (𝓡 3) ∞ N] in
/-- The level followed by the flow. -/
theorem contMDiff_flow :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ fun z : ℝ × N => φ z.1 (ι z.2) :=
  h.isFlow.contMDiff.comp (contMDiff_fst.prodMk (h.contMDiff.comp contMDiff_snd))

omit [IsManifold (𝓡 3) ∞ N] in
/-- The level followed by the flow is injective. -/
theorem injective_flow : Injective fun z : ℝ × N => φ z.1 (ι z.2) := by
  rintro ⟨s, y⟩ ⟨t, z⟩ (e : φ s (ι y) = φ t (ι z))
  have hst : s = t := by simpa [h.levelTime_flow] using congrArg (levelTime f φ c) e
  subst hst
  have := congrArg (φ (-s)) e
  rw [h.isFlow.neg_apply, h.isFlow.neg_apply] at this
  rw [h.injective this]

omit [T2Space M] [IsManifold (𝓡 3) ∞ N] in
/-- The differential of the followed level at time zero. -/
theorem differential_flow (y : N) (a : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    differential (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) (fun z : ℝ × N => φ z.1 (ι z.2)) (0, y) (a, w) =
      a • X (ι y) + differential (𝓡 3) (𝓡 4) ι y w :=
  differential_flowSection h.isFlow (h.contMDiff y) a w

omit [T2Space M] in
/-- The level followed by the flow is a local diffeomorphism. -/
theorem isLocalDiffeomorph_flow :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ fun z : ℝ × N => φ z.1 (ι z.2) := by
  rintro ⟨t, y⟩
  have h0 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞
      (fun z : ℝ × N => φ z.1 (ι z.2)) (0, y) := by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
      BoundarylessManifold.isInteriorPoint univ_mem h.contMDiff_flow.contMDiffOn ?_
    set D := differential (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) (fun z : ℝ × N => φ z.1 (ι z.2)) (0, y)
    have hinj : Injective D := by
      refine (injective_iff_map_eq_zero D).2 fun v hv => ?_
      obtain ⟨a, w⟩ := v
      rw [h.differential_flow] at hv
      have hc : differential (𝓡 3) 𝓘(ℝ, ℝ) (f ∘ ι) y = 0 := by
        rw [show f ∘ ι = fun _ => c from funext h.apply_eq]
        exact mfderiv_const
      have hchain : differential (𝓡 4) 𝓘(ℝ, ℝ) f (ι y) (differential (𝓡 3) (𝓡 4) ι y w) = 0 := by
        rw [differential_comp (h.contMDiff_height.mdifferentiable (by simp) _)
          (h.contMDiff.mdifferentiable (by simp) y)] at hc
        exact DFunLike.congr_fun hc w
      have hpos := h.isGradientLike.2.1 (ι y) fun hy => h.ne_level _ hy (h.apply_eq y)
      have := congrArg (differential (𝓡 4) 𝓘(ℝ, ℝ) f (ι y)) hv
      rw [map_add, map_smul, map_zero, hchain, add_zero, smul_eq_mul, mul_eq_zero] at this
      obtain rfl := this.resolve_right hpos.ne'
      rw [zero_smul, zero_add] at hv
      simp [(injective_iff_map_eq_zero _).1 (h.injective_differential y) w hv]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := D.toLinearMap) (by simp)).1 hinj⟩
  -- move to the other times by the time map
  have hshift : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun z : ℝ × N => (z.1 - t, z.2)) (t, y) := by
    let e : (ℝ × N) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × N) :=
      { toFun := fun z => (z.1 - t, z.2)
        invFun := fun z => (z.1 + t, z.2)
        left_inv := fun z => by simp
        right_inv := fun z => by simp
        contMDiff_toFun := (contMDiff_fst.sub contMDiff_const).prodMk contMDiff_snd
        contMDiff_invFun := (contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd }
    exact e.isLocalDiffeomorph _
  have h0' : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞
      (fun z : ℝ × N => φ z.1 (ι z.2)) (t - t, y) := by rwa [sub_self]
  refine ((hshift.comp (K := 𝓡 4) (P := M) h0').comp (K := 𝓡 4) (P := M)
    (h.isFlow.isLocalDiffeomorph_time t _)).congr_of_eventuallyEq (.of_forall fun z => ?_)
  simp only [comp_apply, ← h.isFlow.map_add, add_sub_cancel]

omit [T2Space M] [IsManifold (𝓡 3) ∞ N] in
/-- An orbit reaching the level is that of its crossing. -/
theorem flow_levelCrossing [Nonempty N] {x : M} (hx : x ∈ levelReach f φ c) :
    φ (-levelTime f φ c x) (ι (levelCrossing f φ c ι x)) = x := by
  have hmem : φ (levelTime f φ c x) x ∈ range ι := h.range_eq ▸ apply_levelTime hx
  rw [levelCrossing, invFun_eq hmem, h.isFlow.neg_apply]

omit [IsManifold (𝓡 3) ∞ N] in
/-- The crossing of the point a time `t` after the level. -/
theorem levelCrossing_flow [Nonempty N] (t : ℝ) (y : N) :
    levelCrossing f φ c ι (φ t (ι y)) = y := by
  rw [levelCrossing, h.levelTime_flow, h.isFlow.neg_apply, leftInverse_invFun h.injective]

omit [IsManifold (𝓡 3) ∞ N] in
/-- The crossing is the same along an orbit. -/
theorem levelCrossing_flow_of_mem [Nonempty N] {x : M} (hx : x ∈ levelReach f φ c) (t : ℝ) :
    levelCrossing f φ c ι (φ t x) = levelCrossing f φ c ι x := by
  conv_lhs => rw [← h.flow_levelCrossing hx, ← h.isFlow.map_add]
  exact h.levelCrossing_flow _ _

omit [T2Space M] [IsManifold (𝓡 3) ∞ N] in
/-- Points with the same crossing lie on one orbit. -/
theorem exists_flow_eq [Nonempty N] {x x' : M} (hx : x ∈ levelReach f φ c)
    (hx' : x' ∈ levelReach f φ c)
    (he : levelCrossing f φ c ι x = levelCrossing f φ c ι x') : ∃ t, φ t x = x' :=
  ⟨-levelTime f φ c x' + levelTime f φ c x, by
    have h1 := h.flow_levelCrossing hx
    rw [he] at h1
    calc φ (-levelTime f φ c x' + levelTime f φ c x) x
        = φ (-levelTime f φ c x' + levelTime f φ c x)
            (φ (-levelTime f φ c x) (ι (levelCrossing f φ c ι x'))) := by rw [h1]
      _ = x' := by rw [← h.isFlow.map_add, add_neg_cancel_right, h.flow_levelCrossing hx']⟩

/-- A section of the orbits reaching the level is carried diffeomorphically onto the level. -/
theorem isLocalDiffeomorphAt_levelCrossing_comp [Nonempty N] {F H : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H]
    {J : ModelWithCorners ℝ F H} [J.Boundaryless] {P : Type*} [TopologicalSpace P]
    [ChartedSpace H P] [IsManifold J ∞ P] {g : P → M} {q : P}
    (hg : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) (𝓡 4) ∞ (fun z : ℝ × P => φ z.1 (g z.2)) (0, q))
    (hq : g q ∈ levelReach f φ c) :
    IsLocalDiffeomorphAt J (𝓡 3) ∞ (fun r => levelCrossing f φ c ι (g r)) q := by
  set Φ : ℝ × N → M := fun z => φ z.1 (ι z.2) with hΦ
  have hreach : ∀ {x}, x ∈ levelReach f φ c →
      invFun Φ x = (-levelTime f φ c x, levelCrossing f φ c ι x) := fun {x} hx => by
    conv_lhs => rw [show x = Φ (-levelTime f φ c x, levelCrossing f φ c ι x) from
      (h.flow_levelCrossing hx).symm]
    exact leftInverse_invFun h.injective_flow _
  have hrange : φ 0 (g q) ∈ range Φ :=
    ⟨(-levelTime f φ c (g q), levelCrossing f φ c ι (g q)),
      (h.flow_levelCrossing hq).trans (h.isFlow.map_zero _).symm⟩
  have hinv : IsLocalDiffeomorphAt (𝓡 4) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (invFun Φ) (φ 0 (g q)) :=
    ⟨(h.isLocalDiffeomorph_flow.toPartialDiffeomorphOfInjective h.injective_flow).symm, hrange,
      fun _ _ => rfl⟩
  have hgs : ContMDiffAt J (𝓡 4) ∞ g q :=
    (hg.contMDiffAt.comp q ((contMDiffAt_const (c := (0 : ℝ))).prodMk contMDiffAt_id))
      |>.congr_of_eventuallyEq (.of_forall fun r => (h.isFlow.map_zero (g r)).symm)
  obtain ⟨Ψ, hΨq, hΨeq⟩ := hg
  have hg : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) (𝓡 4) ∞ (fun z : ℝ × P => φ z.1 (g z.2))
    (0, q) := ⟨Ψ, hΨq, hΨeq⟩
  have hsm : ∀ r, ((0 : ℝ), r) ∈ Ψ.source → ContMDiffAt J (𝓡 4) ∞ g r := fun r hr =>
    ((IsLocalDiffeomorphAt.contMDiffAt ⟨Ψ, hr, hΨeq⟩).comp r
      ((contMDiffAt_const (c := (0 : ℝ))).prodMk contMDiffAt_id))
      |>.congr_of_eventuallyEq (.of_forall fun r => (h.isFlow.map_zero (g r)).symm)
  obtain ⟨U, hU, hUo, hqU⟩ := eventually_nhds_iff.1 ((hgs.continuousAt.eventually
    ((h.isGradientLike.isOpen_levelReach h.isFlow h.contMDiff_height h.ne_level).mem_nhds hq)).and
      ((((continuous_const.prodMk continuous_id).tendsto q).eventually
        (Ψ.open_source.mem_nhds hΨq)).mono hsm))
  set T : P → ℝ := fun r => levelTime f φ c (g r)
  set Q : P → N := fun r => levelCrossing f φ c ι (g r)
  have hT : ContMDiffOn J 𝓘(ℝ, ℝ) ∞ T U := fun r hr =>
    (((h.isGradientLike.contMDiffOn_levelTime h.isFlow h.contMDiff_height h.ne_level).contMDiffAt
      ((h.isGradientLike.isOpen_levelReach h.isFlow h.contMDiff_height h.ne_level).mem_nhds
        (hU r hr).1)).comp r (hU r hr).2).contMDiffWithinAt
  have hQ : ContMDiffOn J (𝓡 3) ∞ Q U := fun r hr => by
    have hr' : g r ∈ range Φ := ⟨(-levelTime f φ c (g r), levelCrossing f φ c ι (g r)),
      h.flow_levelCrossing (hU r hr).1⟩
    have hinv' : ContMDiffAt (𝓡 4) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (invFun Φ) (g r) :=
      (IsLocalDiffeomorphAt.contMDiffAt
        ⟨(h.isLocalDiffeomorph_flow.toPartialDiffeomorphOfInjective h.injective_flow).symm, hr',
          fun _ _ => rfl⟩)
    refine (((contMDiffAt_snd.comp (g r) hinv').comp r (hU r hr).2).congr_of_eventuallyEq
      ?_).contMDiffWithinAt
    filter_upwards [hUo.mem_nhds hr] with r' hr'
    simp only [comp_apply, hreach (hU r' hr').1, Q]
  -- the product map in which the section is a graph
  have hW : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun z : ℝ × P => (z.1 - T z.2, Q z.2)) (0, q) := by
    refine (hg.comp (K := 𝓘(ℝ, ℝ).prod (𝓡 3)) (P := ℝ × N) hinv).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_snd.tendsto ((0 : ℝ), q)).eventually (hUo.mem_nhds hqU)] with z hz
    have hmem := (hU _ hz).1
    rw [comp_apply, hreach ((h.isFlow.flow_mem_levelReach_iff _).2 hmem),
      h.isGradientLike.levelTime_flow h.isFlow h.contMDiff_height h.ne_level hmem,
      h.levelCrossing_flow_of_mem hmem, neg_sub]
  refine isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
    BoundarylessManifold.isInteriorPoint (hUo.mem_nhds hqU) hQ ?_
  have hb := bijective_differential hW (by simp)
  set Q' := differential J (𝓡 3) Q q
  set T' := differential J 𝓘(ℝ, ℝ) T q
  have hd : ∀ a w, differential (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (fun z : ℝ × P => (z.1 - T z.2, Q z.2)) (0, q) (a, w) = (a - T' w, Q' w) := fun a w => by
    have hsnd := hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := J) ((0 : ℝ), q)
    have h1 := ((hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := J) ((0 : ℝ), q)).sub
      (((hT.contMDiffAt (hUo.mem_nhds hqU)).mdifferentiableAt
        (by simp)).hasMFDerivAt.comp ((0 : ℝ), q) hsnd)).prodMk
      (((hQ.contMDiffAt (hUo.mem_nhds hqU)).mdifferentiableAt
        (by simp)).hasMFDerivAt.comp ((0 : ℝ), q) hsnd)
    exact DFunLike.congr_fun h1.mfderiv ((a, w) : ℝ × F)
  refine ⟨(injective_iff_map_eq_zero Q').2 fun w hw => ?_, fun w => ?_⟩
  · exact congrArg Prod.snd (hb.1 (a₁ := ((T' w, w) : ℝ × F)) (a₂ := 0)
      (by rw [hd, map_zero, hw, sub_self]; rfl))
  · obtain ⟨⟨a, u⟩, hu⟩ := hb.2 ((0, w) : ℝ × EuclideanSpace ℝ (Fin 3))
    rw [hd] at hu
    exact ⟨u, congrArg Prod.snd hu⟩

end IsLevelParametrisation

end Canon

end
