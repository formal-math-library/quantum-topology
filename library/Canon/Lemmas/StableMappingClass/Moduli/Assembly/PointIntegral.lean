/-
The integral of `1` over the space of three-pointed spheres.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PolarDimension
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.DiagonalSection
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.ThreePoints
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.VertexIntegrals

/-!
# The integral over the point

Only the identity fixes three points of a surface without forms, so a three-pointed sphere has one
automorphism.  It is the fibre of a family over the ball of dimension `0`, and this family is the
local universal one, as the space is a point.  So on Deligne–Mumford data the integral of `1` over
`M(0, 3)` is `1`, and with the other clauses these data have the facts used for integrals over
graphs.

## Main results

* `apply_eq_self_of_fixed_points`, `automorphismCount_zero_three`.
* `isLocalFamily_zero_three`.
* `integralFacts_of_isDeligneMumford`, `subsingleton_space_zero_three`,
  `stable_of_nonempty_space`.
-/

open Set Filter Topology Function RiemannSurface AlgebraicTopology Asymptotics Module Opposite
open CategoryTheory Simplicial ModuliIntersectionData
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

section Automorphism

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- An affine coordinate has a simple pole, also after a biholomorphism fixing the pole. -/
theorem comp_mem_polarFunctions {f : X → ℂ} {p : X} (hf : IsAffineCoordinate f p)
    (g : RiemannSurface.Biholomorph X X) (hg : g.toEquiv p = p) :
    f ∘ g.toEquiv ∈ polarFunctions (κ := Empty) Empty.elim (fun _ : Unit => p) := by
  have hgc : Continuous g.toEquiv := g.mdifferentiable_toFun.continuous
  have hgp : g.toEquiv.symm p = p := (Equiv.symm_apply_eq _).2 hg.symm
  refine ⟨fun x hx => ?_, fun _ => by simp [hg, hf.apply_pole], fun _ => ?_, fun k => k.elim⟩
  · have hxp : g.toEquiv x ≠ p := fun h => hx ⟨(), g.toEquiv.injective (hg.trans h.symm)⟩
    exact ((hf.mdifferentiableAt _ hxp).comp x
      (g.mdifferentiable_toFun x)).mdifferentiableWithinAt
  obtain ⟨w, hw, hwd, hwe⟩ := hf.inv_rightInverse
  set u : X → ℂ := fun x => (f x)⁻¹
  have hu : u p = 0 := by simp [u, hf.apply_pole]
  set φ := chartAt ℂ p
  have hu0 : Tendsto u (𝓝 p) (𝓝 0) := by
    have h : Tendsto u (𝓝 p) (𝓝 (u p)) := hf.inv_mdifferentiableAt.continuousAt.tendsto
    rwa [hu] at h
  -- the point is read off from the inverse of the coordinate
  have hback : ∀ᶠ y in 𝓝[≠] p, w (u y) = y ∧ f y ≠ 0 := by
    have hlim : Tendsto u (𝓝[≠] p) (𝓝 0) := hu0.mono_left nhdsWithin_le_nhds
    filter_upwards [hlim.eventually hwe, hf.eventually_ne_zero, self_mem_nhdsWithin]
      with y hy hy0 hyp
    have he : f (w (u y)) = f y := inv_injective hy
    refine ⟨(hf.existsUnique (f y)).unique ⟨fun h => hy0 ?_, he⟩ ⟨hyp, rfl⟩, hy0⟩
    rw [← he, h, hf.apply_pole]
  have hd : DifferentiableAt ℂ (φ ∘ g.toEquiv.symm ∘ w) 0 :=
    mdifferentiableAt_iff_differentiableAt.1
      (MDifferentiableAt.comp_of_eq (I' := 𝓘(ℂ)) 0
        ((contMDiffAt_of_mem_maximalAtlas (n := ω) (IsManifold.chart_mem_maximalAtlas p)
          (mem_chart_source ℂ p)).mdifferentiableAt (by simp))
        ((g.mdifferentiable_invFun (w 0)).comp 0 hwd) (by
          show g.toEquiv.symm (w 0) = p
          rw [hw, hgp]))
  have hlim : Tendsto g.toEquiv (𝓝[≠] p) (𝓝[≠] p) :=
    tendsto_nhdsWithin_iff.2 ⟨(hg ▸ hgc.tendsto p).mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with y hy h
         exact hy (g.toEquiv.injective ((show g.toEquiv y = p from h).trans hg.symm))⟩
  have hO : IsBigO (𝓝[≠] p) (fun y => φ y - φ p) (fun y => u (g.toEquiv y)) := by
    have hz : Tendsto (fun y => u (g.toEquiv y)) (𝓝[≠] p) (𝓝 0) :=
      (hu0.mono_left nhdsWithin_le_nhds).comp hlim
    refine (hd.isBigO_sub.comp_tendsto hz).congr' ?_ (Eventually.of_forall fun y => sub_zero _)
    filter_upwards [hlim.eventually hback] with y hy
    simp only [Function.comp_apply]
    rw [hy.1, hw, hgp, Equiv.symm_apply_apply]
  refine (hO.mul (isBigO_refl (f ∘ g.toEquiv) _)).trans (IsBigO.of_bound 1 ?_)
  filter_upwards [hlim.eventually hback] with y hy
  simp [u, inv_mul_cancel₀ hy.2]

/-- **Only the identity fixes three points** of a connected compact surface without holomorphic
forms. -/
theorem apply_eq_self_of_fixed_points [CompactSpace X] [ConnectedSpace X]
    (h0 : finrank ℂ (holomorphicOneForms X) = 0) (g : RiemannSurface.Biholomorph X X) {p q r : X}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hp : g.toEquiv p = p) (hq : g.toEquiv q = q)
    (hr : g.toEquiv r = r) (x : X) : g.toEquiv x = x := by
  classical
  obtain ⟨f, hf⟩ := exists_isAffineCoordinate h0 p
  set P : Unit → X := fun _ => p
  let S := polarFunctions (κ := Empty) Empty.elim P
  have hfin : Module.Finite ℂ (holomorphicOneForms X) := inferInstance
  have hdim : finrank ℂ S = 2 := by
    have h := finrank_polarFunctions_add_finrank_formValues (p := P)
      (Function.injective_of_subsingleton _)
    have h1 := (formValues P).finrank_range_le
    have h2 : Nat.card (ConnectedComponents X) = 1 :=
      Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨.mk p⟩⟩
    rw [Fintype.card_unit, h2] at h
    show finrank ℂ (polarFunctions (κ := Empty) Empty.elim P) = 2
    omega
  have hone : (range P)ᶜ.indicator (fun _ => (1 : ℂ)) ∈ S :=
    (indicator_mem_polarFunctions (f := fun _ => (1 : ℂ)) (p := P)
      (fun _ _ => mdifferentiableAt_const) (a := fun _ => 0) fun _ => by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      simpa [P] using ((continuous_id (X := ℂ)).fun_sub
        (continuous_const (y := chartAt ℂ p p))).tendsto (chartAt ℂ p p)).1
  have hmem : f ∈ S := comp_mem_polarFunctions hf (biholRefl X) rfl
  have hmem' : f ∘ g.toEquiv ∈ S := comp_mem_polarFunctions hf g hp
  have hne : f q ≠ f r := fun h =>
    hqr ((hf.existsUnique (f r)).unique ⟨hpq.symm, h⟩ ⟨hpr.symm, rfl⟩)
  -- a function of the space is determined by its values at the two other points
  let ev : S →ₗ[ℂ] ℂ × ℂ :=
    (((LinearMap.proj q : (X → ℂ) →ₗ[ℂ] ℂ)).prod (LinearMap.proj r)).comp S.subtype
  have hsurj : Surjective ev := fun z => by
    refine ⟨((z.1 - z.2) / (f q - f r)) • ⟨f, hmem⟩ +
      (z.1 - (z.1 - z.2) / (f q - f r) * f q) • ⟨_, hone⟩, ?_⟩
    have hq' : q ∈ (range P)ᶜ := fun ⟨_, h⟩ => hpq h
    have hr' : r ∈ (range P)ᶜ := fun ⟨_, h⟩ => hpr h
    have h1 := indicator_of_mem hq' (fun _ => (1 : ℂ))
    have h2 := indicator_of_mem hr' (fun _ => (1 : ℂ))
    have hd := sub_ne_zero.2 hne
    ext <;> simp [ev, h1, h2]
    field_simp
    ring
  have hinj : Injective ev :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hdim])).2 hsurj
  have heq : f ∘ g.toEquiv = f := congrArg Subtype.val (@hinj ⟨_, hmem'⟩ ⟨_, hmem⟩
    (Prod.ext (congrArg f hq) (congrArg f hr)))
  rcases eq_or_ne x p with rfl | hx
  · exact hp
  · exact (hf.existsUnique (f x)).unique
      ⟨fun h => hx (g.toEquiv.injective (h.trans hp.symm)), congrFun heq x⟩ ⟨hx, rfl⟩

end Automorphism

/-- **A three-pointed curve of genus zero has only the trivial automorphism.** -/
theorem automorphismCount_zero_three (C : StableNodalCurve 0 3) : C.automorphismCount = 1 := by
  have := C.compactSpace
  have := connectedSpace_carrier_of_nodes_eq_zero C (smooth_of_zero_three C).1
  have key : ∀ e : RiemannSurface.Biholomorph C.carrier C.carrier,
      (∀ i, e.toEquiv (C.mark i) = C.mark i) → e = biholRefl C.carrier := fun e he =>
    biholomorph_toEquiv_injective (Equiv.ext fun x => apply_eq_self_of_fixed_points
      (smooth_of_zero_three C).2 e (C.injective_mark.ne (show (0 : Fin 3) ≠ 1 by decide))
      (C.injective_mark.ne (show (0 : Fin 3) ≠ 2 by decide))
      (C.injective_mark.ne (show (1 : Fin 3) ≠ 2 by decide)) (he 0) (he 1) (he 2) x)
  exact Nat.card_eq_one_iff_unique.2
    ⟨⟨fun e e' => Subtype.ext ((key _ e.2).trans (key _ e'.2).symm)⟩,
      ⟨⟨biholRefl _, fun _ => rfl⟩⟩⟩

section LineModel

variable (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X]

/-- A Riemann surface as a manifold modelled on `ℂ¹`. -/
abbrev lineChartedSpace : ChartedSpace (Fin 1 → ℂ) X :=
  letI : ChartedSpace (Fin 1 → ℂ) ℂ :=
    (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm.toHomeomorph.toOpenPartialHomeomorph
      |>.singletonChartedSpace (by simp)
  ChartedSpace.comp (Fin 1 → ℂ) ℂ X

/-- The transition maps in the model `ℂ¹` are holomorphic. -/
theorem isManifold_lineChartedSpace [RiemannSurface X] :
    @IsManifold ℂ _ (Fin 1 → ℂ) _ _ _ _ 𝓘(ℂ, Fin 1 → ℂ) ω X _ (lineChartedSpace X) := by
  let := lineChartedSpace X
  set L := (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨φ, hφ, l, hl, rfl⟩ ⟨ψ, hψ, l', hl', rfl⟩
  obtain rfl : l = L.toHomeomorph.toOpenPartialHomeomorph := hl
  obtain rfl : l' = L.toHomeomorph.toOpenPartialHomeomorph := hl'
  have h : ContDiffOn ℂ ω (ψ ∘ φ.symm) (φ.target ∩ φ.symm ⁻¹' ψ.source) :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas hψ)).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hφ)).mono
          inter_subset_left) inter_subset_right)
  refine ((L.contDiff.comp_contDiffOn (h.comp L.symm.contDiff.contDiffOn
    (mapsTo_preimage _ _))).mono ?_).congr fun y _ => rfl
  rintro y ⟨⟨⟨-, h₁⟩, h₂, -⟩, -⟩
  exact ⟨h₁, h₂⟩

/-- The identity to the model `ℂ¹` has the linear equivalence as derivative. -/
theorem hasMFDerivAt_id_lineModel [RiemannSurface X] (x : X) :
    letI := lineChartedSpace X
    HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ, Fin 1 → ℂ) (id : X → X) x
      ((ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm : ℂ →L[ℂ] Fin 1 → ℂ) := by
  let := lineChartedSpace X
  refine ⟨continuousAt_id, ?_⟩
  simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
    modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe, range_id]
  set L := (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm
  refine (L.hasFDerivAt.congr_of_eventuallyEq ?_).hasFDerivWithinAt
  filter_upwards [(chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x)] with z hz
  exact congrArg L ((chartAt ℂ x).right_inv hz)

end LineModel

/-- **A three-pointed curve of genus zero is the local universal family** of its space. -/
theorem isLocalFamily_zero_three (B : StableNodalCurve 0 3) :
    StableNodalCurve.IsLocalFamily 0 (fun _ => StableNodalCurve.Moduli.mk B) fun _ => B := by
  have := subsingleton_moduli_zero_three
  let : ChartedSpace (Fin (0 + 1) → ℂ) B.carrier := lineChartedSpace B.carrier
  refine ⟨⟨⟨⟨Subsingleton.elim _ _⟩, fun a b _ => Subsingleton.elim a b⟩, ?_⟩, fun _ => rfl,
    fun _ => (smooth_of_zero_three B).1, B.carrier, inferInstance, inferInstance,
    this, isManifold_lineChartedSpace B.carrier, fun _ => 0,
    fun j _ => B.mark j, fun _ => id, ?_, mdifferentiable_const,
    fun _ v => ⟨0, funext fun k => k.elim0⟩, fun K hK _ => ?_,
    fun j => ⟨mdifferentiableOn_const, fun b _ => Subsingleton.elim _ _⟩,
    fun b => ⟨fun x => (hasMFDerivAt_id_lineModel B.carrier x).mdifferentiableAt,
      injective_id, fun x => ?_, ?_, fun j => rfl⟩⟩
  · rw [show range (fun _ : Metric.ball (0 : Fin 0 → ℂ) 1 => StableNodalCurve.Moduli.mk B) = univ
      from eq_univ_of_forall fun x => ⟨⟨0, Metric.mem_ball_self one_pos⟩, Subsingleton.elim _ x⟩]
    exact isOpen_univ
  · rintro _ ⟨p, rfl⟩
    exact Metric.mem_ball_self one_pos
  · have := B.compactSpace
    exact (hK.isClosed.preimage continuous_const).isCompact
  · let := lineChartedSpace B.carrier
    rw [(hasMFDerivAt_id_lineModel B.carrier x).mfderiv]
    exact (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm.injective
  · ext p
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ => ⟨p, rfl⟩⟩

variable {M : ModuliIntersectionData.{1}}

/-- Deligne–Mumford data have one point in `M(0, 3)`. -/
theorem subsingleton_space_zero_three (hM : M.IsDeligneMumford) : Subsingleton (M.space 0 3) := by
  obtain ⟨e, -⟩ := hM
  have := subsingleton_moduli_zero_three
  exact (e 0 3).injective.subsingleton

/-- The non-empty spaces of Deligne–Mumford data are stable. -/
theorem stable_of_nonempty_space (hM : M.IsDeligneMumford) (g n : ℕ)
    (h : Nonempty (M.space g n)) : 2 < 2 * g + n := by
  obtain ⟨e, -⟩ := hM
  by_contra hlt
  exact (isEmpty_moduli_of_le_two (g := g) (n := n) (not_lt.1 hlt)).false (e g n h.some)

/-- **The facts about the integrals** hold on Deligne–Mumford data. -/
theorem integralFacts_of_isDeligneMumford (hM : M.IsDeligneMumford) : IntegralFacts M := by
  have hsub := subsingleton_space_zero_three hM
  obtain ⟨e, -, -, -, -, -, hint, hprod, -⟩ := hM
  refine ⟨fun g n h => (hint g n h).1, hprod, ?_⟩
  obtain ⟨B, -⟩ := exists_threePointedSphere
  let x : M.space 0 3 := (e 0 3).symm (.mk B)
  have hc := (hint 0 3 (by norm_num)).2 _ _ (isLocalFamily_zero_three B) (fun _ => 0)
    ⟨fun _ => Metric.mem_ball_self one_pos, ⟨fun _ => 1, fun _ => one_pos, by simp,
      funext fun k => (k : Fin 0).elim0⟩, by simp⟩
    ((TopCat.toSSetObjEquiv _ _).symm (ContinuousMap.const _ x))
    (fun _ _ => Subsingleton.elim _ _)
    (constantCocycle ℂ (M.space 0 3) (1 : ℂ)) (by
      refine funext fun w => ?_
      exact absurd (Subsingleton.elim _ _)
        ((TopCat.toSSetObjEquiv (TopCat.of _) _ w (stdSimplex.vertex 0)).2))
  rw [automorphismCount_zero_three, Nat.cast_one, mul_one] at hc
  exact hc

end StableMappingClass.Moduli
