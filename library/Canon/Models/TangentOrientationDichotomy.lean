import Canon.Geometry.Manifold.Bordism.Cobordism
import Canon.Models.TangentManifoldOrientation
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Tangent orientations: the two orientations of a connected manifold, and push-forwards

Facts about `TangentOrientation` and `TangentOrientation.IsPreservedBy` used by the tests of
`Canon.Geometry.Manifold.Bordism.Cobordism` and of the oriented manifold category `Or_d`:

* `TangentOrientation.eq_or_eq_neg`: on a connected manifold every tangent orientation is a given
  one or its negative;
* `TangentOrientation.isPreservedBy_iff_map`: a map preserves orientation exactly when its
  derivative, wherever it is an isomorphism, carries the orientation of the source to that of the
  target;
* `TangentOrientation.isPreservedBy_iff_det_nonneg`, `isPreservedBy_iff_det_nonpos`: in a vector
  space with constant orientations this is a condition on the sign of the Jacobian determinant.
-/

open Set Topology Module Manifold Bundle
open scoped Manifold ContDiff

noncomputable section

namespace TangentOrientation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] {m : ℕ}

omit [FiniteDimensional ℝ E] in
/-- Two tangent orientations with the same orientation at every point are equal. -/
theorem ext_toFun {o o' : TangentOrientation I M m} (h : ∀ x, o.toFun x = o'.toFun x) : o = o' := by
  obtain ⟨f, hf⟩ := o
  obtain ⟨f', hf'⟩ := o'
  obtain rfl : f = f' := funext h
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
/-- Against a basis of the tangent space, an orientation is the orientation of the basis or its
negative. -/
theorem eq_or_eq_neg_basis {x : M} (b : Basis (Fin m) ℝ (TangentSpace I x))
    (r : Orientation ℝ (TangentSpace I x) (Fin m)) : r = b.orientation ∨ r = -b.orientation :=
  have := Module.Finite.of_basis b
  Orientation.eq_or_eq_neg r b.orientation (Module.finrank_eq_card_basis b).symm


omit [FiniteDimensional ℝ E] in
/-- The rank of a tangent orientation of a nonempty manifold is the dimension of the model. -/
theorem finrank_eq [Nonempty M] (o : TangentOrientation I M m) : finrank ℝ E = m := by
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨U, hU, v, hv, s, h⟩ := o.exists_frame x
  obtain ⟨b, -, -⟩ := h x (mem_of_mem_nhds hU)
  have h1 : finrank ℝ (TangentSpace I x) = Fintype.card (Fin m) := Module.finrank_eq_card_basis b
  exact h1.trans (Fintype.card_fin m)

/-- Near a point `x₀`, a tangent orientation is read off from the chart at `x₀`: against a fixed
basis `c` of the model space there is a sign `ε ≠ 0` such that, for every `y` near `x₀`, a basis of
the tangent space at `y` is positive exactly when the determinant against `c` of its image under
the derivative at `y` of the extended chart at `x₀` has the sign of `ε`; that determinant does not
vanish. -/
theorem eventually_orientation_eq_iff (o : TangentOrientation I M m) (x₀ : M)
    (c : Basis (Fin m) ℝ E) :
    ∃ ε : ℝ, ε ≠ 0 ∧ ∀ᶠ y in 𝓝 x₀, ∀ b : Basis (Fin m) ℝ (TangentSpace I y),
      c.det (fun i => mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y (b i)) ≠ 0 ∧
        (b.orientation = o.toFun y ↔
          0 < ε * c.det (fun i => mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y (b i))) := by
  obtain ⟨U, hU, v, hv, s, h⟩ := o.exists_frame x₀
  obtain ⟨b₀, hb₀, -⟩ := h x₀ (mem_of_mem_nhds hU)
  have hS : (chartAt H x₀).source ∈ 𝓝 x₀ :=
    (chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀)
  have hV : U ∩ (chartAt H x₀).source ∈ 𝓝 x₀ := Filter.inter_mem hU hS
  have hG : ContinuousAt
      (fun y => fun i => (trivializationAt E (TangentSpace I) x₀ (v i y)).2) x₀ := by
    refine continuousAt_pi.2 fun i => ContinuousOn.continuousAt ?_ hV
    refine continuous_snd.comp_continuousOn
      ((trivializationAt E (TangentSpace I) x₀).continuousOn.comp
        ((hv i).mono inter_subset_left) ?_)
    intro y hy
    obtain ⟨b, hb, -⟩ := h y hy.1
    rw [Trivialization.mem_source, (hb i).1]
    simpa using hy.2
  have hGx : (fun i => (trivializationAt E (TangentSpace I) x₀ (v i x₀)).2) = ⇑b₀ := by
    funext i
    rw [TangentManifoldOrientation.trivializationAt_snd (v i x₀) (hb₀ i).1
      (mem_chart_source H x₀), mfderiv_extChartAt_self, (hb₀ i).2]
    rfl
  set D : M → ℝ := fun y => c.det fun i => (trivializationAt E (TangentSpace I) x₀ (v i y)).2
    with hD
  have hDc : ContinuousAt D x₀ :=
    (TangentManifoldOrientation.continuous_basis_det (E := E) c).continuousAt.comp hG
  have hD₀ : D x₀ ≠ 0 := by
    have h0 : D x₀ = c.det ⇑b₀ := congrArg (fun w => c.det w) hGx
    rw [h0]
    exact (c.isUnit_det b₀).ne_zero
  have hpos : ∀ᶠ y in 𝓝 x₀, 0 < D x₀ * D y :=
    continuousAt_const.eventually_lt (continuousAt_const.mul hDc) (mul_self_pos.2 hD₀)
  refine ⟨(if s then 1 else -1) * D x₀, mul_ne_zero (by split_ifs <;> norm_num) hD₀, ?_⟩
  filter_upwards [hpos, hU, hS] with y hy hyU hyS
  intro b
  obtain ⟨cy, hcy, hsy⟩ := h y hyU
  let L0 : E →L[ℝ] E := mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y
  let L : E →ₗ[ℝ] E := L0
  have hDy : D y = c.det fun i => L (cy i) := by
    refine congrArg (fun w => c.det w) (funext fun i => ?_)
    rw [TangentManifoldOrientation.trivializationAt_snd (v i y) (hcy i).1 hyS, (hcy i).2]
    rfl
  have key : c.det (fun i => L (b i)) = D y * cy.det b := by
    have e := congrArg (fun f : E [⋀^Fin m]→ₗ[ℝ] ℝ => f b)
      (AlternatingMap.eq_smul_basis_det cy (c.det.compLinearMap L))
    rw [hDy]
    exact e
  have hdet : cy.det b ≠ 0 := (cy.isUnit_det b).ne_zero
  have hDy0 : D y ≠ 0 := fun h0 => by rw [h0, mul_zero] at hy; exact lt_irrefl _ hy
  have hiff := Basis.orientation_eq_iff_det_pos cy b
  refine ⟨?_, ?_⟩
  · change c.det (fun i => L (b i)) ≠ 0
    rw [key]
    exact mul_ne_zero hDy0 hdet
  · change b.orientation = o.toFun y ↔ 0 < _ * c.det (fun i => L (b i))
    rw [key]
    cases s
    · have hne : cy.orientation ≠ o.toFun y := fun h1 => Bool.false_ne_true (hsy.1 h1)
      have hneg : o.toFun y = -cy.orientation :=
        (eq_or_eq_neg_basis cy (o.toFun y)).resolve_left (Ne.symm hne)
      have h3 : b.orientation = o.toFun y ↔ ¬ 0 < cy.det b := by
        rw [hneg, ← hiff]
        constructor
        · intro h1 h2
          exact Module.Ray.ne_neg_self _ (h2.trans h1)
        · intro h1
          exact (eq_or_eq_neg_basis cy b.orientation).resolve_left fun h2 => h1 h2.symm
      rw [h3]
      have h4 : (if false = true then (1 : ℝ) else -1) * D x₀ * (D y * cy.det b) =
          -(D x₀ * D y * cy.det b) := by
        rw [if_neg Bool.false_ne_true]
        ring
      rw [h4, neg_pos]
      constructor
      · intro h1
        exact mul_neg_of_pos_of_neg hy (lt_of_le_of_ne (not_lt.1 h1) hdet)
      · intro h1 h2
        exact lt_asymm h1 (mul_pos hy h2)
    · have h4 : (if true = true then (1 : ℝ) else -1) * D x₀ * (D y * cy.det b) =
          D x₀ * D y * cy.det b := by
        rw [if_pos rfl]
        ring
      rw [← hsy.2 rfl, eq_comm, hiff, h4, mul_pos_iff_of_pos_left hy]

/-- Near each point two tangent orientations agree everywhere or nowhere: the set on which they
agree is open and closed. -/
theorem eventually_eq_iff (o o' : TangentOrientation I M m) (x₀ : M) :
    ∀ᶠ y in 𝓝 x₀, (o.toFun y = o'.toFun y ↔ o.toFun x₀ = o'.toFun x₀) := by
  obtain ⟨U, hU, v, hv, s, h⟩ := o.exists_frame x₀
  obtain ⟨b₀, -, -⟩ := h x₀ (mem_of_mem_nhds hU)
  let c : Basis (Fin m) ℝ E := b₀
  obtain ⟨ε, hε, h1⟩ := eventually_orientation_eq_iff o x₀ c
  obtain ⟨ε', hε', h2⟩ := eventually_orientation_eq_iff o' x₀ c
  have key : ∀ᶠ y in 𝓝 x₀, (o.toFun y = o'.toFun y ↔ 0 < ε * ε') := by
    filter_upwards [h1, h2, hU] with y hy hy' hyU
    obtain ⟨b, -, -⟩ := h y hyU
    obtain ⟨hd, hb⟩ := hy b
    obtain ⟨-, hb'⟩ := hy' b
    generalize c.det (fun i => mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y (b i)) = t at hd hb hb'
    have h6 : (ε * t) * (ε' * t) = (ε * ε') * (t * t) := by ring
    constructor
    · intro heq
      have h3 : 0 < ε * t ↔ 0 < ε' * t := by rw [← hb, ← hb', heq]
      have h4 : 0 < (ε * t) * (ε' * t) := by
        rcases lt_or_gt_of_ne (mul_ne_zero hε hd) with h5 | h5
        · exact mul_pos_of_neg_of_neg h5 (lt_of_le_of_ne
            (not_lt.1 fun h7 => lt_asymm h5 (h3.2 h7)) (mul_ne_zero hε' hd))
        · exact mul_pos h5 (h3.1 h5)
      rw [h6] at h4
      exact (mul_pos_iff_of_pos_right (mul_self_pos.2 hd)).1 h4
    · intro hpos
      have h4 : 0 < (ε * t) * (ε' * t) := by
        rw [h6]
        exact mul_pos hpos (mul_self_pos.2 hd)
      have h3 : 0 < ε * t ↔ 0 < ε' * t :=
        ⟨fun h5 => (mul_pos_iff_of_pos_left h5).1 h4, fun h5 => (mul_pos_iff_of_pos_right h5).1 h4⟩
      have hbb : b.orientation = o.toFun y ↔ b.orientation = o'.toFun y :=
        hb.trans (h3.trans hb'.symm)
      rcases eq_or_eq_neg_basis b (o.toFun y) with h7 | h7
      · exact h7.trans (hbb.1 h7.symm)
      · have h8 : b.orientation ≠ o.toFun y := fun h9 => Module.Ray.ne_neg_self _ (h9.trans h7)
        exact h7.trans ((eq_or_eq_neg_basis b (o'.toFun y)).resolve_left
          fun h10 => h8 (hbb.2 h10.symm)).symm
  filter_upwards [key] with y hy
  exact hy.trans key.self_of_nhds.symm

/-- On a connected manifold a tangent orientation is determined up to sign: every tangent
orientation is a given one or its negative. -/
theorem eq_or_eq_neg [PreconnectedSpace M] (o o' : TangentOrientation I M m) :
    o' = o ∨ o' = o.neg := by
  have hlc : IsLocallyConstant fun y => o.toFun y = o'.toFun y :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
      (eventually_eq_iff o o' x).mono fun y hy => propext hy
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact Or.inl (ext_toFun fun x => (hM.false x).elim)
  by_cases h0 : o.toFun x₀ = o'.toFun x₀
  · exact Or.inl (ext_toFun fun y => ((hlc.apply_eq_of_preconnectedSpace y x₀).mpr h0).symm)
  · refine Or.inr (ext_toFun fun y => ?_)
    have hy : ¬ o.toFun y = o'.toFun y := fun h1 =>
      h0 ((hlc.apply_eq_of_preconnectedSpace y x₀).mp h1)
    obtain ⟨U, hU, v, hv, s, h⟩ := o.exists_frame y
    obtain ⟨b, -, -⟩ := h y (mem_of_mem_nhds hU)
    change o'.toFun y = -o.toFun y
    rcases eq_or_eq_neg_basis b (o.toFun y) with h1 | h1 <;>
      rcases eq_or_eq_neg_basis b (o'.toFun y) with h2 | h2
    · exact absurd (h1.trans h2.symm) hy
    · rw [h1, h2]
    · rw [h1, h2]
      exact (neg_neg b.orientation).symm
    · exact absurd (h1.trans h2.symm) hy

omit [FiniteDimensional ℝ E] in
/-- The negative of a tangent orientation differs from it at every point. -/
theorem neg_toFun_ne (o : TangentOrientation I M m) (x : M) : o.neg.toFun x ≠ o.toFun x :=
  fun h => Module.Ray.ne_neg_self _ h.symm

variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]

omit [FiniteDimensional ℝ E] in
/-- Preserving orientation, read on the orientations themselves: `f` preserves the pair `(o, o')`
exactly when, at every point `x` at which the derivative of `f` is a linear isomorphism `A`, the
orientation `o'` at `f x` is the image of the orientation `o` at `x` under `A`. -/
theorem isPreservedBy_iff_map (o : TangentOrientation I M m) (o' : TangentOrientation I N m)
    (f : M → N) :
    o.IsPreservedBy o' f ↔ ∀ (x : M) (A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I (f x)),
      (∀ w, A w = mfderiv I I f x w) →
        Orientation.map (Fin m) A (o.toFun x) = o'.toFun (f x) := by
  constructor
  · intro hp x A hA
    obtain ⟨U, hU, v, hv, s, h⟩ := o.exists_frame x
    obtain ⟨b, -, -⟩ := h x (mem_of_mem_nhds hU)
    have hiff := hp x b (b.map A) fun i => (b.map_apply A i).trans (hA _)
    rw [Basis.orientation_map] at hiff
    rcases eq_or_eq_neg_basis b (o.toFun x) with h1 | h1
    · rw [h1]
      exact hiff.1 h1.symm
    · have h2 : b.orientation ≠ o.toFun x := fun h3 => Module.Ray.ne_neg_self _ (h3.trans h1)
      have h4 := (eq_or_eq_neg_basis (b.map A) (o'.toFun (f x))).resolve_left fun h5 =>
        h2 (hiff.2 ((Basis.orientation_map b A).symm.trans h5.symm))
      rw [h1, Orientation.map_neg, h4, Basis.orientation_map]
  · intro hA x b b' hb
    let A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I (f x) := b.equiv b' (Equiv.refl _)
    have hAw : ∀ w, A w = mfderiv I I f x w := fun w =>
      LinearMap.congr_fun (b.ext (f₁ := (A : TangentSpace I x →ₗ[ℝ] TangentSpace I (f x)))
        (f₂ := (mfderiv I I f x : TangentSpace I x →L[ℝ] TangentSpace I (f x))) fun i => by
          change A (b i) = mfderiv I I f x (b i)
          rw [Basis.equiv_apply, hb]
          rfl) w
    have hb' : b' = b.map A := Basis.eq_of_apply_eq fun i => by
      rw [Basis.map_apply, Basis.equiv_apply]
      rfl
    rw [hb', ← hA x A hAw, Basis.orientation_map]
    exact ((Orientation.map (Fin m) A).injective.eq_iff).symm

section Model

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- In a vector space whose source and target carry the same constant orientation, a map
preserves orientation exactly when its derivative has nowhere a negative determinant. -/
theorem isPreservedBy_iff_det_nonneg (o o' : TangentOrientation 𝓘(ℝ, F) F m)
    (r : Orientation ℝ F (Fin m)) (ho : ∀ x, o.toFun x = r) (ho' : ∀ x, o'.toFun x = r)
    (f : F → F) :
    o.IsPreservedBy o' f ↔ ∀ x, 0 ≤ LinearMap.det (fderiv ℝ f x : F →ₗ[ℝ] F) := by
  have hcard : Fintype.card (Fin m) = finrank ℝ F := (Fintype.card_fin m).trans (finrank_eq o).symm
  rw [isPreservedBy_iff_map]
  constructor
  · intro h x
    by_contra hneg
    have hne : LinearMap.det (fderiv ℝ f x : F →ₗ[ℝ] F) ≠ 0 := fun h0 => hneg h0.ge
    let A : F ≃ₗ[ℝ] F := LinearMap.equivOfDetNeZero (fderiv ℝ f x : F →ₗ[ℝ] F) hne
    have h1 := h x A fun w => by
      rw [mfderiv_eq_fderiv]
      rfl
    rw [ho, ho'] at h1
    exact hneg ((Orientation.map_eq_iff_det_pos r _ hcard).1 h1).le
  · intro h x (A : F ≃ₗ[ℝ] F) hA
    have hAeq : (A : F →ₗ[ℝ] F) = (fderiv ℝ f x : F →ₗ[ℝ] F) :=
      LinearMap.ext fun w => (hA w).trans (by rw [mfderiv_eq_fderiv]; rfl)
    rw [ho, ho']
    refine (Orientation.map_eq_iff_det_pos r A hcard).2 (lt_of_le_of_ne (hAeq ▸ h x) ?_)
    exact Ne.symm (LinearEquiv.isUnit_det' A).ne_zero

/-- In a vector space whose target carries the negative of the constant orientation of the
source, a map preserves orientation exactly when its derivative has nowhere a positive
determinant. -/
theorem isPreservedBy_iff_det_nonpos (o o' : TangentOrientation 𝓘(ℝ, F) F m)
    (r : Orientation ℝ F (Fin m)) (ho : ∀ x, o.toFun x = r) (ho' : ∀ x, o'.toFun x = -r)
    (f : F → F) :
    o.IsPreservedBy o' f ↔ ∀ x, LinearMap.det (fderiv ℝ f x : F →ₗ[ℝ] F) ≤ 0 := by
  have hcard : Fintype.card (Fin m) = finrank ℝ F := (Fintype.card_fin m).trans (finrank_eq o).symm
  rw [isPreservedBy_iff_map]
  constructor
  · intro h x
    by_contra hpos
    have hne : LinearMap.det (fderiv ℝ f x : F →ₗ[ℝ] F) ≠ 0 := fun h0 => hpos h0.le
    let A : F ≃ₗ[ℝ] F := LinearMap.equivOfDetNeZero (fderiv ℝ f x : F →ₗ[ℝ] F) hne
    have h1 := h x A fun w => by
      rw [mfderiv_eq_fderiv]
      rfl
    rw [ho, ho'] at h1
    exact hpos ((Orientation.map_eq_neg_iff_det_neg r _ hcard).1 h1).le
  · intro h x (A : F ≃ₗ[ℝ] F) hA
    have hAeq : (A : F →ₗ[ℝ] F) = (fderiv ℝ f x : F →ₗ[ℝ] F) :=
      LinearMap.ext fun w => (hA w).trans (by rw [mfderiv_eq_fderiv]; rfl)
    rw [ho, ho']
    refine (Orientation.map_eq_neg_iff_det_neg r A hcard).2 (lt_of_le_of_ne (hAeq ▸ h x) ?_)
    exact (LinearEquiv.isUnit_det' A).ne_zero

end Model

end TangentOrientation
