/-
Closed Reeb orbits of an open subset.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold3.ReebVector

/-!
# Closed Reeb orbits of an open subset

A closed Reeb orbit in an open subset is one of the manifold, and it is hyperbolic in the one
exactly when it is in the other.

## Main results

* `Manifold3.Reeb.isReebOrbit_opens_iff`
* `Manifold3.Reeb.isHyperbolicOrbit_opens_iff`
-/

universe u

open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace

noncomputable section

namespace Manifold3.Reeb

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {U : Opens M}

variable (α U) in
/-- The form on an open subset. -/
abbrev formOn : (x : U) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ :=
  Manifold.pullback (𝓡 3) (𝓡 3) (Subtype.val : U → M) α

open Classical in
/-- A map of the manifold to an open subset that is the identity on the subset. -/
def retract (x : U) (m : M) : U := if h : m ∈ U then ⟨m, h⟩ else x

omit [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] in
theorem retract_val (x y : U) : retract x (y : M) = y := dif_pos y.2

omit [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] in
theorem val_retract (x : U) {m : M} (hm : m ∈ U) : (retract x m : M) = m :=
  congrArg Subtype.val (retract_val x ⟨m, hm⟩)

omit [IsManifold (𝓡 3) ∞ M] in
theorem contMDiffAt_retract (x : U) {m : M} (hm : m ∈ U) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (retract x) m := by
  refine (ContMDiffAt.subtypeVal_comp_iff U _ _).1 (contMDiffAt_id.congr_of_eventuallyEq ?_)
  filter_upwards [U.2.mem_nhds hm] with m hm
  exact val_retract x hm

omit [IsManifold (𝓡 3) ∞ M] in
theorem mdifferentiableAt_val (y : U) :
    MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : U → M) y :=
  (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero

omit [IsManifold (𝓡 3) ∞ M] in
/-- The differential of the inclusion is the identity. -/
theorem mfderiv_val_apply (y : U) (v : E3) :
    mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → M) y v = v :=
  congrArg (fun L : E3 →L[ℝ] E3 => L v) (Manifold.mfderiv_opens_subtype_val (I := 𝓡 3) U y)

omit [IsManifold (𝓡 3) ∞ M] in
theorem formOn_apply (x : U) (v : E3) : formOn α U x (fun _ => v) = α (x : M) fun _ => v :=
  (Manifold.pullback_apply _ _ _ _).trans
    (congrArg (α (x : M)) (funext fun _ => mfderiv_val_apply x v))

/-- The Reeb vectors of an open subset are those of the manifold. -/
theorem isReebVector_opens_iff (hα : Manifold.IsSmoothForm (𝓡 3) α) (x : U) (v : E3) :
    IsReebVector (formOn α U) x v ↔ IsReebVector α (x : M) v := by
  have h : ∀ w : E3, Manifold.extDeriv (𝓡 3) (formOn α U) x ![v, w] =
      Manifold.extDeriv (𝓡 3) α (x : M) ![v, w] := fun w => by
    rw [formOn, Manifold.extDeriv_pullback hα contMDiff_subtype_val]
    refine (Manifold.pullback_apply _ _ _ _).trans
      (congrArg (Manifold.extDeriv (𝓡 3) α (x : M)) (funext fun i => ?_))
    fin_cases i
    exacts [mfderiv_val_apply x v, mfderiv_val_apply x w]
  exact and_congr (Eq.congr_left (formOn_apply x v)) (forall_congr' fun w => Eq.congr_left (h w))

omit [IsManifold (𝓡 3) ∞ M] in
/-- On the open subset the differential of the map to it is the identity. -/
theorem mfderiv_retract_apply (x : U) {m : M} (hm : m ∈ U) (v : E3) :
    mfderiv (𝓡 3) (𝓡 3) (retract x) m v = v := by
  have hr : MDifferentiableAt (𝓡 3) (𝓡 3) (retract x) m :=
    (contMDiffAt_retract x hm).mdifferentiableAt (by simp)
  have h : (fun y => ((retract x y : U) : M)) =ᶠ[𝓝 m] id := by
    filter_upwards [U.2.mem_nhds hm] with m hm
    exact val_retract x hm
  have h1 := mfderiv_comp m (mdifferentiableAt_val (retract x m)) hr
  have h2 : mfderiv (𝓡 3) (𝓡 3) (fun y => ((retract x y : U) : M)) m = _ := h.mfderiv_eq
  refine (mfderiv_val_apply (retract x m) _).symm.trans ?_
  refine (congrArg (fun L : E3 →L[ℝ] E3 => L v) h1.symm).trans
    ((congrArg (fun L : E3 →L[ℝ] E3 => L v) h2).trans ?_)
  exact congrArg (fun L : E3 →L[ℝ] E3 => L v) mfderiv_id

omit [IsManifold (𝓡 3) ∞ M] in
theorem mdifferentiableAt_val_comp_iff {δ : ℝ → U} {t : ℝ} :
    MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s => (δ s : M)) t ↔
      MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) δ t :=
  ⟨fun h => (MDifferentiableAt.comp (g := retract (δ t)) (f := fun s => (δ s : M)) t
      ((contMDiffAt_retract (δ t) (δ t).2).mdifferentiableAt (by simp)) h).congr_of_eventuallyEq
        (.of_forall fun s => (retract_val (δ t) (δ s)).symm),
    fun h => (mdifferentiableAt_val (δ t)).comp t h⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- A curve in an open subset has the velocity that it has in the manifold. -/
theorem mfderiv_val_comp (δ : ℝ → U) (t : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => (δ s : M)) t (1 : ℝ) : E3) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) δ t (1 : ℝ) := by
  by_cases h : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) δ t
  · exact (congrArg (fun L : ℝ →L[ℝ] E3 => L 1)
      (mfderiv_comp t (mdifferentiableAt_val (δ t)) h)).trans (mfderiv_val_apply (δ t) _)
  · rw [mfderiv_zero_of_not_mdifferentiableAt h,
      mfderiv_zero_of_not_mdifferentiableAt (mt mdifferentiableAt_val_comp_iff.1 h)]
    rfl

/-- The Reeb trajectories of an open subset are those of the manifold that stay in it. -/
theorem isReebTrajectory_opens_iff (hα : Manifold.IsSmoothForm (𝓡 3) α) {δ : ℝ → U} :
    IsReebTrajectory (formOn α U) δ ↔ IsReebTrajectory α fun s => (δ s : M) := by
  refine and_congr (forall_congr' fun t => mdifferentiableAt_val_comp_iff.symm)
    (forall_congr' fun t => ?_)
  rw [mfderiv_val_comp δ t]
  exact isReebVector_opens_iff hα (δ t) _

/-- The closed Reeb orbits of an open subset are those of the manifold that stay in it. -/
theorem isReebOrbit_opens_iff (hα : Manifold.IsSmoothForm (𝓡 3) α) {δ : ℝ → U} {T : ℝ} :
    IsReebOrbit (formOn α U) δ T ↔ IsReebOrbit α (fun s => (δ s : M)) T :=
  and_congr_right fun _ => and_congr (isReebTrajectory_opens_iff hα) (and_congr
    (forall_congr' fun _ => Subtype.val_injective.eq_iff.symm)
    ⟨fun h _ ha _ hb e => h ha hb (Subtype.ext e), fun h _ ha _ hb e => h ha hb (congrArg _ e)⟩)

/-- A local flow in an open subset is one in the manifold. -/
theorem isReebFlowAlong_val (hα : Manifold.IsSmoothForm (𝓡 3) α) {γ : ℝ → U} {T : ℝ}
    {φ : ℝ → U → U} (h : IsReebFlowAlong (formOn α U) γ T φ) :
    IsReebFlowAlong α (fun s => (γ s : M)) T fun t m => (φ t (retract (γ 0) m) : M) := by
  obtain ⟨h1, ε, V, hε, hV, h0, hs, hr⟩ := h
  refine ⟨fun t ht => ?_, ε, Subtype.val '' V, hε, U.2.isOpenMap_subtype_val V hV,
    mem_image_of_mem _ h0, ?_, ?_⟩
  · show (φ t (retract (γ 0) (γ 0 : M)) : M) = γ t
    rw [retract_val, h1 t ht]
  · rintro ⟨t, _⟩ ⟨ht, y, hy, rfl⟩
    have hφ : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × U => φ p.1 p.2)
        (t, retract (γ 0) (y : M)) := by
      rw [retract_val]
      exact hs.contMDiffAt ((isOpen_Ioo.prod hV).mem_nhds ⟨ht, hy⟩)
    exact (contMDiff_subtype_val.contMDiffAt.comp (t, (y : M)) (hφ.comp (t, (y : M))
      (contMDiffAt_fst.prodMk ((contMDiffAt_retract (γ 0) y.2).comp (t, (y : M))
        contMDiffAt_snd)))).contMDiffWithinAt
  · rintro _ ⟨y, hy, rfl⟩
    have key : ∀ z : U, z = y → (φ 0 z : M) = y ∧ ∀ t ∈ Ioo (-ε) (T + ε), IsReebVector α (φ t z : M)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => (φ s z : M)) t (1 : ℝ)) := by
      rintro z rfl
      refine ⟨congrArg _ (hr z hy).1, fun t ht => ?_⟩
      rw [mfderiv_val_comp fun s => φ s z]
      exact (isReebVector_opens_iff hα _ _).1 ((hr z hy).2 t ht)
    exact key _ (retract_val (γ 0) y)

/-- A local flow along an orbit in an open subset is one in the subset. -/
theorem isReebFlowAlong_restrict (hα : Manifold.IsSmoothForm (𝓡 3) α) {γ : ℝ → U} {T : ℝ}
    (hT : 0 ≤ T) {φ : ℝ → M → M} (h : IsReebFlowAlong α (fun s => (γ s : M)) T φ) :
    IsReebFlowAlong (formOn α U) γ T fun t y => retract (γ 0) (φ t y) := by
  obtain ⟨h1, ε, V, hε, hV, h0, hs, hr⟩ := h
  have hopen : IsOpen ((Ioo (-ε) (T + ε) ×ˢ V) ∩ (fun p : ℝ × M => φ p.1 p.2) ⁻¹' U) :=
    hs.continuousOn.isOpen_inter_preimage (isOpen_Ioo.prod hV) U.2
  obtain ⟨A, B, hA, hB, hIA, hγB, hAB⟩ := generalized_tube_lemma (isCompact_Icc (a := 0) (b := T))
    (isCompact_singleton (x := (γ 0 : M))) hopen (by
      rintro ⟨t, m⟩ ⟨ht, rfl⟩
      refine ⟨⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, h0⟩, ?_⟩
      show φ t (γ 0) ∈ U
      rw [h1 t ht]
      exact (γ t).2)
  obtain ⟨δ, hδ, hδA⟩ := (isCompact_Icc (a := 0) (b := T)).exists_thickening_subset_open hA hIA
  have hI : Ioo (-δ) (T + δ) ⊆ A := fun t ht => hδA (Metric.mem_thickening_iff.2
    ⟨max 0 (min t T), ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩, by
      rw [Real.dist_eq, abs_lt]
      rcases le_total t T with h | h <;> rcases le_total 0 t with h' | h' <;>
        simp [h, h', hT, hδ] <;> constructor <;> linarith [ht.1, ht.2]⟩)
  refine ⟨fun t ht => ?_, δ, Subtype.val ⁻¹' B, hδ, hB.preimage continuous_subtype_val,
    hγB rfl, ?_, ?_⟩
  · show retract (γ 0) (φ t (γ 0)) = γ t
    rw [h1 t ht, retract_val]
  · rintro ⟨t, y⟩ ⟨ht, hy⟩
    obtain ⟨hm, hU⟩ := hAB (mk_mem_prod (hI ht) hy)
    have hφ : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M => φ p.1 p.2)
        (t, (y : M)) := hs.contMDiffAt ((isOpen_Ioo.prod hV).mem_nhds hm)
    exact (ContMDiffAt.comp (t, y) (contMDiffAt_retract (γ 0) hU) (ContMDiffAt.comp (t, y) hφ
      (contMDiffAt_fst.prodMk (contMDiff_subtype_val.contMDiffAt.comp (t, y)
        contMDiffAt_snd)))).contMDiffWithinAt
  · intro y hy
    have hmem : ∀ t ∈ Ioo (-δ) (T + δ), t ∈ Ioo (-ε) (T + ε) ∧ (y : M) ∈ V ∧ φ t y ∈ U :=
      fun t ht => and_assoc.1 (hAB (mk_mem_prod (hI ht) hy))
    have h0 : (0 : ℝ) ∈ Ioo (-δ) (T + δ) := ⟨by linarith, by linarith⟩
    refine ⟨(congrArg (retract (γ 0)) (hr y (hmem 0 h0).2.1).1).trans (retract_val _ _),
      fun t ht => (isReebVector_opens_iff hα _ _).2 ?_⟩
    have hev : (fun s => ((retract (γ 0) (φ s y) : U) : M)) =ᶠ[𝓝 t] fun s => φ s y := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact val_retract (γ 0) (hmem s hs).2.2
    have hd : (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => retract (γ 0) (φ s y)) t (1 : ℝ) : E3) =
        mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => φ s y) t (1 : ℝ) :=
      (mfderiv_val_comp (fun s => retract (γ 0) (φ s y)) t).symm.trans
        (congrArg (fun L : ℝ →L[ℝ] E3 => L 1) hev.mfderiv_eq)
    have key : ∀ (m : M) (v : E3), m = φ t y →
        v = mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => φ s y) t (1 : ℝ) → IsReebVector α m v := by
      rintro _ _ rfl rfl
      exact (hr y (hmem t ht).2.1).2 t (hmem t ht).1
    exact key _ _ (val_retract (γ 0) (hmem t ht).2.2) hd

/-- The return map of a local flow is differentiable at the starting point. -/
theorem mdifferentiableAt_of_isReebFlowAlong {γ : ℝ → M} {T : ℝ} (hT : 0 ≤ T) {φ : ℝ → M → M}
    (h : IsReebFlowAlong α γ T φ) : MDifferentiableAt (𝓡 3) (𝓡 3) (φ T) (γ 0) := by
  obtain ⟨-, ε, V, hε, hV, h0, hs, -⟩ := h
  have hφ : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M => φ p.1 p.2) (T, γ 0) :=
    hs.contMDiffAt ((isOpen_Ioo.prod hV).mem_nhds ⟨⟨by linarith, by linarith⟩, h0⟩)
  exact (hφ.comp (γ 0) (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)

omit [IsManifold (𝓡 3) ∞ M] in
/-- A map of an open subset to itself has the differential that it has in the manifold. -/
theorem mfderiv_val_retract {ψ : U → U} {x : U} (h : MDifferentiableAt (𝓡 3) (𝓡 3) ψ x) (v : E3) :
    (mfderiv (𝓡 3) (𝓡 3) (fun m => (ψ (retract x m) : M)) (x : M) v : E3) =
      mfderiv (𝓡 3) (𝓡 3) ψ x v := by
  let L : E3 →L[ℝ] E3 := mfderiv (𝓡 3) (𝓡 3) ψ x
  have hψ : HasMFDerivAt (𝓡 3) (𝓡 3) ψ (retract x (x : M)) L :=
    (show ∀ z, z = x → HasMFDerivAt (𝓡 3) (𝓡 3) ψ z L by
      rintro _ rfl; exact h.hasMFDerivAt) _ (retract_val x x)
  have hr := ((contMDiffAt_retract x x.2).mdifferentiableAt (by simp)).hasMFDerivAt
  have hc := (mdifferentiableAt_val (ψ (retract x (x : M)))).hasMFDerivAt.comp (x : M)
    (hψ.comp (x : M) hr)
  refine (congrArg (fun L : E3 →L[ℝ] E3 => L v) hc.mfderiv).trans ?_
  exact (mfderiv_val_apply _ _).trans (congrArg L (mfderiv_retract_apply x x.2 v))

omit [IsManifold (𝓡 3) ∞ M] in
/-- A map of the manifold has the differential that it has on an open subset. -/
theorem mfderiv_retract_comp {f : M → M} {x y : U} (h : MDifferentiableAt (𝓡 3) (𝓡 3) f y)
    (hy : f y ∈ U) (v : E3) :
    (mfderiv (𝓡 3) (𝓡 3) (fun z : U => retract x (f z)) y v : E3) =
      mfderiv (𝓡 3) (𝓡 3) f (y : M) v := by
  have hr := ((contMDiffAt_retract x hy).mdifferentiableAt (by simp)).hasMFDerivAt
  have hc := hr.comp y (h.hasMFDerivAt.comp y (mdifferentiableAt_val y).hasMFDerivAt)
  refine (congrArg (fun L : E3 →L[ℝ] E3 => L v) hc.mfderiv).trans ?_
  exact (mfderiv_retract_apply x hy _).trans (congrArg (fun w : E3 =>
    (mfderiv (𝓡 3) (𝓡 3) f (y : M) w : E3)) (mfderiv_val_apply y v))

/-- **A closed orbit is hyperbolic in an open subset exactly when it is in the manifold.** -/
theorem isHyperbolicOrbit_opens_iff (hα : Manifold.IsSmoothForm (𝓡 3) α) {C : Set U} :
    IsHyperbolicOrbit (formOn α U) C ↔ IsHyperbolicOrbit α (Subtype.val '' C) := by
  constructor
  · rintro ⟨γ, T, φ, hγ, rfl, hφ, v, r, hv, hr, hr', hker, h⟩
    exact ⟨_, T, _, (isReebOrbit_opens_iff hα).1 hγ, range_comp _ _, isReebFlowAlong_val hα hφ, v,
      r, hv, hr, hr', (formOn_apply _ _).symm.trans hker,
      (mfderiv_val_retract (mdifferentiableAt_of_isReebFlowAlong hγ.1.le hφ) v).trans h⟩
  · rintro ⟨γ', T, φ, hγ, hr, hφ, v, r, hv, hr1, hr2, hker, h⟩
    have hU : ∀ t, γ' t ∈ U := fun t => by
      obtain ⟨y, -, hy⟩ := hr ▸ mem_range_self (f := γ') t
      exact hy ▸ y.2
    obtain ⟨γ, rfl⟩ : ∃ γ : ℝ → U, γ' = fun t => (γ t : M) := ⟨fun t => ⟨γ' t, hU t⟩, rfl⟩
    exact ⟨γ, T, _, (isReebOrbit_opens_iff hα).2 hγ, Subtype.val_injective.image_injective
      ((range_comp _ _).symm.trans hr), isReebFlowAlong_restrict hα hγ.1.le hφ, v, r, hv, hr1, hr2,
      (formOn_apply _ _).trans hker, (mfderiv_retract_comp
        (mdifferentiableAt_of_isReebFlowAlong hγ.1.le hφ)
        (hφ.1 T ⟨hγ.1.le, le_rfl⟩ ▸ hU T) v).trans h⟩

end Manifold3.Reeb

end
