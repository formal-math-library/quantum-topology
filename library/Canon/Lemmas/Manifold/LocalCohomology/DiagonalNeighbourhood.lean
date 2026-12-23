/-
Closed forms near the diagonal which vanish on it are exact near it.
-/
import Canon.Lemmas.Analysis.ConvexPrimitive
import Canon.Lemmas.Manifold.LocalCohomology.BoundaryNeighbourhood
import Canon.Lemmas.Manifold.LocalCohomology.ChartForm
import Canon.Manifold.Orientation.Prod

/-!
# Closed forms near the diagonal

Let `M` be a manifold, with boundary or corners allowed.  A closed form given near a compact piece
of the diagonal of `M × M` whose pull-back to the diagonal vanishes is, near that piece, the
differential of a form of the same kind.  So near the diagonal the two pull-backs of a closed
form of `M` differ by an exact form.

## Main results

* `Manifold.LocalCohomology.isAcyclicNear_diagonalZero`: exactness near the diagonal.
* `Manifold.LocalCohomology.exists_primitive_of_convex`: the Poincaré lemma in a convex piece of
  a chart, with the primitive given by the cone construction.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

/-- If the centre lies in a subspace and the form vanishes on the vectors of the subspace at its
points, then so does the cone primitive. -/
theorem ConvexPrimitive.conePrimitive_eq_zero_of_mem {E V : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {k : ℕ}
    {S : Set E} {p : E} {β : E → E [⋀^Fin (k + 1)]→L[ℝ] V} (hS : Convex ℝ S) (hp : p ∈ S)
    (hβ : ContDiffOn ℝ ∞ β S) (D : Submodule ℝ E) (hpD : p ∈ D)
    (h0 : ∀ y ∈ S, y ∈ D → ∀ w : Fin (k + 1) → E, (∀ i, w i ∈ D) → β y w = 0)
    {x : E} (hx : x ∈ S) (hxD : x ∈ D) {v : Fin k → E} (hv : ∀ i, v i ∈ D) :
    ConvexPrimitive.conePrimitive p β x v = 0 := by
  have hint : IntervalIntegrable
      (fun t => t ^ k • (β (p + t • (x - p))).curryLeft (x - p)) MeasureTheory.volume 0 1 :=
    ((ConvexPrimitive.contDiffOn_coneIntegrand hS hp hβ).continuousOn.comp
      (by fun_prop : Continuous fun t : ℝ => (x, t)).continuousOn
      fun t ht => ⟨hx, ht⟩).intervalIntegrable_of_Icc zero_le_one
  show ContinuousAlternatingMap.apply ℝ E V v
    (∫ t in (0 : ℝ)..1, t ^ k • (β (p + t • (x - p))).curryLeft (x - p)) = 0
  rw [← (ContinuousAlternatingMap.apply ℝ E V v).intervalIntegral_comp_comm hint]
  refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
  rw [uIcc_of_le zero_le_one] at ht
  show t ^ k • β (p + t • (x - p)) (Matrix.vecCons (x - p) v) = 0
  rw [h0 _ (hS.add_smul_sub_mem hp hx ht)
    (D.add_mem hpD (D.smul_mem t (D.sub_mem hxD hpD))) _
    (Fin.cases (D.sub_mem hxD hpD) fun i => hv i), smul_zero]

namespace Manifold.LocalCohomology

section Convex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {P : (q : ℕ) → (x : M) → Submodule ℝ (TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ)}
  {c : M} {O : Set E} {q : ℕ} {η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}

/-- A closed form on a piece of a chart, read in the chart, is smooth and closed. -/
theorem contDiffOn_formInChartB_of_cocycle (hO : IsOpen O)
    (hOt : O ∩ range I ⊆ (extChartAt I c).target)
    (hη : η ∈ cocyclesOn P ((extChartAt I c).source ∩ extChartAt I c ⁻¹' O) q) :
    ContDiffOn ℝ ∞ (formInChartB I c η) (O ∩ range I) ∧
      ∀ z ∈ O ∩ range I, extDerivWithin (formInChartB I c η) (O ∩ range I) z = 0 := by
  set e := extChartAt I c
  set S := O ∩ range I
  have hu : UniqueDiffOn ℝ S := by
    rw [show S = range I ∩ O from inter_comm _ _]
    exact I.uniqueDiffOn.inter hO
  have hSV : ∀ z ∈ S, e.symm z ∈ e.source ∩ e ⁻¹' O := fun z hz => ⟨e.map_target (hOt hz), by
    rw [mem_preimage, e.right_inv (hOt hz)]
    exact hz.1⟩
  have hsm : ∀ z ∈ S, ContDiffWithinAt ℝ ∞ (formInChartB I c η) (range I) z :=
    fun z hz => contDiffWithinAt_formInChart c (hOt hz) (hη.1 _ (hSV z hz)).1
  refine ⟨fun z hz => (hsm z hz).mono inter_subset_right, fun z hz => ?_⟩
  have h1 := formInChart_extDeriv_of_differentiableWithinAt c (hOt hz)
    ((hη.1 _ (hSV z hz)).1.differentiableWithinAt (by simp))
  rw [extDerivWithin, fderivWithin_of_mem_nhdsWithin
    (show range I ∈ 𝓝[S] z from mem_of_superset self_mem_nhdsWithin inter_subset_right)
    (hu z hz) ((hsm z hz).differentiableWithinAt (by simp))]
  refine h1.symm.trans ?_
  show ((Manifold.extDeriv I η (e.symm z)).compContinuousLinearMap _) = 0
  rw [hη.2 _ (hSV z hz)]
  rfl

/-- A closed form of degree zero on a convex piece of a chart takes one value there. -/
theorem formInChartB_eq_of_convex (hO : IsOpen O) (hOc : Convex ℝ O)
    (hOt : O ∩ range I ⊆ (extChartAt I c).target)
    {η : (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] ℝ}
    (hη : η ∈ cocyclesOn P ((extChartAt I c).source ∩ extChartAt I c ⁻¹' O) 0)
    {z p : E} (hz : z ∈ O ∩ range I) (hp : p ∈ O ∩ range I) :
    formInChartB I c η z = formInChartB I c η p := by
  set S := O ∩ range I
  have hS : Convex ℝ S := hOc.inter I.convex_range
  have hu : UniqueDiffOn ℝ S := by
    rw [show S = range I ∩ O from inter_comm _ _]
    exact I.uniqueDiffOn.inter hO
  obtain ⟨hβ, hβd⟩ := contDiffOn_formInChartB_of_cocycle hO hOt hη
  set g : E → ℝ := fun z => formInChartB I c η z ![]
  have hg : DifferentiableOn ℝ g S := fun z hz =>
    (ContinuousAlternatingMap.apply ℝ E ℝ ![]).differentiableAt.comp_differentiableWithinAt z
      (hβ.differentiableOn (by simp) z hz)
  have hg0 : ∀ z ∈ S, fderivWithin ℝ g S z = 0 := fun z hz => by
    refine ContinuousLinearMap.ext fun u => ?_
    have h := congrArg (fun a => a ![u]) (hβd z hz)
    rw [extDerivWithin_apply (hβ.differentiableOn (by simp) z hz) (hu z hz)] at h
    have hrem : ∀ i : Fin 1, i.removeNth ![u] = (![] : Fin 0 → E) :=
      fun i => Subsingleton.elim _ _
    simpa [g, S, hrem] using h
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [Subsingleton.elim v ![]]
  exact hS.is_const_of_fderivWithin_eq_zero hg hg0 hz hp

/-- **The Poincaré lemma on a convex piece of a chart**: a closed form is the differential of the
cone primitive about any of the points, read in the chart. -/
theorem exists_primitive_of_convex (hO : IsOpen O) (hOc : Convex ℝ O)
    (hOt : O ∩ range I ⊆ (extChartAt I c).target) {l : ℕ}
    {η : (x : M) → TangentSpace I x [⋀^Fin (l + 1)]→L[ℝ] ℝ}
    (hη : η ∈ cocyclesOn P ((extChartAt I c).source ∩ extChartAt I c ⁻¹' O) (l + 1))
    {p : E} (hp : p ∈ O ∩ range I) :
    ∀ x ∈ (extChartAt I c).source ∩ extChartAt I c ⁻¹' O,
      ContDiffWithinAt ℝ ∞ (formInChartB I x
          (chartForm I c (ConvexPrimitive.conePrimitive p (formInChartB I c η))))
        (range I) (extChartAt I x x) ∧
      Manifold.extDeriv I
        (chartForm I c (ConvexPrimitive.conePrimitive p (formInChartB I c η))) x = η x := by
  set e := extChartAt I c
  set S := O ∩ range I
  have hS : Convex ℝ S := hOc.inter I.convex_range
  have hu : UniqueDiffOn ℝ S := by
    rw [show S = range I ∩ O from inter_comm _ _]
    exact I.uniqueDiffOn.inter hO
  obtain ⟨hβ, hβd⟩ := contDiffOn_formInChartB_of_cocycle hO hOt hη
  set θ := ConvexPrimitive.conePrimitive p (formInChartB I c η)
  have hθ : ContDiffOn ℝ ∞ θ S := ConvexPrimitive.contDiffOn_conePrimitive hS hu hp hβ
  intro x hx
  have hz : e x ∈ S := ⟨hx.2, extChartAt_target_subset_range c (e.map_source hx.1)⟩
  have hSn : S ∈ 𝓝[range I] e x :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hz.1)) self_mem_nhdsWithin
  have hθx : ContDiffWithinAt ℝ ∞ θ (range I) (e x) := (hθ _ hz).mono_of_mem_nhdsWithin hSn
  refine ⟨contDiffWithinAt_chartForm hx.1 hθx, ?_⟩
  rw [extDeriv_chartForm hx.1 hθx, ← chartForm_formInChartB c η hx.1]
  show (show E [⋀^Fin (l + 1)]→L[ℝ] ℝ from
    (extDerivWithin θ (range I) (e x)).compContinuousLinearMap _) =
      (formInChartB I c η (e x)).compContinuousLinearMap _
  rw [extDerivWithin, ← fderivWithin_of_mem_nhdsWithin
    (show range I ∈ 𝓝[S] e x from mem_of_superset self_mem_nhdsWithin inter_subset_right) (hu _ hz)
    (hθx.differentiableWithinAt (by simp)), ← extDerivWithin,
    ConvexPrimitive.extDerivWithin_conePrimitive hS hu hp hβ hβd hz]

end Convex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable (I M) in
/-- At the points of the diagonal, the forms which vanish on the vectors tangent to it. -/
def diagonalZero (q : ℕ) (z : M × M) :
    Submodule ℝ (TangentSpace (I.prod I) z [⋀^Fin q]→L[ℝ] ℝ) where
  carrier := {a | z.1 = z.2 → ∀ v : Fin q → E × E, (∀ i, (v i).1 = (v i).2) → a v = 0}
  zero_mem' _ _ _ := rfl
  add_mem' {a b} ha hb hz v hv := show a v + b v = 0 by rw [ha hz v hv, hb hz v hv, add_zero]
  smul_mem' c a ha hz v hv := show c • a v = 0 by rw [ha hz v hv, smul_zero]

omit [IsManifold I ∞ M] in
/-- The differential of the diagonal map doubles a vector. -/
theorem mfderiv_diag_apply (x : M) (u : TangentSpace I x) :
    mfderiv I (I.prod I) (fun y : M => (y, y)) x u = (show E × E from (u, u)) := by
  have h := mfderiv_prodMk (I := I) (I' := I) (I'' := I) (x := x) (f := fun y : M => y)
    (g := fun y : M => y) mdifferentiableAt_id mdifferentiableAt_id
  rw [h]
  exact Prod.ext (congrArg (fun T : E →L[ℝ] E => T u) (mfderiv_id (I := I) (x := x)))
    (congrArg (fun T : E →L[ℝ] E => T u) (mfderiv_id (I := I) (x := x)))

/-- The exterior derivative keeps the condition. -/
theorem isStableUnderExtDeriv_diagonalZero :
    IsStableUnderExtDeriv (I := I.prod I) (diagonalZero I M) := by
  rintro q U hU η hη ⟨x, y⟩ hz (rfl : x = y) v hv
  set δ : M → M × M := fun y => (y, y)
  have hδ : ContMDiff I (I.prod I) ∞ δ := contMDiff_id.prodMk contMDiff_id
  have h0 : ∀ᶠ y in 𝓝 x, pullback I (I.prod I) δ η y =
      (0 : (y : M) → TangentSpace I y [⋀^Fin q]→L[ℝ] ℝ) y := by
    filter_upwards [hδ.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hz)] with y hy
    refine ContinuousAlternatingMap.ext fun w => ?_
    rw [pullback_apply]
    refine (hη _ hy).2 rfl _ fun i => ?_
    exact (congrArg Prod.fst (mfderiv_diag_apply y (w i))).trans
      (congrArg Prod.snd (mfderiv_diag_apply y (w i))).symm
  have h := extDeriv_pullback_apply (x := x) (f := δ) (η := η)
    (Eventually.of_forall fun y => hδ y) (differentiableWithinAt_of_mem hη hz)
  rw [extDeriv_congr_of_eventuallyEq h0, extDeriv_zero_apply] at h
  have h' := congrArg (fun a : TangentSpace I x [⋀^Fin (q + 1)]→L[ℝ] ℝ =>
    a fun i => (show TangentSpace I x from (v i).1)) h
  refine Eq.trans (congrArg (Manifold.extDeriv (I.prod I) η (x, x)) (funext fun i => ?_)) h'.symm
  refine Eq.trans ?_ (mfderiv_diag_apply x (v i).1).symm
  exact Prod.ext rfl (hv i).symm

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- A compact convex piece of a chart gives an acyclic piece of the diagonal. -/
theorem isAcyclicNear_diagonal_of_convex {c : M} {C : Set E} (hC : IsCompact C)
    (hCc : Convex ℝ C) (hCt : C ⊆ (extChartAt I c).target) :
    IsAcyclicNear (I := I.prod I) (diagonalZero I M)
      ((fun x => (x, x)) '' ((extChartAt I c).symm '' C)) := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · rw [image_empty, image_empty]
    exact isAcyclicNear_empty
  set e := extChartAt I c with he
  set e₂ := extChartAt (I.prod I) (c, c) with he₂
  have he₂' : e₂ = e.prod e := extChartAt_prod (I := I) (I' := I) (c, c)
  intro q U hU hCU
  -- an open set of the model over `U`
  obtain ⟨A, hA, hAeq⟩ := (_root_.continuousOn_iff'.1
    (continuousOn_extChartAt_symm (I := I.prod I) (c, c))) U hU
  set G := A ∩ (I.prod I).symm ⁻¹' (chartAt (ModelProd H H) (c, c)).target
  have hG : IsOpen G := hA.inter ((chartAt (ModelProd H H) (c, c)).open_target.preimage
    (I.prod I).continuous_symm)
  have hGsub : ∀ z ∈ G ∩ range (I.prod I), z ∈ e₂.target ∧ e₂.symm z ∈ U := fun z hz => by
    have hzt : z ∈ e₂.target := by
      rw [he₂, extChartAt_target]
      exact ⟨hz.1.2, hz.2⟩
    exact ⟨hzt, (hAeq.symm ▸ ⟨hz.1.1, hzt⟩ : z ∈ e₂.symm ⁻¹' U ∩ e₂.target).1⟩
  set C₂ := (fun a : E => (a, a)) '' C
  have hC₂t : ∀ a ∈ C, (a, a) ∈ e₂.target := fun a ha => by
    rw [he₂']
    exact ⟨hCt ha, hCt ha⟩
  have hsymm : ∀ a : E, e₂.symm (a, a) = (e.symm a, e.symm a) := fun a => by
    rw [he₂']
    rfl
  have hC₂G : C₂ ⊆ G := by
    rintro _ ⟨a, ha, rfl⟩
    have hzA : (a, a) ∈ A ∩ e₂.target := hAeq ▸
      ⟨by rw [mem_preimage, hsymm]; exact hCU (mem_image_of_mem _ (mem_image_of_mem _ ha)),
        hC₂t a ha⟩
    rw [he₂, extChartAt_target] at hzA
    exact ⟨hzA.1, hzA.2.1⟩
  have hC₂ : IsCompact C₂ := hC.image (continuous_id.prodMk continuous_id)
  obtain ⟨δ, hδ, hδG⟩ := hC₂.exists_thickening_subset_open hG hC₂G
  set O := thickening δ C₂
  have hOc : Convex ℝ O := (hCc.linear_image
    ((LinearMap.id : E →ₗ[ℝ] E).prod LinearMap.id)).thickening δ
  have hOt : O ∩ range (I.prod I) ⊆ e₂.target := fun z hz => (hGsub z ⟨hδG hz.1, hz.2⟩).1
  set V := e₂.source ∩ e₂ ⁻¹' O
  have hVU : V ⊆ U := fun x hx => by
    have := (hGsub (e₂ x) ⟨hδG hx.2, extChartAt_target_subset_range _ (e₂.map_source hx.1)⟩).2
    rwa [e₂.left_inv hx.1] at this
  have hCV : ∀ a ∈ C, e₂.symm (a, a) ∈ V := fun a ha => ⟨e₂.map_target (hC₂t a ha), by
    rw [mem_preimage, e₂.right_inv (hC₂t a ha)]
    exact self_subset_thickening hδ C₂ (mem_image_of_mem _ ha)⟩
  have hpS : (p, p) ∈ O ∩ range (I.prod I) :=
    ⟨self_subset_thickening hδ C₂ (mem_image_of_mem _ hp),
      extChartAt_target_subset_range _ (hC₂t p hp)⟩
  refine ⟨V, (continuousOn_extChartAt _).isOpen_inter_preimage (isOpen_extChartAt_source _)
    isOpen_thickening, ?_, hVU, fun η hη => ?_⟩
  · rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    have h := hCV a ha
    rw [hsymm] at h
    exact h
  replace hη := cocyclesOn_anti hVU q hη
  -- at the points of the diagonal the chart is the chart of `M` doubled
  have hdiag : ∀ z ∈ e₂.source, z.1 = z.2 →
      (e₂ z).1 = (e₂ z).2 ∧ ∀ v : E × E, v.1 = v.2 →
        (show E × E from tangentCoordChange (I.prod I) z (c, c) z v).1 =
          (show E × E from tangentCoordChange (I.prod I) z (c, c) z v).2 := by
    rintro ⟨x, y⟩ hz (rfl : x = y)
    have hxs : x ∈ e.source := by
      rw [he₂'] at hz
      exact hz.1
    refine ⟨by rw [he₂']; rfl, fun v hv => ?_⟩
    rw [tangentCoordChange_prod (p := (x, x)) (q := (c, c)) (z := (x, x))
      ⟨mem_extChartAt_source x, hxs⟩ ⟨mem_extChartAt_source x, hxs⟩]
    show tangentCoordChange I x c x v.1 = tangentCoordChange I x c x v.2
    rw [hv]
  have hread : ∀ y ∈ O ∩ range (I.prod I), y.1 = y.2 → ∀ w : Fin q → E × E,
      (∀ i, (w i).1 = (w i).2) → formInChartB (I.prod I) (c, c) η y w = 0 := by
    intro y hy hy' w hw
    have hyt := hOt hy
    have hys : e₂.symm y = (e.symm y.1, e.symm y.1) := by
      conv_lhs => rw [show y = (y.1, y.1) from Prod.ext rfl hy'.symm]
      exact hsymm y.1
    have hmem : e₂.symm y ∈ V := ⟨e₂.map_target hyt, by
      rw [mem_preimage, e₂.right_inv hyt]; exact hy.1⟩
    rw [formInChart_apply]
    refine (hη.1 _ hmem).2 (by rw [hys]) _ fun i => ?_
    have hs : e.symm y.1 ∈ e.source := e.map_target (by rw [he₂'] at hyt; exact hyt.1)
    show (show E × E from tangentCoordChange (I.prod I) (c, c) (e₂.symm y) (e₂.symm y) (w i)).1 =
      (show E × E from tangentCoordChange (I.prod I) (c, c) (e₂.symm y) (e₂.symm y) (w i)).2
    rw [hys, tangentCoordChange_prod (p := (c, c))
      (q := (e.symm y.1, e.symm y.1)) (z := (e.symm y.1, e.symm y.1))
      ⟨hs, mem_extChartAt_source _⟩ ⟨hs, mem_extChartAt_source _⟩]
    show tangentCoordChange I c _ _ (w i).1 = tangentCoordChange I c _ _ (w i).2
    rw [hw i]
  cases q with
  | zero =>
    intro x hx
    rw [← chartForm_formInChartB (c, c) η hx.1]
    have hz : e₂ x ∈ O ∩ range (I.prod I) :=
      ⟨hx.2, extChartAt_target_subset_range _ (e₂.map_source hx.1)⟩
    refine ContinuousAlternatingMap.ext fun v => ?_
    show formInChartB (I.prod I) (c, c) η (e₂ x) _ = 0
    rw [formInChartB_eq_of_convex isOpen_thickening hOc hOt hη hz hpS]
    exact hread _ hpS rfl _ fun i => i.elim0
  | succ l =>
    have hprim := exists_primitive_of_convex isOpen_thickening hOc hOt hη hpS
    refine ⟨_, fun x hx => ⟨(hprim x hx).1, fun hx' v hv => ?_⟩, fun x hx => (hprim x hx).2⟩
    obtain ⟨h1, h2⟩ := hdiag x hx.1 hx'
    refine ConvexPrimitive.conePrimitive_eq_zero_of_mem (hOc.inter (I.prod I).convex_range) hpS
      (contDiffOn_formInChartB_of_cocycle isOpen_thickening hOt hη).1
      (LinearMap.eqLocus (LinearMap.fst ℝ E E) (LinearMap.snd ℝ E E)) rfl
      (fun y hy hy' w hw => hread y hy hy' w hw)
      ⟨hx.2, extChartAt_target_subset_range _ (e₂.map_source hx.1)⟩ h1 fun i => h2 (v i) (hv i)

/-- **Closed forms which vanish on the diagonal are exact near a compact piece of it.** -/
theorem isAcyclicNear_diagonalZero [T2Space M] [SigmaCompactSpace M] {L : Set M}
    (hL : IsCompact L) :
    IsAcyclicNear (I := I.prod I) (diagonalZero I M) ((fun x => (x, x)) '' L) := by
  set δ : M → M × M := fun x => (x, x)
  have hδ : Continuous δ := continuous_id.prodMk continuous_id
  have hinj : Function.Injective δ := fun a b h => congrArg Prod.fst h
  have hsource : ∀ {c : M} {K : Set M}, IsCompact K → K ⊆ (extChartAt I c).source →
      IsAcyclicNear (I := I.prod I) (diagonalZero I M) (δ '' K) := by
    intro c K hK hKc
    set e := extChartAt I c
    refine isAcyclicNear_of_forall_exists_between fun U hU hKU => ?_
    have hsmall : ∀ x ∈ K, ∃ r > 0, closedBall (e x) r ∩ range I ⊆
        e.target ∩ e.symm ⁻¹' (δ ⁻¹' U) := fun x hx => by
      have h1 : e.target ∩ e.symm ⁻¹' (δ ⁻¹' U) ∈ 𝓝[range I] (e x) := by
        refine inter_mem (extChartAt_target_mem_nhdsWithin' (hKc hx)) ?_
        refine mem_nhdsWithin_of_mem_nhds ?_
        exact (continuousAt_extChartAt_symm' (hKc hx)).preimage_mem_nhds
          ((hU.preimage hδ).mem_nhds
            (by rw [e.left_inv (hKc hx)]; exact hKU (mem_image_of_mem δ hx)))
      obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.1 h1
      exact ⟨r / 2, half_pos hr,
        fun z hz => hsub ⟨closedBall_subset_ball (half_lt_self hr) hz.1, hz.2⟩⟩
    choose r hr hrsub using hsmall
    obtain ⟨s, hs⟩ := hK.elim_nhds_subcover'
      (fun x hx => e.source ∩ e ⁻¹' ball (e x) (r x hx)) fun x hx =>
        inter_mem ((isOpen_extChartAt_source c).mem_nhds (hKc hx))
          ((continuousAt_extChartAt' (hKc hx)).preimage_mem_nhds (ball_mem_nhds _ (hr x hx)))
    refine ⟨⋃ a ∈ s, δ '' (e.symm '' (closedBall (e a.1) (r a.1 a.2) ∩ range I)),
      ?_, iUnion₂_subset fun a _ => ?_,
      isAcyclicNear_biUnion isStableUnderExtDeriv_diagonalZero
        ((fun C => δ '' (e.symm '' C)) '' {C | IsCompact C ∧ Convex ℝ C ∧ C ⊆ e.target})
        ?_ ?_ ?_ s _ fun a _ => ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (hs hx)
      exact mem_iUnion₂.2 ⟨a, ha, x, ⟨e x, ⟨ball_subset_closedBall hxa.2,
        extChartAt_target_subset_range c (e.map_source hxa.1)⟩, e.left_inv hxa.1⟩, rfl⟩
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact (hrsub a.1 a.2 hz).2
    · rintro _ ⟨C, ⟨hC, -, hCt⟩, rfl⟩
      exact (hC.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono hCt)).image hδ
    · rintro _ ⟨C, ⟨hC, hCc, hCt⟩, rfl⟩ _ ⟨C', ⟨hC', hC'c, hC't⟩, rfl⟩
      refine ⟨C ∩ C', ⟨hC.inter hC', hCc.inter hC'c, inter_subset_left.trans hCt⟩, ?_⟩
      show δ '' (e.symm '' (C ∩ C')) = _
      rw [e.symm.injOn.image_inter (s := C) (t := C') hCt hC't, image_inter hinj]
    · rintro _ ⟨C, ⟨hC, hCc, hCt⟩, rfl⟩
      exact isAcyclicNear_diagonal_of_convex hC hCc hCt
    · exact mem_image_of_mem _ ⟨(isCompact_closedBall _ _).inter_right I.isClosed_range,
        (convex_closedBall _ _).inter I.convex_range, fun z hz => (hrsub a.1 a.2 hz).1⟩
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  refine isAcyclicNear_of_forall_exists_between fun U hU hLU => ?_
  have hnhds : ∀ x ∈ L, ∃ D, IsCompact D ∧ D ∈ 𝓝 x ∧
      D ⊆ (extChartAt I x).source ∩ δ ⁻¹' U := fun x hx => by
    obtain ⟨D, hD, hxD, hDs⟩ := exists_compact_subset
      ((isOpen_extChartAt_source (I := I) x).inter (hU.preimage hδ))
      ⟨mem_extChartAt_source x, hLU (mem_image_of_mem δ hx)⟩
    exact ⟨D, hD, mem_interior_iff_mem_nhds.1 hxD, hDs⟩
  choose D hDc hDn hDs using hnhds
  obtain ⟨s, hs⟩ := hL.elim_nhds_subcover' D hDn
  refine ⟨⋃ a ∈ s, δ '' D a.1 a.2, ?_, iUnion₂_subset fun a _ =>
      image_subset_iff.2 ((hDs a.1 a.2).trans inter_subset_right),
    isAcyclicNear_biUnion isStableUnderExtDeriv_diagonalZero
      ((fun D => δ '' D) '' {D | IsCompact D ∧ ∃ c, D ⊆ (extChartAt I c).source})
      ?_ ?_ ?_ s _ fun a _ => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (hs hx)
    exact mem_iUnion₂.2 ⟨a, ha, mem_image_of_mem δ hxa⟩
  · rintro _ ⟨D, ⟨hD, -⟩, rfl⟩
    exact hD.image hδ
  · rintro _ ⟨D, ⟨hD, c, hDc⟩, rfl⟩ _ ⟨D', ⟨hD', -⟩, rfl⟩
    exact ⟨D ∩ D', ⟨hD.inter hD', c, inter_subset_left.trans hDc⟩, image_inter hinj⟩
  · rintro _ ⟨D, ⟨hD, c, hDc⟩, rfl⟩
    exact hsource hD hDc
  · exact mem_image_of_mem _ ⟨hDc a.1 a.2, a.1, (hDs a.1 a.2).trans inter_subset_left⟩

end Manifold.LocalCohomology
