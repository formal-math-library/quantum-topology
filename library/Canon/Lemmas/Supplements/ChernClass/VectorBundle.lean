/-
Chern classes of complex vector bundles over compact complex manifolds.
-/
import Canon.Lemmas.GromovWitten.ChernClass.TorusQuotient
import Mathlib.Topology.VectorBundle.Constructions

/-!
# Vector bundles as orbibundles

A complex vector bundle over a space with complex charts is an orbibundle whose groups are trivial.

## Main definitions

* `Supplements.ChernClass.manifoldChart`: the charts of a manifold as orbifold charts.
* `Supplements.ChernClass.orbibundle`: a vector bundle as an orbibundle.
-/

open Bundle GromovWitten Set StableMappingClass.Moduli Topology

noncomputable section

namespace Supplements.ChernClass

variable {D : ℕ} {B : Type} [TopologicalSpace B] [ChartedSpace (Fin D → ℂ) B]

/-- The inverse of the chart at a point, with the point at `0`. -/
def centredChart (b : B) (u : Fin D → ℂ) : B :=
  (chartAt (Fin D → ℂ) b).symm (u + chartAt (Fin D → ℂ) b b)

/-- The domain of this map. -/
def centredTarget (b : B) : Set (Fin D → ℂ) :=
  (· + chartAt (Fin D → ℂ) b b) ⁻¹' (chartAt (Fin D → ℂ) b).target

theorem centredChart_zero (b : B) : centredChart b (0 : Fin D → ℂ) = b := by
  rw [centredChart, zero_add, (chartAt (Fin D → ℂ) b).left_inv (mem_chart_source _ b)]

theorem continuousOn_centredChart (b : B) :
    ContinuousOn (centredChart (D := D) b) (centredTarget b) :=
  (chartAt (Fin D → ℂ) b).continuousOn_symm.comp (continuous_add_const _).continuousOn
    fun _ hu => hu

theorem isOpen_image_centredChart (b : B) {O : Set (Fin D → ℂ)} (h : O ⊆ centredTarget b)
    (hO : IsOpen O) : IsOpen (centredChart b '' O) := by
  rw [show centredChart b '' O = (chartAt (Fin D → ℂ) b).symm ''
    ((· + chartAt (Fin D → ℂ) b b) '' O) by rw [image_image]; rfl]
  refine (chartAt (Fin D → ℂ) b).symm.isOpen_image_of_subset_source
    ((isOpenMap_add_right _) _ hO) ?_
  rintro _ ⟨u, hu, rfl⟩
  exact h hu

theorem injOn_centredChart (b : B) : InjOn (centredChart (D := D) b) (centredTarget b) :=
  fun _ hu _ hv h => add_right_cancel ((chartAt (Fin D → ℂ) b).symm.injOn hu hv h)

/-- Small balls go to a neighbourhood of the point. -/
theorem exists_ball {b : B} {S : Set B} (hS : IsOpen S) (hb : b ∈ S) : ∃ ε > 0,
    Metric.ball (0 : Fin D → ℂ) ε ⊆ centredTarget b ∩ centredChart b ⁻¹' S := by
  refine Metric.isOpen_iff.1 ((continuousOn_centredChart b).isOpen_inter_preimage
    ((chartAt (Fin D → ℂ) b).open_target.preimage (continuous_add_const _)) hS) 0 ⟨?_, ?_⟩
  · rw [centredTarget, mem_preimage, zero_add]
    exact (chartAt (Fin D → ℂ) b).map_source (mem_chart_source _ b)
  · rwa [mem_preimage, centredChart_zero]

/-- **The charts of a manifold** as orbifold charts with trivial groups. -/
def manifoldChart (b : B) : OrbifoldChart D B where
  G := Unit
  act := 1
  source := Metric.ball 0 (exists_ball isOpen_univ (mem_univ b)).choose
  isOpen_source := Metric.isOpen_ball
  convex_source := convex_ball _ _
  zero_mem := Metric.mem_ball_self (exists_ball isOpen_univ (mem_univ b)).choose_spec.1
  act_mem _ _ h := h
  toFun := centredChart b
  continuousOn := (continuousOn_centredChart b).mono fun _ hu =>
    ((exists_ball isOpen_univ (mem_univ b)).choose_spec.2 hu).1
  isOpen_image _ h := isOpen_image_centredChart b fun _ hu =>
    ((exists_ball isOpen_univ (mem_univ b)).choose_spec.2 (h hu)).1
  eq_iff _ hu _ hv := (injOn_centredChart b).eq_iff
    ((exists_ball isOpen_univ (mem_univ b)).choose_spec.2 hu).1
    ((exists_ball isOpen_univ (mem_univ b)).choose_spec.2 hv).1 |>.trans
      ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {V : B → Type}
  [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)] [∀ b, TopologicalSpace (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] {v : ℕ} (L : F ≃L[ℂ] (Fin v → ℂ))

variable (F V) in
/-- The part of the chart at a point over which the bundle is trivial. -/
def bundleSource (b : B) : Set (Fin D → ℂ) :=
  (manifoldChart (D := D) b).source ∩ Metric.ball 0 (exists_ball (D := D)
    (trivializationAt F V b).open_baseSet (mem_baseSet_trivializationAt F V b)).choose

omit [NormedSpace ℂ F] [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)] in
theorem bundleSource_subset (b : B) : bundleSource F V b ⊆
    centredTarget b ∩ centredChart (D := D) b ⁻¹' (trivializationAt F V b).baseSet := fun _ hu =>
  (exists_ball (trivializationAt F V b).open_baseSet
    (mem_baseSet_trivializationAt F V b)).choose_spec.2 hu.2

variable (V) in
/-- The vector with given coordinates over a point of the chart. -/
def bundleVector (b : B) (q : (Fin D → ℂ) × (Fin v → ℂ)) : TotalSpace F V :=
  (trivializationAt F V b).toOpenPartialHomeomorph.symm (centredChart b q.1, L.symm q.2)

omit [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)] in
theorem bundleVector_mem (b : B) {q : (Fin D → ℂ) × (Fin v → ℂ)} (hq : q.1 ∈ bundleSource F V b) :
    (centredChart b q.1, L.symm q.2) ∈ (trivializationAt F V b).target :=
  (trivializationAt F V b).mem_target.2 (bundleSource_subset b hq).2

/-- **The chart of a vector bundle** over the chart at a point. -/
def bundleChart (b : B) : OrbibundleChart (π F V) (manifoldChart (D := D) b) v where
  source := bundleSource F V b
  isOpen_source := (manifoldChart b).isOpen_source.inter Metric.isOpen_ball
  convex_source := (manifoldChart b).convex_source.inter (convex_ball _ _)
  zero_mem := ⟨(manifoldChart b).zero_mem, Metric.mem_ball_self (exists_ball (D := D)
    (trivializationAt F V b).open_baseSet (mem_baseSet_trivializationAt F V b)).choose_spec.1⟩
  source_subset := inter_subset_left
  act_mem _ _ h := h
  rep := 1
  toFun := bundleVector V L b
  continuousOn := by
    refine (trivializationAt F V b).toOpenPartialHomeomorph.continuousOn_symm.comp
      (ContinuousOn.prodMk ((continuousOn_centredChart b).comp continuous_fst.continuousOn
        fun q hq => (bundleSource_subset b hq.1).1)
          (L.symm.continuous.comp continuous_snd).continuousOn) fun q hq =>
            bundleVector_mem L b hq.1
  isOpen_image O hO hO' := by
    rw [show bundleVector V L b '' O = (trivializationAt F V b).toOpenPartialHomeomorph.symm ''
      (Prod.map (centredChart b) L.symm '' O) by rw [image_image]; rfl]
    refine (trivializationAt F V b).toOpenPartialHomeomorph.symm.isOpen_image_of_subset_source
      (isOpen_image_prodMap ((manifoldChart b).isOpen_source.inter Metric.isOpen_ball) isOpen_univ
        (fun U hU => isOpen_image_centredChart b fun _ hu => (bundleSource_subset b (hU hu)).1)
        (fun U _ => L.symm.toHomeomorph.isOpenMap U) hO hO') ?_
    rintro _ ⟨q, hq, rfl⟩
    exact bundleVector_mem L b (hO hq).1
  eq_iff u hu u' hu' y y' := by
    refine ((trivializationAt F V b).toOpenPartialHomeomorph.symm.injOn.eq_iff
      (bundleVector_mem L b (q := (u, y)) hu) (bundleVector_mem L b (q := (u', y')) hu')).trans ?_
    rw [Prod.mk_inj, (injOn_centredChart b).eq_iff (bundleSource_subset b hu).1
      (bundleSource_subset b hu').1, L.symm.injective.eq_iff]
    exact ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩
  proj_apply u hu y :=
    (trivializationAt F V b).proj_symm_apply (bundleVector_mem L b (q := (u, y)) hu)

variable [VectorBundle ℂ F V]

/-- The linear identification of a fibre near a point with the model fibre. -/
def fibreEquiv (b : B) {u : Fin D → ℂ} (hu : u ∈ bundleSource F V b) :
    (Fin v → ℂ) ≃L[ℂ] V (centredChart b u) :=
  L.symm.trans ((trivializationAt F V b).continuousLinearEquivAt ℂ (centredChart b u)
    (bundleSource_subset b hu).2).symm

/-- The vector with given coordinates, by the linear identification of its fibre. -/
theorem bundleVector_eq (b : B) {u : Fin D → ℂ} (hu : u ∈ bundleSource F V b) (y : Fin v → ℂ) :
    bundleVector V L b (u, y) = ⟨centredChart b u, fibreEquiv L b hu y⟩ :=
  (trivializationAt F V b).symm_apply_eq_mk_continuousLinearEquivAt_symm _
    (bundleSource_subset b hu).2 _

/-- **A complex vector bundle** over a manifold as an orbibundle. -/
def orbibundle : Orbibundle (manifoldChart (D := D) (B := B)) fun _ : Fin v => 1 where
  Total := TotalSpace F V
  proj := ⟨π F V, FiberBundle.continuous_proj F V⟩
  zero := ⟨zeroSection F V, Trivialization.continuous_zeroSection ℂ⟩
  scale t x := ⟨x.proj, t • x.2⟩
  chartAt := bundleChart L
  apply_zero := centredChart_zero
  exists_eq x := by
    have hx : x ∈ (trivializationAt F V x.proj).source :=
      (trivializationAt F V x.proj).mem_source.2 (mem_baseSet_trivializationAt F V x.proj)
    refine ⟨L (trivializationAt F V x.proj x).2, ?_⟩
    change (trivializationAt F V x.proj).toOpenPartialHomeomorph.symm
      (centredChart x.proj 0, L.symm (L (trivializationAt F V x.proj x).2)) = x
    rw [L.symm_apply_apply, centredChart_zero, (trivializationAt F V x.proj).mk_proj_snd hx]
    exact (trivializationAt F V x.proj).toOpenPartialHomeomorph.left_inv hx
  zero_apply b u hu := by
    refine Eq.trans ?_ (bundleVector_eq L b hu 0).symm
    rw [map_zero]
    rfl
  scale_apply b u hu t y := by
    refine Eq.trans ?_ (bundleVector_eq L b hu _).symm
    refine (congrArg (fun x : TotalSpace F V => (⟨x.proj, t • x.2⟩ : TotalSpace F V))
      (bundleVector_eq L b hu y)).trans (congrArg _ ?_)
    rw [← map_smul]
    congr 1
    ext i
    simp [weightScale]
  exists_linear b b' u hu u' hu' h := by
    have key : ∀ {c c' : B} (hc : c = c') (A : (Fin v → ℂ) ≃L[ℂ] V c)
        (A' : (Fin v → ℂ) ≃L[ℂ] V c'), ∃ T : (Fin v → ℂ) ≃L[ℂ] (Fin v → ℂ),
          ∀ y, (⟨c, A y⟩ : TotalSpace F V) = ⟨c', A' (T y)⟩ := by
      rintro c _ rfl A A'
      exact ⟨A.trans A'.symm, fun y => by simp⟩
    obtain ⟨T, hT⟩ := key h (fibreEquiv L b hu) (fibreEquiv L b' hu')
    exact ⟨T, fun y => (bundleVector_eq L b hu y).trans ((hT y).trans
      (bundleVector_eq L b' hu' _).symm)⟩
  weight_pos _ := one_pos

end Supplements.ChernClass
