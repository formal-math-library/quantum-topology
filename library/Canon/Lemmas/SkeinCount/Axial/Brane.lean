/-
Branes on products of Lagrangian surfaces with a line.
-/
import Canon.Geometry.SkeinCount.Brane
import Canon.Lemmas.Manifold.BilinearFormSection
import Canon.Lemmas.Manifold.PullbackBilinearSection
import Canon.Lemmas.SkeinCount.Axial.Model
import Canon.Lemmas.SkeinCount.FlatBrane

/-!
# Axial branes

A Lagrangian threefold in `ℂ³` which is the part `y₃ = 0` of a closed set that does not change with
the third coordinate is a brane, with the third coordinate field, the metric of `ℂ³` and the two
flaps.

## Main definitions

* `SkeinsOnBranes.Axial.IsAxial.brane`: the brane.
-/

noncomputable section

open Set Module Topology
open scoped Manifold ContDiff

namespace SkeinsOnBranes.Axial

open Flat (form form_apply mulI mulI_apply symplectic complexStructure)

/-- The metric of `ℂ³`. -/
def dot : (Fin 3 → ℂ) →L[ℝ] (Fin 3 → ℂ) →L[ℝ] ℝ :=
  ∑ k : Fin 3, (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ).bilinearComp (ContinuousLinearMap.proj k)
    (ContinuousLinearMap.proj k)

theorem dot_apply (v w : Fin 3 → ℂ) :
    dot v w = ∑ k, ((v k).re * (w k).re + (v k).im * (w k).im) := by
  simp [dot, Fin.sum_univ_three, ContinuousLinearMap.bilinearComp_apply, Complex.inner, mul_comm]

theorem dot_self_pos {v : Fin 3 → ℂ} (hv : v ≠ 0) : 0 < dot v v := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hv
  rw [dot_apply]
  exact Finset.sum_pos' (fun i _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
    ⟨k, Finset.mem_univ k, Complex.normSq_pos.2 hk⟩

namespace IsAxial

variable {D : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))} {Z : Set (Fin 3 → ℂ)}
  {f : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ} {g : (Fin 3 → ℂ) → EuclideanSpace ℝ (Fin 3)}
  (h : IsAxial D Z f g)

/-- The metric which a parametrisation induces at a point. -/
def induced (f : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ) (x : D) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  dot.bilinearComp
    (mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (fun x : D => f x) x :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℂ))
    (mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (fun x : D => f x) x :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℂ))

include h in
theorem induced_apply (x : D) (v w : EuclideanSpace ℝ (Fin 3)) :
    induced f x v w = dot (fderiv ℝ f x v) (fderiv ℝ f x w) :=
  congrArg₂ (fun a b : Fin 3 → ℂ => dot a b) (h.mfderiv_apply x v) (h.mfderiv_apply x w)

include h in
theorem induced_self_pos (x : D) {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    0 < induced f x v v := by
  rw [h.induced_apply]
  exact dot_self_pos fun h0 => hv (h.fderiv_injective x.2 (h0.trans (map_zero _).symm))

/-- The metric which the parametrisation induces. -/
def metric : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    fun x : D => TangentSpace (𝓡 3) x where
  inner x := induced f x
  symm x v w := by
    refine (h.induced_apply x v w).trans (Eq.trans ?_ (h.induced_apply x w v).symm)
    rw [dot_apply, dot_apply]
    exact Finset.sum_congr rfl fun k _ => by ring
  pos x v hv := h.induced_self_pos x hv
  isVonNBounded x := isVonNBounded_setOf_posDef_lt_one (F := EuclideanSpace ℝ (Fin 3)) (induced f x)
    fun v hv => h.induced_self_pos x hv
  contMDiff x := Manifold.contMDiffAt_bilinearComp_mfderiv (β := fun _ => dot) contMDiffAt_const
    (h.contMDiff x)

include h in
theorem contMDiff_field : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3).tangent ∞
    fun p : ℝ × D => (⟨p.2, field f g p.2⟩ : TangentBundle (𝓡 3) D) := by
  intro p
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_snd, ?_⟩
  have h1 : (fun q : ℝ × D => (trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3)) p.2
      ⟨q.2, field f g q.2⟩).2) = fun q : ℝ × D => field f g q.2 := by
    funext q
    show tangentCoordChange (𝓡 3) q.2 p.2 q.2 (field f g q.2) = _
    rw [Manifold.tangentCoordChange_opens]
    simp
  rw [h1]
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × D => q.2.1 :=
    contMDiff_subtype_val.comp contMDiff_snd
  exact (h.contDiffAt_field p.2.2).contMDiffAt.comp p (h2 p)

include h in
/-- The third coordinate field, turned by the complex structure. -/
theorem mulI_field (x : D) :
    mulI (mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (fun x : D => f x) x (field f g x)) =
    Pi.single 2 Complex.I := by
  refine (congrArg mulI ((h.mfderiv_apply x _).trans (h.fderiv_field x.2))).trans ?_
  rw [mulI_apply, ← Pi.single_smul, smul_eq_mul, mul_one]

include h in
/-- The flaps start along the rays. -/
theorem startsAlongRays : StartsAlongRays (fun x : D => f x) (IM := 𝓡 3) (fun x => field f g x)
    (chainMap f) boundaryParam complexStructure := by
  intro m ν hν
  have hν0 := ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 hν).2
  obtain ⟨u, rfl⟩ : ∃ u : EuclideanSpace ℝ (Fin 4), u = ν := ⟨ν, rfl⟩
  refine ⟨-u 0, -base u, neg_pos.2 hν0, ?_⟩
  have key (e : ℝ) (x : D) : -(show Fin 3 → ℂ from mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ)
        (fun v : halfDomain D => flap f e v.1.val) (edge x) u) =
      (e * -u 0) • mulI (show Fin 3 → ℂ from
          mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (fun x : D => f x) x (field f g x)) +
        (show Fin 3 → ℂ from mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (fun x : D => f x) x (-base u)) := by
    have h1 := h.mfderiv_flap e (edge x) u
    rw [show base (edge x).1.val = x.1 from base_edgeLinear x.1] at h1
    refine ((congrArg Neg.neg h1).trans ?_).trans
      (congrArg₂ (fun p q : Fin 3 → ℂ => (e * -u 0) • p + q)
      (h.mulI_field x) (h.mfderiv_apply x _)).symm
    show -((fderiv ℝ f x.1 (base u) : Fin 3 → ℂ) + Pi.single 2 (((e * u 0 : ℝ) : ℂ) * Complex.I)) =
      (e * -u 0) • (Pi.single 2 Complex.I : Fin 3 → ℂ) + fderiv ℝ f x.1 (-base u)
    rw [map_neg, neg_add_rev, ← Pi.single_smul, ← Pi.single_neg, mul_neg, neg_smul,
      Complex.real_smul]
  rcases m with x | x
  · have h1 := mfderiv_comp (edge x)
      (h.contMDiff_chainMap.mdifferentiable (by simp) (Sum.inl (edge x)))
      (ContMDiff.inl.mdifferentiable (n := ∞) (by simp) (edge x))
    rw [mfderiv_sumInl (q := edge x) (p := Sum.inl (edge x))] at h1
    exact (congrArg Neg.neg (DFunLike.congr_fun h1 u).symm).trans (key 1 x)
  · have h1 := mfderiv_comp (edge x)
      (h.contMDiff_chainMap.mdifferentiable (by simp) (Sum.inr (edge x)))
      (ContMDiff.inr.mdifferentiable (n := ∞) (by simp) (edge x))
    rw [mfderiv_sumInr (q' := edge x)] at h1
    exact (congrArg Neg.neg (DFunLike.congr_fun h1 u).symm).trans (key (-1) x)

/-- Against the rays the form is the inner product with the field. -/
theorem symplectic_dual (x : D) (w : TangentSpace (𝓡 3) x) :
    symplectic.toFun (f x) ![mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (fun x : D => f x) x w,
      complexStructure (f x)
        (mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (fun x : D => f x) x (field f g x))] =
      h.metric.inner x (field f g x) w := by
  refine (congrArg₂ (fun a b : Fin 3 → ℂ => form ![a, b]) (h.mfderiv_apply x w)
    (h.mulI_field x)).trans (Eq.trans ?_ (h.induced_apply x _ w).symm)
  rw [h.fderiv_field x.2, form_apply, dot_apply]
  simp [Fin.sum_univ_three]

/-- The component over which a point of the flaps lies. -/
def component : LocallyConstant (Chain D) (ConnectedComponents D) where
  toFun := Sum.elim (fun v => (⟨base v.1.val, v.2⟩ : D)) fun v => (⟨base v.1.val, v.2⟩ : D)
  isLocallyConstant := by
    have := D.2.isOpenEmbedding_subtypeVal.locallyConnectedSpace
    have : DiscreteTopology (ConnectedComponents D) :=
      ConnectedComponents.discreteTopology_iff.2 fun _ => isOpen_connectedComponent
    have h := ConnectedComponents.continuous_coe.comp
      (show Continuous fun v : halfDomain D => (⟨base v.1.val, v.2⟩ : D) by fun_prop)
    exact (IsLocallyConstant.iff_continuous _).2 (h.sumElim h)

/-- The brane. -/
def brane : RadialBraneFamily (fun _ : ℝ => symplectic) (𝓡 3) D where
  contDiffAt_form := symplectic.contDiffAt_localTwoForm
  ambientOrientation := Flat.ambient
  isPositive_ambientOrientation _ := Flat.isPositiveOrientation
  map _ x := f x
  contMDiff_map := h.contMDiff.comp contMDiff_snd
  isClosedEmbedding_map := IsClosedEmbedding.id.prodMap h.isClosedEmbedding
  isLagrangian _ := h.isLagrangian
  orientation := orientation D
  metric _ := h.metric
  contMDiff_metric := h.metric.contMDiff.comp contMDiff_snd
  vectorField _ x := field f g x
  contMDiff_vectorField := h.contMDiff_field
  transverse_vectorField _ x hx := absurd hx (h.field_ne_zero x.2)
  Chain := Chain D
  chainOrientation := chainOrientation D
  chainWeight := LocallyConstant.const _ 1
  chainMap _ := chainMap f
  contMDiff_chainMap := h.contMDiff_chainMap.comp contMDiff_snd
  isProperMap_chainMap := isProperMap_id.prodMap h.isProperMap_chainMap
  boundaryParam := boundaryParam
  boundaryOrientation := (orientation D).sum (orientation D)
  preserves_inl := Manifold.Orientation.preserves_inl _ _
  preserves_inr := Manifold.Orientation.preserves_inr _ _
  contMDiff_boundaryParam := contMDiff_boundaryParam
  isBoundary := isBoundary_boundaryParam
  chainWeight_boundaryParam _ := rfl
  chainMap_boundaryParam _ m := chainMap_boundaryParam f m
  chainMap_notMem _ _ hw := h.chainMap_notMem hw
  startsAlongCovectors _ := h.startsAlongRays.startsAlongCovectors h.isLagrangian h.symplectic_dual
  isTransverse _ _ hw m hm := absurd ⟨m, hm.symm⟩ (h.chainMap_notMem hw)
  eventually_vectorField_eq_zero _ _ := .of_forall fun _ hw m hm =>
    absurd ⟨m, hm.symm⟩ (h.chainMap_notMem hw)
  chainComponent := component
  chainComponent_boundaryParam := by
    rintro (x | x) <;> exact congrArg _ (Subtype.ext (base_edgeLinear x.1))

end IsAxial

end SkeinsOnBranes.Axial
