/-
Two parallel copies of ℝ³ in ℂ³ with four half-spaces.
-/
import Canon.Lemmas.Manifold.InducedMetric
import Canon.Lemmas.Manifold.OrientedBoundarySumMap
import Canon.Lemmas.SkeinCount.FlatModel
import Canon.Lemmas.Topology.ProperNeighbourhood

/-!
# Two parallel copies of `ℝ³`

`ℝ³` and `ℝ³ + (i, 0, 0)`, each with the field `∂/∂x₃` and two half-spaces over it.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

open Set Module Topology
open scoped Manifold ContDiff

namespace SkeinsOnBranes.Flat

/-- The vector from the first copy of `ℝ³` to the second. -/
def offset : Fin 3 → ℂ :=
  Pi.single 0 Complex.I

/-- The two copies of `ℝ³`. -/
def twoReal : EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℂ) :=
  Sum.elim real fun x => real x + offset

theorem contMDiff_twoReal : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) ∞ twoReal :=
  real.contMDiff.sumElim (real.contDiff.add contDiff_const).contMDiff

theorem mfderiv_twoReal (m : EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3)) : mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) twoReal m v = real v := by
  rcases m with x | x
  · refine (DFunLike.congr_fun (Manifold.mfderiv_comp_inl twoReal x) v).symm.trans ?_
    show mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) real x v = _
    rw [mfderiv_eq_fderiv, real.fderiv]
    rfl
  · refine (DFunLike.congr_fun (Manifold.mfderiv_comp_inr twoReal x) v).symm.trans ?_
    show mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (fun x => real x + offset) x v = _
    rw [mfderiv_eq_fderiv, fderiv_add_const, real.fderiv]
    rfl

/-- The first coordinates of the two copies are different. -/
theorem im_twoReal (m : EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3)) :
    (twoReal m 0).im = Sum.elim (fun _ => 0) (fun _ => 1) m := by
  rcases m with x | x <;> simp [twoReal, offset, real_apply]

theorem twoReal_injective : Function.Injective twoReal := by
  intro m m' h
  have h0 := (im_twoReal m).symm.trans ((congrArg (fun z : Fin 3 → ℂ => (z 0).im) h).trans
    (im_twoReal m'))
  rcases m with x | x <;> rcases m' with y | y
  · exact congrArg _ (real_injective h)
  · simp at h0
  · simp at h0
  · exact congrArg _ (real_injective (add_right_cancel h))

theorem isClosedEmbedding_twoReal : IsClosedEmbedding twoReal := by
  have h : IsClosedEmbedding real :=
    real.toLinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 real_injective)
  exact h.sumElim ((Homeomorph.addRight offset).isClosedEmbedding.comp h) twoReal_injective

theorem isLagrangian_twoReal : symplectic.IsLagrangianEmbedding (𝓡 3) twoReal := by
  refine ⟨⟨isClosedEmbedding_twoReal.isEmbedding, contMDiff_twoReal, fun m v w h => ?_⟩,
    isLagrangian.2.1, fun m v w => ?_⟩
  · exact real_injective ((mfderiv_twoReal m v).symm.trans (h.trans (mfderiv_twoReal m w)))
  · exact (congrArg₂ (fun a b => form ![a, b]) (mfderiv_twoReal m v) (mfderiv_twoReal m w)).trans
      (form_real v w)

/-- One half-space for each copy of `ℝ³`. -/
def twoHalf (e : ℝ) : Chain → (Fin 3 → ℂ) :=
  Sum.elim (fun v => halfLinear e v.val) fun v => halfLinear e v.val + offset

theorem contMDiff_twoHalf (e : ℝ) : ContMDiff (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) ∞ (twoHalf e) :=
  ((halfLinear e).contMDiff.comp (ModelWithCorners.contMDiff (I := 𝓡∂ 4))).sumElim
    (((halfLinear e).contDiff.add contDiff_const).contMDiff.comp
      (ModelWithCorners.contMDiff (I := 𝓡∂ 4)))

theorem mfderiv_twoHalf (e : ℝ) (w : Chain) (ν : EuclideanSpace ℝ (Fin 4)) :
    mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) (twoHalf e) w ν = halfLinear e ν := by
  rcases w with v | v
  · exact (DFunLike.congr_fun (Manifold.mfderiv_comp_inl (twoHalf e) v) ν).symm.trans
      (mfderiv_half e v ν)
  · refine (DFunLike.congr_fun (Manifold.mfderiv_comp_inr (twoHalf e) v) ν).symm.trans ?_
    have h := ((halfLinear e).hasFDerivAt (x := v.val)).add_const offset |>.hasMFDerivAt.comp v
      ((𝓡∂ 4).hasMFDerivAt (x := v))
    exact DFunLike.congr_fun h.mfderiv ν

/-- The half-spaces meet the copies of `ℝ³` in their edges only. -/
theorem exists_of_twoHalf_eq {e : ℝ} (he : e ≠ 0) {w : Chain}
    {m : EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3)} (h : twoHalf e w = twoReal m) :
    w ∈ range boundaryParam := by
  have h0 : (twoHalf e w 2).im = 0 := by
    rw [h]
    rcases m with x | x <;> simp [twoReal, offset, real_apply]
  have key : ∀ v : EuclideanHalfSpace 4, (halfLinear e v.val 2).im = 0 → v ∈ range edge := by
    intro v hv
    rw [range_edge, mem_boundary_iff]
    rw [halfLinear_apply] at hv
    simpa [he] using hv
  rcases w with v | v
  · obtain ⟨x, rfl⟩ := key v h0
    exact ⟨Sum.inl x, rfl⟩
  · obtain ⟨x, rfl⟩ := key v (by simpa [twoHalf, offset] using h0)
    exact ⟨Sum.inr x, rfl⟩

theorem isProperMap_twoHalf {e : ℝ} (he : e ≠ 0) : IsProperMap (twoHalf e) :=
  isProperMap_sumElim (isClosedEmbedding_half he).isProperMap
    ((Homeomorph.addRight offset).isClosedEmbedding.comp (isClosedEmbedding_half he)).isProperMap

theorem twoHalf_boundaryParam (e : ℝ)
    (m : EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3)) :
    twoHalf e (boundaryParam m) = twoReal m := by
  rcases m with x | x <;> simp [twoHalf, twoReal, boundaryParam, halfLinear_edge]

/-- The four half-spaces start along the covectors of the field and their negatives. -/
theorem exists_covector_twoReal
    (m : (EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3)) ⊕
      (EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3))) (ν : EuclideanSpace ℝ (Fin 4))
    (hν : Manifold.IsOutwardPointing (𝓡∂ 4) (Sum.map boundaryParam boundaryParam m) ν) :
    ∃ r : ℝ, 0 < r ∧ ∀ w : EuclideanSpace ℝ (Fin 3),
      form ![mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) twoReal (Sum.elim id id m) w,
        -mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) (Sum.elim (twoHalf 1) (twoHalf (-1)))
          (Sum.map boundaryParam boundaryParam m) ν] =
      Sum.elim (fun _ => 1) (fun _ => -1) m * r * inner ℝ field w := by
  have hν0 := ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 hν).2
  have key (e : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
      form ![real w, -halfLinear e ν] = e * -ν 0 * inner ℝ field w := by
    have h (a b c : Fin 3 → ℂ) (t : ℝ) :
        form ![a, t • b + c] = t * form ![a, b] + form ![a, c] := by
      have h (v : Fin 3 → ℂ) : (![a, v] : Fin 2 → Fin 3 → ℂ) = Function.update ![a, 0] 1 v := by
        ext i; fin_cases i <;> rfl
      rw [h, form.map_update_add, form.map_update_smul, ← h, ← h, smul_eq_mul]
    rw [neg_halfLinear, h, form_dual, form_real, add_zero]
  refine ⟨-ν 0, neg_pos.2 hν0, fun w => ?_⟩
  rcases m with m | m
  · exact (congrArg₂ (fun a b : Fin 3 → ℂ => form ![a, -b]) (mfderiv_twoReal m w)
      ((DFunLike.congr_fun (Manifold.mfderiv_comp_inl (I := 𝓡∂ 4) (I₂ := 𝓘(ℝ, Fin 3 → ℂ))
        (Sum.elim (twoHalf 1) (twoHalf (-1))) (boundaryParam m)) ν).symm.trans
          (mfderiv_twoHalf 1 (boundaryParam m) ν))).trans (key 1 w)
  · exact (congrArg₂ (fun a b : Fin 3 → ℂ => form ![a, -b]) (mfderiv_twoReal m w)
      ((DFunLike.congr_fun (Manifold.mfderiv_comp_inr (I := 𝓡∂ 4) (I₂ := 𝓘(ℝ, Fin 3 → ℂ))
        (Sum.elim (twoHalf 1) (twoHalf (-1))) (boundaryParam m)) ν).symm.trans
          (mfderiv_twoHalf (-1) (boundaryParam m) ν))).trans (key (-1) w)

/-- The Euclidean metric on the two copies. -/
theorem exists_twoMetric : ∃ g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞
    (EuclideanSpace ℝ (Fin 3)) (fun m : EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3) =>
      TangentSpace (𝓡 3) m), ∀ m (v w : EuclideanSpace ℝ (Fin 3)), g.inner m v w = inner ℝ v w := by
  have hf : ContMDiff (𝓡 3) (𝓡 3) ∞ (Sum.elim id id : EuclideanSpace ℝ (Fin 3) ⊕
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) := contMDiff_id.sumElim contMDiff_id
  have hd (m : EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3)) (v : EuclideanSpace ℝ (Fin 3)) :
      mfderiv (𝓡 3) (𝓡 3) (Sum.elim id id : EuclideanSpace ℝ (Fin 3) ⊕
        EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) m v = v := by
    rcases m with x | x
    · exact (DFunLike.congr_fun (Manifold.mfderiv_comp_inl (Sum.elim id id) x) v).symm.trans
        (DFunLike.congr_fun mfderiv_id v)
    · exact (DFunLike.congr_fun (Manifold.mfderiv_comp_inr (Sum.elim id id) x) v).symm.trans
        (DFunLike.congr_fun mfderiv_id v)
  obtain ⟨g, hg⟩ := Manifold.exists_inducedMetric (β := innerSL ℝ)
    (fun v w : EuclideanSpace ℝ (Fin 3) => real_inner_comm w v)
    (fun v hv => real_inner_self_pos.2 hv) hf fun m v w h => (hd m v).symm.trans (h.trans (hd m w))
  exact ⟨g, fun m v w => (hg m v w).trans (congrArg₂
    (fun a b : EuclideanSpace ℝ (Fin 3) => inner ℝ a b) (hd m v) (hd m w))⟩

/-- The field `∂/∂x₃` on the two copies is smooth. -/
theorem contMDiff_twoField : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
    fun m : EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3) =>
      (⟨m, field⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3))) := by
  have h : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x : EuclideanSpace ℝ (Fin 3) =>
      (⟨x, field⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
    contMDiff_field.comp ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)
  have hl := (ContMDiff.inl (I := 𝓡 3) (n := ∞) (M := EuclideanSpace ℝ (Fin 3))
    (M' := EuclideanSpace ℝ (Fin 3))).contMDiff_tangentMap (m := ∞) le_rfl |>.comp h
  have hr := (ContMDiff.inr (I := 𝓡 3) (n := ∞) (M := EuclideanSpace ℝ (Fin 3))
    (M' := EuclideanSpace ℝ (Fin 3))).contMDiff_tangentMap (m := ∞) le_rfl |>.comp h
  refine (hl.sumElim hr).congr fun m => ?_
  rcases m with x | x
  · exact congrArg (Bundle.TotalSpace.mk (F := EuclideanSpace ℝ (Fin 3)) (Sum.inl x))
      (DFunLike.congr_fun (mfderiv_sumInl (I := 𝓡 3) (M' := EuclideanSpace ℝ (Fin 3)) (q := x)
        (p := Sum.inl x)) field).symm
  · exact congrArg (Bundle.TotalSpace.mk (F := EuclideanSpace ℝ (Fin 3)) (Sum.inr x))
      (DFunLike.congr_fun (mfderiv_sumInr (I := 𝓡 3) (M := EuclideanSpace ℝ (Fin 3)) (q' := x))
        field).symm

/-- The four half-spaces meet the copies of `ℝ³` in their edges only. -/
theorem mem_range_parallel {w : Chain ⊕ Chain}
    {m : EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3)}
    (h : Sum.elim (twoHalf 1) (twoHalf (-1)) w = twoReal m) :
    w ∈ range (Sum.map boundaryParam boundaryParam) := by
  rcases w with w | w
  · obtain ⟨x, rfl⟩ := exists_of_twoHalf_eq one_ne_zero h
    exact ⟨Sum.inl x, rfl⟩
  · obtain ⟨x, rfl⟩ := exists_of_twoHalf_eq (by norm_num) h
    exact ⟨Sum.inr x, rfl⟩

/-- The copies of `ℝ³` are the components of the brane. -/
def copy (b : Bool) : ConnectedComponents (EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3)) :=
  (bif b then Sum.inl 0 else Sum.inr 0 : EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3))

theorem copy_isLeft (m : EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3)) :
    copy m.isLeft = m := by
  rcases m with x | x
  · exact ConnectedComponents.coe_eq_coe'.2 ((isPreconnected_range continuous_inl
      ).subset_connectedComponent (mem_range_self x) (mem_range_self 0))
  · exact ConnectedComponents.coe_eq_coe'.2 ((isPreconnected_range continuous_inr
      ).subset_connectedComponent (mem_range_self x) (mem_range_self 0))

theorem copy_injective : Function.Injective copy := by
  have h : copy true ≠ copy false := fun h => by
    obtain ⟨_, h⟩ := isClopen_range_inl.connectedComponent_subset (mem_range_self 0)
      (ConnectedComponents.coe_eq_coe'.1 h.symm)
    cases h
  rintro (_ | _) (_ | _) h'
  exacts [rfl, absurd h'.symm h, absurd h' h, rfl]

/-- The copy of `ℝ³` to which a half-space belongs. -/
def chainCopy : LocallyConstant (Chain ⊕ Chain)
    (ConnectedComponents (EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3))) :=
  LocallyConstant.map copy ⟨fun w => (Sum.elim id id w).isLeft,
    (IsLocallyConstant.iff_continuous _).2
      (continuous_sum_dom.2 ⟨continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩,
        continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩⟩)⟩

end SkeinsOnBranes.Flat
