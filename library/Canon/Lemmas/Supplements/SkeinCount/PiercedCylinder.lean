/-
The standing cylinder with a four-space through its discs.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.FlatClosedPart
import Canon.Lemmas.SkeinCount.Cylinder.Families
import Canon.Lemmas.Topology.ProperNeighbourhood

/-!
# A four-space through the discs of the cylinder

A part without boundary that misses the Lagrangian may be added to the chain of a brane any number
of times.  For the cylinder `|z₁| = 1` this can be the four-space `{z₁ = 0}`, which meets each of
the discs `z ↦ (z, x, 0)` once.

## Main definitions

* `Supplements.PiercedCylinder.withPart`: a brane with a further part of the chain.
* `Supplements.PiercedCylinder.pierced k`: the cylinder with `k` times the four-space.

## Main result

* `Supplements.PiercedCylinder.linkingNumber_disc`: the discs have the linking number `k`.
-/

open Set Module
open SkeinsOnBranes SkeinsOnBranes.Cylinder
open SkeinCount.Flat (Part boundary_part contMDiff_part_val partOrientation)
open Canon.Models.CayleyDisc
open scoped Manifold ContDiff

noncomputable section

namespace Supplements.PiercedCylinder

section WithPart

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
  {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace (EuclideanHalfSpace 4) P]
  [IsManifold (𝓡∂ 4) ∞ P]

/-- **A brane with the part `g : P → X`, without boundary, added `k` times to its chain.**  The part
belongs to the component of `m₀`. -/
def withPart (B : RadialBraneFamily σ IM M) (hP : (𝓡∂ 4).boundary P = ∅)
    (o : Manifold.Orientation (𝓡∂ 4) P) (k : ℤ) (m₀ : M) {g : P → X}
    (hg : ContMDiff (𝓡∂ 4) 𝓘(ℝ, E) ∞ g) (hg' : IsProperMap g)
    (hgB : ∀ s w, g w ∉ range (B.map s)) : RadialBraneFamily σ IM M :=
  { B with
    Chain := B.Chain ⊕ P
    chainTopology := inferInstance
    chainT2 := inferInstance
    chainCharts := inferInstance
    chainManifold := inferInstance
    chainOrientation := B.chainOrientation.sum o
    chainWeight := ⟨Sum.elim B.chainWeight fun _ => k, fun u =>
      isOpen_sum_iff.2 ⟨B.chainWeight.isLocallyConstant u, IsLocallyConstant.const k u⟩⟩
    chainMap := fun s => Sum.elim (B.chainMap s) g
    contMDiff_chainMap := by
      have h : (fun p : ℝ × (B.Chain ⊕ P) => Sum.elim (B.chainMap p.1) g p.2) =
          Sum.elim (fun p : ℝ × B.Chain => B.chainMap p.1 p.2) (fun p : ℝ × P => g p.2) ∘
            Equiv.prodSumDistrib ℝ B.Chain P := by
        funext ⟨s, w⟩
        rcases w with w | w <;> rfl
      rw [h]
      exact (B.contMDiff_chainMap.sumElim (hg.comp contMDiff_snd)).comp
        (Diffeomorph.contMDiff_prodSumDistrib _ _ _ _ _ _)
    isProperMap_chainMap := by
      have h : (fun p : ℝ × (B.Chain ⊕ P) => (p.1, Sum.elim (B.chainMap p.1) g p.2)) =
          Sum.elim (fun p : ℝ × B.Chain => (p.1, B.chainMap p.1 p.2)) (Prod.map id g) ∘
            (Homeomorph.prodSumDistrib : ℝ × (B.Chain ⊕ P) ≃ₜ _) := by
        funext ⟨s, w⟩
        rcases w with w | w <;> rfl
      rw [h]
      exact (isProperMap_sumElim B.isProperMap_chainMap (isProperMap_id.prodMap hg')).comp
        (Homeomorph.prodSumDistrib : ℝ × (B.Chain ⊕ P) ≃ₜ _).isProperMap
    boundaryParam := Sum.inl ∘ B.boundaryParam
    contMDiff_boundaryParam := ContMDiff.inl.comp B.contMDiff_boundaryParam
    isBoundary := B.isBoundary.inl_comp hP o
    chainWeight_boundaryParam := B.chainWeight_boundaryParam
    chainMap_boundaryParam := B.chainMap_boundaryParam
    startsAlongCovectors := fun s m ν hν => by
      have h2 := (Manifold.isOutwardPointing_iff_apply_zero_neg (W := B.Chain ⊕ P) _ ν).1 hν
      obtain ⟨r, hr, h⟩ := B.startsAlongCovectors s m ν
        ((Manifold.isOutwardPointing_iff_apply_zero_neg _ ν).2
          ⟨(Manifold.Orientation.isBoundaryPoint_inl_iff _).1 h2.1, h2.2⟩)
      exact ⟨r, hr, fun w => (congrArg (fun a : E => (σ s).toFun _ ![_, -a]) (DFunLike.congr_fun
        (Manifold.mfderiv_comp_inl (Sum.elim (B.chainMap s) g) _).symm ν)).trans (h w)⟩
    eventually_vectorField_eq_zero := by
      refine fun s _ => Filter.Eventually.of_forall ?_
      rintro (w | w) hw m h
      · exact absurd ⟨m, h.symm⟩ (B.chainMap_notMem s w fun ⟨m, hm⟩ => hw ⟨m, congrArg Sum.inl hm⟩)
      · exact absurd ⟨m, h.symm⟩ (hgB s w)
    isTransverse := by
      rintro s (w | w) hw m h
      · exact absurd ⟨m, h.symm⟩ (B.chainMap_notMem s w fun ⟨m, hm⟩ => hw ⟨m, congrArg Sum.inl hm⟩)
      · exact absurd ⟨m, h.symm⟩ (hgB s w)
    chainMap_notMem := by
      rintro s (w | w) hw
      · exact B.chainMap_notMem s w fun ⟨m, hm⟩ => hw ⟨m, congrArg Sum.inl hm⟩
      · exact hgB s w
    chainComponent := ⟨Sum.elim B.chainComponent fun _ => m₀, fun u =>
      isOpen_sum_iff.2 ⟨B.chainComponent.isLocallyConstant u, IsLocallyConstant.const _ u⟩⟩
    chainComponent_boundaryParam := B.chainComponent_boundaryParam }

end WithPart

/-- The coordinates of the four-space, in terms of `exp x₂`, `y₂`, `x₃` and `y₃`. -/
def axisFun (v : EuclideanSpace ℝ (Fin 4)) : Fin 3 → ℂ :=
  ![0, ⟨Real.log (v 0), v 1⟩, ⟨v 2, v 3⟩]

/-- The four-space `{z₁ = 0}` of `ℂ³`, with the open half-space for domain. -/
def axis (v : Part) : Fin 3 → ℂ :=
  axisFun v.1.val

theorem contMDiff_axis : ContMDiff (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) ∞ axis := by
  intro v
  have hp (k : Fin 4) : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 4) => w k) v.1.val :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt
  have hl := (hp 0).log (show 0 < v.1.val 0 from v.2).ne'
  have hc {f g : EuclideanSpace ℝ (Fin 4) → ℝ} (hf : ContDiffAt ℝ ∞ f v.1.val)
      (hg : ContDiffAt ℝ ∞ g v.1.val) : ContDiffAt ℝ ∞ (fun w => (⟨f w, g w⟩ : ℂ)) v.1.val :=
    Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp _ (hf.prodMk hg)
  have h : ContDiffAt ℝ ∞ axisFun v.1.val := contDiffAt_pi.2 fun k => by
    fin_cases k
    exacts [contDiffAt_const, hc hl (hp 1), hc (hp 2) (hp 3)]
  exact h.contMDiffAt.comp v (contMDiff_part_val v)

/-- The point of the four-space over `(z₂, z₃)`. -/
def axisPoint (z : Fin 3 → ℂ) : Part :=
  ⟨⟨WithLp.toLp 2 ![Real.exp (z 1).re, (z 1).im, (z 2).re, (z 2).im], (Real.exp_pos _).le⟩,
    Real.exp_pos _⟩

theorem axisPoint_axis (v : Part) : axisPoint (axis v) = v := by
  refine Subtype.ext (Subtype.ext (PiLp.ext fun k => ?_))
  fin_cases k <;> simp [axisPoint, axis, axisFun, Real.exp_log (show 0 < v.1.val 0 from v.2)]

theorem axis_axisPoint {z : Fin 3 → ℂ} (hz : z 0 = 0) : axis (axisPoint z) = z := by
  funext k
  fin_cases k <;> simp [axisPoint, axis, axisFun, hz]

theorem isProperMap_axis : IsProperMap axis := by
  have hr : Continuous axisPoint := by
    refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)).subtype_mk _
      |>.subtype_mk _
    fin_cases k <;> simp <;> fun_prop
  exact (Function.LeftInverse.isClosedEmbedding axisPoint_axis hr
    contMDiff_axis.continuous).isProperMap

theorem axis_notMem (s : ℝ) (v : Part) : axis v ∉ range (standing.map s) := fun h => by
  have h0 := ((range_cylinderMap one_pos).subset h).1
  simp [axis, axisFun] at h0

/-- **The standing cylinder with the four-space `{z₁ = 0}` in its chain**, `k` times. -/
def pierced (k : ℤ) : RadialBraneFamily (fun _ : ℝ => Flat.symplectic) (𝓡 3) space :=
  withPart standing boundary_part partOrientation k (Classical.arbitrary space) contMDiff_axis
    isProperMap_axis axis_notMem

theorem hasFDerivAt_axisFun {v : EuclideanSpace ℝ (Fin 4)} (hv : 0 < v 0) :
    ∃ D : EuclideanSpace ℝ (Fin 4) →L[ℝ] Fin 3 → ℂ, HasFDerivAt axisFun D v ∧
      ∀ ν, D ν = ![0, ⟨(v 0)⁻¹ * ν 0, ν 1⟩, ⟨ν 2, ν 3⟩] := by
  let p (k : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj k
  let D (a b : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ :=
    (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp (a.prod b)
  have hp (k : Fin 4) : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 4) => w k) (p k) v :=
    (p k).hasFDerivAt
  have hl := (hp 0).log hv.ne'
  have hc {f g : EuclideanSpace ℝ (Fin 4) → ℝ} {f' g' : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ}
      (hf : HasFDerivAt f f' v) (hg : HasFDerivAt g g' v) :
      HasFDerivAt (fun w => (⟨f w, g w⟩ : ℂ)) (D f' g') v :=
    Complex.equivRealProdCLM.symm.hasFDerivAt.comp v (hf.prodMk hg)
  refine ⟨ContinuousLinearMap.pi ![0, D ((v 0)⁻¹ • p 0) (p 1), D (p 2) (p 3)],
    hasFDerivAt_pi.2 fun k => ?_, fun ν => ?_⟩
  · fin_cases k
    exacts [hasFDerivAt_const _ _, hc hl (hp 1), hc (hp 2) (hp 3)]
  · funext k
    fin_cases k <;> apply Complex.ext <;> simp [D, p]

theorem mfderiv_axis (v : Part) (ν : EuclideanSpace ℝ (Fin 4)) :
    mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) axis v ν =
      ![0, ⟨(v.1.val 0)⁻¹ * ν 0, ν 1⟩, ⟨ν 2, ν 3⟩] := by
  obtain ⟨D, hD, hν⟩ := hasFDerivAt_axisFun (show 0 < v.1.val 0 from v.2)
  have h2 := ((𝓡∂ 4).hasMFDerivAt (x := v.1)).comp v
    ((contMDiff_subtype_val (I := 𝓡∂ 4) (n := ∞) (U := Part)).mdifferentiable (by simp)
      v).hasMFDerivAt
  rw [Manifold.mfderiv_opens_subtype_val] at h2
  exact (DFunLike.congr_fun ((HasFDerivAt.hasMFDerivAt hD).comp v h2).mfderiv ν).trans (hν ν)

/-- The only meeting point of the disc and the chain. -/
theorem eq_middle {k : ℤ} {q : ℝ × ℝ} {s : ℝ} {p : Surface} {w : Chain ⊕ Part}
    (hp : p ∈ (𝓡∂ 2).interior Surface) (h : (discAt q).toFun p = (pierced k).chainMap s w) :
    p = Disc.middle ∧ w = Sum.inr (axisPoint (offset q)) := by
  rcases w with w | v
  · exact absurd h (chainMap_ne_discAt q s hp w)
  · have h' : ![val p, (q.1 : ℂ), (q.2 : ℂ)] = axis v := (discAt_apply q p).symm.trans h
    have h0 : val p = 0 := congrFun h' 0
    rw [h0] at h'
    exact ⟨val_injective h0, congrArg Sum.inr ((axisPoint_axis v).symm.trans
      (congrArg axisPoint h'.symm))⟩

theorem apply_middle (k : ℤ) (q : ℝ × ℝ) (s : ℝ) : (discAt q).toFun Disc.middle =
    (pierced k).chainMap s (Sum.inr (axisPoint (offset q)) : Chain ⊕ Part) :=
  (discAt_apply q Disc.middle).trans (axis_axisPoint (z := offset q) rfl).symm

/-- The differentials of the disc and the chain at the meeting point. -/
theorem sumDeriv_middle (k : ℤ) (q : ℝ × ℝ) (s : ℝ) (u : EuclideanSpace ℝ (Fin 2))
    (ν : EuclideanSpace ℝ (Fin 4)) :
    Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) (discAt q).toFun ((pierced k).chainMap s)
        Disc.middle (Sum.inr (axisPoint (offset q)) : Chain ⊕ Part) (u, ν) =
      ![⟨u 0 / 2, -(u 1) / 2⟩, ⟨(Real.exp q.1)⁻¹ * ν 0, ν 1⟩, ⟨ν 2, ν 3⟩] := by
  refine (congrArg₂ (fun a b : Fin 3 → ℂ => a + b) (mfderiv_discAt q Disc.middle u)
    ((DFunLike.congr_fun (Manifold.mfderiv_comp_inr (I := 𝓡∂ 4) (I₂ := 𝓘(ℝ, Fin 3 → ℂ))
      (Sum.elim (standing.chainMap s) axis) (axisPoint (offset q))) ν).symm.trans
        (mfderiv_axis _ ν))).trans ?_
  rw [Disc.index_middle, Disc.val_middle, firstAxis_apply]
  funext k
  fin_cases k <;> apply Complex.ext <;>
    simp [Disc.scale, centre, Disc.planeEquiv_apply, planeCoord_apply, axisPoint, offset] <;> ring

theorem sumDeriv_bijective (k : ℤ) (q : ℝ × ℝ) (s : ℝ) :
    Function.Bijective (Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) (discAt q).toFun
      ((pierced k).chainMap s) Disc.middle (Sum.inr (axisPoint (offset q)) : Chain ⊕ Part)) := by
  have hinj : Function.Injective (Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) (discAt q).toFun
      ((pierced k).chainMap s) Disc.middle (Sum.inr (axisPoint (offset q)) : Chain ⊕ Part)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨u, ν⟩ h
    have h := (sumDeriv_middle k q s u ν).symm.trans h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [Complex.ext_iff, (Real.exp_pos q.1).ne'] at h0 h1 h2
    refine Prod.ext ?_ ?_ <;> ext k <;> fin_cases k <;> simp [h0, h1, h2]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Disc.finrank_joint, Flat.finrank_complex_three])).1 hinj⟩

/-- The crossing of the disc and the four-space is positive. -/
theorem sign_middle (k : ℤ) (q : ℝ × ℝ) (s : ℝ) :
    Manifold.intersectionSign Disc.orientation (pierced k).chainOrientation Flat.ambient
      (discAt q).toFun ((pierced k).chainMap s) Disc.middle
        (Sum.inr (axisPoint (offset q)) : Chain ⊕ Part) = 1 := by
  have hb := sumDeriv_bijective k q s
  refine (dif_pos ⟨apply_middle k q s, hb⟩).trans (if_pos ?_)
  have e4 : (Matrix.of fun a c : Fin 4 => Flat.frameFour
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm c) a) = 1 := by
    ext a c
    simp [Flat.frameFour, EuclideanSpace.basisFun_apply, Matrix.one_apply]
  have hF : Flat.frameFour.orientation = (Manifold.Orientation.euclidean 4).toFun 0 :=
    (Manifold.orientation_eq_euclidean_iff Flat.frameFour 0).2
      (by rw [e4, Matrix.det_one]; exact one_pos)
  have hc : (pierced k).chainOrientation.toFun (Sum.inr (axisPoint (offset q)) : Chain ⊕ Part) =
      Flat.frameFour.orientation := hF.symm
  rw [hc]
  show Orientation.reindex ℝ (Fin 3 → ℂ) (finCongr (LinearEquiv.ofBijective _ hb).finrank_eq)
      (Orientation.map _ (LinearEquiv.ofBijective _ hb)
        (Orientation.prod Disc.boundaryFrame.orientation Flat.frameFour.orientation)) =
      Flat.frame.orientation
  rw [Orientation.prod_basis_orientation, ← Basis.orientation_map, ← Basis.orientation_reindex]
  refine Eq.symm ?_
  rw [Basis.orientation_eq_iff_det_pos, Basis.det_apply,
    ← Matrix.det_reindex_self (finCongr Flat.finrank_complex_three)]
  have e : Matrix.reindex (finCongr Flat.finrank_complex_three)
      (finCongr Flat.finrank_complex_three) (Flat.frame.toMatrix
        ((Disc.jointFrame.map (LinearEquiv.ofBijective _ hb)).reindex
          (finCongr (LinearEquiv.ofBijective _ hb).finrank_eq))) =
      !![0, 1/2, 0, 0, 0, 0; -1/2, 0, 0, 0, 0, 0; 0, 0, (Real.exp q.1)⁻¹, 0, 0, 0;
        0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 1] := by
    ext i j
    have hj : (finCongr (LinearEquiv.ofBijective _ hb).finrank_eq).symm
        ((finCongr Flat.finrank_complex_three).symm j) = j.cast Disc.finrank_joint.symm :=
      Fin.ext rfl
    have ha : (Disc.jointFrame.map (LinearEquiv.ofBijective _ hb)).reindex
          (finCongr (LinearEquiv.ofBijective _ hb).finrank_eq)
          ((finCongr Flat.finrank_complex_three).symm j) =
        Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) (discAt q).toFun ((pierced k).chainMap s)
          Disc.middle (Sum.inr (axisPoint (offset q)) : Chain ⊕ Part)
            (Disc.jointFrame (j.cast Disc.finrank_joint.symm)) := by
      rw [Basis.reindex_apply, hj, Basis.map_apply]
      rfl
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Basis.toMatrix_apply, ha,
      Disc.jointFrame_apply, Disc.frame_repr]
    fin_cases i <;> fin_cases j <;> simp [sumDeriv_middle]
  rw [show (Disc.boundaryFrame.prod Flat.frameFour).reindex (Orientation.finSumFinrankEquiv ℝ _ _) =
    Disc.jointFrame from rfl, e]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  nlinarith [inv_pos.2 (Real.exp_pos q.1)]

theorem isTransverse_disc (k : ℤ) (q : ℝ × ℝ) (s : ℝ) :
    (discAt q).IsTransverse (pierced k).toBraneFamily s := by
  obtain ⟨h0, h1, -⟩ := isTransverse_discAt q s
  refine NodalMap.isTransverseOff_of_radial ⟨h0, fun p hp => ⟨(h1 p hp).1.1, (h1 p hp).2⟩,
    fun p hp => ⟨notMem_standing_discAt q s hp.1, fun w hw => ?_⟩⟩
  obtain ⟨rfl, rfl⟩ := eq_middle hp.1 hw
  exact (sumDeriv_bijective k q s).2

/-- The discs leave the chain at their boundary. -/
theorem leavesChain_disc (k : ℤ) (q : ℝ × ℝ) (s : ℝ) :
    (discAt q).LeavesChain (pierced k).toBraneFamily s :=
  ⟨(leavesChain_discAt q s).1, fun p hp => ⟨fun w hw => by_contra fun h =>
    (pierced k).chainMap_notMem s w h (hw ▸ (leavesChain_discAt q s).1 hp),
    ((leavesChain_discAt q s).2 p hp).2⟩⟩

/-- **The discs have the linking number `k`** with the cylinder. -/
theorem linkingNumber_disc (k : ℤ) (q : ℝ × ℝ) (s : ℝ) :
    (discAt q).linkingNumber (pierced k) s =
      Finsupp.single (Classical.arbitrary space : ConnectedComponents space) k := by
  classical
  rw [(leavesChain_disc k q s).linkingNumber_eq, NodalMap.chainCount,
    finsum_eq_single (α := (discAt q).carrier × (pierced k).Chain) _
    ((Disc.middle, Sum.inr (axisPoint (offset q))) : Surface × (Chain ⊕ Part))]
  · refine (if_pos (show (Disc.middle : (discAt q).carrier) ∈
      (𝓡∂ 2).interior (discAt q).carrier from Disc.middle_mem_interior)).trans
        (congrArg (Finsupp.single _) ?_)
    exact (congrArg (k * ·) (sign_middle k q s)).trans (mul_one k)
  · rintro ⟨p, w⟩ hne
    split_ifs with hp
    · rw [Manifold.intersectionSign_of_ne, mul_zero, Finsupp.single_zero]
      exact fun h => hne (Prod.ext (eq_middle hp h).1 (eq_middle hp h).2)
    · rfl

/-- The class of the discs. -/
def piercedClass (k : ℤ) : (pierced k).RelativeClass :=
  flatDiscClass 0

/-- The disc `z ↦ (z, x, 0)` at the position `x` of the parameter. -/
abbrev moving (k : ℤ) : CurveFamily (pierced k) (piercedClass k) where
  Label := ℝ
  curve x := discAt (x, 0)
  eq_of_isomorphic := Cylinder.moving.eq_of_isomorphic
  hasCurveTopology := Cylinder.moving.hasCurveTopology
  Param := ℝ
  pathConnected := inferInstance
  time _ := 0
  continuous_time := continuous_const
  moduli x := {x}
  isCurveAt := Cylinder.moving.isCurveAt
  isCurveAt_time := Cylinder.moving.isCurveAt_time

end Supplements.PiercedCylinder
