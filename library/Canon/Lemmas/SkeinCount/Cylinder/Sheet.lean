/-
The standing cylinder with a further sheet of its four-chain.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.FlatClosedPart
import Canon.Lemmas.SkeinCount.CylinderBrane
import Canon.Lemmas.SkeinCount.DiscModel

/-!
# A cylinder whose chain has a further sheet

The four-space `{0} × ℂ²` of `ℂ³` misses the standing cylinder and crosses each of the discs
`z ↦ (z, a, b)` in one point, positively.  It may be added to the chain with any weight.

## Main definitions and results

* `SkeinsOnBranes.Cylinder.pierced n`: the brane, with the weight `n` for the four-space.
* `SkeinsOnBranes.Cylinder.axisDisc`: the discs.
* `SkeinsOnBranes.Cylinder.finsum_crossings`: sums over the crossings of a disc with the chain.
-/

noncomputable section

open Set Module
open SkeinCount.Flat (Part boundary_part contMDiff_part_val partOrientation)
open scoped Manifold ContDiff
open EuclideanHalfSpace Canon.Models.CayleyDisc

namespace SkeinsOnBranes.Cylinder

/-- The four-space `{0} × ℂ²`, in terms of `exp x₂`, `y₂`, `x₃` and `y₃`. -/
def sheetFun (v : EuclideanSpace ℝ (Fin 4)) : Fin 3 → ℂ :=
  ![0, ⟨Real.log (v 0), v 1⟩, ⟨v 2, v 3⟩]

/-- The four-space `{0} × ℂ²`, with the open half-space for domain. -/
def sheet (v : Part) : Fin 3 → ℂ :=
  sheetFun v.1.val

theorem hasFDerivAt_sheetFun {v : EuclideanSpace ℝ (Fin 4)} (hv : 0 < v 0) :
    ∃ D : EuclideanSpace ℝ (Fin 4) →L[ℝ] Fin 3 → ℂ, HasFDerivAt sheetFun D v ∧
      ∀ u : EuclideanSpace ℝ (Fin 4), D u = ![0, ⟨(v 0)⁻¹ * u 0, u 1⟩, ⟨u 2, u 3⟩] := by
  let p (k : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj k
  let D (a b : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ :=
    (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp (a.prod b)
  have hp (k : Fin 4) : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 4) => w k) (p k) v :=
    (p k).hasFDerivAt
  have hc {f g : EuclideanSpace ℝ (Fin 4) → ℝ} {f' g' : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ}
      (hf : HasFDerivAt f f' v) (hg : HasFDerivAt g g' v) :
      HasFDerivAt (fun w => (⟨f w, g w⟩ : ℂ)) (D f' g') v :=
    Complex.equivRealProdCLM.symm.hasFDerivAt.comp v (hf.prodMk hg)
  refine ⟨ContinuousLinearMap.pi ![0, D ((v 0)⁻¹ • p 0) (p 1), D (p 2) (p 3)],
    hasFDerivAt_pi.2 fun k => ?_, fun u => ?_⟩
  · fin_cases k
    exacts [hasFDerivAt_const _ _, hc ((hp 0).log hv.ne') (hp 1), hc (hp 2) (hp 3)]
  · funext k
    fin_cases k <;> apply Complex.ext <;> simp [D, p]

theorem contMDiff_sheet : ContMDiff (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) ∞ sheet := by
  intro v
  have hp (k : Fin 4) : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 4) => w k) v.1.val :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt
  have hc {f g : EuclideanSpace ℝ (Fin 4) → ℝ} (hf : ContDiffAt ℝ ∞ f v.1.val)
      (hg : ContDiffAt ℝ ∞ g v.1.val) : ContDiffAt ℝ ∞ (fun w => (⟨f w, g w⟩ : ℂ)) v.1.val :=
    Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp _ (hf.prodMk hg)
  have h : ContDiffAt ℝ ∞ sheetFun v.1.val := contDiffAt_pi.2 fun k => by
    fin_cases k
    · exact contDiffAt_const
    · exact hc ((hp 0).log (show 0 < v.1.val 0 from v.2).ne') (hp 1)
    · exact hc (hp 2) (hp 3)
  exact h.contMDiffAt.comp v (contMDiff_part_val v)

/-- The point of the four-space with the given last two coordinates. -/
def sheetPoint (z : Fin 3 → ℂ) : Part :=
  ⟨⟨WithLp.toLp 2 ![Real.exp (z 1).re, (z 1).im, (z 2).re, (z 2).im], (Real.exp_pos _).le⟩,
    Real.exp_pos _⟩

theorem sheetPoint_sheet (v : Part) : sheetPoint (sheet v) = v := by
  refine Subtype.ext (Subtype.ext (PiLp.ext fun k => ?_))
  fin_cases k <;> simp [sheetPoint, sheet, sheetFun, Real.exp_log (show 0 < v.1.val 0 from v.2)]

theorem isProperMap_sheet : IsProperMap sheet := by
  have hr : Continuous sheetPoint := by
    refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)).subtype_mk _
      |>.subtype_mk _
    fin_cases k <;> simp <;> fun_prop
  exact (Function.LeftInverse.isClosedEmbedding sheetPoint_sheet hr
    contMDiff_sheet.continuous).isProperMap

theorem sheet_notMem (v : Part) (s : ℝ) : sheet v ∉ range (standing.map s) := fun h => by
  have h0 := ((range_cylinderMap one_pos).subset h).1
  rw [show sheet v 0 = 0 from rfl, norm_zero] at h0
  exact zero_ne_one h0

theorem contMDiff_chainMap : ContMDiff (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) ∞ (chainMap 1) :=
  standing.contMDiff_chainMap.comp
    (contMDiff_const.prodMk contMDiff_id : ContMDiff (𝓡∂ 4) _ ∞ fun w : Chain => ((0 : ℝ), w))

theorem isProperMap_chainMap_one : IsProperMap (chainMap 1) := by
  refine isProperMap_of_comp_of_inj contMDiff_chainMap.continuous
    (Continuous.prodMk_right (0 : ℝ)) ?_ (Prod.mk_right_injective 0)
  exact standing.isProperMap_chainMap.comp (Function.LeftInverse.isClosedEmbedding
    (f := Prod.snd) (fun _ => rfl) continuous_snd (Continuous.prodMk_right (0 : ℝ))).isProperMap

theorem chainMap_notMem_pierced (s : ℝ) (w : Chain ⊕ Part)
    (hw : w ∉ range (Sum.inl ∘ boundaryParam)) :
    Sum.elim (chainMap 1) sheet w ∉ range (standing.map s) := by
  rcases w with w | w
  · exact standing.chainMap_notMem s w fun ⟨m, hm⟩ => hw ⟨m, congrArg Sum.inl hm⟩
  · exact sheet_notMem w s

/-- The **standing cylinder with the four-space** `{0} × ℂ²`, of weight `n`, added to its chain. -/
def pierced (n : ℤ) : RadialBraneFamily (fun _ : ℝ => Flat.symplectic) (𝓡 3) space :=
  { standing with
    Chain := Chain ⊕ Part
    chainTopology := inferInstance
    chainT2 := inferInstance
    chainCharts := inferInstance
    chainManifold := inferInstance
    chainOrientation := chainOrientation.sum partOrientation
    chainWeight := ⟨Sum.elim (fun _ => 1) fun _ => n,
      (IsLocallyConstant.iff_continuous _).2 (continuous_const.sumElim continuous_const)⟩
    chainMap := fun _ => Sum.elim (chainMap 1) sheet
    contMDiff_chainMap := (contMDiff_chainMap.sumElim contMDiff_sheet).comp contMDiff_snd
    isProperMap_chainMap := isProperMap_id.prodMap
      (TopologicalFour.HalfSpaceModels.isProperMap_sumElim isProperMap_chainMap_one
        isProperMap_sheet)
    boundaryParam := Sum.inl ∘ boundaryParam
    contMDiff_boundaryParam := ContMDiff.inl.comp contMDiff_boundaryParam
    isBoundary := isBoundary_boundaryParam.inl_comp boundary_part _
    chainWeight_boundaryParam := fun _ => rfl
    chainMap_boundaryParam := fun s m => standing.chainMap_boundaryParam s m
    startsAlongCovectors := fun s m ν hν => by
      have h2 := (Manifold.isOutwardPointing_iff_apply_zero_neg (W := Chain ⊕ Part) _ ν).1 hν
      obtain ⟨r, hr, h⟩ := standing.startsAlongCovectors s m ν
        ((Manifold.isOutwardPointing_iff_apply_zero_neg _ ν).2
          ⟨(Manifold.Orientation.isBoundaryPoint_inl_iff _).1 h2.1, h2.2⟩)
      exact ⟨r, hr, fun w => Eq.trans (congrArg (fun a : Fin 3 → ℂ => Flat.form ![_, -a])
        (DFunLike.congr_fun (Manifold.mfderiv_comp_inl (Sum.elim (chainMap 1) sheet) _).symm ν))
          (h w)⟩
    isTransverse := fun s w hw m h => absurd ⟨m, h.symm⟩ (chainMap_notMem_pierced s w hw)
    eventually_vectorField_eq_zero := fun s _ => .of_forall fun w hw m h =>
      absurd ⟨m, h.symm⟩ (chainMap_notMem_pierced s w hw)
    chainMap_notMem := chainMap_notMem_pierced
    chainComponent := LocallyConstant.const _ (Classical.arbitrary space)
    chainComponent_boundaryParam := fun _ => Subsingleton.elim _ _ }

/-! ### The crossing with a disc -/

variable (q : ℝ × ℝ)

/-- The disc `z ↦ (z, a, b)`, as a map. -/
def axisDisc (p : Surface) : Fin 3 → ℂ :=
  ![val p, q.1, q.2]

theorem contMDiff_axisDisc : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ (axisDisc q) := by
  have h : ContDiff ℝ ∞ fun z : ℂ => (![z, q.1, q.2] : Fin 3 → ℂ) := contDiff_pi.2 fun k => by
    fin_cases k
    exacts [contDiff_id, contDiff_const, contDiff_const]
  exact h.contMDiff.comp Disc.contMDiff_val

theorem mfderiv_axisDisc (p : Surface) (v : EuclideanSpace ℝ (Fin 2)) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (axisDisc q) p v =
      ![Disc.scale (Disc.index p) (val p) * Disc.planeEquiv v, 0, 0] := by
  have h : HasFDerivAt (fun z : ℂ => (![z, q.1, q.2] : Fin 3 → ℂ))
      (ContinuousLinearMap.pi ![ContinuousLinearMap.id ℝ ℂ, 0, 0]) (val p) :=
    hasFDerivAt_pi.2 fun k => by
      fin_cases k
      exacts [hasFDerivAt_id _, hasFDerivAt_const _ _, hasFDerivAt_const _ _]
  have h' := h.hasMFDerivAt.comp p
    ((Disc.contMDiff_val.mdifferentiable (by norm_num)) p).hasMFDerivAt
  rw [← Disc.mfderiv_val]
  refine (DFunLike.congr_fun h'.mfderiv v).trans ?_
  funext k
  fin_cases k <;> rfl

/-- The point in which the disc crosses the four-space. -/
def piercing : Part :=
  sheetPoint ![0, q.1, q.2]

theorem axisDisc_middle : axisDisc q Disc.middle = sheet (piercing q) := by
  funext k
  fin_cases k <;> apply Complex.ext <;>
    simp [axisDisc, Disc.val_middle, piercing, sheetPoint, sheet, sheetFun]

/-- The differentials of the disc and of the chain at the crossing. -/
def crossingDeriv : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4)) →ₗ[ℝ] (Fin 3 → ℂ) :=
  Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) (axisDisc q) (Sum.elim (chainMap 1) sheet)
    Disc.middle (Sum.inr (piercing q))

theorem crossingDeriv_apply (u : EuclideanSpace ℝ (Fin 2)) (ν : EuclideanSpace ℝ (Fin 4)) :
    crossingDeriv q (u, ν) =
      ![⟨u 0 / 2, -u 1 / 2⟩, ⟨(Real.exp q.1)⁻¹ * ν 0, ν 1⟩, ⟨ν 2, ν 3⟩] := by
  obtain ⟨D, hD, hν⟩ := hasFDerivAt_sheetFun (piercing q).2
  have h1 : mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) sheet (piercing q) = D := by
    have h2 := ((𝓡∂ 4).hasMFDerivAt (x := (piercing q).1)).comp (piercing q)
      ((contMDiff_subtype_val (I := 𝓡∂ 4) (n := ∞) (U := Part)).mdifferentiable (by simp)
        (piercing q)).hasMFDerivAt
    rw [Manifold.mfderiv_opens_subtype_val] at h2
    exact ((HasFDerivAt.hasMFDerivAt hD).comp (piercing q) h2).mfderiv
  have h3 : (show Fin 3 → ℂ from mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) (Sum.elim (chainMap 1) sheet)
      (Sum.inr (piercing q)) ν) = D ν :=
    (DFunLike.congr_fun (Manifold.mfderiv_comp_inr (Sum.elim (chainMap 1) sheet) _).symm ν).trans
      (DFunLike.congr_fun h1 ν)
  show (show Fin 3 → ℂ from mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (axisDisc q) Disc.middle u) +
      (show Fin 3 → ℂ from mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) (Sum.elim (chainMap 1) sheet)
        (Sum.inr (piercing q)) ν) = _
  rw [h3, hν, mfderiv_axisDisc, Disc.index_middle, Disc.val_middle]
  funext k
  fin_cases k <;> apply Complex.ext <;>
    simp [Disc.scale, centre, Disc.planeEquiv_apply, planeCoord_apply, piercing, sheetPoint] <;>
    ring

theorem crossingDeriv_bijective : Function.Bijective (crossingDeriv q) := by
  have h : Function.Injective (crossingDeriv q) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨u, ν⟩ h
    rw [crossingDeriv_apply] at h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [Complex.ext_iff] at h0 h1 h2
    refine Prod.ext ?_ ?_ <;> ext k <;> fin_cases k <;>
      simp [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
  exact ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Disc.finrank_joint, Flat.finrank_complex_three])).1 h⟩

/-- The disc crosses the four-space positively. -/
theorem sign_piercing : Manifold.intersectionSign Disc.orientation
    (chainOrientation.sum partOrientation) Flat.ambient (axisDisc q)
    (Sum.elim (chainMap 1) sheet) Disc.middle (Sum.inr (piercing q)) = 1 := by
  have hb := crossingDeriv_bijective q
  refine (dif_pos ⟨axisDisc_middle q, hb⟩).trans (if_pos ?_)
  have e4 : (Matrix.of fun a c : Fin 4 => Flat.frameFour
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm c) a) = 1 := by
    ext a c
    simp [Flat.frameFour, EuclideanSpace.basisFun_apply, Matrix.one_apply]
  have hF : Flat.frameFour.orientation = (Manifold.Orientation.euclidean 4).toFun 0 :=
    (Manifold.orientation_eq_euclidean_iff Flat.frameFour 0).2
      (by rw [e4, Matrix.det_one]; exact one_pos)
  have hc : (chainOrientation.sum partOrientation).toFun (Sum.inr (piercing q)) =
      Flat.frameFour.orientation := hF.symm
  rw [hc]
  show Orientation.reindex ℝ (Fin 3 → ℂ) (finCongr (LinearEquiv.ofBijective _ hb).finrank_eq)
      (Orientation.map _ (LinearEquiv.ofBijective _ hb)
        (Orientation.prod Disc.boundaryFrame.orientation Flat.frameFour.orientation)) =
      Flat.frame.orientation
  rw [Orientation.prod_basis_orientation, ← Basis.orientation_map, ← Basis.orientation_reindex,
    eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_apply,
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
        crossingDeriv q (Disc.jointFrame (j.cast Disc.finrank_joint.symm)) := by
      rw [Basis.reindex_apply, hj, Basis.map_apply]
      rfl
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Basis.toMatrix_apply, ha,
      Disc.jointFrame_apply, Disc.frame_repr]
    fin_cases i <;> fin_cases j <;> simp [crossingDeriv_apply]
  rw [show (Disc.boundaryFrame.prod Flat.frameFour).reindex
    (Orientation.finSumFinrankEquiv ℝ _ _) = Disc.jointFrame from rfl, e]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  linarith [inv_pos.2 (Real.exp_pos q.1)]

/-- A disc meets the chain in one point only. -/
theorem eq_of_axisDisc_eq {p : Surface} {w : Chain ⊕ Part} (hp : p ∈ (𝓡∂ 2).interior Surface)
    (h : axisDisc q p = Sum.elim (chainMap 1) sheet w) :
    p = Disc.middle ∧ w = Sum.inr (piercing q) := by
  rcases w with w | w
  · have hlt : ‖val p‖ < 1 := lt_of_le_of_ne (norm_val_le p) fun h => Set.disjoint_left.1
      ((𝓡∂ 2).disjoint_interior_boundary (M := Surface)) hp ((mem_boundary_iff p).2 h)
    have key (e : ℝ) (he : e * e = 1) (v : halfDomain) : flapFun 1 e v.1.val ≠ axisDisc q p :=
      fun hv => hlt.ne ((flapFun_mem one_pos he _).1 ⟨v, hv⟩).1
    rcases w with v | v
    exacts [absurd h.symm (key 1 (one_mul 1) v), absurd h.symm (key (-1) (by norm_num) v)]
  · refine ⟨val_injective ((congrFun h 0).trans Disc.val_middle.symm), congrArg Sum.inr ?_⟩
    rw [← sheetPoint_sheet w, ← show _ = sheet w from h]
    rfl

open Classical in
/-- **Sums over the crossings** of a disc with the chain have one term, that of the four-space with
the sign one. -/
theorem finsum_crossings {G : Type*} [AddCommMonoid G] (g : Chain ⊕ Part → ℤ → G)
    (hg : ∀ w, g w 0 = 0) :
    ∑ᶠ r : Surface × (Chain ⊕ Part), (if r.1 ∈ (𝓡∂ 2).interior Surface then
      g r.2 (Manifold.intersectionSign Disc.orientation (chainOrientation.sum partOrientation)
        Flat.ambient (axisDisc q) (Sum.elim (chainMap 1) sheet) r.1 r.2) else 0) =
      g (Sum.inr (piercing q)) 1 := by
  rw [finsum_eq_single _ (Disc.middle, Sum.inr (piercing q)), if_pos Disc.middle_mem_interior,
    sign_piercing]
  rintro ⟨p, w⟩ hne
  split_ifs with hp
  · rw [Manifold.intersectionSign_of_ne, hg]
    exact fun h => hne (Prod.ext (eq_of_axisDisc_eq q hp h).1 (eq_of_axisDisc_eq q hp h).2)
  · rfl

end SkeinsOnBranes.Cylinder
