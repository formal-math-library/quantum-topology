import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Bound.SheetEuler
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.StepSheet
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerBridge
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Homotopy.Lifting

/-!
# Components of a sheet away from the edge

In a simply connected manifold a compact part of a sheet away from the edge that is closed off
from the rest of the sheet can be dropped: near it the map is turned once around the circle, and
the turning has a lift, so the class does not change. Dropping the spheres gives a sheet without
sphere components, and dropping the other components away from the edge one whose components meet
the edge, without lowering the Euler characteristic.

## Main results

* `Canon.Sutured.Piece.IsSheet.exists_sheet_eq_diff`
* `Canon.Sutured.Piece.IsSheet.exists_sphereFree`
* `Canon.Sutured.Piece.IsSheet.exists_meetsEdge`
* `Canon.Sutured.Piece.IsRepresentative.exists_meetsEdge`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ₀ φ : N → ℂ} {δ : ℝ} {o : N → ℝ} {k : ℕ}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- In a smaller relatively clopen part the components are the old ones. -/
theorem _root_.Canon.connectedComponentIn_of_clopen {A B : Set N} {x : N} (hBA : B ⊆ A)
    (hB : IsClosed B) (hopen : ∀ z ∈ B, ∀ᶠ y in 𝓝 z, y ∈ A → y ∈ B) (hx : x ∈ B) :
    connectedComponentIn B x = connectedComponentIn A x := by
  refine (connectedComponentIn_mono x hBA).antisymm
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (hBA hx)) fun y hy => ?_)
  by_contra hyB
  let U := interior {y | y ∈ A → y ∈ B}
  obtain ⟨w, hw, hwU, hwB⟩ := isPreconnected_connectedComponentIn U Bᶜ isOpen_interior
    hB.isOpen_compl
    (fun w _ => (em (w ∈ B)).imp (fun h => mem_interior_iff_mem_nhds.2 (hopen w h)) id)
    ⟨x, mem_connectedComponentIn (hBA hx), mem_interior_iff_mem_nhds.2 (hopen x hx)⟩
    ⟨y, hy, hyB⟩
  exact hwB (interior_subset hwU (connectedComponentIn_subset _ _ hw))

/-- A turn of the circle in the window of width `ε`: constantly `2π` below it, `0` above it and
`π` at zero. -/
private def turnAngle (ε t : ℝ) : ℝ :=
  π * (1 + (Real.smoothTransition (-t / ε) - Real.smoothTransition (t / ε)))

/-- The turn is smooth. -/
private theorem contDiff_turnAngle (ε : ℝ) : ContDiff ℝ ∞ (turnAngle ε) :=
  contDiff_const.mul (contDiff_const.add
    ((Real.smoothTransition.contDiff.comp (contDiff_neg.div_const ε)).sub
      (Real.smoothTransition.contDiff.comp (contDiff_id.div_const ε))))

/-- Outside the window the turn is a whole one. -/
private theorem exp_turnAngle_eq_one {ε t : ℝ} (hε : 0 < ε) (ht : ε ≤ |t|) :
    Circle.exp (turnAngle ε t) = 1 := by
  rcases le_abs'.1 ht with ht | ht
  · rw [turnAngle, Real.smoothTransition.one_of_one_le ((one_le_div hε).2 (by linarith)),
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)]
    exact Circle.exp_eq_one.2 ⟨1, by push_cast; ring⟩
  · rw [turnAngle, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le),
      Real.smoothTransition.one_of_one_le ((one_le_div hε).2 ht)]
    simp

/-- The turn moves no value of positive real part to one. -/
private theorem mul_exp_turnAngle_ne_one {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hre : 0 < z.re) :
    z * (Circle.exp (turnAngle ε z.im) : ℂ) ≠ 1 := by
  intro h
  set s := turnAngle ε z.im with hs
  have hz : z = ((Circle.exp (-s) : Circle) : ℂ) := by
    rw [← mul_one ((Circle.exp (-s) : Circle) : ℂ), ← h, mul_left_comm, ← Circle.coe_mul,
      ← Circle.exp_add, neg_add_cancel, Circle.exp_zero, Circle.coe_one, mul_one]
  have hzre : z.re = Real.cos s := by
    rw [hz, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hzim : z.im = -Real.sin s := by
    rw [hz, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  have hπ := Real.pi_pos
  rcases lt_trichotomy z.im 0 with hi | hi | hi
  · have h0 : Real.smoothTransition (z.im / ε) = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hi.le hε.le)
    have hs' : π ≤ s ∧ s ≤ 2 * π := by
      have := Real.smoothTransition.nonneg (-z.im / ε)
      have := Real.smoothTransition.le_one (-z.im / ε)
      rw [hs, turnAngle, h0]
      constructor <;> nlinarith
    have hsin : Real.sin (s - π) = -Real.sin s := Real.sin_sub_pi s
    have := Real.sin_nonneg_of_nonneg_of_le_pi (x := s - π) (by linarith) (by linarith)
    linarith
  · rw [hs, hi, turnAngle] at hzre
    simp at hzre
    linarith
  · have h0 : Real.smoothTransition (-z.im / ε) = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)
    have hs' : 0 ≤ s ∧ s ≤ π := by
      have := Real.smoothTransition.nonneg (z.im / ε)
      have := Real.smoothTransition.le_one (z.im / ε)
      rw [hs, turnAngle, h0]
      constructor <;> nlinarith
    have := Real.sin_nonneg_of_nonneg_of_le_pi hs'.1 hs'.2
    linarith

section Drop

variable [T2Space N] [SimplyConnectedSpace N]

/-- A part of a sheet away from the edge, closed off from the rest, can be dropped without
changing the map on the edge or the class. -/
theorem IsSheet.exists_sheet_eq_diff (hφ : P.IsSheet φ) {C : Set N} (hC : C ⊆ P.sheet φ)
    (hCc : IsCompact C) (hrest : IsCompact (P.sheet φ \ C)) (hCe : Disjoint C P.edge) :
    ∃ φ' : N → ℂ, P.IsSheet φ' ∧ P.sheet φ' = P.sheet φ \ C ∧ EqOn φ' φ P.edge ∧
      (∀ x ∈ P.sheet φ', φ' =ᶠ[𝓝 x] φ) ∧ ∃ θ : N → ℝ, ContinuousOn θ P.side ∧
        ∀ x ∈ P.side, φ' x = φ x * (Circle.exp (θ x) : ℂ) := by
  classical
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  have : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  have hφc := hφ.contMDiff.continuous
  obtain ⟨V, hV, hCV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hCc
    (U := {x | 0 < P.height x} ∩ {x | 0 < (φ x).re} ∩ (P.sheet φ \ C)ᶜ)
    (((isOpen_lt continuous_const P.continuous_height).inter
      (isOpen_lt continuous_const (Complex.continuous_re.comp hφc))).inter
        hrest.isClosed.isOpen_compl)
    fun x hx => ⟨⟨(hC hx).1.lt_of_ne fun e => disjoint_left.1 hCe hx e.symm,
      by simp [(hC hx).2]⟩, fun h => h.2 hx⟩
  have hne : ∀ x ∈ frontier V, 0 < |(φ x).im| := by
    intro x hx
    refine abs_pos.2 fun h0 => ?_
    have hU := hVU (frontier_subset_closure hx)
    have hxS : x ∈ P.sheet φ :=
      ⟨hU.1.1.le, hφ.eq_one_of_im_eq_zero hU.1.1.le h0 hU.1.2.le⟩
    have hxC : x ∈ C := by
      by_contra h
      exact hU.2 ⟨hxS, h⟩
    exact hx.2 (hV.interior_eq.symm ▸ hCV hxC)
  obtain ⟨ε, hε, hεV⟩ : ∃ ε > 0, ∀ x ∈ frontier V, ε < |(φ x).im| := by
    rcases (frontier V).eq_empty_or_nonempty with he | hn
    · exact ⟨1, one_pos, fun x hx => absurd hx (he ▸ notMem_empty x)⟩
    · obtain ⟨x₀, hx₀, hmin⟩ := (hVc.of_isClosed_subset isClosed_frontier
        frontier_subset_closure).exists_isMinOn hn
          (Complex.continuous_im.comp hφc).abs.continuousOn
      exact ⟨|(φ x₀).im| / 2, half_pos (hne x₀ hx₀), fun x hx =>
        (half_lt_self (hne x₀ hx₀)).trans_le (hmin hx)⟩
  let T : N → Circle := fun x => Circle.exp (turnAngle ε (φ x).im)
  let g : N → Circle := fun x => if x ∈ V then T x else 1
  have hg_out : ∀ x ∉ V, g =ᶠ[𝓝 x] fun _ => 1 := by
    intro x hx
    by_cases hxV : x ∈ closure V
    · filter_upwards [(isOpen_lt continuous_const (Complex.continuous_im.comp hφc).abs).mem_nhds
        (hεV x ⟨hxV, fun h => hx (interior_subset h)⟩)] with y hy
      by_cases hyV : y ∈ V
      · exact (if_pos hyV).trans (exp_turnAngle_eq_one hε hy.le)
      · exact if_neg hyV
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxV] with y hy
      exact if_neg fun h => hy (subset_closure h)
  have hg_in : ∀ x ∈ V, g =ᶠ[𝓝 x] T := fun x hx => by
    filter_upwards [hV.mem_nhds hx] with y hy
    exact if_pos hy
  have hT : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x => (T x : ℂ) :=
    (show ContDiff ℝ ∞ fun t => ((Circle.exp (turnAngle ε t) : Circle) : ℂ) by
      simp only [Circle.coe_exp]
      exact ((Complex.ofRealCLM.contDiff.comp (contDiff_turnAngle ε)).mul
        contDiff_const).cexp).contMDiff.comp hφ.contMDiff_im
  have hgs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x => (g x : ℂ) := fun x => by
    by_cases hx : x ∈ V
    · exact hT.contMDiffAt.congr_of_eventuallyEq ((hg_in x hx).fun_comp _)
    · exact contMDiffAt_const.congr_of_eventuallyEq ((hg_out x hx).fun_comp _)
  have hgc : Continuous g := (hgs.continuous).subtype_mk _
  let φ' : N → ℂ := fun x => φ x * g x
  have hφ's : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ' :=
    contDiff_mul.contMDiff.comp (hφ.contMDiff.prodMk_space hgs)
  have hfar : ∀ x ∉ closure V, φ' =ᶠ[𝓝 x] φ := fun x hx => by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
    show φ y * g y = φ y
    rw [show g y = 1 from if_neg fun h => hy (subset_closure h), Circle.coe_one, mul_one]
  have hedge : ∀ x ∈ P.edge, x ∉ closure V := fun x hx h => (hVU h).1.1.ne' hx
  have hsheet : P.sheet φ' = P.sheet φ \ C := by
    ext x
    by_cases hx : x ∈ V
    · refine iff_of_false (fun h => ?_) fun h => (hVU (subset_closure hx)).2 h
      have h1 : φ x * g x = 1 := h.2
      rw [show g x = T x from if_pos hx] at h1
      exact mul_exp_turnAngle_ne_one hε (hVU (subset_closure hx)).1.2 h1
    · have h1 : φ' x = φ x := by
        show φ x * g x = φ x
        rw [show g x = 1 from if_neg hx, Circle.coe_one, mul_one]
      exact ⟨fun h => ⟨⟨h.1, h1 ▸ h.2⟩, fun hC' => hx (hCV hC')⟩,
        fun h => ⟨h.1.1, h1.trans h.1.2⟩⟩
  have hnear : ∀ x, 0 ≤ P.height x → φ' x = 1 → x ∉ closure V ∧ φ x = 1 := fun x hx h => by
    have hm : x ∈ P.sheet φ \ C := hsheet ▸ (show x ∈ P.sheet φ' from ⟨hx, h⟩)
    exact ⟨fun hc => (hVU hc).2 hm, hm.1.2⟩
  obtain ⟨x₀⟩ : Nonempty N := inferInstance
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨g, hgc⟩ x₀ (g x₀ : ℂ).arg (Circle.exp_arg _)
  refine ⟨φ', ⟨hφ's, fun x hx => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x hx hs h => ?_,
    fun x hx => ?_⟩, hsheet, fun x hx => (hfar x (hedge x hx)).eq_of_nhds,
    fun x hx => hfar x (hnear x hx.1 hx.2).1, θ, θ.continuous.continuousOn, fun x _ => ?_⟩
  · rw [norm_mul, hφ.norm_eq_one x hx, Circle.norm_coe, mul_one]
  · obtain ⟨hc, h1⟩ := hnear x hx h
    rw [(show (fun y => (φ' y).im) =ᶠ[𝓝 x] fun y => (φ y).im from
      (hfar x hc).fun_comp Complex.im).mfderiv_eq]
    exact hφ.regular x hx h1
  · obtain ⟨hc, h1⟩ := hnear x hx.ge h
    rw [(show (fun y => (P.height y, (φ' y).im)) =ᶠ[𝓝 x] fun y => (P.height y, (φ y).im) from
      (hfar x hc).mono fun y hy => by simp only [hy]).mfderiv_eq]
    exact hφ.transverse x hx h1
  · obtain ⟨hc, h1⟩ := hnear x hx.ge h
    rw [(show (fun y => (P.height y, P.sign y, (φ' y).im)) =ᶠ[𝓝 x]
      fun y => (P.height y, P.sign y, (φ y).im) from
      (hfar x hc).mono fun y hy => by simp only [hy]).mfderiv_eq]
    exact hφ.transverse_sutures x hx hs h1
  · rw [(hfar x (hedge x (P.filled_subset hx).1)).eq_of_nhds]
    exact hφ.ne_one_of_filled x hx
  · show φ x * g x = _
    rw [show g x = Circle.exp (θ x) from (congrFun hθ x).symm]

end Drop

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- A sheet is a surface bounded by its rim. -/
theorem IsSheet.isTopologicalManifoldWithBoundary_sheet (hφ : P.IsSheet φ) :
    IsTopologicalManifoldWithBoundary 2 (P.sheet φ) ∧
      manifoldBoundary 2 (P.sheet φ) = {x : P.sheet φ | P.height x = 0} :=
  isTopologicalManifoldWithBoundary_levelPart P.isCompactSide hφ.contMDiff_im
    (isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous)) hφ.sheet_eq
    hφ.isCompact_sheet (fun x hx => hφ.regular x hx.1 hx.2)
    fun x hx h0 => surjective_mfderiv_swap_pair (hφ.contMDiff_im.mdifferentiableAt (by simp))
      (P.isCompactSide.contMDiff.mdifferentiableAt (by simp)) (hφ.transverse x h0 hx.2)

/-- A union of components of a sheet is compact. -/
theorem IsSheet.isCompact_setOf_component (hφ : P.IsSheet φ) (p : Set N → Prop) :
    IsCompact {x | x ∈ P.sheet φ ∧ p (connectedComponentIn (P.sheet φ) x)} := by
  have : CompactSpace (P.sheet φ) := isCompact_iff_compactSpace.1 hφ.isCompact_sheet
  have := hφ.isTopologicalManifoldWithBoundary_sheet.1.locallyPathConnectedSpace
  have hA : IsClosed {x : P.sheet φ | p (connectedComponentIn (P.sheet φ) x)} := by
    refine ⟨isOpen_iff_mem_nhds.2 fun x hx => ?_⟩
    refine mem_of_superset (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
      fun y hy hpy => hx ?_
    have hy' : (y : N) ∈ connectedComponentIn (P.sheet φ) x := by
      rw [connectedComponentIn_eq_image x.2]
      exact mem_image_of_mem _ hy
    show p (connectedComponentIn (P.sheet φ) x)
    rw [connectedComponentIn_eq hy']
    exact hpy
  rw [show {x | x ∈ P.sheet φ ∧ p (connectedComponentIn (P.sheet φ) x)} =
    Subtype.val '' {x : P.sheet φ | p (connectedComponentIn (P.sheet φ) x)} from
      Set.ext fun x => ⟨fun h => ⟨⟨x, h.1⟩, h.2, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩⟩]
  exact hA.isCompact.image continuous_subtype_val

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- The components that stay do not change. -/
private theorem connectedComponentIn_sdiff {p : Set N → Prop} {x : N}
    (hx : x ∈ P.sheet φ \ {y | y ∈ P.sheet φ ∧ p (connectedComponentIn (P.sheet φ) y)}) :
    connectedComponentIn
      (P.sheet φ \ {y | y ∈ P.sheet φ ∧ p (connectedComponentIn (P.sheet φ) y)}) x =
        connectedComponentIn (P.sheet φ) x :=
  (connectedComponentIn_mono x sdiff_subset).antisymm
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hx.1) fun _ hy => ⟨connectedComponentIn_subset _ _ hy,
        fun h => hx.2 ⟨hx.1, connectedComponentIn_eq hy ▸ h.2⟩⟩)

/-- A sphere component of a sheet misses the edge. -/
theorem IsSheet.height_ne_zero_of_sphere (hφ : P.IsSheet φ) {x y : N}
    (hy : y ∈ connectedComponentIn (P.sheet φ) x)
    (e : connectedComponentIn (P.sheet φ) x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    P.height y ≠ 0 := by
  obtain ⟨hM, hB⟩ := hφ.isTopologicalManifoldWithBoundary_sheet
  have hx : x ∈ P.sheet φ := connectedComponentIn_nonempty_iff.1 ⟨y, hy⟩
  have := hM.locallyPathConnectedSpace
  have hK : IsOpenEmbedding (Subtype.val : connectedComponent (⟨x, hx⟩ : P.sheet φ) → P.sheet φ) :=
    isOpen_connectedComponent.isOpenEmbedding_subtypeVal
  let e' : connectedComponent (⟨x, hx⟩ : P.sheet φ) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ((IsEmbedding.subtypeVal.homeomorphImage _).trans
      (Homeomorph.setCongr (connectedComponentIn_eq_image hx).symm)).trans e
  rw [connectedComponentIn_eq_image hx] at hy
  obtain ⟨y', hy', rfl⟩ := hy
  intro h0
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hb : e' ⟨y', hy'⟩ ∈ manifoldBoundary 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    rw [← image_manifoldBoundary e']
    refine mem_image_of_mem _ ?_
    rw [← mem_manifoldBoundary_iff_of_isOpenEmbedding hK, hB]
    exact h0
  rw [manifoldBoundary_eq_empty_iff.2 manifoldInterior_eq_univ_of_chartedSpace] at hb
  exact hb

/-- A sheet without spheres loses no Euler characteristic with components away from the edge. -/
theorem IsSheet.eulerCharacteristic_le_sdiff (hN : IsOrientableManifold 3 N)
    [SimplyConnectedSpace N] (hφ : P.IsSheet φ) (hfree : SphereFree (P.sheet φ))
    {C : Set N} (hC : C ⊆ P.sheet φ) (hCc : IsCompact C) (hrest : IsCompact (P.sheet φ \ C))
    (hCe : Disjoint C P.edge) :
    eulerCharacteristic ↥(P.sheet φ) ≤ eulerCharacteristic ↥(P.sheet φ \ C) := by
  obtain ⟨φ', hφ', hsheet, -⟩ := hφ.exists_sheet_eq_diff hC hCc hrest hCe
  obtain ⟨b, hb⟩ := hφ'.exists_hasEulerChar hN
  replace hb : HasEulerChar ↥(P.sheet φ \ C) b := hb.of_homeomorph (Homeomorph.setCongr hsheet)
  have hLC : C = {x | x ∈ {y | 0 < (φ y).re} ∩ (P.sheet φ \ C)ᶜ ∧
      0 ≤ P.height x ∧ (φ x).im = 0} := by
    ext x
    refine ⟨fun h => ⟨⟨by simp [(hC h).2], fun h' => h'.2 h⟩, (hC h).1, by simp [(hC h).2]⟩,
      fun h => ?_⟩
    by_contra hx
    exact h.1.2 ⟨⟨h.2.1, hφ.eq_one_of_im_eq_zero h.2.1 h.2.2 h.1.1.le⟩, hx⟩
  have hO : IsOpen ({y | 0 < (φ y).re} ∩ (P.sheet φ \ C)ᶜ) :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous)).inter
      hrest.isClosed.isOpen_compl
  have hreg : ∀ x ∈ C, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x ≠ 0 := fun x hx =>
    hφ.regular x (hC hx).1 (hC hx).2
  have htr : ∀ x ∈ C, P.height x = 0 → Surjective
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, P.height y)) x) := fun x hx h0 =>
    absurd h0 (fun e => disjoint_left.1 hCe hx e)
  obtain ⟨hfin, -⟩ := exists_hasEulerChar_levelPart hN P.isCompactSide hφ.contMDiff_im hO hLC hCc
    hreg htr
  obtain ⟨a, ha, ha0⟩ := exists_hasEulerChar_of_components hfin (fun _ => 0) fun x => by
    obtain ⟨c, hc, -, -, h0⟩ := exists_hasEulerChar_component_levelPart hN P.isCompactSide
      hφ.contMDiff_im hO hLC hCc hreg htr x
    refine ⟨c, hc, h0 (fun y _ h => disjoint_left.1 hCe y.2 h) ⟨fun e => ?_⟩⟩
    have hop : ∀ y ∈ connectedComponentIn (P.sheet φ) x, y ∈ C := by
      have hcl : IsPreconnected (connectedComponentIn (P.sheet φ) x) :=
        isPreconnected_connectedComponentIn
      intro y hy
      by_contra hyC
      obtain ⟨z, -, hz₁, hz₂⟩ := isPreconnected_closed_iff.1 hcl C (P.sheet φ \ C)
        hCc.isClosed hrest.isClosed
        (fun z hz => (em (z ∈ C)).imp_right fun h => ⟨connectedComponentIn_subset _ _ hz, h⟩)
        ⟨x, mem_connectedComponentIn (hC x.2), x.2⟩
        ⟨y, hy, connectedComponentIn_subset _ _ hy, hyC⟩
      exact hz₂.2 hz₁
    have heq : connectedComponentIn C x = connectedComponentIn (P.sheet φ) x :=
      (connectedComponentIn_mono _ hC).antisymm
        (isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn (hC x.2)) hop)
    exact (hfree x (hC x.2)).false ((Homeomorph.setCongr
      (heq.symm.trans (connectedComponentIn_eq_image x.2))).trans
        ((IsEmbedding.subtypeVal.homeomorphImage (connectedComponent x)).symm.trans e))
  rw [Finset.sum_const_zero] at ha0
  let U : Set (P.sheet φ) := Subtype.val ⁻¹' C
  have hUo : IsOpen U := by
    rw [show U = (Subtype.val ⁻¹' (P.sheet φ \ C))ᶜ from Set.ext fun x =>
      ⟨fun h h' => h'.2 h, fun h => by_contra fun h' => h ⟨x.2, h'⟩⟩]
    exact (hrest.isClosed.preimage continuous_subtype_val).isOpen_compl
  let eC : C ≃ₜ U :=
    { toFun := fun x => ⟨⟨x.1, hC x.2⟩, x.2⟩
      invFun := fun x => ⟨x.1.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eR : ↥(P.sheet φ \ C) ≃ₜ ↥(Uᶜ) :=
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      invFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hS := HasEulerChar.of_disjoint (U := U) (V := Uᶜ) hUo
    (hCc.isClosed.preimage continuous_subtype_val).isOpen_compl (union_compl_self U)
    disjoint_compl_right (ha.of_homeomorph eC) (hb.of_homeomorph eR)
  rw [hS.eulerCharacteristic_eq, hb.eulerCharacteristic_eq]
  linarith

variable [SimplyConnectedSpace N]

/-- The sphere components of a sheet can be dropped. -/
theorem IsSheet.exists_sphereFree (hφ : P.IsSheet φ) :
    ∃ φ', P.IsSheet φ' ∧ SphereFree (P.sheet φ') ∧
      P.sheet φ' = P.sheet φ \ {x | x ∈ P.sheet φ ∧ Nonempty
        (connectedComponentIn (P.sheet φ) x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)} ∧
      EqOn φ' φ P.edge ∧ (∀ x ∈ P.sheet φ', φ' =ᶠ[𝓝 x] φ) ∧
      ∃ θ : N → ℝ, ContinuousOn θ P.side ∧
        ∀ x ∈ P.side, φ' x = φ x * (Circle.exp (θ x) : ℂ) := by
  let p : Set N → Prop := fun K => Nonempty (K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have hrest : IsCompact
      (P.sheet φ \ {x | x ∈ P.sheet φ ∧ p (connectedComponentIn (P.sheet φ) x)}) := by
    convert hφ.isCompact_setOf_component fun K => ¬ p K using 1
    ext x
    exact ⟨fun h => ⟨h.1, fun hp => h.2 ⟨h.1, hp⟩⟩, fun h => ⟨h.1, fun h' => h.2 h'.2⟩⟩
  obtain ⟨φ', hφ', hsheet, hedge, hev, hθ⟩ := hφ.exists_sheet_eq_diff
    (fun x hx => hx.1) (hφ.isCompact_setOf_component p) hrest
    (disjoint_left.2 fun x ⟨hx, ⟨e⟩⟩ he =>
      hφ.height_ne_zero_of_sphere (mem_connectedComponentIn hx) e he)
  refine ⟨φ', hφ', fun x hx => ⟨fun e => ?_⟩, hsheet, hedge, hev, hθ⟩
  rw [hsheet] at hx e
  exact hx.2 ⟨hx.1, ⟨(Homeomorph.setCongr (connectedComponentIn_sdiff hx)).symm.trans e⟩⟩

/-- A sheet without spheres loses no Euler characteristic when its components away from the edge
are dropped. -/
theorem IsSheet.exists_meetsEdge (hN : IsOrientableManifold 3 N) (hφ : P.IsSheet φ)
    (hfree : SphereFree (P.sheet φ)) :
    ∃ φ', P.IsSheet φ' ∧ P.MeetsEdge φ' ∧ SphereFree (P.sheet φ') ∧ EqOn φ' φ P.edge ∧
      eulerCharacteristic ↥(P.sheet φ) ≤ eulerCharacteristic ↥(P.sheet φ') ∧
      P.sheet φ' ⊆ P.sheet φ ∧ (∀ x ∈ P.sheet φ', φ' =ᶠ[𝓝 x] φ) ∧
      ∃ θ : N → ℝ, ContinuousOn θ P.side ∧
        ∀ x ∈ P.side, φ' x = φ x * (Circle.exp (θ x) : ℂ) := by
  let p : Set N → Prop := fun K => Disjoint K P.edge
  have hrest : IsCompact
      (P.sheet φ \ {x | x ∈ P.sheet φ ∧ p (connectedComponentIn (P.sheet φ) x)}) := by
    convert hφ.isCompact_setOf_component fun K => ¬ p K using 1
    ext x
    exact ⟨fun h => ⟨h.1, fun hp => h.2 ⟨h.1, hp⟩⟩, fun h => ⟨h.1, fun h' => h.2 h'.2⟩⟩
  have hCe : Disjoint {x | x ∈ P.sheet φ ∧ p (connectedComponentIn (P.sheet φ) x)} P.edge :=
    disjoint_left.2 fun x ⟨hx, hp⟩ he =>
      disjoint_left.1 hp (mem_connectedComponentIn hx) he
  obtain ⟨φ', hφ', hsheet, hedge, hev, hθ⟩ := hφ.exists_sheet_eq_diff
    (fun x hx => hx.1) (hφ.isCompact_setOf_component p) hrest hCe
  refine ⟨φ', hφ', fun x hx => ?_, fun x hx => ⟨fun e => ?_⟩, hedge, ?_,
    hsheet ▸ sdiff_subset, hev, hθ⟩
  · rw [hsheet] at hx ⊢
    rw [connectedComponentIn_sdiff hx, ← not_disjoint_iff_nonempty_inter]
    exact fun h => hx.2 ⟨hx.1, h⟩
  · rw [hsheet] at hx e
    exact (hfree x hx.1).false
      ((Homeomorph.setCongr (connectedComponentIn_sdiff hx)).symm.trans e)
  · rw [hsheet]
    exact hφ.eulerCharacteristic_le_sdiff hN hfree (fun x hx => hx.1)
      (hφ.isCompact_setOf_component p) hrest hCe

/-- With a connected edge a representative loses no Euler characteristic when its components away
from the edge are dropped, and is a representative still. -/
theorem IsRepresentative.exists_meetsEdge (hN : IsOrientableManifold 3 N)
    (hE : IsPreconnected P.edge) (hφ : P.IsRepresentative φ₀ δ o k φ) :
    ∃ φ', P.IsRepresentative φ₀ δ o k φ' ∧ P.MeetsEdge φ' ∧
      eulerCharacteristic ↥(P.sheet φ) ≤ eulerCharacteristic ↥(P.sheet φ') := by
  obtain ⟨φ', hφ', hm, hfree, hedge, hχ, -, -, θ, hθc, hθ⟩ :=
    hφ.isSheet.exists_meetsEdge hN hφ.sphereFree
  exact ⟨φ', ⟨hφ', hφ.isShifted.of_eqOn_edge hE hφ.isSheet hedge hθc hθ, hfree⟩, hm, hχ⟩

end Canon.Sutured.Piece

end
