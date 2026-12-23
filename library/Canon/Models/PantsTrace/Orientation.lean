import Canon.Models.PantsTrace.Lemmas

open Set Function Metric Topology Module Manifold ClosedOrientedManifold PlaneCircles
open scoped Manifold ContDiff

noncomputable section

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E1" => EuclideanSpace ℝ (Fin 1)
local notation "HM" => ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)

namespace PantsTrace

/-- The planar area form `v₀ w₁ - v₁ w₀` of `ℝ²`. -/
def pdet (v w : E2) : ℝ := v 0 * w 1 - v 1 * w 0

/-- The first standard vector `(1, 0)` of `ℝ¹ × ℝ¹`. -/
def e₀ : E1 × E1 := (EuclideanSpace.single 0 1, 0)

/-- The second standard vector `(0, 1)` of `ℝ¹ × ℝ¹`. -/
def e₁ : E1 × E1 := (0, EuclideanSpace.single 0 1)

/-- The standard basis `(e₀, e₁)` of `ℝ¹ × ℝ¹`. -/
def stdB : Basis (Fin 2) ℝ (E1 × E1) :=
  ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.prod
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis).reindex finSumFinEquiv

/-- The area form of `ℝ¹ × ℝ¹` in coordinates, `v₁ w₂ - v₂ w₁`. -/
def qdet (v w : E1 × E1) : ℝ := v.1 0 * w.2 0 - v.2 0 * w.1 0

/-- The determinant in the standard basis is the area form. -/
theorem stdB_det (v : Fin 2 → E1 × E1) : stdB.det v = qdet (v 0) (v 1) := by
  rw [Basis.det_apply, Matrix.det_fin_two]
  have e0 : (finSumFinEquiv.symm (0 : Fin (1 + 1)) : Fin 1 ⊕ Fin 1) = Sum.inl 0 := rfl
  have e1 : (finSumFinEquiv.symm (1 : Fin (1 + 1)) : Fin 1 ⊕ Fin 1) = Sum.inr 0 := rfl
  simp only [stdB, Basis.toMatrix_apply, Basis.repr_reindex_apply, e0, e1]
  simp only [Fin.isValue, Basis.prod_repr_inl, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, Basis.prod_repr_inr, mul_comm, qdet]

/-- The coordinates of `e₀` and `e₁`. -/
theorem e_coords : e₀.1 0 = 1 ∧ e₀.2 0 = 0 ∧ e₁.1 0 = 0 ∧ e₁.2 0 = 1 := by
  simp only [Fin.isValue, e₀, PiLp.single_eq_same, PiLp.zero_apply, e₁, and_self]

/-- A vector of `ℝ¹ × ℝ¹` in the standard basis. -/
theorem eq_coords (v : E1 × E1) : v = v.1 0 • e₀ + v.2 0 • e₁ := by
  refine Prod.ext ?_ ?_
  · ext i
    rw [Subsingleton.elim i 0]
    simp only [Fin.isValue, e₀, Prod.smul_mk, smul_zero, e₁, Prod.mk_add_mk, add_zero,
      zero_add, PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one]
  · ext i
    rw [Subsingleton.elim i 0]
    simp only [Fin.isValue, e₀, Prod.smul_mk, smul_zero, e₁, Prod.mk_add_mk, add_zero,
      zero_add, PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one]

/-- The area of the image of two vectors by a linear map `ℝ¹ × ℝ¹ → ℝ²`: the area form times the
area of the image of the standard frame. -/
theorem pdet_map (A : E1 × E1 →L[ℝ] E2) (v w : E1 × E1) :
    pdet (A v) (A w) = qdet v w * pdet (A e₀) (A e₁) := by
  conv_lhs => rw [eq_coords v, eq_coords w]
  simp only [map_add, map_smul, pdet, qdet, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- An injective linear map `ℝ¹ × ℝ¹ → ℝ²` has non-zero area on the standard frame. -/
theorem pdet_ne_zero {A : E1 × E1 →L[ℝ] E2} (hA : Injective A) : pdet (A e₀) (A e₁) ≠ 0 := by
  intro h
  have key : ∀ i : Fin 2, A ((A e₁ i) • e₀ - (A e₀ i) • e₁) = 0 := by
    intro i
    ext j
    fin_cases i <;> fin_cases j <;>
      simp only [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.zero_apply, Fin.zero_eta, Fin.mk_one] <;>
      unfold pdet at h <;> linarith
  have hz : ∀ i : Fin 2, A e₁ i = 0 ∧ A e₀ i = 0 := by
    intro i
    have h0 := hA ((key i).trans (map_zero A).symm)
    have c1 := congrArg (fun v : E1 × E1 => v.1 0) h0
    have c2 := congrArg (fun v : E1 × E1 => v.2 0) h0
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, e_coords, Prod.fst_zero, Prod.snd_zero,
      PiLp.zero_apply] at c1 c2
    exact ⟨by linarith, by linarith⟩
  have h0 : A e₀ = 0 := by
    ext i
    exact (hz i).2
  have he : e₀ = 0 := hA (h0.trans (map_zero A).symm)
  have := congrArg (fun v : E1 × E1 => v.1 0) he
  simp only [Fin.isValue, e₀, PiLp.single_eq_same, Prod.fst_zero, PiLp.zero_apply,
    one_ne_zero] at this

/-- In a two-dimensional space, `[b] = -o` iff `[b] ≠ o`. -/
theorem orientation_eq_neg_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Basis (Fin 2) ℝ V) (o : Orientation ℝ V (Fin 2)) :
    b.orientation = -o ↔ b.orientation ≠ o := by
  have := Module.Finite.of_basis b
  exact (Orientation.ne_iff_eq_neg _ _ (Module.finrank_eq_card_basis b).symm).symm

/-- The orientation of `ℝ¹ × ℝ¹` for which a linear map `A` to `ℝ²` preserves orientation:
the standard one if `A` has positive area on the standard frame, else its opposite. -/
def pullOr (A : E1 × E1 →L[ℝ] E2) : Orientation ℝ (E1 × E1) (Fin 2) :=
  if 0 < pdet (A e₀) (A e₁) then stdB.orientation else -stdB.orientation

/-- A basis is positive for `pullOr A` iff its image by `A` has positive planar area. -/
theorem orientation_eq_pullOr_iff {A : E1 × E1 →L[ℝ] E2} (hA : Injective A)
    (b : Basis (Fin 2) ℝ (E1 × E1)) :
    b.orientation = pullOr A ↔ 0 < pdet (A (b 0)) (A (b 1)) := by
  have hb : stdB.det b ≠ 0 := (stdB.isUnit_det b).ne_zero
  have hs : b.orientation = stdB.orientation ↔ 0 < stdB.det b := by
    rw [eq_comm, Basis.orientation_eq_iff_det_pos]
  have hδ := pdet_ne_zero hA
  rw [pdet_map, ← stdB_det]
  unfold pullOr
  split_ifs with h
  · rw [hs]
    constructor
    · intro h'
      exact mul_pos h' h
    · intro h'
      exact pos_of_mul_pos_left h' h.le
  · have h' : pdet (A e₀) (A e₁) < 0 := lt_of_le_of_ne (not_lt.1 h) hδ
    rw [orientation_eq_neg_iff, Ne, hs]
    constructor
    · intro h1
      exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (not_lt.1 h1) hb) h'
    · intro h1 h2
      exact absurd h1 (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos h2.le h'.le))

/-- The linear map `v ↦ (α v₀ + β v₁, γ v₀ + δ v₁)` of `ℝ²`. -/
def lin2 (α β γ δ : ℝ) : E2 →L[ℝ] E2 := LinearMap.toContinuousLinearMap
  { toFun := fun v => pt (α * v 0 + β * v 1) (γ * v 0 + δ * v 1)
    map_add' := fun v w => ext2
      (by simp only [pt_zero, PiLp.add_apply]; ring) (by simp only [pt_one, PiLp.add_apply]; ring)
    map_smul' := fun r v => ext2
      (by simp only [pt_zero, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring)
      (by simp only [pt_one, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring) }

/-- `lin2` in coordinates. -/
theorem lin2_apply (α β γ δ : ℝ) (v : E2) :
    lin2 α β γ δ v = pt (α * v 0 + β * v 1) (γ * v 0 + δ * v 1) := rfl

/-- An affine map `q ↦ lin2 α β γ δ q + c` is smooth, with derivative `lin2 α β γ δ`. -/
theorem hasFDerivAt_lin2 {F : E2 → E2} (α β γ δ : ℝ) (c : E2)
    (h : ∀ q, F q = lin2 α β γ δ q + c) (q : E2) :
    HasFDerivAt F (lin2 α β γ δ) q ∧ ContDiff ℝ ∞ F := by
  have hF : F = fun q => lin2 α β γ δ q + c := funext h
  rw [hF]
  exact ⟨HasFDerivAt.add_const c (lin2 α β γ δ).hasFDerivAt,
    (lin2 α β γ δ).contDiff.add contDiff_const⟩

/-- A point of `Σ₁` lies on the unit circle about `(3, 0)`. -/
theorem circle_one (y : Circles 1) : (y.1 0 - 3) ^ 2 + y.1 1 ^ 2 = 1 ∧ cx y.1 = 3 := by
  obtain ⟨h, k, hk1, hk2, hc⟩ := circle_of_mem y.2
  obtain rfl : k = 1 := le_antisymm hk2 hk1
  rw [hc, Nat.cast_one, mul_one] at h
  exact ⟨h, by rw [hc, Nat.cast_one, mul_one]⟩

/-- A point of `Σ₂` lies on the unit circle about `(3, 0)` (abscissa `< 9/2`) or on the
one about `(6, 0)` (abscissa `> 9/2`). -/
theorem circle_two (y : Circles 2) :
    ((y.1 0 - 3) ^ 2 + y.1 1 ^ 2 = 1 ∧ cx y.1 = 3 ∧ y.1 0 < 9 / 2) ∨
      ((y.1 0 - 6) ^ 2 + y.1 1 ^ 2 = 1 ∧ cx y.1 = 6 ∧ 9 / 2 < y.1 0) := by
  obtain ⟨h, k, hk1, hk2, hc⟩ := circle_of_mem y.2
  interval_cases k
  · rw [hc, Nat.cast_one, mul_one] at h
    exact Or.inl ⟨h, by rw [hc, Nat.cast_one, mul_one], by nlinarith [sq_nonneg (y.1 1)]⟩
  · rw [hc, Nat.cast_ofNat] at h
    refine Or.inr ⟨by linear_combination h, by rw [hc, Nat.cast_ofNat]; norm_num, ?_⟩
    nlinarith [sq_nonneg (y.1 1)]

section OverAtlas

variable [ChartedSpace HM Pants] [IsManifold (𝓑 1) ∞ Pants]

/-- The differential of the inclusion `Pants → ℝ²` at `x`. -/
abbrev dval (x : Pants) : E1 × E1 →L[ℝ] E2 := mfderiv (𝓑 1) 𝓘(ℝ, E2) Subtype.val x

omit [IsManifold (𝓑 1) ∞ Pants] in
/-- Under the bridge, the inclusion `Pants → ℝ²` is smooth. -/
theorem contMDiff_val (hbr : PantsBridge) :
    ContMDiff (𝓑 1) 𝓘(ℝ, E2) ∞ (Subtype.val : Pants → E2) := fun x =>
  contMDiffWithinAt_univ.1 ((hbr.1 (𝓑 1) id univ x).1 contMDiffWithinAt_id)

/-- The trivialization of `T Pants` at `x₀`. -/
abbrev triv (x₀ : Pants) :=
  trivializationAt (E1 × E1) (TangentSpace (𝓑 1) : Pants → Type) x₀

/-- The frame of `T Pants` near `x₀` that is the standard one in the chart at `x₀`. -/
def frame (i : Fin 2) (x₀ x : Pants) : TangentBundle (𝓑 1) Pants :=
  ⟨x, (triv x₀).symm x (stdB i)⟩

/-- The frame is continuous on the base set. -/
theorem continuousOn_frame (i : Fin 2) (x₀ : Pants) :
    ContinuousOn (frame i x₀) (triv x₀).baseSet :=
  (triv x₀).continuousOn_symm.comp (continuousOn_id.prodMk continuousOn_const)
    fun _ hx => ⟨hx, mem_univ _⟩

/-- The frame at `x`, as a basis of `T_x Pants`. -/
def frameBasis (x₀ x : Pants) (hx : x ∈ (triv x₀).baseSet) :
    Basis (Fin 2) ℝ (TangentSpace (𝓑 1) x) :=
  stdB.map ((triv x₀).continuousLinearEquivAt ℝ x hx).symm.toLinearEquiv

/-- The vectors of `frameBasis` are the frame. -/
theorem frameBasis_apply (x₀ x : Pants) (hx : x ∈ (triv x₀).baseSet) (i : Fin 2) :
    frameBasis x₀ x hx i = (frame i x₀ x).2 := by
  rw [frameBasis, Basis.map_apply]
  exact (congrFun (Bundle.Trivialization.symm_continuousLinearEquivAt_eq (R := ℝ) _ hx) _).trans
    (Bundle.Trivialization.symmL_apply (R := ℝ) _ hx _)

/-- The planar area of the image of the frame in `ℝ²`. -/
def frameSign (x₀ x : Pants) : ℝ :=
  pdet (tangentMap (𝓑 1) 𝓘(ℝ, E2) (Subtype.val : Pants → E2) (frame 0 x₀ x)).2
    (tangentMap (𝓑 1) 𝓘(ℝ, E2) (Subtype.val : Pants → E2) (frame 1 x₀ x)).2

/-- The area of the frame is the area of the image of `frameBasis` by `d val`. -/
theorem frameSign_eq (x₀ x : Pants) (hx : x ∈ (triv x₀).baseSet) :
    frameSign x₀ x = pdet (dval x (frameBasis x₀ x hx 0)) (dval x (frameBasis x₀ x hx 1)) := by
  rw [frameBasis_apply, frameBasis_apply]
  rfl

/-- The area of the frame is continuous. -/
theorem continuousOn_frameSign (hbr : PantsBridge) (x₀ : Pants) :
    ContinuousOn (frameSign x₀) (triv x₀).baseSet := by
  have h1 : Continuous (tangentMap (𝓑 1) 𝓘(ℝ, E2) (Subtype.val : Pants → E2)) :=
    (contMDiff_val hbr).continuous_tangentMap (by norm_num)
  have h2 : ∀ i : Fin 2, ContinuousOn (fun x => ((tangentMap (𝓑 1) 𝓘(ℝ, E2)
      (Subtype.val : Pants → E2) (frame i x₀ x)).2 : E2)) (triv x₀).baseSet := fun i =>
    (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E2)).continuous).comp_continuousOn
      (h1.comp_continuousOn (continuousOn_frame i x₀))
  have hp : Continuous (fun v : E2 × E2 => pdet v.1 v.2) := by
    have c0 := (contDiff_c2 0).continuous
    have c1 := (contDiff_c2 1).continuous
    unfold pdet
    fun_prop
  exact hp.comp_continuousOn ((h2 0).prodMk (h2 1))

/-- The frame is positive for the pull-back of the planar orientation iff its area is. -/
theorem frameBasis_iff (hbr : PantsBridge) (x₀ x : Pants) (hx : x ∈ (triv x₀).baseSet) :
    (frameBasis x₀ x hx).orientation = pullOr (dval x) ↔ 0 < frameSign x₀ x := by
  rw [frameSign_eq x₀ x hx]
  exact orientation_eq_pullOr_iff (hbr.2 x) (frameBasis x₀ x hx)

/-- The area of the frame at `x₀` is not zero. -/
theorem frameSign_self_ne_zero (hbr : PantsBridge) (x₀ : Pants) (hx : x₀ ∈ (triv x₀).baseSet) :
    frameSign x₀ x₀ ≠ 0 := by
  have key : frameSign x₀ x₀ =
      stdB.det (frameBasis x₀ x₀ hx) * pdet (dval x₀ e₀) (dval x₀ e₁) :=
    (frameSign_eq x₀ x₀ hx).trans ((pdet_map _ _ _).trans
      (congrArg (· * pdet (dval x₀ e₀) (dval x₀ e₁)) (stdB_det _).symm))
  rw [key]
  exact mul_ne_zero (stdB.isUnit_det _).ne_zero (pdet_ne_zero (hbr.2 x₀))

/-- The planar orientation of `Pants`: a basis of `T_x Pants` is positive iff its image by
`d val` has positive area in `ℝ²`. -/
def planarOrientation (hbr : PantsBridge) : TangentOrientation (𝓑 1) Pants 2 where
  toFun x := pullOr (dval x)
  exists_frame x₀ := by
    have hx₀ : x₀ ∈ (triv x₀).baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
    have hopen := (triv x₀).open_baseSet
    have hc : ContinuousAt (frameSign x₀) x₀ :=
      (continuousOn_frameSign hbr x₀).continuousAt (hopen.mem_nhds hx₀)
    have hne : frameSign x₀ x₀ ≠ 0 := frameSign_self_ne_zero hbr x₀ hx₀
    have hU : {x | x ∈ (triv x₀).baseSet ∧
        (0 < frameSign x₀ x ↔ 0 < frameSign x₀ x₀)} ∈ 𝓝 x₀ := by
      rcases hne.lt_or_gt with h | h
      · filter_upwards [hopen.mem_nhds hx₀, hc.eventually (gt_mem_nhds h)] with x hx hx''
        exact ⟨hx, fun h1 => absurd h1 (not_lt.2 hx''.le),
          fun h1 => absurd h1 (not_lt.2 h.le)⟩
      · filter_upwards [hopen.mem_nhds hx₀, hc.eventually (lt_mem_nhds h)] with x hx hx''
        exact ⟨hx, iff_of_true hx'' h⟩
    refine ⟨_, hU, fun i => frame i x₀, fun i => (continuousOn_frame i x₀).mono fun x hx => hx.1,
      decide (0 < frameSign x₀ x₀), fun x hx => ⟨frameBasis x₀ x hx.1,
        fun i => ⟨rfl, frameBasis_apply x₀ x hx.1 i⟩, ?_⟩⟩
    rw [frameBasis_iff hbr x₀ x hx.1, hx.2, decide_eq_true_iff]

/-- A basis of `T_x Pants` is positive for the planar orientation iff its image by `d val` has
positive area. -/
theorem planarOrientation_iff (hbr : PantsBridge) (x : Pants)
    (b : Basis (Fin 2) ℝ (TangentSpace (𝓑 1) x)) :
    b.orientation = (planarOrientation hbr).toFun x ↔ 0 < pdet (dval x (b 0)) (dval x (b 1)) :=
  orientation_eq_pullOr_iff (hbr.2 x) b

/-- The second chart coordinate of a tangent vector `w` at `p` is `g' (d val w)`, where `g` is the
second coordinate of the chart formula at `p` and `g'` its derivative. -/
theorem snd_eq_of_chart (hS : ChartSpec) (hbr : PantsBridge) (p : Pants) {g : E2 → ℝ}
    {g' : E2 →L[ℝ] ℝ} (hg : HasFDerivAt g g' p.1)
    (hgc : ∀ q : E2, (chartFormula p.1 q).2 0 = g q) (w : E1 × E1) :
    w.2 0 = g' (dval p w) := by
  let L : E1 × E1 →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).comp (ContinuousLinearMap.snd ℝ E1 E1)
  have hp : p ∈ (chartAt HM p).source := mem_chart_source HM p
  have hL : HasFDerivAt L L (extChartAt (𝓑 1) p p) := L.hasFDerivAt
  have h1 := hL.hasMFDerivAt.comp p (hasMFDerivAt_extChartAt (I := 𝓑 1) hp)
  have hmv : MDifferentiableAt (𝓑 1) 𝓘(ℝ, E2) (Subtype.val : Pants → E2) p :=
    ((contMDiff_val hbr) p).mdifferentiableAt (by norm_num)
  have h2 := hg.hasMFDerivAt.comp p hmv.hasMFDerivAt
  have hev : (fun q : Pants => L (extChartAt (𝓑 1) p q)) =ᶠ[𝓝 p] g ∘ Subtype.val := by
    filter_upwards [(chartAt HM p).open_source.mem_nhds hp] with q hq
    rw [(hS p).2 q hq, comp_apply, ← hgc]
    rfl
  have h3 := h2.congr_of_eventuallyEq hev
  have heq := h1.mfderiv.symm.trans h3.mfderiv
  have hw : L (mfderiv (𝓑 1) (𝓑 1) (chartAt HM p) p w) = g' (dval p w) :=
    congrArg (fun A => A w) heq
  rw [mfderiv_chartAt_eq_tangentCoordChange hp] at hw
  have ht : tangentCoordChange (𝓑 1) p p p w = w :=
    tangentCoordChange_self (by rwa [extChartAt_source])
  exact (congrArg L ht).symm.trans hw

/-- On the outer circle, the second chart coordinate of `w` is `-2 ⟪p, d val w⟫`: it decreases
along the outward vectors. -/
theorem snd_outer (hS : ChartSpec) (hbr : PantsBridge) (p : Pants) (hp : ‖p.1‖ = R)
    (w : E1 × E1) : w.2 0 = -(2 * inner ℝ p.1 (dval p w)) := by
  have hk : chartKind p.1 = .outer := by
    unfold chartKind
    rw [if_pos (by rw [hp]; norm_num [R])]
  have hg := (hasStrictFDerivAt_norm_sq p.1).hasFDerivAt.const_sub (R ^ 2)
  refine (snd_eq_of_chart hS hbr p hg (fun q => ?_) w).trans ?_
  · simp only [chartFormula, hk, PiLp.single_eq_same]
  · simp only [neg_apply, smul_apply, innerSL_apply_apply,
      nsmul_eq_mul, Nat.cast_ofNat]

/-- On the right hole circle, the second chart coordinate of `w` is `2 ⟪p - cP, d val w⟫`. -/
theorem snd_right (hS : ChartSpec) (hbr : PantsBridge) (p : Pants) (hp : dist p.1 cP = 1)
    (w : E1 × E1) : w.2 0 = 2 * inner ℝ (p.1 - cP) (dval p w) := by
  have h2 := dist_cP_sq p.1
  rw [hp] at h2
  have hn := norm_sq_coords p.1
  have hk : chartKind p.1 = .right := by
    unfold chartKind
    have h4 : ¬ 4 < ‖p.1‖ := fun h => by
      have : (16 : ℝ) < ‖p.1‖ ^ 2 := by nlinarith [norm_nonneg p.1]
      simp only [a] at h2
      nlinarith
    rw [if_neg h4, if_pos (by rw [hp]; norm_num)]
  have hg := (((hasFDerivAt_id p.1).sub_const cP).norm_sq).sub_const 1
  refine (snd_eq_of_chart hS hbr p hg (fun q => ?_) w).trans ?_
  · simp only [chartFormula, hk, PiLp.single_eq_same, id]
  · simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      ContinuousLinearMap.id_apply, nsmul_eq_mul, Nat.cast_ofNat, id]

/-- On the left hole circle, the second chart coordinate of `w` is `2 ⟪p - cM, d val w⟫`. -/
theorem snd_left (hS : ChartSpec) (hbr : PantsBridge) (p : Pants) (hp : dist p.1 cM = 1)
    (w : E1 × E1) : w.2 0 = 2 * inner ℝ (p.1 - cM) (dval p w) := by
  have h2 := dist_cM_sq p.1
  rw [hp] at h2
  have h3 := dist_cP_sq p.1
  have hn := norm_sq_coords p.1
  have hk : chartKind p.1 = .left := by
    unfold chartKind
    have h4 : ¬ 4 < ‖p.1‖ := fun h => by
      have : (16 : ℝ) < ‖p.1‖ ^ 2 := by nlinarith [norm_nonneg p.1]
      simp only [a] at h2
      nlinarith
    have h5 : ¬ dist p.1 cP < 21 / 20 := fun h => by
      have : dist p.1 cP ^ 2 < (21 / 20) ^ 2 := by nlinarith [dist_nonneg (x := p.1) (y := cP)]
      simp only [a] at h2 h3
      nlinarith
    rw [if_neg h4, if_neg h5, if_pos (by rw [hp]; norm_num)]
  have hg := (((hasFDerivAt_id p.1).sub_const cM).norm_sq).sub_const 1
  refine (snd_eq_of_chart hS hbr p hg (fun q => ?_) w).trans ?_
  · simp only [chartFormula, hk, PiLp.single_eq_same, id]
  · simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      ContinuousLinearMap.id_apply, nsmul_eq_mul, Nat.cast_ofNat, id]

omit [IsManifold (𝓑 1) ∞ Pants] in
/-- The differential of an end `ι : Σ_n → Pants` which reads, near `y`, `F` in `ℝ²` (`F` smooth
with derivative `L` at `y`): `d val (dι v) = L (v₀ u^⊥)`, `u^⊥ = (-y₁, y₀ - c)`. -/
theorem dval_end (hbr : PantsBridge) {n : ℕ} {ι : Circles n → Pants} {F : E2 → E2}
    {L : E2 →L[ℝ] E2} (y : Circles n) (hFs : ContDiff ℝ ∞ F) (hF : HasFDerivAt F L y.1)
    (hι : (fun z => (ι z : E2)) =ᶠ[𝓝 y] F ∘ Subtype.val) (v : E1) :
    dval (ι y) (mfderiv (𝓡 1) (𝓑 1) ι y v) = L (v 0 • pt (-y.1 1) (y.1 0 - cx y.1)) := by
  have hv : ContMDiff (𝓡 1) 𝓘(ℝ, E2) ∞ (Subtype.val : Circles n → E2) :=
    isSmoothEmbedding_val.contMDiff
  have hsm : ContMDiffAt (𝓡 1) (𝓑 1) ∞ ι y := by
    have h := ((hFs.comp_contMDiff hv) y).congr_of_eventuallyEq hι
    exact contMDiffWithinAt_univ.1 ((hbr.1 (𝓡 1) ι univ y).2 (contMDiffWithinAt_univ.2 h))
  have hmv : MDifferentiableAt (𝓑 1) 𝓘(ℝ, E2) (Subtype.val : Pants → E2) (ι y) :=
    ((contMDiff_val hbr) (ι y)).mdifferentiableAt (by norm_num)
  have hc := mfderiv_comp_apply (I' := 𝓑 1) y hmv (hsm.mdifferentiableAt (by norm_num)) v
  have hvy : MDifferentiableAt (𝓡 1) 𝓘(ℝ, E2) (Subtype.val : Circles n → E2) y :=
    (hv y).mdifferentiableAt (by norm_num)
  have h2 := (hF.hasMFDerivAt.comp y hvy.hasMFDerivAt).congr_of_eventuallyEq hι
  refine hc.symm.trans ?_
  have h3 := congrArg (fun A => A v) h2.mfderiv
  refine h3.trans ?_
  change L (mfderiv (𝓡 1) 𝓘(ℝ, E2) (Subtype.val : Circles n → E2) y v) = _
  rw [mfderiv_val]
  rfl

/-- The in-end induces `-o_{Σ₁}` on the outer circle (outward normal last). -/
theorem isBoundaryOrientation_in (hS : ChartSpec) (hbr : PantsBridge) :
    (planarOrientation hbr).IsBoundaryOrientation inclIn
      fun y => -(sigmaCircles 1).orientation.toFun y := by
  intro y c e hc hN
  have hN' : (c 1).2 0 < 0 := hN
  obtain ⟨hy, hcx⟩ := circle_one y
  have hP : (inclIn y : E2) = inclInAmb y.1 := toPants_val (inclInAmb_mem hy).1
  have hR : ‖(inclIn y : E2)‖ = R := by rw [hP]; exact (inclInAmb_mem hy).2
  have hd := snd_outer hS hbr (inclIn y) hR (c 1)
  have hι : (fun z => (inclIn z : E2)) =ᶠ[𝓝 y] inclInAmb ∘ Subtype.val :=
    Filter.Eventually.of_forall fun z => toPants_val (inclInAmb_mem (circle_one z).1).1
  obtain ⟨hF, hFs⟩ := hasFDerivAt_lin2 (F := inclInAmb) 0 R (-R) 0 (pt 0 (3 * R))
    (fun q => ext2 (by simp only [inclInAmb, lin2_apply, pt_zero, PiLp.add_apply]; ring)
      (by simp only [inclInAmb, lin2_apply, pt_one, PiLp.add_apply]; ring)) y.1
  have h0 : dval (inclIn y) (c 0) =
      lin2 0 R (-R) 0 (WithLp.ofLp (e 0 : E1) 0 • pt (-y.1 1) (y.1 0 - cx y.1)) := by
    rw [show c 0 = mfderiv (𝓡 1) (𝓑 1) inclIn y (e 0) from hc 0]
    exact dval_end hbr y hFs hF hι (e 0)
  have key : pdet (dval (inclIn y) (c 0)) (dval (inclIn y) (c 1)) =
      WithLp.ofLp (e 0 : E1) 0 * ((c 1).2 0 / 2) := by
    rw [h0, hd, inner_coords, hP]
    simp only [pdet, lin2_apply, pt_zero, pt_one, PiLp.smul_apply, smul_eq_mul, inclInAmb, hcx]
    ring
  refine (planarOrientation_iff hbr _ c).trans (Iff.trans ?_ (orientation_iff y e).2.symm)
  rw [key]
  constructor
  · intro h
    by_contra h'
    exact absurd h (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (not_lt.1 h') (by linarith)))
  · intro h
    exact mul_pos_of_neg_of_neg h (by linarith)

/-- The out-end induces `o_{Σ₂}` on the two hole circles (outward normal last). -/
theorem isBoundaryOrientation_out (hS : ChartSpec) (hbr : PantsBridge) :
    (planarOrientation hbr).IsBoundaryOrientation inclOut (sigmaCircles 2).orientation.toFun := by
  intro y c e hc hN
  have hN' : (c 1).2 0 < 0 := hN
  refine (planarOrientation_iff hbr _ c).trans (Iff.trans ?_ (orientation_iff y e).1.symm)
  have hc0 : c 0 = mfderiv (𝓡 1) (𝓑 1) inclOut y (e 0) := hc 0
  have hcont : Continuous fun z : Circles 2 => z.1 0 :=
    (contDiff_c2 0).continuous.comp continuous_subtype_val
  rcases circle_two y with ⟨hy, hcx, hlt⟩ | ⟨hy, hcx, hgt⟩
  · have hP : (inclOut y : E2) = inclOutAmb y.1 := toPants_val (inclOutAmb_mem_one hy).1
    have hD : dist (inclOut y : E2) cP = 1 := by rw [hP]; exact (inclOutAmb_mem_one hy).2
    have hd := snd_right hS hbr (inclOut y) hD (c 1)
    have hι : (fun z => (inclOut z : E2)) =ᶠ[𝓝 y]
        (fun q : E2 => pt (a + 3 - q 0) (-q 1)) ∘ Subtype.val := by
      filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds hlt] with z hz
      have hz1 : (z.1 0 - 3) ^ 2 + z.1 1 ^ 2 = 1 := by
        rcases circle_two z with ⟨h1, -, -⟩ | ⟨-, -, h2⟩
        · exact h1
        · exact absurd hz (not_lt.2 h2.le)
      exact (toPants_val (inclOutAmb_mem_one hz1).1).trans (if_pos hz)
    obtain ⟨hF, hFs⟩ := hasFDerivAt_lin2 (F := fun q : E2 => pt (a + 3 - q 0) (-q 1))
      (-1) 0 0 (-1) (pt (a + 3) 0)
      (fun q => ext2 (by simp only [lin2_apply, pt_zero, PiLp.add_apply]; ring)
        (by simp only [lin2_apply, pt_one, PiLp.add_apply]; ring)) y.1
    have h0 : dval (inclOut y) (c 0) =
        lin2 (-1) 0 0 (-1) (WithLp.ofLp (e 0 : E1) 0 • pt (-y.1 1) (y.1 0 - cx y.1)) := by
      rw [hc0]
      exact dval_end hbr y hFs hF hι (e 0)
    have key : pdet (dval (inclOut y) (c 0)) (dval (inclOut y) (c 1)) =
        -(WithLp.ofLp (e 0 : E1) 0 * ((c 1).2 0 / 2)) := by
      rw [h0, hd, inner_coords, hP]
      simp only [pdet, lin2_apply, pt_zero, pt_one, PiLp.smul_apply, smul_eq_mul, inclOutAmb,
        if_pos hlt, hcx, cP, PiLp.sub_apply, eX_zero, eX_one]
      ring
    rw [key]
    constructor
    · intro h
      by_contra h'
      exact absurd h (not_lt.2 (neg_nonpos.2
        (mul_nonneg_of_nonpos_of_nonpos (not_lt.1 h') (by linarith))))
    · intro h
      exact neg_pos.2 (mul_neg_of_pos_of_neg h (by linarith))
  · have hP : (inclOut y : E2) = inclOutAmb y.1 := toPants_val (inclOutAmb_mem_two hy).1
    have hD : dist (inclOut y : E2) cM = 1 := by rw [hP]; exact (inclOutAmb_mem_two hy).2
    have hd := snd_left hS hbr (inclOut y) hD (c 1)
    have hι : (fun z => (inclOut z : E2)) =ᶠ[𝓝 y]
        (fun q : E2 => pt (q 0 - 6 - a) (q 1)) ∘ Subtype.val := by
      filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds hgt] with z hz
      have hz1 : (z.1 0 - 6) ^ 2 + z.1 1 ^ 2 = 1 := by
        rcases circle_two z with ⟨-, -, h1⟩ | ⟨h2, -, -⟩
        · exact absurd hz (not_lt.2 h1.le)
        · exact h2
      exact (toPants_val (inclOutAmb_mem_two hz1).1).trans (if_neg (not_lt.2 hz.le))
    obtain ⟨hF, hFs⟩ := hasFDerivAt_lin2 (F := fun q : E2 => pt (q 0 - 6 - a) (q 1))
      1 0 0 1 (pt (-6 - a) 0)
      (fun q => ext2 (by simp only [lin2_apply, pt_zero, PiLp.add_apply]; ring)
        (by simp only [lin2_apply, pt_one, PiLp.add_apply]; ring)) y.1
    have h0 : dval (inclOut y) (c 0) =
        lin2 1 0 0 1 (WithLp.ofLp (e 0 : E1) 0 • pt (-y.1 1) (y.1 0 - cx y.1)) := by
      rw [hc0]
      exact dval_end hbr y hFs hF hι (e 0)
    have key : pdet (dval (inclOut y) (c 0)) (dval (inclOut y) (c 1)) =
        -(WithLp.ofLp (e 0 : E1) 0 * ((c 1).2 0 / 2)) := by
      rw [h0, hd, inner_coords, hP]
      simp only [pdet, lin2_apply, pt_zero, pt_one, PiLp.smul_apply, smul_eq_mul, inclOutAmb,
        if_neg (not_lt.2 hgt.le), hcx, cM, PiLp.sub_apply, eX_zero, eX_one]
      ring
    rw [key]
    constructor
    · intro h
      by_contra h'
      exact absurd h (not_lt.2 (neg_nonpos.2
        (mul_nonneg_of_nonpos_of_nonpos (not_lt.1 h') (by linarith))))
    · intro h
      exact neg_pos.2 (mul_neg_of_pos_of_neg h (by linarith))

end OverAtlas

/-- For any atlas with the chart formulas and the bridge, the planar orientation of
`Pants` induces `-o_{Σ₁}` on the in-end and `o_{Σ₂}` on the out-end. -/
def pantsOrientation : ∀ [ChartedSpace HM Pants] [IsManifold (𝓑 1) ∞ Pants], ChartSpec →
    PantsBridge → PantsOrientation := fun hS hbr =>
  { o := planarOrientation hbr
    isBoundaryOrientation_in := isBoundaryOrientation_in hS hbr
    isBoundaryOrientation_out := isBoundaryOrientation_out hS hbr }

end PantsTrace
