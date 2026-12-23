/-
Finitely many directions of perturbation make the singular parameters null.
-/
import Canon.Lemmas.FloerAnalysis.TR.ParametrisedRegular
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Sard's theorem with finitely many parameters out of a space of parameters

Let `F` be a smooth map on an open subset of `E × W`, with `E` a normed space of parameters,
whose derivative in `W` at a zero has finite dimensional kernel and closed range of finite
codimension, and suppose that together with the derivatives in a set of directions of `E` it has
dense range.  Then finitely many of the directions will do, and in every finite family of
directions that contains them the parameters with a singular zero nearby form a null set; the
neighbourhood of the zero does not depend on the family.

## Main results

* `FarTopology.InstantonClosed.exists_finset_range_sup_eq_top`: finitely many directions will do.
* `FarTopology.InstantonClosed.exists_nhds_null_singular`: the null sets.
-/

open Set Function Filter Metric MeasureTheory
open scoped ContDiff Topology

noncomputable section

namespace FarTopology.InstantonClosed

variable {E W L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup L] [NormedSpace ℝ L]

/-- The combination of finitely many directions with given coefficients. -/
def directionMap {m : ℕ} (y : Fin m → E) : EuclideanSpace ℝ (Fin m) →L[ℝ] E :=
  ∑ i, (EuclideanSpace.proj i).smulRight (y i)

/-- The combination is the sum of the multiples. -/
theorem directionMap_apply {m : ℕ} (y : Fin m → E) (c : EuclideanSpace ℝ (Fin m)) :
    directionMap y c = ∑ i, c i • y i := by
  simp [directionMap]

/-- The combinations form the span of the directions. -/
theorem range_directionMap {m : ℕ} (y : Fin m → E) :
    (directionMap y).range = Submodule.span ℝ (range y) := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨c, rfl⟩
    exact (directionMap_apply y c).symm ▸ Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    exact ⟨EuclideanSpace.single i 1, by simp [directionMap_apply, ite_smul]⟩

/-- If the range of `D` is closed of finite codimension and spans a dense subspace with the images
of the directions in `S`, finitely many directions of `S` span the whole space with it. -/
theorem exists_finset_range_sup_eq_top (D : W →L[ℝ] L) (A : E →L[ℝ] L)
    (hcl : IsClosed (D.range : Set L)) [FiniteDimensional ℝ (L ⧸ D.range)] {S : Set E}
    (hdense : (D.range ⊔ (Submodule.span ℝ S).map (A : E →ₗ[ℝ] L)).topologicalClosure = ⊤) :
    ∃ Y : Finset E, ↑Y ⊆ S ∧
      D.range ⊔ (Submodule.span ℝ (Y : Set E)).map (A : E →ₗ[ℝ] L) = ⊤ := by
  classical
  set R := D.range
  have : IsClosed (R : Set L) := hcl
  set V := R ⊔ (Submodule.span ℝ S).map (A : E →ₗ[ℝ] L)
  have hV : IsClosed (V : Set L) := by
    have h : V = (V.map R.mkQ).comap R.mkQ := by
      rw [Submodule.comap_map_mkQ, sup_eq_right.2 le_sup_left]
    rw [h]
    exact (V.map R.mkQ).closed_of_finiteDimensional.preimage continuous_quotient_mk'
  have hVtop : V = ⊤ := by rwa [hV.submodule_topologicalClosure_eq] at hdense
  have hspan : Submodule.span ℝ ((fun v => R.mkQ (A v)) '' S) = ⊤ := by
    rw [show (fun v => R.mkQ (A v)) '' S = (R.mkQ.comp (A : E →ₗ[ℝ] L)) '' S from rfl,
      Submodule.span_image, Submodule.map_comp]
    refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨z, rfl⟩ := R.mkQ_surjective z
    obtain ⟨r, hr, v, hv, rfl⟩ := Submodule.mem_sup.1 (hVtop.symm ▸ Submodule.mem_top : z ∈ V)
    exact ⟨v, hv, by rw [map_add]; simp [(Submodule.Quotient.mk_eq_zero R).2 hr]⟩
  obtain ⟨T, hTS, hT⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1
    (IsNoetherian.noetherian (Submodule.span ℝ ((fun v => R.mkQ (A v)) '' S)))
  obtain ⟨Y, hYS, rfl⟩ := Finset.subset_set_image_iff.1 hTS
  refine ⟨Y, hYS, eq_top_iff.2 fun z _ => ?_⟩
  have hz : R.mkQ z ∈ ((Submodule.span ℝ (Y : Set E)).map (A : E →ₗ[ℝ] L)).map R.mkQ := by
    rw [← Submodule.map_comp, ← Submodule.span_image]
    rw [hspan, Finset.coe_image] at hT
    exact hT ▸ Submodule.mem_top
  rw [← Submodule.comap_map_mkQ]
  exact hz

variable {U : Set (E × W)} {F : E × W → L}

/-- The family of `F` through the parameter `p` in the directions `y`. -/
def restrictFamily (F : E × W → L) (p : E) {m : ℕ} (y : Fin m → E)
    (z : EuclideanSpace ℝ (Fin m) × W) : L :=
  F (p + directionMap y z.1, z.2)

/-- The derivative of a finite family, and its part in `W`. -/
theorem hasFDerivAt_restrictFamily (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) (p : E) {m : ℕ}
    (y : Fin m → E) {z : EuclideanSpace ℝ (Fin m) × W}
    (hz : (p + directionMap y z.1, z.2) ∈ U) :
    HasFDerivAt (restrictFamily F p y)
      ((fderiv ℝ F (p + directionMap y z.1, z.2)).comp
        ((directionMap y).prodMap (ContinuousLinearMap.id ℝ W))) z := by
  have h : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) × W =>
      (p + directionMap y z.1, z.2)) ((directionMap y).prodMap (ContinuousLinearMap.id ℝ W)) z :=
    (((directionMap y).hasFDerivAt.comp z hasFDerivAt_fst).const_add p).prodMk hasFDerivAt_snd
  exact ((hF.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp z h

/-- The part in `W` of the derivative of a finite family is that of the map. -/
theorem fderiv_restrictFamily_comp_inr (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) (p : E) {m : ℕ}
    (y : Fin m → E) {z : EuclideanSpace ℝ (Fin m) × W}
    (hz : (p + directionMap y z.1, z.2) ∈ U) :
    (fderiv ℝ (restrictFamily F p y) z).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin m)) W) =
      (fderiv ℝ F (p + directionMap y z.1, z.2)).comp (ContinuousLinearMap.inr ℝ E W) := by
  rw [(hasFDerivAt_restrictFamily hU hF p y hz).fderiv]
  ext w
  simp

/-- The range of the derivative of a finite family at the parameter zero. -/
theorem surjective_fderiv_restrictFamily_iff (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) (p : E)
    {m : ℕ} (y : Fin m → E) {w : W} (hw : (p, w) ∈ U) :
    Surjective (fderiv ℝ (restrictFamily F p y) (0, w)) ↔
      ((fderiv ℝ F (p, w)).comp (ContinuousLinearMap.inr ℝ E W)).range ⊔
        (Submodule.span ℝ (range y)).map
          ((fderiv ℝ F (p, w)).comp (ContinuousLinearMap.inl ℝ E W) : E →ₗ[ℝ] L) = ⊤ := by
  have h0 : (p + directionMap y (0 : EuclideanSpace ℝ (Fin m)), w) = (p, w) := by simp
  rw [(hasFDerivAt_restrictFamily hU hF p y (z := (0, w)) (by rw [h0]; exact hw)).fderiv, h0,
    ← range_directionMap]
  set L₁ := fderiv ℝ F (p, w)
  have hsplit : ∀ c v, L₁ (directionMap y c, v) =
      L₁.comp (.inl ℝ E W) (directionMap y c) + L₁.comp (.inr ℝ E W) v := fun c v => by
    simp [← map_add]
  constructor
  · refine fun h => eq_top_iff.2 fun l _ => ?_
    obtain ⟨⟨c, v⟩, rfl⟩ := h l
    rw [show L₁.comp ((directionMap y).prodMap (ContinuousLinearMap.id ℝ W)) (c, v) =
      L₁ (directionMap y c, v) from rfl, hsplit, add_comm]
    exact Submodule.mem_sup.2 ⟨_, ⟨v, rfl⟩, _, ⟨_, ⟨c, rfl⟩, rfl⟩, rfl⟩
  · intro h l
    obtain ⟨_, ⟨v, rfl⟩, _, ⟨_, ⟨c, rfl⟩, rfl⟩, rfl⟩ :=
      Submodule.mem_sup.1 (h.symm ▸ Submodule.mem_top : l ∈ _)
    exact ⟨(c, v), (hsplit c v).trans (add_comm _ _)⟩

/-- A finite family is smooth on the parameters and points that lie over the domain. -/
theorem contDiffOn_restrictFamily (hF : ContDiffOn ℝ ∞ F U) (p : E) {m : ℕ} (y : Fin m → E) :
    ContDiffOn ℝ ∞ (restrictFamily F p y) {z | (p + directionMap y z.1, z.2) ∈ U} :=
  hF.comp ((contDiff_const.add ((directionMap y).contDiff.comp contDiff_fst)).prodMk
    contDiff_snd).contDiffOn fun _ hz => hz

omit [NormedSpace ℝ W] in
/-- The parameters and points over an open domain form an open set. -/
theorem isOpen_restrictFamily_domain (hU : IsOpen U) (p : E) {m : ℕ} (y : Fin m → E) :
    IsOpen {z : EuclideanSpace ℝ (Fin m) × W | (p + directionMap y z.1, z.2) ∈ U} :=
  hU.preimage ((continuous_const.add ((directionMap y).continuous.comp continuous_fst)).prodMk
    continuous_snd)

variable [CompleteSpace W] [CompleteSpace L]

/-- **Null sets of singular parameters.**  Near a zero at which the part in `W` of the derivative
has finite dimensional kernel and closed range of finite codimension and spans with the directions
in `S` a dense subspace, there are finitely many directions in `S` such that in every finite
family that contains them the small parameters with a singular zero nearby form a null set. -/
theorem exists_nhds_null_singular (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) {p : E} {w : W}
    (hw : (p, w) ∈ U)
    [FiniteDimensional ℝ ((fderiv ℝ F (p, w)).comp (ContinuousLinearMap.inr ℝ E W)).ker]
    (hcl : IsClosed (((fderiv ℝ F (p, w)).comp (ContinuousLinearMap.inr ℝ E W)).range : Set L))
    [FiniteDimensional ℝ (L ⧸ ((fderiv ℝ F (p, w)).comp (ContinuousLinearMap.inr ℝ E W)).range)]
    (h0 : F (p, w) = 0) {S : Set E}
    (hdense : (((fderiv ℝ F (p, w)).comp (ContinuousLinearMap.inr ℝ E W)).range ⊔
      (Submodule.span ℝ S).map ((fderiv ℝ F (p, w)).comp (ContinuousLinearMap.inl ℝ E W) :
        E →ₗ[ℝ] L)).topologicalClosure = ⊤) :
    ∃ Y : Finset E, ↑Y ⊆ S ∧ ∃ O ∈ 𝓝 (p, w), O ⊆ U ∧
      ∀ {m : ℕ} (y : Fin m → E), ↑Y ⊆ range y → ∃ δ > 0,
        volume {c : EuclideanSpace ℝ (Fin m) | ‖c‖ < δ ∧ ∃ v, (p + directionMap y c, v) ∈ O ∧
          F (p + directionMap y c, v) = 0 ∧
          ¬ Surjective ((fderiv ℝ F (p + directionMap y c, v)).comp
            (ContinuousLinearMap.inr ℝ E W))} = 0 := by
  classical
  obtain ⟨Y, hYS, hY⟩ := exists_finset_range_sup_eq_top
    ((fderiv ℝ F (p, w)).comp (ContinuousLinearMap.inr ℝ E W))
    ((fderiv ℝ F (p, w)).comp (ContinuousLinearMap.inl ℝ E W)) hcl hdense
  let y₀ : Fin Y.card → E := fun i => (Y.equivFin.symm i : E)
  have hy₀ : range y₀ = Y := by
    ext v
    exact ⟨by rintro ⟨i, rfl⟩; exact (Y.equivFin.symm i).2, fun hv =>
      ⟨Y.equivFin ⟨v, hv⟩, by simp [y₀]⟩⟩
  set U₀ := {z : EuclideanSpace ℝ (Fin Y.card) × W | (p + directionMap y₀ z.1, z.2) ∈ U}
  set G := restrictFamily F p y₀
  have hw₀ : ((0 : EuclideanSpace ℝ (Fin Y.card)), w) ∈ U₀ := by simpa [U₀] using hw
  have hGsurj : Surjective (fderiv ℝ G (0, w)) :=
    (surjective_fderiv_restrictFamily_iff hU hF p y₀ hw).2 (by rw [hy₀]; exact hY)
  have hker : FiniteDimensional ℝ ((fderiv ℝ G (0, w)).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin Y.card)) W)).ker := by
    rw [fderiv_restrictFamily_comp_inr hU hF p y₀ hw₀, map_zero, add_zero]
    infer_instance
  have := FloerAnalysis.finiteDimensional_ker_of_comp_inr (fderiv ℝ G (0, w))
  obtain ⟨Φ, hwΦ, hΦU, hΦsm, hΦssm, hfst, hΦw, honto⟩ := FloerAnalysis.exists_straightening
    (r := ∞) (by simp) (isOpen_restrictFamily_domain hU p y₀)
    (contDiffOn_restrictFamily hF p y₀) hw₀ (LinearMap.range_eq_top.2 hGsurj)
    (Submodule.ClosedComplemented.of_finiteDimensional _)
  -- the kernel stays finite dimensional over the chart
  have hfin : ∀ z ∈ Φ.source, FiniteDimensional ℝ ((fderiv ℝ G z).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin Y.card)) W)).ker := by
    intro z hz
    have hd : HasFDerivAt Φ (fderiv ℝ Φ z) z :=
      ((hΦsm.contDiffAt (Φ.open_source.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have hs : HasFDerivAt Φ.symm (fderiv ℝ Φ.symm (Φ z)) (Φ z) :=
      ((hΦssm.contDiffAt (Φ.open_target.mem_nhds (Φ.map_source hz))).differentiableAt
        (by simp)).hasFDerivAt
    have hid : (fderiv ℝ Φ.symm (Φ z)).comp (fderiv ℝ Φ z) = ContinuousLinearMap.id ℝ _ :=
      (hs.comp z hd).unique ((hasFDerivAt_id z).congr_of_eventuallyEq (by
        filter_upwards [Φ.open_source.mem_nhds hz] with x hx using Φ.left_inv hx))
    have hg : (ContinuousLinearMap.fst ℝ L _).comp (fderiv ℝ Φ z) = fderiv ℝ G z :=
      ((hasFDerivAt_fst.comp z hd).congr_of_eventuallyEq (by
        filter_upwards [Φ.open_source.mem_nhds hz] with x hx
        exact (hfst x hx).symm)).fderiv.symm
    let f : ((fderiv ℝ G z).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin Y.card)) W)).ker →ₗ[ℝ]
          (fderiv ℝ G (0, w)).ker :=
      ((ContinuousLinearMap.snd ℝ L _).comp ((fderiv ℝ Φ z).comp
        ((ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin Y.card)) W).comp
          (Submodule.subtypeL _)))).toLinearMap
    refine Module.Finite.of_injective f fun u v huv => ?_
    have hzero : ∀ u : ((fderiv ℝ G z).comp (ContinuousLinearMap.inr ℝ
        (EuclideanSpace ℝ (Fin Y.card)) W)).ker, (fderiv ℝ Φ z (0, u.1)).1 = 0 := fun u => by
      have h : fderiv ℝ G z (0, u.1) = 0 := u.2
      exact (DFunLike.congr_fun hg _).trans h
    have heq : fderiv ℝ Φ z (0, u.1) = fderiv ℝ Φ z (0, v.1) :=
      Prod.ext ((hzero u).trans (hzero v).symm) huv
    have := congrArg (fderiv ℝ Φ.symm (Φ z)) heq
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, hid] at this
    exact Subtype.ext (congrArg Prod.snd this)
  -- a compact set of zeros at the parameter
  have hmem : ((0 : L), (0 : (fderiv ℝ G (0, w)).ker)) ∈ Φ.target := by
    have hG0 : restrictFamily F p y₀ (0, w) = 0 := by simpa [restrictFamily] using h0
    have := Φ.map_source hwΦ
    rwa [hΦw, hG0] at this
  obtain ⟨ε, hε, hεt⟩ : ∃ ε > 0, ∀ κ ∈ closedBall (0 : (fderiv ℝ G (0, w)).ker) ε,
      ((0 : L), κ) ∈ Φ.target := by
    obtain ⟨ε, hε, h⟩ := nhds_basis_closedBall.mem_iff.1
      ((Φ.open_target.preimage (Continuous.prodMk continuous_const continuous_id)).mem_nhds hmem)
    exact ⟨ε, hε, fun κ hκ => h hκ⟩
  set Kb := closedBall (0 : (fderiv ℝ G (0, w)).ker) ε
  set Zc := (fun κ => Φ.symm (0, κ)) '' Kb
  have hZc : IsCompact Zc := (isCompact_closedBall _ _).image_of_continuousOn
    (Φ.continuousOn_symm.comp (Continuous.prodMk continuous_const continuous_id).continuousOn
      fun κ hκ => hεt κ hκ)
  set Z := Prod.snd '' (Zc ∩ {z | z.1 = 0})
  have hZ : IsCompact Z :=
    (hZc.inter_right (isClosed_singleton.preimage continuous_fst)).image continuous_snd
  have hZmem : ∀ v ∈ Z, (0, v) ∈ Φ.source ∧ G (0, v) = 0 := by
    rintro v ⟨z, ⟨⟨κ, hκ, rfl⟩, hz1⟩, rfl⟩
    have he : ((0 : EuclideanSpace ℝ (Fin Y.card)), (Φ.symm (0, κ)).2) = Φ.symm (0, κ) :=
      Prod.ext hz1.symm rfl
    rw [he]
    exact ⟨Φ.map_target (hεt κ hκ), (hfst _ (Φ.map_target (hεt κ hκ))).symm.trans
      (congrArg Prod.fst (Φ.right_inv (hεt κ hκ)))⟩
  -- the neighbourhood and its bound
  have hnear : ∀ᶠ z in 𝓝 (p, w), z ∈ U ∧ ‖fderiv ℝ F z‖ ≤ ‖fderiv ℝ F (p, w)‖ + 1 ∧
      (0, z.2) ∈ Φ.source ∧ (Φ (0, z.2)).2 ∈ Kb := by
    have hc0 : ContinuousAt (fun z : E × W => ((0 : EuclideanSpace ℝ (Fin Y.card)), z.2))
        (p, w) := (continuous_const.prodMk continuous_snd).continuousAt
    refine Eventually.and (hU.mem_nhds hw) (Eventually.and ?_ (Eventually.and
      (hc0.preimage_mem_nhds (Φ.open_source.mem_nhds hwΦ)) ?_))
    · exact ((hF.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt
        (hU.mem_nhds hw)).norm.eventually (Iic_mem_nhds (lt_add_one _))
    · refine (continuousAt_snd.comp (ContinuousAt.comp (f := fun z : E × W =>
        ((0 : EuclideanSpace ℝ (Fin Y.card)), z.2)) (x := (p, w))
        (Φ.continuousAt hwΦ) hc0)).eventually
        (?_ : ∀ᶠ κ in 𝓝 (Φ (0, w)).2, κ ∈ Kb)
      rw [hΦw]
      exact closedBall_mem_nhds _ hε
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  refine ⟨Y, hYS, ball (p, w) r, ball_mem_nhds _ hr, fun z hz => (hball z hz).1,
    fun {m} y hy => ?_⟩
  -- regular families near the compact set
  set Uy := {z : EuclideanSpace ℝ (Fin m) × W | (p + directionMap y z.1, z.2) ∈ U}
  have hloc : ∀ v ∈ Z, ∃ B : Set (EuclideanSpace ℝ (Fin m) × W), IsOpen B ∧ (0, v) ∈ B ∧
      B ⊆ Uy ∧ volume (Prod.fst '' {z ∈ B | restrictFamily F p y z = 0 ∧
        ¬ Surjective ((fderiv ℝ (restrictFamily F p y) z).comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin m)) W))}) = 0 := by
    intro v hv
    obtain ⟨hs, -⟩ := hZmem v hv
    have hpv : (p, v) ∈ U := by simpa [U₀] using hΦU hs
    have hvy : ((0 : EuclideanSpace ℝ (Fin m)), v) ∈ Uy := by simpa [Uy] using hpv
    have h1 : Surjective (fderiv ℝ (restrictFamily F p y) (0, v)) := by
      refine (surjective_fderiv_restrictFamily_iff hU hF p y hpv).2 (eq_top_iff.2 ?_)
      rw [← (surjective_fderiv_restrictFamily_iff hU hF p y₀ hpv).1 (honto _ hs), hy₀]
      exact sup_le_sup_left (Submodule.map_mono (Submodule.span_mono hy)) _
    have h2 := hfin _ hs
    rw [fderiv_restrictFamily_comp_inr hU hF p y₀ (by simpa using hpv)] at h2
    have : FiniteDimensional ℝ ((fderiv ℝ (restrictFamily F p y) (0, v)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin m)) W)).ker := by
      rw [fderiv_restrictFamily_comp_inr hU hF p y (by simpa using hpv)]
      rw [map_zero, add_zero] at h2 ⊢
      exact h2
    exact FloerAnalysis.exists_nhds_null_singular_parameters volume
      (isOpen_restrictFamily_domain hU p y) (contDiffOn_restrictFamily hF p y) hvy h1
  choose! B hBo hvB hBU hBnull using hloc
  obtain ⟨T, hT, hcover⟩ := hZ.elim_nhds_subcover (fun v => (fun u => ((0 :
      EuclideanSpace ℝ (Fin m)), u)) ⁻¹' B v) fun v hv =>
    ((hBo v hv).preimage (Continuous.prodMk continuous_const continuous_id)).mem_nhds (hvB v hv)
  set B₀ := ⋃ v ∈ T, B v
  have hB₀ : IsOpen B₀ := isOpen_biUnion fun v hv => hBo v (hT v hv)
  have hev : ∀ᶠ x in 𝓝 ((0 : EuclideanSpace ℝ (Fin m)), (0 : L)), ∀ κ ∈ Kb,
      (x.2, κ) ∈ Φ.target → (Φ.symm (x.2, κ)).1 = 0 → (x.1, (Φ.symm (x.2, κ)).2) ∈ B₀ := by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun κ hκ => ?_
    have hsym : ContinuousAt (fun q : (EuclideanSpace ℝ (Fin m) × L) ×
        (fderiv ℝ G (0, w)).ker => Φ.symm (q.1.2, q.2)) ((0, 0), κ) :=
      ContinuousAt.comp (f := fun q : (EuclideanSpace ℝ (Fin m) × L) ×
        (fderiv ℝ G (0, w)).ker => (q.1.2, q.2)) (x := ((0, 0), κ))
        (Φ.continuousAt_symm (hεt κ hκ))
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd).continuousAt
    by_cases h1 : (Φ.symm (0, κ)).1 = 0
    · have hv : (Φ.symm (0, κ)).2 ∈ Z := ⟨_, ⟨⟨κ, hκ, rfl⟩, h1⟩, rfl⟩
      obtain ⟨v, hvT, hvB⟩ := mem_iUnion₂.1 (hcover hv)
      have : ∀ᶠ q : (EuclideanSpace ℝ (Fin m) × L) × (fderiv ℝ G (0, w)).ker in 𝓝 ((0, 0), κ),
          (q.1.1, (Φ.symm (q.1.2, q.2)).2) ∈ B₀ :=
        ((continuous_fst.comp continuous_fst).continuousAt.prodMk
          (continuousAt_snd.comp hsym)).eventually
          (hB₀.mem_nhds (mem_iUnion₂.2 ⟨v, hvT, hvB⟩))
      exact this.mono fun q hq _ _ => hq
    · exact ((continuousAt_fst.comp hsym).eventually_ne h1).mono fun q hq _ h => absurd h hq
  obtain ⟨δ, hδ, hsmall⟩ : ∃ δ > 0, ∀ (c : EuclideanSpace ℝ (Fin m)) (v : W), ‖c‖ < δ →
      (p + directionMap y c, v) ∈ ball (p, w) r → F (p + directionMap y c, v) = 0 →
        (c, v) ∈ B₀ := by
    obtain ⟨δ, hδ, hev⟩ := Metric.eventually_nhds_iff_ball.1 hev
    set C := ‖fderiv ℝ F (p, w)‖ + 1
    set K := C * ‖directionMap y‖ + 1
    have hC : 0 ≤ C := add_nonneg (norm_nonneg _) zero_le_one
    have hK : 1 ≤ K := le_add_of_nonneg_left (mul_nonneg hC (norm_nonneg _))
    refine ⟨δ / K, by positivity, fun c v hc hmem h0v => ?_⟩
    have hpv : (p, v) ∈ ball (p, w) r := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff] at hmem ⊢
      exact ⟨by simpa using hr, hmem.2⟩
    have hlip : ‖F (p, v) - F (p + directionMap y c, v)‖ ≤
        C * ‖(p, v) - (p + directionMap y c, v)‖ :=
      (convex_ball (p, w) r).norm_image_sub_le_of_norm_fderiv_le
        (fun z hz => (hF.contDiffAt (hU.mem_nhds (hball z hz).1)).differentiableAt (by simp))
        (fun z hz => (hball z hz).2.1) hmem hpv
    have hFv : ‖F (p, v)‖ < δ := by
      rw [h0v, sub_zero] at hlip
      refine hlip.trans_lt ?_
      have : ‖(p, v) - (p + directionMap y c, v)‖ ≤ ‖directionMap y‖ * ‖c‖ := by
        simpa [Prod.norm_def] using (directionMap y).le_opNorm c
      refine (mul_le_mul_of_nonneg_left this hC).trans_lt ?_
      rw [lt_div_iff₀ (by linarith)] at hc
      nlinarith [norm_nonneg c]
    have hcδ : ‖c‖ < δ := hc.trans_le (div_le_self hδ.le hK)
    obtain ⟨-, -, hs, hK⟩ := hball _ hpv
    have hΦv : Φ (0, v) = (F (p, v), (Φ (0, v)).2) := Prod.ext (by
      rw [hfst _ hs]; simp [restrictFamily]) rfl
    have ht : (F (p, v), (Φ (0, v)).2) ∈ Φ.target := hΦv ▸ Φ.map_source hs
    have hb : (c, F (p, v)) ∈ ball ((0 : EuclideanSpace ℝ (Fin m)), (0 : L)) δ := by
      rw [mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right]
      exact max_lt hcδ hFv
    have := hev _ hb _ hK ht
    rw [← hΦv, Φ.left_inv hs] at this
    exact this rfl
  refine ⟨δ, hδ, measure_mono_null (t := ⋃ v ∈ T, Prod.fst '' {z ∈ B v |
    restrictFamily F p y z = 0 ∧ ¬ Surjective ((fderiv ℝ (restrictFamily F p y) z).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin m)) W))}) ?_
    ((measure_biUnion_null_iff T.countable_toSet).2 fun v hv => hBnull v (hT v hv))⟩
  rintro c ⟨hc, v, hmem, h0v, hns⟩
  obtain ⟨u, hu, huB⟩ := mem_iUnion₂.1 (hsmall c v hc hmem h0v)
  refine mem_iUnion₂.2 ⟨u, hu, (c, v), ⟨huB, h0v, ?_⟩, rfl⟩
  rwa [fderiv_restrictFamily_comp_inr hU hF p y (z := (c, v)) (hball _ hmem).1]

end FarTopology.InstantonClosed
