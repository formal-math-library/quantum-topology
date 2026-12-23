/-
Maps to the circle of a compact 3-manifold as sheets in its side model.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.Sheet
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.SideExtension
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.SideModel
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Torus
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.GeneralPosition

/-!
# Maps to the circle in a side model

Two smooth maps to the circle of a compact oriented 3-manifold are, in a small enough side model,
restrictions of smooth maps to the circle.  A map is regular over `1`, also on the boundary,
exactly when the map of the side model gives a sheet, and the sheet is a copy of the fibre.

## Main results

* `Manifold3.DoubleSum.exists_isSideModel_pair`
* `Manifold3.DoubleSum.IsSideModel.sheetHomeomorph`
* `Manifold3.DoubleSum.IsSideModel.isSideSheet`, `Manifold3.DoubleSum.IsSideModel.regular_fibre`
-/

noncomputable section

open Set Filter Function Topology Real TopologicalSpace
open scoped Manifold ContDiff

namespace Manifold3

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]

/-- At a global minimum the differential kills the vectors tangent to the half-space's edge. -/
theorem mfderiv_eq_zero_of_forall_le {F : N → ℝ} {y : N}
    (hF : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) F y) (hmin : ∀ z, F y ≤ F z)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : w 0 = 0) :
    (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) F y w) = 0 := by
  set p := extChartAt (𝓡∂ 3) y y
  have hd := ((mdifferentiableAt_iff _ _).1 hF).2.hasFDerivWithinAt
  have hm : IsLocalMinOn (writtenInExtChartAt (𝓡∂ 3) 𝓘(ℝ, ℝ) y F) (range (𝓡∂ 3)) p :=
    Filter.Eventually.of_forall fun z => by
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
        comp_apply, id_eq, p, extChartAt_to_inv]
      exact hmin _
  have hcone : ∀ u : EuclideanSpace ℝ (Fin 3), u 0 = 0 →
      u ∈ posTangentConeAt (range (𝓡∂ 3)) p := fun u hu => by
    have hp : p ∈ range (𝓡∂ 3) := extChartAt_target_subset_range y (mem_extChartAt_target y)
    refine mem_posTangentConeAt_of_segment_subset ?_
    rw [range_modelWithCornersEuclideanHalfSpace] at hp ⊢
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    show (0 : ℝ) ≤ a * p 0 + b * (p 0 + u 0)
    rw [hu, add_zero, ← add_mul, hab, one_mul]
    exact hp
  rw [hF.mfderiv]
  exact hm.hasFDerivWithinAt_eq_zero hd (hcone w hw) (hcone (-w) (by simp [hw]))

namespace DoubleSum

open Canon Canon.Sutured

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  {h : X → ℝ} {s : N → X} {r : X → N}

/-- Where the map to the circle is `1` the differential of its imaginary part is that of the turn,
times `2π`. -/
theorem mvfderiv_im_eq_nearTurn {φ : X → ℂ} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ)
    (hn : ∀ x, ‖φ x‖ = 1) {x : X} (hx : φ x = 1) (v : TangentSpace (𝓡 3) x) :
    mvfderiv (𝓡 3) (fun z => (φ z).im) x v =
      2 * π * mvfderiv (𝓡 3) (fun z => nearTurn (φ z)) x v := by
  refine mfderiv_im_of_angle (((contDiff_nearTurn.contMDiff.comp hφ) x).mdifferentiableAt
    (by simp)) ?_ (n := 0) (by
      rw [Int.cast_zero]
      exact (eq_one_iff_nearTurn (hn x) (by rw [hx, Complex.one_re]; norm_num)).1 hx) v
  filter_upwards [(Complex.continuous_re.comp hφ.continuous).continuousAt.eventually_const_lt
    (show (1 : ℝ) / 2 < (φ x).re by rw [hx, Complex.one_re]; norm_num)] with z hz
  show φ z = (Circle.exp (2 * π * nearTurn (φ z)) : ℂ)
  rw [nearTurn_eq (by linarith [show (1 : ℝ) / 2 < (φ z).re from hz]),
    exp_signedTurn (hn z) (by linarith [show (1 : ℝ) / 2 < (φ z).re from hz])]

namespace IsSideModel

variable (hm : IsSideModel h s r)
include hm

/-- The differential of the inclusion of the side is bijective, also on the edge. -/
theorem bijective_mfderiv [IsManifold (𝓡∂ 3) ∞ N] (y : N) :
    Bijective (mfderiv (𝓡∂ 3) (𝓡 3) s y) := by
  have hs := ((hm.contMDiff y).mdifferentiableAt (by simp)).hasMFDerivAt
  have hr := ((hm.contMDiffOn_retract (s y) (hm.mem_side y)).mdifferentiableWithinAt
    (by simp)).hasMFDerivWithinAt
  have hc := (hr.comp y hs.hasMFDerivWithinAt (s := univ) fun z _ => hm.mem_side z)
  rw [show r ∘ s = id from funext hm.retract_apply] at hc
  have hid := (hasMFDerivWithinAt_univ.1 hc).mfderiv.symm.trans mfderiv_id
  set D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡∂ 3) (𝓡 3) s y
  have hinj : Injective D := fun a b hab => by
    have ha := DFunLike.congr_fun hid a
    have hb := DFunLike.congr_fun hid b
    exact ha.symm.trans ((congrArg (mfderivWithin (𝓡 3) (𝓡∂ 3) r {x | 0 ≤ h x} (s y)) hab).trans
      hb)
  exact ⟨hinj, (LinearMap.injective_iff_surjective
    (f := (D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)))).1 hinj⟩

/-- On the edge a vector is tangent to the boundary exactly when it keeps the height. -/
theorem apply_zero_iff [IsManifold (𝓡∂ 3) ∞ N] {y : N} (hy : (𝓡∂ 3).IsBoundaryPoint y)
    (w : EuclideanSpace ℝ (Fin 3)) :
    mvfderiv (𝓡 3) h (s y) (mfderiv (𝓡∂ 3) (𝓡 3) s y w) = 0 ↔ w 0 = 0 := by
  have h0 := (hm.edge_iff y).2 hy
  have hh := ((hm.isCompactSide.contMDiff) (s y)).mdifferentiableAt (n := ∞) (by simp)
  have hsd := (hm.contMDiff y).mdifferentiableAt (n := ∞) (by simp)
  have hcomp := mfderiv_comp y hh hsd
  have htan : ∀ u : EuclideanSpace ℝ (Fin 3), u 0 = 0 →
      mvfderiv (𝓡 3) h (s y) (mfderiv (𝓡∂ 3) (𝓡 3) s y u) = 0 := fun u hu =>
    (DFunLike.congr_fun hcomp u).symm.trans
      (mfderiv_eq_zero_of_forall_le (hh.comp y hsd) (fun z => h0.le.trans (hm.mem_side z)) hu)
  refine ⟨fun hw => ?_, htan w⟩
  by_contra hne
  refine hm.isCompactSide.regular (s y) h0 (ContinuousLinearMap.ext fun v => ?_)
  obtain ⟨u, rfl⟩ : ∃ u : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡∂ 3) (𝓡 3) s y u = v :=
    (hm.bijective_mfderiv y).2 v
  have hu : u = (u 0 / w 0) • w + (u - (u 0 / w 0) • w) := by abel
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    (mvfderiv (𝓡 3) h (s y)).comp (mfderiv (𝓡∂ 3) (𝓡 3) s y)
  show L u = 0
  rw [hu, map_add, map_smul, show L w = 0 from hw, smul_zero, zero_add]
  exact htan _ (by simp [div_mul_cancel₀ _ hne])

/-- The sheet of a map is a copy of the fibre over `1` of its restriction. -/
def sheetHomeomorph {φ : X → ℂ} {f : N → Circle} (hf : ∀ y, φ (s y) = f y) :
    sheet h φ ≃ₜ {y | f y = 1} where
  toFun x := ⟨r x.1, Subtype.ext (((hf _).symm.trans (congrArg φ (hm.apply_retract _ x.2.1))).trans
    x.2.2)⟩
  invFun y := ⟨s y.1, hm.mem_side _, by rw [hf, show f y.1 = 1 from y.2, Circle.coe_one]⟩
  left_inv x := Subtype.ext (hm.apply_retract _ x.2.1)
  right_inv y := Subtype.ext (hm.retract_apply _)
  continuous_toFun := (hm.contMDiffOn_retract.continuousOn.comp_continuous continuous_subtype_val
    fun x => x.2.1).subtype_mk _
  continuous_invFun := (hm.contMDiff.continuous.comp continuous_subtype_val).subtype_mk _

variable [IsManifold (𝓡∂ 3) ∞ N] {φ : X → ℂ} {f : N → Circle}
  (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ) (hn : ∀ x, ‖φ x‖ = 1) (hf : ∀ y, φ (s y) = f y)
include hf

omit [IsManifold (𝓡∂ 3) ∞ N] in
include hφ hn in
/-- The differential of the imaginary part of the restriction, read in the side model. -/
theorem mfderiv_im_restrict {y : N} (hy : f y = 1) (w : EuclideanSpace ℝ (Fin 3)) :
    (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun z => (f z : ℂ).im) y w) =
      2 * π * mvfderiv (𝓡 3) (fun x => nearTurn (φ x)) (s y)
        (mfderiv (𝓡∂ 3) (𝓡 3) s y w) := by
  rw [← mvfderiv_im_eq_nearTurn hφ hn (by rw [hf, hy, Circle.coe_one]),
    show (fun z => (f z : ℂ).im) = (fun x => (φ x).im) ∘ s from funext fun z => by simp [hf]]
  exact DFunLike.congr_fun (mfderiv_comp y
    (((Complex.imCLM.contMDiff.comp hφ) (s y)).mdifferentiableAt (n := ∞) (by simp))
    ((hm.contMDiff y).mdifferentiableAt (n := ∞) (by simp))) w

include hφ hn in
/-- A map regular over `1`, also on the boundary, gives a sheet. -/
theorem isSideSheet (hreg : ∀ y, f y = 1 → ∃ v : EuclideanSpace ℝ (Fin 3),
      (y ∈ (𝓡∂ 3).boundary N → v 0 = 0) ∧
        mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun z => (f z : ℂ).im) y v ≠ 0) :
    IsSideSheet h φ := by
  have key : ∀ x ∈ sheet h φ, ∃ v : TangentSpace (𝓡 3) x,
      mvfderiv (𝓡 3) (fun z => nearTurn (φ z)) x v ≠ 0 ∧
        (h x = 0 → mvfderiv (𝓡 3) h x v = 0) := by
    rintro x ⟨hx, hx1⟩
    obtain ⟨y, rfl⟩ : ∃ y, s y = x := ⟨r x, hm.apply_retract x hx⟩
    have hy : f y = 1 := Subtype.ext ((hf y).symm.trans hx1)
    obtain ⟨w, hw0, hw⟩ := hreg y hy
    refine ⟨mfderiv (𝓡∂ 3) (𝓡 3) s y w, fun h0 => hw ?_, fun hb => ?_⟩
    · exact (hm.mfderiv_im_restrict hφ hn hf hy w).trans
        ((congrArg _ h0).trans (mul_zero _))
    · exact (hm.apply_zero_iff ((hm.edge_iff y).1 hb) w).2 (hw0 ((hm.edge_iff y).1 hb))
  refine ⟨hm.isCompactSide, hφ, hn, fun x hx => ?_, fun x hx h0 => ?_⟩
  · obtain ⟨v, hv, -⟩ := key x hx
    exact mfderiv_ne_zero_of_vector hv
  · obtain ⟨v, hv, hv0⟩ := key x hx
    obtain ⟨u, hu⟩ := exists_vector_ne_zero (hm.isCompactSide.regular x h0)
    exact surjective_pair_of_vectors
      (((contDiff_nearTurn.contMDiff.comp hφ) x).mdifferentiableAt (by simp))
      ((hm.isCompactSide.contMDiff x).mdifferentiableAt (by simp)) hv (hv0 h0) hu

/-- A sheet restricts to a map regular over `1`, also on the boundary. -/
theorem regular_fibre (hφs : IsSideSheet h φ) {y : N} (hy : f y = 1) :
    ∃ v : EuclideanSpace ℝ (Fin 3), ((𝓡∂ 3).IsBoundaryPoint y → v 0 = 0) ∧
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun z => (f z : ℂ).im) y v ≠ 0 := by
  have hx : s y ∈ sheet h φ := ⟨hm.mem_side y, by rw [hf, hy, Circle.coe_one]⟩
  obtain ⟨v, hv, hv0⟩ : ∃ v : TangentSpace (𝓡 3) (s y),
      mvfderiv (𝓡 3) (fun z => nearTurn (φ z)) (s y) v ≠ 0 ∧
        (h (s y) = 0 → mvfderiv (𝓡 3) h (s y) v = 0) := by
    by_cases h0 : h (s y) = 0
    · obtain ⟨v, hv1, hv2⟩ := exists_pair_vector
        ((hφs.contMDiff_nearTurn (s y)).mdifferentiableAt (by simp))
        ((hm.isCompactSide.contMDiff (s y)).mdifferentiableAt (by simp))
        (hφs.transverse _ hx h0) 1 0
      exact ⟨v, by rw [hv1]; exact one_ne_zero, fun _ => hv2⟩
    · obtain ⟨v, hv⟩ := exists_vector_ne_zero (hφs.regular _ hx)
      exact ⟨v, hv, fun e => absurd e h0⟩
  obtain ⟨w, rfl⟩ := (hm.bijective_mfderiv y).2 v
  refine ⟨w, fun hb => (hm.apply_zero_iff hb w).1 (hv0 ((hm.edge_iff y).2 hb)), fun e => hv ?_⟩
  have := (hm.mfderiv_im_restrict hφs.contMDiff hφs.norm_eq_one hf hy w).symm.trans e
  exact (mul_eq_zero.1 this).resolve_left (by positivity)

end IsSideModel

/-- A side model restricts to each open subset containing the side. -/
theorem IsSideModel.exists_restrict (hm : IsSideModel h s r) (U : Opens X)
    (hU : {x | 0 ≤ h x} ⊆ U) :
    ∃ s' : N → U, (∀ y, (s' y : X) = s y) ∧
      IsSideModel (fun x : U => h x) s' (fun x : U => r x) := by
  have hι : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (Subtype.val : U → X) :=
    Manifold.isLocalDiffeomorph_subtype_val U
  refine ⟨fun y => ⟨s y, hU (hm.mem_side y)⟩, fun y => rfl,
    ⟨hm.isCompactSide.contMDiff.comp hι.contMDiff, fun x hx h0 => ?_, ?_⟩, ?_,
    fun y => hm.mem_side y, ?_, hm.retract_apply, fun x hx => Subtype.ext (hm.apply_retract _ hx),
    hm.edge_iff⟩
  · refine hm.isCompactSide.regular x hx (ContinuousLinearMap.ext fun v => ?_)
    obtain ⟨u, rfl⟩ := ((hι x).mfderivToContinuousLinearEquiv (by simp)).surjective v
    exact (hι.mfderiv_comp_eq ((hm.isCompactSide.contMDiff _).mdifferentiableAt (by simp))
      u).symm.trans (DFunLike.congr_fun h0 u)
  · exact IsInducing.subtypeVal.isCompact_preimage' hm.isCompactSide.isCompact
      (by rw [Subtype.range_coe]; exact hU)
  · exact Canon.contMDiff_of_comp_isOpenEmbedding hι U.isOpenEmbedding' hm.contMDiff
  · exact hm.contMDiffOn_retract.comp hι.contMDiff.contMDiffOn fun x hx => hx

variable [T2Space N] [SecondCountableTopology N] [CompactSpace N] [Nonempty N]
  [IsManifold (𝓡∂ 3) ∞ N]

omit [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] in
/-- **Two maps in one side model.**  Two smooth maps to the circle of a compact oriented
3-manifold are restrictions of maps to the circle of a side model. -/
theorem exists_isSideModel_pair (o : Manifold.Orientation (𝓡∂ 3) N) {f g : N → Circle}
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (f y : ℂ))
    (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ)) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : SecondCountableTopology X)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) X) (_ : IsManifold (𝓡 3) ∞ X)
      (_ : SigmaCompactSpace X) (h : X → ℝ) (s : N → X) (r : X → N) (φ ψ : X → ℂ),
      IsSideModel h s r ∧ Canon.IsOrientableManifold 3 X ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ ∧ (∀ x, ‖φ x‖ = 1) ∧ (∀ y, φ (s y) = f y) ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ ∧ (∀ x, ‖ψ x‖ = 1) ∧ ∀ y, ψ (s y) = g y := by
  obtain ⟨X, _, _, _, _, _, h, s, r, hm, hor⟩ := exists_isSideModel o
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) X
  obtain ⟨F, hF, hFe⟩ := exists_contMDiff_extension hm.isCompactSide
    (hf.comp_contMDiffOn hm.contMDiffOn_retract)
  obtain ⟨G, hG, hGe⟩ := exists_contMDiff_extension hm.isCompactSide
    (hg.comp_contMDiffOn hm.contMDiffOn_retract)
  let U : Opens X := ⟨{x | 1 / 2 < ‖F x‖} ∩ {x | 1 / 2 < ‖G x‖},
    (isOpen_lt continuous_const hF.continuous.norm).inter
      (isOpen_lt continuous_const hG.continuous.norm)⟩
  have hU : {x | 0 ≤ h x} ⊆ U := fun x hx =>
    ⟨show 1 / 2 < ‖F x‖ by rw [hFe x hx]; simp only [comp_apply, Circle.norm_coe]; norm_num,
      show 1 / 2 < ‖G x‖ by rw [hGe x hx]; simp only [comp_apply, Circle.norm_coe]; norm_num⟩
  obtain ⟨s', hs', hm'⟩ := hm.exists_restrict U hU
  have : Nonempty U := ⟨s' (Classical.arbitrary N)⟩
  have : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  have hnormalise : ∀ {H : X → ℂ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ H → (∀ x : U, H x ≠ 0) →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun x : U => ‖H x‖⁻¹ • H x) ∧
        ∀ x : U, ‖‖H x‖⁻¹ • H x‖ = 1 := fun {H} hH hne => by
    refine ⟨fun x => ?_, fun x => norm_smul_inv_norm (hne x)⟩
    have h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun x : U => H x) x :=
      (hH.comp contMDiff_subtype_val) x
    have h2 : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖⁻¹ • z) (H x) :=
      ((contDiffAt_norm ℝ (hne x)).inv (norm_ne_zero_iff.2 (hne x))).smul contDiffAt_id
    exact h2.contMDiffAt.comp x h1
  have hpos : ∀ {z : ℂ}, 1 / 2 < ‖z‖ → z ≠ 0 := fun hz h0 => by
    rw [h0, norm_zero] at hz; linarith
  obtain ⟨hφ, hφn⟩ := hnormalise hF fun x => hpos x.2.1
  obtain ⟨hψ, hψn⟩ := hnormalise hG fun x => hpos x.2.2
  refine ⟨U, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, _, s', _, _, _, hm', ?_, hφ, hφn, fun y => ?_, hψ, hψn, fun y => ?_⟩
  · exact Canon.isOrientableManifold_of_partialHomeomorph
      (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
        manifoldInterior_eq_univ_of_chartedSpace)
      hor (U.isOpenEmbedding'.toOpenPartialHomeomorph _) fun x _ => mem_univ x
  · show ‖F (s' y)‖⁻¹ • F (s' y) = _
    rw [hs', hFe _ (hm.mem_side y)]
    simp [hm.retract_apply, Circle.norm_coe]
  · show ‖G (s' y)‖⁻¹ • G (s' y) = _
    rw [hs', hGe _ (hm.mem_side y)]
    simp [hm.retract_apply, Circle.norm_coe]

end DoubleSum

end Manifold3

end
