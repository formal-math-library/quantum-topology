/-
The surface with boundary left by open discs tangent to the punctures.
-/
import Canon.Lemmas.Manifold.Subdomain
import Canon.Lemmas.Skein.RogerYang.Span.Ends
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# A surface with a boundary point at each puncture

At each puncture `v` remove from the surface a small open disc whose closure passes through `v`.
What is left is a surface with boundary which has the punctures on its boundary, one on each new
circle.  So a boundary tangle over this surface with ends over the punctures is, through the
inclusion, a generalized framed link of the punctured surface.

## Main definitions

* `Skein.RogerYang.Holes V`: disjoint charts centred at the punctures, with radii.
* `Skein.RogerYang.Holes.center`, `hole`, `body`, `marks`: the discs, what is left, and the
  punctures as points of it.

## Main results

* `Skein.RogerYang.Holes.nonempty`: holes exist.
* `Skein.RogerYang.Holes.exists_subdomainChart`: `body` is a manifold with boundary.
* `Skein.RogerYang.Holes.marks_subset_boundary`: the punctures are boundary points.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Manifold

noncomputable section

namespace Skein.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]

/-- Charts centred at the punctures with disjoint domains, and radii of discs well inside
them. -/
structure Holes (V : Set Sbar) where
  /-- The charts. -/
  chart : V → OpenPartialHomeomorph Sbar ℂ
  isEndChart : ∀ v : V, Straighten.IsEndChart V (chart v) v
  /-- The radii. -/
  radius : V → ℝ
  radius_pos : ∀ v, 0 < radius v
  closedBall_subset : ∀ v, closedBall 0 (4 * radius v) ⊆ (chart v).target
  disjoint : Pairwise fun v w => Disjoint (chart v).source (chart w).source
  finite : V.Finite

variable {V : Set Sbar}

/-- Holes exist at finitely many punctures. -/
theorem Holes.nonempty [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] (hV : V.Finite) :
    Nonempty (Holes V) := by
  obtain ⟨U, hU, hd⟩ := hV.t2_separation
  have h : ∀ v : V, ∃ χ : OpenPartialHomeomorph Sbar ℂ, Straighten.IsEndChart V χ v ∧
      χ.source ⊆ U v := fun v => by
    obtain ⟨χ, h1⟩ := Straighten.exists_isEndChart (v : Sbar) (hV.subset sdiff_subset).isClosed
    refine ⟨χ.restrOpen (U v) (hU v).2, ⟨⟨h1.mem_source, (hU v).1⟩, h1.map_self,
      h1.contMDiffOn.mono inter_subset_left, h1.contMDiffOn_symm.mono inter_subset_left,
      fun x hx => h1.inter_subset ⟨hx.1.1, hx.2⟩⟩, fun x hx => hx.2⟩
  choose χ hχ hs using h
  have h0 : ∀ v : V, (0 : ℂ) ∈ (χ v).target := fun v =>
    (hχ v).map_self ▸ (χ v).map_source (hχ v).mem_source
  choose r hr hrb using fun v : V => nhds_basis_closedBall.mem_iff.1
    ((χ v).open_target.mem_nhds (h0 v))
  exact ⟨⟨χ, hχ, fun v => r v / 4, fun v => div_pos (hr v) four_pos, fun v => by
    rw [mul_div_cancel₀ _ four_ne_zero]; exact hrb v,
    fun v w hvw => (hd v.2 w.2 (Subtype.coe_ne_coe.2 hvw)).mono (hs v) (hs w), hV⟩⟩

namespace Holes

variable (H : Holes V)

/-- The centre of the removed disc, in the chart. -/
def center (v : V) : ℂ :=
  -(H.radius v * Complex.I)

/-- The open disc removed at a puncture, on whose rim the puncture lies. -/
def hole (v : V) : Set Sbar :=
  (H.chart v).source ∩ H.chart v ⁻¹' ball (H.center v) (H.radius v)

/-- The surface with the discs removed. -/
def body : Set Sbar :=
  (⋃ v, H.hole v)ᶜ

/-- The punctures, as points of the surface with the discs removed. -/
def marks : Set H.body :=
  Subtype.val ⁻¹' V

theorem norm_center (v : V) : ‖H.center v‖ = H.radius v := by
  simp [center, (H.radius_pos v).le]

theorem closedBall_center_subset (v : V) :
    closedBall (H.center v) (H.radius v) ⊆ (H.chart v).target :=
  (closedBall_subset_closedBall' (by
    rw [dist_zero_right, norm_center]; linarith [H.radius_pos v])).trans (H.closedBall_subset v)

theorem isOpen_hole (v : V) : IsOpen (H.hole v) :=
  (H.chart v).isOpen_inter_preimage isOpen_ball

theorem isClosed_body : IsClosed H.body :=
  (isOpen_iUnion H.isOpen_hole).isClosed_compl

/-- Inside the chart at `v`, the body is the outside of the disc. -/
theorem mem_body_iff {v : V} {x : Sbar} (hx : x ∈ (H.chart v).source) :
    x ∈ H.body ↔ H.radius v ≤ ‖H.chart v x - H.center v‖ := by
  simp only [body, mem_compl_iff, mem_iUnion, not_exists, hole, mem_inter_iff, mem_preimage,
    mem_ball, dist_eq_norm, not_and, not_lt]
  refine ⟨fun h => h v hx, fun h w hw => ?_⟩
  obtain rfl : w = v := not_not.1 fun hne => disjoint_left.1 (H.disjoint hne) hw hx
  exact h

/-- The punctures belong to the body. -/
theorem subset_body : V ⊆ H.body := fun x hx => by
  rw [H.mem_body_iff (H.isEndChart ⟨x, hx⟩).mem_source, (H.isEndChart ⟨x, hx⟩).map_self, zero_sub,
    norm_neg, norm_center]

variable [T2Space Sbar]

/-- A point of the body outside its interior is on the rim of one of the discs. -/
theorem exists_of_notMem_interior {x : Sbar} (hx : x ∈ H.body) (hi : x ∉ interior H.body) :
    ∃ v, x ∈ (H.chart v).source ∧ ‖H.chart v x - H.center v‖ = H.radius v := by
  have : Finite V := H.finite.to_subtype
  rw [body, interior_compl, notMem_compl_iff, closure_iUnion_of_finite, mem_iUnion] at hi
  obtain ⟨v, hv⟩ := hi
  have hcl : IsClosed ((H.chart v).symm '' closedBall (H.center v) (H.radius v)) :=
    ((isCompact_closedBall _ _).image_of_continuousOn
      ((H.chart v).continuousOn_symm.mono (H.closedBall_center_subset v))).isClosed
  obtain ⟨z, hz, rfl⟩ := closure_minimal (fun y hy =>
    show y ∈ (H.chart v).symm '' _ from
      ⟨H.chart v y, ball_subset_closedBall hy.2, (H.chart v).left_inv hy.1⟩) hcl hv
  have hzt := H.closedBall_center_subset v hz
  refine ⟨v, (H.chart v).map_target hzt, le_antisymm ?_
    ((H.mem_body_iff ((H.chart v).map_target hzt)).1 hx)⟩
  rw [(H.chart v).right_inv hzt, ← dist_eq_norm]
  exact hz

omit [T2Space Sbar] in
/-- On the rim of a disc the logarithm flattens the body. -/
theorem exists_subdomainChart_of_rim {v : V} {x : Sbar} (hx : x ∈ (H.chart v).source)
    (hr : ‖H.chart v x - H.center v‖ = H.radius v) :
    ∃ c : SubdomainChart 2 H.body, x ∈ c.toFlat.source ∧ c.toFlat x 0 = 0 := by
  set χ := H.chart v
  set b := H.center v
  set q := χ x - b with hq
  have hq0 : q ≠ 0 := norm_pos_iff.1 (hr ▸ H.radius_pos v)
  let A : ℂ ≃ₜ ℂ :=
    { toFun := fun z => (z - b) * q⁻¹
      invFun := fun z => z * q + b
      left_inv := fun z => by simp [hq0]
      right_inv := fun z => by simp [hq0]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let L : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let P : OpenPartialHomeomorph Sbar (EuclideanSpace ℝ (Fin 2)) :=
    ((χ.trans A.toOpenPartialHomeomorph).trans Complex.expOpenPartialHomeomorph.symm).trans
      L.toHomeomorph.toOpenPartialHomeomorph
  have hP : ∀ y, P y = L (Complex.log ((χ y - b) * q⁻¹)) := fun y => rfl
  have hPs : ∀ z, P.symm z = χ.symm (Complex.exp (L.symm z) * q + b) := fun z => rfl
  have hsrc : ∀ y ∈ P.source, y ∈ χ.source ∧ (χ y - b) * q⁻¹ ∈ Complex.slitPlane := fun y hy =>
    ⟨hy.1.1.1, hy.1.2⟩
  have hL : ∀ w : ℂ, L w 0 = w.re := fun w => by
    simp [L, Complex.orthonormalBasisOneI_repr_apply]
  have hval : ∀ y, P y 0 = Real.log (‖χ y - b‖ / H.radius v) := fun y => by
    rw [hP, hL, Complex.log_re, norm_mul, norm_inv, hr, div_eq_mul_inv]
  have hone : (χ x - b) * q⁻¹ ∈ Complex.slitPlane := by
    rw [← hq, mul_inv_cancel₀ hq0]
    exact Complex.one_mem_slitPlane
  have hxP : x ∈ P.source := ⟨⟨⟨hx, trivial⟩, hone⟩, trivial⟩
  have htgt : ∀ z ∈ P.target, Complex.exp (L.symm z) * q + b ∈ χ.target := fun z hz =>
    hz.2.2.2
  clear_value P L
  have hlog : ContDiffOn ℝ ∞ (fun z : ℂ => L (Complex.log ((z - b) * q⁻¹)))
      {z | (z - b) * q⁻¹ ∈ Complex.slitPlane} := by
    intro z hz
    have h : ContDiffAt ℝ ∞ Complex.log ((z - b) * q⁻¹) :=
      (Complex.contDiffAt_log hz).restrict_scalars ℝ
    have hA : ContDiff ℝ ∞ fun z : ℂ => (z - b) * q⁻¹ :=
      (contDiff_id.sub contDiff_const).mul contDiff_const
    exact (L.contDiff.contDiffAt.comp z (h.comp z hA.contDiffAt)).contDiffWithinAt
  have hexp : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) => Complex.exp (L.symm z) * q + b :=
    (((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).comp L.symm.contDiff).mul contDiff_const
      |>.add contDiff_const
  refine ⟨⟨P, ?_, ?_, fun y hy => ?_⟩, hxP, ?_⟩
  · exact (hlog.contMDiffOn.comp ((H.isEndChart v).contMDiffOn.mono fun y hy => (hsrc y hy).1)
      fun y hy => (hsrc y hy).2).congr fun y _ => hP y
  · exact ((H.isEndChart v).contMDiffOn_symm.comp hexp.contMDiff.contMDiffOn htgt).congr
      fun z _ => hPs z
  · obtain ⟨h1, h2⟩ := hsrc y hy
    rw [H.mem_body_iff h1, hval, Real.log_nonneg_iff (div_pos
      (norm_pos_iff.2 (left_ne_zero_of_mul (Complex.slitPlane_ne_zero h2))) (H.radius_pos v)),
      one_le_div (H.radius_pos v)]
  · rw [hval, hr, div_self (H.radius_pos v).ne', Real.log_one]

variable [IsManifold (𝓡 2) ∞ Sbar]

/-- The body is flattened near each of its points. -/
theorem exists_subdomainChart (x : H.body) :
    ∃ c : SubdomainChart 2 H.body, (x : Sbar) ∈ c.toFlat.source := by
  by_cases hi : (x : Sbar) ∈ interior H.body
  · exact SubdomainChart.exists_of_mem_interior hi
  · obtain ⟨v, h1, h2⟩ := H.exists_of_notMem_interior x.2 hi
    exact (H.exists_subdomainChart_of_rim h1 h2).imp fun c hc => hc.1

instance : ChartedSpace (EuclideanHalfSpace 2) H.body :=
  SubdomainChart.chartedSpace H.exists_subdomainChart

instance : IsManifold (𝓡∂ 2) ∞ H.body :=
  SubdomainChart.isManifold H.exists_subdomainChart

/-- The inclusion of the body is smooth. -/
theorem contMDiff_val : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ (Subtype.val : H.body → Sbar) :=
  SubdomainChart.contMDiff_val H.exists_subdomainChart

/-- The inclusion of the body has bijective differential. -/
theorem bijective_mfderiv_val (x : H.body) :
    Function.Bijective (mfderiv (𝓡∂ 2) (𝓡 2) (Subtype.val : H.body → Sbar) x) :=
  SubdomainChart.bijective_mfderiv_val H.exists_subdomainChart x

/-- The punctures lie on the boundary of the body. -/
theorem marks_subset_boundary : H.marks ⊆ (𝓡∂ 2).boundary H.body := fun x hx => by
  obtain ⟨c, h1, h2⟩ := H.exists_subdomainChart_of_rim (v := ⟨x, hx⟩)
    (H.isEndChart ⟨x, hx⟩).mem_source (by
      rw [(H.isEndChart ⟨x, hx⟩).map_self, zero_sub, norm_neg, norm_center])
  exact (SubdomainChart.isBoundaryPoint_iff H.exists_subdomainChart c x h1).2 h2

end Holes

end Skein.RogerYang
