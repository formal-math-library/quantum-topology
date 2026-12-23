/-
Functions with simple poles at given points of a curve glued along pairs of points.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Geometry.Manifold.Complex
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Functions with simple poles on a nodal curve

For a Riemann surface `X`, pairs `node k` of points of `X` and points `p j`, the functions that
are holomorphic off the `p j`, have at most simple poles there, take equal values at the two points
of every pair and have the value `0` at every `p j` form the space `polarFunctions node p`.  These
are the functions on the nodal curve obtained by gluing the pairs; the value at a pole carries no
information and is fixed to be `0`.

## Main results

* `StableMappingClass.Moduli.polarFunctions`: the space.
* `StableMappingClass.Moduli.polarFunctions.exists_eq_div`: in any chart at a pole such a function
  is a holomorphic function over the coordinate.
* `StableMappingClass.Moduli.norm_le_of_glued`, `StableMappingClass.Moduli.norm_le_of_linked`: the
  maximum modulus principle on a connected glued curve and on a linked piece of one.
-/

open Set Filter Topology Asymptotics
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {ι κ : Type*}
  {node : κ → X × X} {p : ι → X}

/-- The functions on the curve glued along the pairs `node` which are holomorphic off the points
`p j` and have at most simple poles there, their values at the `p j` being set to `0`. -/
def polarFunctions (node : κ → X × X) (p : ι → X) : Submodule ℂ (X → ℂ) where
  carrier := {F | MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F (range p)ᶜ ∧ (∀ j, F (p j) = 0) ∧
    (∀ j, IsBigO (𝓝[≠] (p j))
      (fun x => (chartAt ℂ (p j) x - chartAt ℂ (p j) (p j)) * F x) (fun _ => (1 : ℂ))) ∧
    ∀ k, F (node k).1 = F (node k).2}
  zero_mem' := ⟨(mdifferentiableOn_const : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun _ : X => (0 : ℂ)) _),
    fun _ => rfl,
    fun j => (isBigO_zero (E' := ℂ) (fun _ : X => (1 : ℂ)) (𝓝[≠] (p j))).congr_left
      fun x => by simp, fun _ => rfl⟩
  add_mem' {F G} hF hG := ⟨hF.1.add hG.1,
    fun j => by rw [Pi.add_apply, hF.2.1 j, hG.2.1 j, add_zero],
    fun j => ((hF.2.2.1 j).add (hG.2.2.1 j)).congr_left fun x => by simp [mul_add],
    fun k => by simp [hF.2.2.2 k, hG.2.2.2 k]⟩
  smul_mem' c F hF := ⟨hF.1.const_smul c,
    fun j => by rw [Pi.smul_apply, hF.2.1 j, smul_zero],
    fun j => ((hF.2.2.1 j).const_mul_left c).congr_left fun x => by
      simp [smul_eq_mul, mul_left_comm],
    fun k => by simp [hF.2.2.2 k]⟩

namespace polarFunctions

variable [IsManifold 𝓘(ℂ) ω X] {F : X → ℂ}

omit [IsManifold 𝓘(ℂ) ω X] in
/-- In a holomorphic chart a function of the space is holomorphic off the poles. -/
theorem differentiableOn_comp_symm (hF : F ∈ polarFunctions node p)
    {φ : OpenPartialHomeomorph X ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) {U : Set ℂ}
    (hU : U ⊆ φ.target) (hUp : ∀ w ∈ U, φ.symm w ∉ range p) :
    DifferentiableOn ℂ (F ∘ φ.symm) U :=
  (hF.1.comp
    (((contMDiffOn_symm_of_mem_maximalAtlas hφ).mdifferentiableOn (n := ω) (by simp)).mono hU)
    hUp).differentiableOn

omit [IsManifold 𝓘(ℂ) ω X] in
/-- Two holomorphic coordinates vanishing at a point are bounded by each other near it. -/
theorem isBigO_coordinate {φ ψ : OpenPartialHomeomorph X ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X)
    {x : X} (hxφ : x ∈ φ.source) (hxψ : x ∈ ψ.source) :
    IsBigO (𝓝[≠] x) (fun y => φ y - φ x) (fun y => ψ y - ψ x) := by
  have hd : DifferentiableAt ℂ (φ ∘ ψ.symm) (ψ x) := by
    refine mdifferentiableAt_iff_differentiableAt.1
      (MDifferentiableAt.comp (I' := 𝓘(ℂ)) (ψ x) ?_ ?_)
    · rw [ψ.left_inv hxψ]
      exact (contMDiffAt_of_mem_maximalAtlas hφ hxφ).mdifferentiableAt (n := ω) (by simp)
    · exact (contMDiffOn_symm_of_mem_maximalAtlas hψ).mdifferentiableOn (n := ω) (by simp) (ψ x)
        (ψ.map_source hxψ) |>.mdifferentiableAt (ψ.open_target.mem_nhds (ψ.map_source hxψ))
  refine ((hd.isBigO_sub.comp_tendsto (ψ.continuousAt hxψ).tendsto).congr' ?_ EventuallyEq.rfl
    ).mono nhdsWithin_le_nhds
  filter_upwards [ψ.open_source.mem_nhds hxψ] with y hy
  show φ (ψ.symm (ψ y)) - φ (ψ.symm (ψ x)) = φ y - φ x
  rw [ψ.left_inv hy, ψ.left_inv hxψ]

omit [IsManifold 𝓘(ℂ) ω X] in
/-- Boundedness of a function times a coordinate vanishing at a point does not depend on the
coordinate. -/
theorem isBigO_mul_of_coordinate {φ ψ : OpenPartialHomeomorph X ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X)
    {x : X} (hxφ : x ∈ φ.source) (hxψ : x ∈ ψ.source) {F : X → ℂ}
    (h : IsBigO (𝓝[≠] x) (fun y => (ψ y - ψ x) * F y) (fun _ => (1 : ℂ))) :
    IsBigO (𝓝[≠] x) (fun y => (φ y - φ x) * F y) (fun _ => (1 : ℂ)) :=
  ((isBigO_coordinate hφ hψ hxφ hxψ).mul (isBigO_refl F _)).trans h

/-- Near a pole a function of the space times any coordinate vanishing there is bounded. -/
theorem isBigO_mul_comp_symm (hF : F ∈ polarFunctions node p) {φ : OpenPartialHomeomorph X ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) {j : ι} (hj : p j ∈ φ.source) :
    IsBigO (𝓝[≠] φ (p j)) (fun w => (w - φ (p j)) * F (φ.symm w)) (fun _ => (1 : ℂ)) := by
  have hlim : Tendsto φ.symm (𝓝[≠] φ (p j)) (𝓝[≠] p j) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := φ.continuousAt_symm (φ.map_source hj)
      rw [ContinuousAt, φ.left_inv hj] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (φ.open_target.mem_nhds (φ.map_source hj))] with w hw hwt hwx
      exact hw (by rw [← φ.right_inv hwt, show φ.symm w = p j from hwx]; rfl)
  refine ((isBigO_mul_of_coordinate hφ (IsManifold.chart_mem_maximalAtlas _) hj
    (mem_chart_source ℂ _) (hF.2.2.1 j)).comp_tendsto hlim).congr' ?_ EventuallyEq.rfl
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (φ.open_target.mem_nhds (φ.map_source hj))] with w hw
  show (φ (φ.symm w) - φ (p j)) * F (φ.symm w) = (w - φ (p j)) * F (φ.symm w)
  rw [φ.right_inv hw]

/-- **A simple pole.**  On an open set of a chart which contains the image of one pole and no
other, a function of the space is a holomorphic function divided by the coordinate. -/
theorem exists_eq_div (hF : F ∈ polarFunctions node p) {φ : OpenPartialHomeomorph X ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) {j : ι} (hj : p j ∈ φ.source) {U : Set ℂ}
    (hUo : IsOpen U) (hUc : φ (p j) ∈ U) (hU : U ⊆ φ.target)
    (hUp : ∀ w ∈ U, w ≠ φ (p j) → φ.symm w ∉ range p) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H U ∧
      ∀ w ∈ U, w ≠ φ (p j) → F (φ.symm w) = H w / (w - φ (p j)) := by
  set c := φ (p j) with hc
  let H₀ : ℂ → ℂ := fun w => (w - c) * F (φ.symm w)
  have hd : DifferentiableOn ℂ H₀ (U \ {c}) :=
    ((differentiableOn_id.sub (differentiableOn_const c)).mul
      (differentiableOn_comp_symm hF hφ (sdiff_subset.trans hU) fun w hw => hUp w hw.1 hw.2))
  have hb : IsBoundedUnder (· ≤ ·) (𝓝[≠] c) fun w => ‖H₀ w - H₀ c‖ := by
    obtain ⟨C, hC⟩ := (isBigO_iff.1 (isBigO_mul_comp_symm hF hφ hj))
    refine ⟨C + ‖H₀ c‖, eventually_map.2 (hC.mono fun w hw => ?_)⟩
    exact (norm_sub_le _ _).trans (add_le_add_left (by simpa [H₀] using hw) _)
  refine ⟨Function.update H₀ c (limUnder (𝓝[≠] c) H₀),
    Complex.differentiableOn_update_limUnder_of_isLittleO (hUo.mem_nhds hUc) hd
      hb.isLittleO_sub_self_inv, fun w _ hw => ?_⟩
  rw [Function.update_of_ne hw, eq_div_iff (sub_ne_zero.2 hw), mul_comm]

end polarFunctions

/-- Where a bound on the frontier fails, the points of largest modulus form a set, nonempty, closed
and open, inside the interior, which contains the partner of each of its glued points. -/
private theorem exists_maximal_set [CompactSpace X] [IsManifold 𝓘(ℂ) ω X] {S : Set X}
    (hS : IsClosed S) (hnode : ∀ k, (node k).1 ∈ S ↔ (node k).2 ∈ S) {F : X → ℂ}
    (hd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F (interior S)) (hc : ContinuousOn F S)
    (heq : ∀ k, (node k).1 ∈ S → F (node k).1 = F (node k).2) {C : ℝ}
    (hC : ∀ x ∈ frontier S, ‖F x‖ ≤ C) {x₀ : X} (hx₀ : x₀ ∈ S) (hlt : C < ‖F x₀‖) :
    ∃ A : Set X, A.Nonempty ∧ A ⊆ interior S ∧ IsClosed A ∧ IsOpen A ∧
      ∀ k, (node k).1 ∈ A ↔ (node k).2 ∈ A := by
  obtain ⟨a, ha, hmax⟩ := hS.isCompact.exists_isMaxOn ⟨x₀, hx₀⟩ hc.norm
  let A : Set X := S ∩ (fun x => ‖F x‖) ⁻¹' {‖F a‖}
  have hAint : A ⊆ interior S := fun x hx => by
    by_contra h
    exact (hC x ⟨subset_closure hx.1, h⟩).not_gt
      (lt_of_lt_of_le hlt ((hmax hx₀).trans_eq hx.2.symm))
  refine ⟨A, ⟨a, ha, rfl⟩, hAint, hc.norm.preimage_isClosed_of_isClosed hS isClosed_singleton,
    isOpen_iff_mem_nhds.2 fun x hx => ?_, fun k => ?_⟩
  · have hi : ∀ᶠ y in 𝓝 x, y ∈ interior S := isOpen_interior.mem_nhds (hAint hx)
    have h := Complex.norm_eventually_eq_of_mdifferentiableAt_of_isLocalMax (I := 𝓘(ℂ))
      ((eventually_eventually_nhds.2 hi).mono fun y hy =>
        (hd y hy.self_of_nhds).mdifferentiableAt hy)
      (hi.mono fun y hy => (hmax (interior_subset hy)).trans_eq hx.2.symm)
    filter_upwards [hi, h] with y hy hy'
    exact ⟨interior_subset hy, hy'.trans hx.2⟩
  · exact ⟨fun h => ⟨(hnode k).1 h.1, (congrArg norm (heq k h.1)).symm.trans h.2⟩,
      fun h => ⟨(hnode k).2 h.1, (congrArg norm (heq k ((hnode k).2 h.1))).trans h.2⟩⟩

/-- **The maximum modulus principle on a glued curve.**  Let the glued curve be connected, `S` a
closed proper subset containing all glued points, and `F` holomorphic on the interior, continuous
on `S`, with equal values at glued points.  Then a bound on `F` at the frontier holds on `S`. -/
theorem norm_le_of_glued [CompactSpace X] [IsManifold 𝓘(ℂ) ω X]
    (hconn : ConnectedSpace (Quot fun x y => ∃ k, node k = (x, y))) {S : Set X}
    (hS : IsClosed S) (hne : S ≠ univ) (hnode : ∀ k, (node k).1 ∈ S ∧ (node k).2 ∈ S) {F : X → ℂ}
    (hd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F (interior S)) (hc : ContinuousOn F S)
    (heq : ∀ k, F (node k).1 = F (node k).2) {C : ℝ} (hC : ∀ x ∈ frontier S, ‖F x‖ ≤ C) :
    ∀ x ∈ S, ‖F x‖ ≤ C := by
  refine fun x₀ hx₀ => not_lt.1 fun hlt => ?_
  obtain ⟨A, ⟨a, ha⟩, hAS, hAc, hAo, hsat⟩ := exists_maximal_set hS
    (fun k => iff_of_true (hnode k).1 (hnode k).2) hd hc (fun k _ => heq k) hC hx₀ hlt
  let T : Set (Quot fun x y => ∃ k, node k = (x, y)) := Quot.lift (fun x => x ∈ A) <| by
    rintro x y ⟨k, hk⟩
    have := hsat k
    rw [hk] at this
    exact propext this
  have hT : IsClopen T := ⟨isOpen_compl_iff.1 hAc.isOpen_compl, hAo⟩
  rcases isClopen_iff.1 hT with h | h
  · exact (h.subset (show Quot.mk _ a ∈ T from ha)).elim
  · exact hne (eq_univ_of_forall fun x =>
      interior_subset (hAS (h.symm.subset (mem_univ (Quot.mk _ x)))))

/-- **The maximum modulus principle on a linked piece.**  Let `S` be closed with nonempty
frontier, contain with each glued point its partner, and not fall into two closed parts with this
property.  Then a bound on `F` at the frontier holds on `S`. -/
theorem norm_le_of_linked [CompactSpace X] [IsManifold 𝓘(ℂ) ω X] {S : Set X} (hS : IsClosed S)
    (hne : (frontier S).Nonempty) (hnode : ∀ k, (node k).1 ∈ S ↔ (node k).2 ∈ S)
    (hlink : ∀ A ⊆ S, IsClosed A → IsClosed (S \ A) →
      (∀ k, (node k).1 ∈ A ↔ (node k).2 ∈ A) → A = ∅ ∨ A = S) {F : X → ℂ}
    (hd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F (interior S)) (hc : ContinuousOn F S)
    (heq : ∀ k, (node k).1 ∈ S → F (node k).1 = F (node k).2) {C : ℝ}
    (hC : ∀ x ∈ frontier S, ‖F x‖ ≤ C) : ∀ x ∈ S, ‖F x‖ ≤ C := by
  refine fun x₀ hx₀ => not_lt.1 fun hlt => ?_
  obtain ⟨A, hA, hAS, hAc, hAo, hsat⟩ := exists_maximal_set hS hnode hd hc heq hC hx₀ hlt
  rcases hlink A (hAS.trans interior_subset) hAc (hS.inter hAo.isClosed_compl) hsat with h | h
  · exact hA.ne_empty h
  · obtain ⟨y, hy⟩ := hne
    exact hy.2 (hAS (h.symm.subset (hS.frontier_subset hy)))

end StableMappingClass.Moduli
