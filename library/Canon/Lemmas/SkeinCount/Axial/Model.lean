/-
Lagrangian threefolds in ℂ³ which are products with a line, with two flaps.
-/
import Canon.Lemmas.SkeinCount.Axial.Edge
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Products with a line

A Lagrangian threefold in `ℂ³` may be the part `y₃ = 0` of a closed set `Z` which does not change
when the third coordinate does. The set `Z` is then the union of two flaps over the threefold.

## Main definitions

* `SkeinsOnBranes.Axial.IsAxial`: such a threefold with a parametrisation by an open set.
* `SkeinsOnBranes.Axial.chainMap`: the flaps.
-/

noncomputable section

open Set Module Topology
open scoped Manifold ContDiff

namespace SkeinsOnBranes.Axial

open Flat (form form_apply mulI mulI_apply symplectic)

/-- The map `f`, with the inverse `g`, parametrises by the open set `D` the part `y₃ = 0` of the
closed set `Z`, which is Lagrangian. The set `Z` does not change when the third coordinate does. -/
structure IsAxial (D : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) (Z : Set (Fin 3 → ℂ))
    (f : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ) (g : (Fin 3 → ℂ) → EuclideanSpace ℝ (Fin 3)) :
    Prop where
  isClosed : IsClosed Z
  add_mem : ∀ z ∈ Z, ∀ c : ℂ, z + Pi.single 2 c ∈ Z
  contDiffAt : ∀ x ∈ D, ContDiffAt ℝ ∞ f x
  contDiff_inverse : ContDiff ℝ ∞ g
  inverse_add : ∀ z (t : ℝ), g (z + Pi.single 2 (t * Complex.I)) = g z
  apply_mem : ∀ x ∈ D, f x ∈ Z
  im_apply : ∀ x ∈ D, (f x 2).im = 0
  inverse_mem : ∀ z ∈ Z, g z ∈ D
  inverse_apply : ∀ x ∈ D, g (f x) = x
  apply_inverse : ∀ z ∈ Z, (z 2).im = 0 → f (g z) = z
  form_eq_zero : ∀ x ∈ D, ∀ v w, form ![fderiv ℝ f x v, fderiv ℝ f x w] = 0

variable {D : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))} {Z : Set (Fin 3 → ℂ)}
  {f : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ} {g : (Fin 3 → ℂ) → EuclideanSpace ℝ (Fin 3)}

/-- One flap. -/
def flap (f : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ) (e : ℝ) (v : EuclideanSpace ℝ (Fin 4)) :
    Fin 3 → ℂ :=
  f (base v) + Pi.single 2 (((e * v 0 : ℝ) : ℂ) * Complex.I)

/-- The two flaps. -/
def chainMap (f : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ) : Chain D → Fin 3 → ℂ :=
  Sum.elim (fun v => flap f 1 v.1.val) fun v => flap f (-1) v.1.val

/-- The vector field which the parametrisation carries to the third coordinate field. -/
def field (f : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ) (g : (Fin 3 → ℂ) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  fderiv ℝ g (f x) (Pi.single 2 1)

/-- A point of the half-space with a given height and projection. -/
theorem exists_base_eq (h : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ∃ v : EuclideanSpace ℝ (Fin 4), v 0 = h ∧ base v = x := by
  refine ⟨Flat.edgeLinear x + EuclideanSpace.single 0 h, ?_, ?_⟩
  · rw [PiLp.add_apply, Flat.edgeLinear_apply]
    simp
  · rw [map_add, base_edgeLinear, add_eq_left]
    ext k
    fin_cases k <;> simp [base]

theorem chainMap_boundaryParam (f : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ) (m : D ⊕ D) :
    chainMap f (boundaryParam m) = f (Sum.elim id id m : D) := by
  have h (e : ℝ) (x : D) : flap f e (edge x).1.val = f x := by
    rw [flap, edge, Flat.edge_val, base_edgeLinear, Flat.edgeLinear_apply]
    simp
  rcases m with x | x
  exacts [h 1 x, h (-1) x]

namespace IsAxial

variable (h : IsAxial D Z f g)

include h

/-! ### The threefold -/

theorem contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) ∞ fun x : D => f x :=
  fun x => (h.contDiffAt x x.2).contMDiffAt.comp x (contMDiff_subtype_val x)

theorem mfderiv_apply (x : D) (v : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (fun x : D => f x) x v = fderiv ℝ f x v := by
  have h1 := (((h.contDiffAt x x.2).differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt).comp x
    ((contMDiff_subtype_val (I := 𝓡 3) (n := ∞)).mdifferentiable (by simp) x).hasMFDerivAt
  have h2 := DFunLike.congr_fun h1.mfderiv v
  rw [Manifold.mfderiv_opens_subtype_val] at h2
  exact h2

theorem fderiv_inverse {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ D) (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ g (f x) (fderiv ℝ f x v) = v := by
  have h1 := ((h.contDiff_inverse.differentiable (by simp)) (f x)).hasFDerivAt.comp x
    ((h.contDiffAt x hx).differentiableAt (by simp)).hasFDerivAt
  have h2 : g ∘ f =ᶠ[𝓝 x] id := Filter.eventuallyEq_of_mem (D.2.mem_nhds hx) h.inverse_apply
  exact DFunLike.congr_fun ((h2.hasFDerivAt_iff.1 h1).unique (hasFDerivAt_id x)) v

theorem fderiv_injective {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ D) :
    Function.Injective (fderiv ℝ f x) :=
  Function.LeftInverse.injective (g := fderiv ℝ g (f x)) (h.fderiv_inverse hx)

/-- The parametrisation carries the field to the third coordinate field. -/
theorem fderiv_field {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ D) :
    fderiv ℝ f x (field f g x) = Pi.single 2 1 := by
  have h0 : HasDerivAt (fun t : ℝ => f x + t • (Pi.single 2 1 : Fin 3 → ℂ)) (Pi.single 2 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single 2 1 : Fin 3 → ℂ)).const_add (f x)
  have h1 : HasFDerivAt g (fderiv ℝ g (f x)) (f x) :=
    ((h.contDiff_inverse.differentiable (by simp)) (f x)).hasFDerivAt
  have h2 := h1.comp_hasDerivAt_of_eq (0 : ℝ) h0 (by simp)
  have h3 : HasFDerivAt f (fderiv ℝ f x) x :=
    ((h.contDiffAt x hx).differentiableAt (by simp)).hasFDerivAt
  have h4 := h3.comp_hasDerivAt_of_eq (0 : ℝ) h2 (by simp [h.inverse_apply x hx])
  refine (h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).unique h0
  have hs : t • (Pi.single 2 1 : Fin 3 → ℂ) = Pi.single 2 (t : ℂ) := by
    rw [← Pi.single_smul]
    simp
  refine (h.apply_inverse _ (hs ▸ h.add_mem _ (h.apply_mem x hx) _) ?_).symm
  simp [h.im_apply x hx]

theorem field_ne_zero {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ D) : field f g x ≠ 0 := by
  intro h0
  have h1 := congrFun (h.fderiv_field hx) 2
  rw [h0, map_zero] at h1
  simp at h1

theorem contDiffAt_field {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ D) :
    ContDiffAt ℝ ∞ (field f g) x :=
  ((h.contDiff_inverse.fderiv_right (m := ∞) (by simp)).contDiffAt.comp x
    (h.contDiffAt x hx)).clm_apply contDiffAt_const

theorem range_eq : (range fun x : D => f x) = {z ∈ Z | (z 2).im = 0} := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨h.apply_mem x x.2, h.im_apply x x.2⟩
  · rintro ⟨hz, hz'⟩
    exact ⟨⟨g z, h.inverse_mem z hz⟩, h.apply_inverse z hz hz'⟩

theorem isClosedEmbedding : IsClosedEmbedding fun x : D => f x := by
  refine ⟨IsEmbedding.of_comp h.contMDiff.continuous h.contDiff_inverse.continuous ?_, ?_⟩
  · rw [show g ∘ (fun x : D => f x) = Subtype.val from funext fun x => h.inverse_apply x x.2]
    exact IsEmbedding.subtypeVal
  · rw [h.range_eq]
    exact h.isClosed.inter (isClosed_eq (Complex.continuous_im.comp (continuous_apply 2))
      continuous_const)

theorem isLagrangian : symplectic.IsLagrangianEmbedding (𝓡 3) fun x : D => f x := by
  refine ⟨⟨h.isClosedEmbedding.isEmbedding, h.contMDiff, fun x v w hvw => ?_⟩, ?_, fun x v w => ?_⟩
  · exact h.fderiv_injective x.2
      ((h.mfderiv_apply x v).symm.trans (hvw.trans (h.mfderiv_apply x w)))
  · rw [finrank_real_of_complex, Module.finrank_fin_fun, finrank_euclideanSpace_fin]
  · exact (congrArg₂ (fun a b : Fin 3 → ℂ => form ![a, b]) (h.mfderiv_apply x v)
      (h.mfderiv_apply x w)).trans (h.form_eq_zero x x.2 v w)

/-! ### The flaps -/

theorem contDiffAt_flap (e : ℝ) {v : EuclideanSpace ℝ (Fin 4)} (hv : base v ∈ D) :
    ContDiffAt ℝ ∞ (flap f e) v := by
  refine ((h.contDiffAt _ hv).comp v base.contDiff.contDiffAt).add ?_
  exact (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℂ) 2).contDiff.contDiffAt.comp v
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp v (contDiffAt_const.mul
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffAt)).mul contDiffAt_const)

/-- The derivative of a flap. -/
theorem fderiv_flap (e : ℝ) {v : EuclideanSpace ℝ (Fin 4)} (hv : base v ∈ D)
    (ν : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ (flap f e) v ν =
      fderiv ℝ f (base v) (base ν) + Pi.single 2 (((e * ν 0 : ℝ) : ℂ) * Complex.I) := by
  have h1 := ((h.contDiffAt _ hv).differentiableAt (by simp)).hasFDerivAt.comp v base.hasFDerivAt
  have h2 := (((Complex.ofRealCLM.comp (e • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4))).smulRight
    Complex.I)).hasFDerivAt (x := v)
  have h3 := (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℂ) 2).hasFDerivAt.comp v h2
  have h4 : HasFDerivAt (flap f e) _ v := h1.add h3
  rw [h4.fderiv]
  simp

theorem inverse_flap (e : ℝ) {v : EuclideanSpace ℝ (Fin 4)} (hv : base v ∈ D) :
    g (flap f e v) = base v := by
  rw [flap, h.inverse_add, h.inverse_apply _ hv]

theorem im_flap (e : ℝ) {v : EuclideanSpace ℝ (Fin 4)} (hv : base v ∈ D) :
    (flap f e v 2).im = e * v 0 := by
  simp [flap, h.im_apply _ hv]

theorem range_flap {e : ℝ} (he : e * e = 1) :
    (range fun v : halfDomain D => flap f e v.1.val) = {z ∈ Z | 0 ≤ e * (z 2).im} := by
  ext z
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨h.add_mem _ (h.apply_mem _ v.2) _, ?_⟩
    rw [h.im_flap e v.2, ← mul_assoc, he, one_mul]
    exact v.1.2
  · rintro ⟨hz, hz'⟩
    obtain ⟨v, hv, hb⟩ := exists_base_eq (e * (z 2).im) (g z)
    refine ⟨⟨⟨v, hv ▸ hz'⟩, show base v ∈ D from hb ▸ h.inverse_mem z hz⟩, ?_⟩
    show f (base v) + Pi.single 2 (((e * v 0 : ℝ) : ℂ) * Complex.I) = z
    have h1 := h.apply_inverse (z + Pi.single 2 (((-(z 2).im : ℝ) : ℂ) * Complex.I))
      (h.add_mem z hz _) (by simp)
    rw [h.inverse_add] at h1
    rw [hb, h1, hv, ← mul_assoc e, he, one_mul, add_assoc, ← Pi.single_add, ← add_mul]
    simp

theorem isClosedEmbedding_flap {e : ℝ} (he : e * e = 1) :
    IsClosedEmbedding fun v : halfDomain D => flap f e v.1.val := by
  have hval : IsEmbedding fun v : halfDomain D => v.1.val :=
    (IsEmbedding.subtypeVal (p := fun v : EuclideanSpace ℝ (Fin 4) => 0 ≤ v 0)).comp
      IsEmbedding.subtypeVal
  refine ⟨?_, ?_⟩
  · refine IsEmbedding.of_comp (continuous_iff_continuousAt.2 fun v =>
      ContinuousAt.comp (f := fun v : halfDomain D => v.1.val)
        (h.contDiffAt_flap e v.2).continuousAt hval.continuous.continuousAt)
      (g := fun z => (e * (z 2).im, g z)) ((continuous_const.mul (Complex.continuous_im.comp
        (continuous_apply 2))).prodMk h.contDiff_inverse.continuous) ?_
    have h1 : ((fun z => (e * (z 2).im, g z)) ∘ fun v : halfDomain D => flap f e v.1.val) =
        (fun v : EuclideanSpace ℝ (Fin 4) => (v 0, base v)) ∘ fun v : halfDomain D => v.1.val := by
      funext v
      simp only [Function.comp_apply, h.im_flap e v.2, h.inverse_flap e v.2, ← mul_assoc, he,
        one_mul]
    rw [h1]
    refine IsEmbedding.comp ?_ hval
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).prod
      base).toLinearMap.isClosedEmbedding_of_injective
      (LinearMap.ker_eq_bot.2 fun v w hvw =>
        ext_base (congrArg Prod.fst hvw) (congrArg Prod.snd hvw)) |>.isEmbedding
  · rw [h.range_flap he]
    exact h.isClosed.inter (isClosed_le continuous_const (continuous_const.mul
      (Complex.continuous_im.comp (continuous_apply 2))))

theorem contMDiff_flap (e : ℝ) :
    ContMDiff (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) ∞ fun v : halfDomain D => flap f e v.1.val := fun v =>
  (h.contDiffAt_flap e v.2).contMDiffAt.comp v
    (((𝓡∂ 4).contMDiff.comp (contMDiff_subtype_val (U := halfDomain D))) v)

theorem contMDiff_chainMap : ContMDiff (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) ∞ (chainMap (D := D) f) :=
  (h.contMDiff_flap 1).sumElim (h.contMDiff_flap (-1))

theorem isProperMap_chainMap : IsProperMap (chainMap (D := D) f) := by
  have h1 := (h.isClosedEmbedding_flap (one_mul 1)).isProperMap
  have h2 := (h.isClosedEmbedding_flap (e := -1) (by norm_num)).isProperMap
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2
    ⟨h.contMDiff_chainMap.continuous, h1.isClosedMap.sumElim h2.isClosedMap, fun y => ?_⟩
  have e : chainMap (D := D) f ⁻¹' {y} =
      Sum.inl '' ((fun v : halfDomain D => flap f 1 v.1.val) ⁻¹' {y}) ∪
        Sum.inr '' ((fun v : halfDomain D => flap f (-1) v.1.val) ⁻¹' {y}) := by
    ext w
    rcases w with v | v <;> simp [chainMap]
  rw [e]
  exact ((h1.isCompact_preimage isCompact_singleton).image continuous_inl).union
    ((h2.isCompact_preimage isCompact_singleton).image continuous_inr)

/-- The flaps meet the threefold in their edges alone. -/
theorem chainMap_notMem {w : Chain D} (hw : w ∉ range boundaryParam) :
    chainMap f w ∉ range fun x : D => f x := by
  rw [h.range_eq]
  rintro ⟨-, h0⟩
  have key (e : ℝ) (he : e ≠ 0) (v : halfDomain D) (h0 : (flap f e v.1.val 2).im = 0) :
      v ∈ range edge := by
    rw [range_edge]
    rw [h.im_flap e v.2] at h0
    exact (isBoundaryPoint_iff v).2 ((mul_eq_zero.1 h0).resolve_left he)
  rcases w with v | v
  · obtain ⟨x, rfl⟩ := key 1 one_ne_zero v h0
    exact hw ⟨Sum.inl x, rfl⟩
  · obtain ⟨x, rfl⟩ := key (-1) (by norm_num) v h0
    exact hw ⟨Sum.inr x, rfl⟩

theorem mfderiv_flap (e : ℝ) (v : halfDomain D) (ν : EuclideanSpace ℝ (Fin 4)) :
    mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) (fun u : halfDomain D => flap f e u.1.val) v ν =
      fderiv ℝ f (base v.1.val) (base ν) + Pi.single 2 (((e * ν 0 : ℝ) : ℂ) * Complex.I) := by
  refine Eq.trans ?_ (h.fderiv_flap e v.2 ν)
  have h1 := (((h.contDiffAt_flap e v.2).differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt.comp
    v.1 ((𝓡∂ 4).hasMFDerivAt (x := v.1))).comp v
    ((contMDiff_subtype_val (I := 𝓡∂ 4) (n := ∞) (U := halfDomain D)).mdifferentiable
      (by simp) v).hasMFDerivAt
  have h2 := DFunLike.congr_fun h1.mfderiv ν
  rw [Manifold.mfderiv_opens_subtype_val] at h2
  exact h2

/-- The derivative of the chain at a point of a flap. -/
theorem exists_mfderiv_chainMap (w : Chain D) :
    ∃ (e : ℝ) (x : EuclideanSpace ℝ (Fin 3)), e ≠ 0 ∧ x ∈ D ∧
    ∀ ν : EuclideanSpace ℝ (Fin 4), mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) (chainMap f) w ν =
      fderiv ℝ f x (base ν) + Pi.single 2 (((e * ν 0 : ℝ) : ℂ) * Complex.I) := by
  rcases w with v | v
  · refine ⟨1, _, one_ne_zero, v.2, fun ν => ?_⟩
    have h1 := mfderiv_comp v (h.contMDiff_chainMap.mdifferentiable (by simp) (Sum.inl v))
      (ContMDiff.inl.mdifferentiable (n := ∞) (by simp) v)
    rw [mfderiv_sumInl (q := v) (p := Sum.inl v)] at h1
    exact (DFunLike.congr_fun h1 ν).symm.trans (h.mfderiv_flap 1 v ν)
  · refine ⟨-1, _, by norm_num, v.2, fun ν => ?_⟩
    have h1 := mfderiv_comp v (h.contMDiff_chainMap.mdifferentiable (by simp) (Sum.inr v))
      (ContMDiff.inr.mdifferentiable (n := ∞) (by simp) v)
    rw [mfderiv_sumInr (q' := v)] at h1
    exact (DFunLike.congr_fun h1 ν).symm.trans (h.mfderiv_flap (-1) v ν)

/-- The chain is immersed. -/
theorem injective_mfderiv_chainMap (w : Chain D) :
    Function.Injective (mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) (chainMap f) w) := by
  obtain ⟨e, x, he, hx, hd⟩ := h.exists_mfderiv_chainMap w
  have him (v : EuclideanSpace ℝ (Fin 3)) : (fderiv ℝ f x v 2).im = 0 := by
    have h1 := Complex.imCLM.hasFDerivAt.comp x ((hasFDerivAt_pi'.1
      ((h.contDiffAt x hx).differentiableAt (by simp)).hasFDerivAt) 2)
    have h2 : (fun y => (f y 2).im) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (D.2.mem_nhds hx) h.im_apply
    exact DFunLike.congr_fun ((h2.hasFDerivAt_iff.1 h1).unique (hasFDerivAt_const _ _)) v
  intro (v : EuclideanSpace ℝ (Fin 4)) (u : EuclideanSpace ℝ (Fin 4)) hvu
  have h1 : (fderiv ℝ f x (base v) : Fin 3 → ℂ) + Pi.single 2 (((e * v 0 : ℝ) : ℂ) * Complex.I) =
      fderiv ℝ f x (base u) + Pi.single 2 (((e * u 0 : ℝ) : ℂ) * Complex.I) :=
    (hd v).symm.trans (hvu.trans (hd u))
  have h2 := congrArg Complex.im (congrFun h1 2)
  simp [him, he] at h2
  rw [h2, add_left_inj] at h1
  exact ext_base h2 (h.fderiv_injective hx h1)

theorem chainMap_mem (w : Chain D) : chainMap f w ∈ Z := by
  rcases w with v | v <;> exact h.add_mem _ (h.apply_mem _ v.2) _

/-- The chain covers every point of the closed set off the threefold once. -/
theorem existsUnique_chainMap {z : Fin 3 → ℂ} (hz : z ∈ Z) (h2 : (z 2).im ≠ 0) :
    ∃! w : Chain D, chainMap f w = z := by
  have key {e : ℝ} (he : e * e = 1) :
      (∃ v : halfDomain D, flap f e v.1.val = z) ↔ 0 ≤ e * (z 2).im :=
    (Set.ext_iff.1 (h.range_flap he) z).trans (and_iff_right hz)
  have h1 := key (one_mul 1)
  have h1' := key (e := -1) (by norm_num)
  have hinj := (h.isClosedEmbedding_flap (one_mul 1)).injective
  have hinj' := (h.isClosedEmbedding_flap (e := -1) (by norm_num)).injective
  rcases lt_or_gt_of_ne h2 with hlt | hgt
  · obtain ⟨v, hv⟩ := h1'.2 (by linarith)
    refine ⟨Sum.inr v, hv, ?_⟩
    rintro (u | u) hu
    · exact absurd (h1.1 ⟨u, hu⟩) (by linarith)
    · exact congrArg Sum.inr (hinj' (hu.trans hv.symm))
  · obtain ⟨v, hv⟩ := h1.2 (by linarith)
    refine ⟨Sum.inl v, hv, ?_⟩
    rintro (u | u) hu
    · exact congrArg Sum.inl (hinj (hu.trans hv.symm))
    · exact absurd (h1'.1 ⟨u, hu⟩) (by linarith)

end IsAxial

end SkeinsOnBranes.Axial
