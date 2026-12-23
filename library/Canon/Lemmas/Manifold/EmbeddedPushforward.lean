/-
Functions and vector fields pushed forward along an open embedding and extended by zero.
-/
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Pushing forward along an open embedding

Along an injective local diffeomorphism `e : P → W` a function or a vector field on `P` that
vanishes outside a compact set, or a set with closed image, gives one on `W`, extended by zero.
It is smooth.

## Main definitions

* `Manifold.pushFieldZero e V`: the field `V` pushed forward by `e`, zero outside its range.

## Main results

* `Manifold.contMDiff_extend_zero`: the extension of a function is smooth.
* `Manifold.contMDiff_pushFieldZero`: the extension of a field is smooth.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {P : Type*} [TopologicalSpace P] [ChartedSpace G P]
  {e : P → W}

/-- Near the image of a point, a map defined on the range of an injective local diffeomorphism
through its preimages is that map composed with the local inverse. -/
theorem extend_eventuallyEq_comp_localInverse {Z : Type*} (he : Injective e) (f : P → Z)
    (g : W → Z) {p : P} (hp : IsLocalDiffeomorphAt J I ∞ e p) :
    extend e f g =ᶠ[𝓝 (e p)] f ∘ hp.localInverse := by
  filter_upwards [hp.localInverse.open_source.mem_nhds hp.localInverse_mem_source] with w hw
  conv_lhs => rw [← hp.localInverse_right_inv hw]
  rw [he.extend_apply]
  rfl

/-- A smooth function that vanishes outside a set with closed image, extended by zero along an
injective local diffeomorphism, is smooth. -/
theorem contMDiff_extend_zero_of_isClosed_image {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (hd : IsLocalDiffeomorph J I ∞ e) (he : Injective e) {f : P → Z}
    (hf : ContMDiff J 𝓘(ℝ, Z) ∞ f) {K : Set P} (hK : IsClosed (e '' K))
    (h0 : ∀ p ∉ K, f p = 0) :
    ContMDiff I 𝓘(ℝ, Z) ∞ (extend e f 0) := by
  intro w
  by_cases hw : w ∈ range e
  · obtain ⟨p, rfl⟩ := hw
    exact (hf.contMDiffAt.comp (e p) (hd p).localInverse_contMDiffAt).congr_of_eventuallyEq
      (extend_eventuallyEq_comp_localInverse he f 0 (hd p))
  · refine (contMDiffAt_const (c := (0 : Z))).congr_of_eventuallyEq ?_
    filter_upwards [hK.isOpen_compl.mem_nhds
      fun ⟨q, _, hq⟩ => hw ⟨q, hq⟩] with w' hw'
    by_cases h : w' ∈ range e
    · obtain ⟨q, rfl⟩ := h
      rw [he.extend_apply]
      exact h0 q fun hq => hw' ⟨q, hq, rfl⟩
    · rw [extend_apply' _ _ _ h]
      rfl

/-- A smooth function that vanishes outside a compact set, extended by zero along an injective
local diffeomorphism, is smooth. -/
theorem contMDiff_extend_zero [T2Space W] {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (hd : IsLocalDiffeomorph J I ∞ e) (he : Injective e) {f : P → Z}
    (hf : ContMDiff J 𝓘(ℝ, Z) ∞ f) {K : Set P} (hK : IsCompact K) (h0 : ∀ p ∉ K, f p = 0) :
    ContMDiff I 𝓘(ℝ, Z) ∞ (extend e f 0) :=
  contMDiff_extend_zero_of_isClosed_image hd he hf
    (hK.image hd.contMDiff.continuous).isClosed h0

variable [IsManifold I ∞ W]

open Classical in
/-- The field `V` pushed forward by `e`, zero outside the range of `e`. -/
def pushFieldZero (e : P → W) (V : ∀ p : P, TangentSpace J p) (w : W) : TangentSpace I w :=
  extend e (fun p => (mfderiv J I e p (V p) : E)) 0 w

omit [IsManifold I ∞ W] in
/-- On the range the field is the image of `V`. -/
theorem pushFieldZero_apply (he : Injective e) (V : ∀ p : P, TangentSpace J p) (p : P) :
    pushFieldZero (I := I) e V (e p) = mfderiv J I e p (V p) :=
  he.extend_apply _ _ _

omit [IsManifold I ∞ W] in
/-- Outside the range the field is zero. -/
theorem pushFieldZero_of_notMem_range (V : ∀ p : P, TangentSpace J p) {w : W} (hw : w ∉ range e) :
    pushFieldZero (I := I) e V w = 0 :=
  extend_apply' _ _ _ hw

/-- A smooth field that vanishes outside a set with closed image, pushed forward along an
injective local diffeomorphism and extended by zero, is smooth. -/
theorem contMDiff_pushFieldZero_of_isClosed_image [IsManifold J ∞ P]
    (hd : IsLocalDiffeomorph J I ∞ e) (he : Injective e) {V : ∀ p : P, TangentSpace J p}
    (hV : ContMDiff J J.tangent ∞ fun p => (⟨p, V p⟩ : TangentBundle J P))
    {K : Set P} (hK : IsClosed (e '' K)) (h0 : ∀ p ∉ K, V p = 0) :
    ContMDiff I I.tangent ∞ fun w => (⟨w, pushFieldZero e V w⟩ : TangentBundle I W) := by
  intro w
  by_cases hw : w ∈ range e
  · obtain ⟨p, rfl⟩ := hw
    have h : ContMDiff J I.tangent ∞
        ((tangentMap J I e) ∘ fun p => (⟨p, V p⟩ : TangentBundle J P)) :=
      (hd.contMDiff.contMDiff_tangentMap (m := ∞) le_rfl).comp hV
    refine (h.contMDiffAt.comp (e p) (hd p).localInverse_contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [(hd p).localInverse.open_source.mem_nhds
      (hd p).localInverse_mem_source] with w' hw'
    conv_lhs => rw [← (hd p).localInverse_right_inv hw']
    show (⟨e _, pushFieldZero e V (e _)⟩ : TangentBundle I W) = _
    rw [pushFieldZero_apply he]
    rfl
  · refine ((Bundle.contMDiff_zeroSection ℝ (TangentSpace I)) w).congr_of_eventuallyEq ?_
    filter_upwards [hK.isOpen_compl.mem_nhds
      fun ⟨q, _, hq⟩ => hw ⟨q, hq⟩] with w' hw'
    show (⟨w', pushFieldZero e V w'⟩ : TangentBundle I W) = ⟨w', 0⟩
    congr 1
    by_cases h : w' ∈ range e
    · obtain ⟨q, rfl⟩ := h
      rw [pushFieldZero_apply he, h0 q fun hq => hw' ⟨q, hq, rfl⟩, map_zero]
    · exact pushFieldZero_of_notMem_range V h

/-- A smooth field that vanishes outside a compact set, pushed forward along an injective local
diffeomorphism and extended by zero, is smooth. -/
theorem contMDiff_pushFieldZero [T2Space W] [IsManifold J ∞ P]
    (hd : IsLocalDiffeomorph J I ∞ e) (he : Injective e) {V : ∀ p : P, TangentSpace J p}
    (hV : ContMDiff J J.tangent ∞ fun p => (⟨p, V p⟩ : TangentBundle J P))
    {K : Set P} (hK : IsCompact K) (h0 : ∀ p ∉ K, V p = 0) :
    ContMDiff I I.tangent ∞ fun w => (⟨w, pushFieldZero e V w⟩ : TangentBundle I W) :=
  contMDiff_pushFieldZero_of_isClosed_image hd he hV
    (hK.image hd.contMDiff.continuous).isClosed h0

end Manifold
