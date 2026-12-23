/-
Collars of the ends of a manifold: shrinking along a collar, and the bilinear map of skein
modules which places links of the thickened surface in the collar.
-/
import Canon.Skein.Algebra
import Canon.Lemmas.Skein.Algebra
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Manifold.Orientation.SupportedDiffeomorph
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Collars and the union of a link of the surface with a link of the manifold

Let `e : F × ℝ → M` be a collar: an injective local diffeomorphism of the thickened surface
`F × ℝ` into `M` such that `e (F × [0, ∞))` is closed.  The points of `M` can be moved along the
collar: `Skein.Collar.push e φ` sends `e (x, t)` to `e (x, φ t)` and fixes the other points.  For
the squeeze profile `φ = Skein.Collar.squeeze`, which fixes the heights `t ≤ 0` and has values
less than `1`, this is the shrinking `Skein.Collar.shrink e` of `M` into the complement of the
part of the collar above the height `1`; the thickened surface is copied into that part by
`Skein.Collar.outer e`, the map `(x, t) ↦ e (x, 1 + e^t)`.

For an orientation-preserving collar there is a bilinear map of skein modules sending the
classes of a framed link `L₁` of `F × ℝ` and a framed link `L₂` of `M` to the class of
`outer e (L₁) ∪ shrink e (L₂)`.  This file proves that such a map exists and is unique, that the
empty link acts by the identity, that a stack of two links acts by the composite, that the
empty link of `M` is sent to the image of `L₁` under the collar, and that for the identity
collar of `F × ℝ` the map is the product of the skein algebra.

## Main definitions

* `Skein.Collar.squeeze`, `Skein.Collar.lift`: the two height changes.
* `Skein.Collar.push`, `Skein.Collar.shrink`, `Skein.Collar.outer`: the maps described above.

## Main results

* `Skein.Collar.exists_height_bound`: a collar runs out of every compact set.
* `Skein.Collar.contMDiff_push_family`, `Skein.Collar.preserves_push`: pushes are smooth, also
  in families, and preserve orientation.
* `Skein.Collar.map_shrink`: the shrinking induces the identity of the skein module.
* `Skein.Collar.exists_bilinear_collar`, `Skein.Collar.bilinear_collar_unique`: existence and
  uniqueness of the bilinear map.
* `Skein.Collar.bilinear_collar_one`, `Skein.Collar.bilinear_collar_mul`: the module laws.
* `Skein.Collar.bilinear_collar_empty`: the value on the empty link of `M`.
* `Skein.Collar.bilinear_collar_id`: the identity collar gives the product of the skein algebra.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Collar

/-! ### The height changes -/

/-- The squeeze profile: the function `t ↦ t (1 - e^{-1/t})` for `t > 0`, continued by the
identity for `t ≤ 0`.  It is smooth and strictly increasing, and its values are less than `1`. -/
def squeeze (t : ℝ) : ℝ := t * (1 - expNegInvGlue t)

/-- The squeeze profile is the identity on the nonpositive half line. -/
theorem squeeze_of_nonpos {t : ℝ} (ht : t ≤ 0) : squeeze t = t := by
  rw [squeeze, expNegInvGlue.zero_of_nonpos ht, sub_zero, mul_one]

/-- The squeeze profile is smooth. -/
theorem contDiff_squeeze : ContDiff ℝ ∞ squeeze :=
  contDiff_id.mul (contDiff_const.sub expNegInvGlue.contDiff)

/-- The values of the squeeze profile are less than `1`. -/
theorem squeeze_lt_one (t : ℝ) : squeeze t < 1 := by
  rcases le_or_gt t 0 with ht | ht
  · rw [squeeze_of_nonpos ht]
    linarith
  · have h1 : expNegInvGlue t = Real.exp (-t⁻¹) := by
      simp [expNegInvGlue, not_le.2 ht]
    have h2 : -t⁻¹ + 1 < Real.exp (-t⁻¹) :=
      Real.add_one_lt_exp (neg_ne_zero.2 (inv_ne_zero ht.ne'))
    have h3 : t * (1 - Real.exp (-t⁻¹)) < t * t⁻¹ :=
      mul_lt_mul_of_pos_left (by linarith) ht
    rw [squeeze, h1]
    rwa [mul_inv_cancel₀ ht.ne'] at h3

/-- The derivative of the squeeze profile is positive. -/
theorem deriv_squeeze_pos (t : ℝ) : 0 < deriv squeeze t := by
  have hE : DifferentiableAt ℝ expNegInvGlue t :=
    (expNegInvGlue.contDiff (n := 1)).differentiable (by simp) t
  have h : HasDerivAt squeeze (1 * (1 - expNegInvGlue t) + t * (0 - deriv expNegInvGlue t)) t :=
    (hasDerivAt_id t).mul ((hasDerivAt_const t (1 : ℝ)).sub hE.hasDerivAt)
  rw [h.deriv]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h0 : expNegInvGlue =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds ht] with s hs
      exact expNegInvGlue.zero_of_nonpos hs.le
    rw [h0.deriv_eq, expNegInvGlue.zero_of_nonpos ht.le]
    simp
  · rw [expNegInvGlue.zero]
    simp
  · have h0 : expNegInvGlue =ᶠ[𝓝 t] fun s => Real.exp (-s⁻¹) := by
      filter_upwards [lt_mem_nhds ht] with s hs
      simp [expNegInvGlue, not_le.2 hs]
    have h1 : HasDerivAt (fun s : ℝ => Real.exp (-s⁻¹)) (Real.exp (-t⁻¹) * -(-(t ^ 2)⁻¹)) t :=
      ((hasDerivAt_inv ht.ne').neg).exp
    rw [h0.deriv_eq, h1.deriv, h0.self_of_nhds]
    have h2 : t⁻¹ + 1 < Real.exp t⁻¹ := Real.add_one_lt_exp (inv_ne_zero ht.ne')
    have h3 : Real.exp (-t⁻¹) * Real.exp t⁻¹ = 1 := by
      rw [← Real.exp_add]
      simp
    have h4 : 0 < Real.exp (-t⁻¹) := Real.exp_pos _
    have h5 : t * (Real.exp (-t⁻¹) * -(-(t ^ 2)⁻¹)) = Real.exp (-t⁻¹) * t⁻¹ := by
      field_simp
    have h6 : Real.exp (-t⁻¹) * (t⁻¹ + 1) < 1 := by
      calc Real.exp (-t⁻¹) * (t⁻¹ + 1) < Real.exp (-t⁻¹) * Real.exp t⁻¹ :=
            mul_lt_mul_of_pos_left h2 h4
        _ = 1 := h3
    linarith

/-- The squeeze profile is strictly increasing. -/
theorem strictMono_squeeze : StrictMono squeeze := strictMono_of_deriv_pos deriv_squeeze_pos

/-- The height change `t ↦ 1 + e^t`, which carries the line onto the heights above `1`. -/
def lift (t : ℝ) : ℝ := 1 + Real.exp t

/-- The values of `lift` are greater than `1`. -/
theorem one_lt_lift (t : ℝ) : 1 < lift t := by
  have := Real.exp_pos t
  unfold lift
  linarith

/-- The height change `lift` is smooth. -/
theorem contDiff_lift : ContDiff ℝ ∞ lift := contDiff_const.add Real.contDiff_exp

/-- The derivative of the height change `lift` is positive. -/
theorem deriv_lift_pos (t : ℝ) : 0 < deriv lift t := by
  have h : HasDerivAt lift (0 + Real.exp t) t := (hasDerivAt_const t (1 : ℝ)).add
    (Real.hasDerivAt_exp t)
  rw [h.deriv, zero_add]
  exact Real.exp_pos t

/-- The derivative of a composite of two differentiable real functions with positive derivative
is positive. -/
theorem deriv_comp_pos {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (df : ∀ t, 0 < deriv f t) (dg : ∀ t, 0 < deriv g t) (t : ℝ) :
    0 < deriv (fun s => f (g s)) t := by
  have h : HasDerivAt (fun s => f (g s)) (deriv f (g t) * deriv g t) t :=
    (hf (g t)).hasDerivAt.comp t (hg t).hasDerivAt
  rw [h.deriv]
  exact mul_pos (df _) (dg _)

/-! ### Moving the points of a collar along the collar -/

section Push

variable {F M : Type*} {e : F × ℝ → M} {φ : ℝ → ℝ}

open Classical in
/-- The self-map of `M` which moves the points of the collar `e : F × ℝ → M` along the collar
direction: `e (x, t)` goes to `e (x, φ t)`, and the points outside the collar stay fixed. -/
def push (e : F × ℝ → M) (φ : ℝ → ℝ) (w : M) : M :=
  if h : ∃ p, e p = w then e (h.choose.1, φ h.choose.2) else w

/-- On the collar, the push moves `e (x, t)` to `e (x, φ t)`. -/
theorem push_apply (hinj : Injective e) (φ : ℝ → ℝ) (p : F × ℝ) :
    push e φ (e p) = e (p.1, φ p.2) := by
  have h : ∃ q, e q = e p := ⟨p, rfl⟩
  have hq : h.choose = p := hinj h.choose_spec
  unfold push
  rw [dif_pos h, hq]

/-- Outside the collar, the push is the identity. -/
theorem push_of_notMem_range {w : M} (hw : w ∉ range e) (φ : ℝ → ℝ) : push e φ w = w := by
  unfold push
  rw [dif_neg]
  rintro ⟨p, hp⟩
  exact hw ⟨p, hp⟩

/-- A push by a function which fixes the nonpositive half line fixes every point outside the
part `e (F × [0, ∞))` of the collar. -/
theorem push_of_notMem_image (hinj : Injective e) (hφ : ∀ t, t ≤ 0 → φ t = t) {w : M}
    (hw : w ∉ e '' {p | 0 ≤ p.2}) : push e φ w = w := by
  by_cases h : w ∈ range e
  · obtain ⟨p, rfl⟩ := h
    have hp : p.2 ≤ 0 := by
      by_contra hp
      exact hw ⟨p, (not_le.1 hp).le, rfl⟩
    rw [push_apply hinj, hφ _ hp]
  · exact push_of_notMem_range h φ

/-- The push by the identity is the identity. -/
theorem push_id (hinj : Injective e) : push e id = id := by
  funext w
  by_cases h : w ∈ range e
  · obtain ⟨p, rfl⟩ := h
    rw [push_apply hinj]
    rfl
  · exact push_of_notMem_range h id

/-- The push does not depend on the parametrisation of the levels of the collar: composing the
collar with a bijection of the first factor, at each height, does not change it. -/
theorem push_comp_prodMap {F' : Type*} (hinj : Injective e) {f : F' → F} (hf : Bijective f)
    (φ : ℝ → ℝ) : push (e ∘ Prod.map f (id : ℝ → ℝ)) φ = push e φ := by
  have hinj' : Injective (e ∘ Prod.map f (id : ℝ → ℝ)) :=
    hinj.comp (hf.injective.prodMap injective_id)
  funext w
  by_cases h : w ∈ range e
  · obtain ⟨⟨x, t⟩, rfl⟩ := h
    obtain ⟨a, rfl⟩ := hf.surjective x
    have h1 : e (f a, t) = (e ∘ Prod.map f (id : ℝ → ℝ)) (a, t) := rfl
    rw [push_apply hinj, h1, push_apply hinj']
    rfl
  · rw [push_of_notMem_range h, push_of_notMem_range]
    rintro ⟨q, hq⟩
    exact h ⟨_, hq⟩

/-- Pushes compose as the functions do. -/
theorem push_push (hinj : Injective e) (φ ψ : ℝ → ℝ) (w : M) :
    push e ψ (push e φ w) = push e (ψ ∘ φ) w := by
  by_cases h : w ∈ range e
  · obtain ⟨p, rfl⟩ := h
    rw [push_apply hinj, push_apply hinj, push_apply hinj]
    rfl
  · rw [push_of_notMem_range h, push_of_notMem_range h, push_of_notMem_range h]

/-- The push by an injective function is injective. -/
theorem injective_push (hinj : Injective e) (hφ : Injective φ) : Injective (push e φ) := by
  intro w w' h
  by_cases hw : w ∈ range e <;> by_cases hw' : w' ∈ range e
  · obtain ⟨p, rfl⟩ := hw
    obtain ⟨p', rfl⟩ := hw'
    rw [push_apply hinj, push_apply hinj] at h
    have h' := Prod.ext_iff.1 (hinj h)
    exact congrArg e (Prod.ext h'.1 (hφ h'.2))
  · obtain ⟨p, rfl⟩ := hw
    rw [push_apply hinj, push_of_notMem_range hw'] at h
    exact absurd ⟨_, h⟩ hw'
  · obtain ⟨p', rfl⟩ := hw'
    rw [push_apply hinj, push_of_notMem_range hw] at h
    exact absurd ⟨_, h.symm⟩ hw
  · rwa [push_of_notMem_range hw, push_of_notMem_range hw'] at h

/-- The push by a function with values less than `a` misses the part `e (F × [a, ∞))` of the
collar. -/
theorem disjoint_range_push (hinj : Injective e) {a : ℝ} (hφ : ∀ t, φ t < a) :
    Disjoint (range (push e φ)) (e '' {p | a ≤ p.2}) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨w, rfl⟩ ⟨q, hq, hqw⟩
  by_cases hw : w ∈ range e
  · obtain ⟨p, rfl⟩ := hw
    rw [push_apply hinj] at hqw
    have h' := Prod.ext_iff.1 (hinj hqw)
    have hq' : a ≤ q.2 := hq
    rw [h'.2] at hq'
    exact absurd (hφ p.2) (not_lt.2 hq')
  · rw [push_of_notMem_range hw] at hqw
    exact hw ⟨q, hqw⟩

/-- The range of a collar followed by a change of heights with values in `S` lies in the part of
the collar over `S`. -/
theorem range_level_subset {h : ℝ → ℝ} {S : Set ℝ} (hS : ∀ t, h t ∈ S) :
    range (fun p : F × ℝ => e (p.1, h p.2)) ⊆ e '' {p | p.2 ∈ S} := by
  rintro _ ⟨p, rfl⟩
  exact ⟨(p.1, h p.2), hS p.2, rfl⟩

/-- A collar followed by a change of heights with positive derivative is injective. -/
theorem injective_level (hinj : Injective e) {h : ℝ → ℝ} (hd : ∀ t, 0 < deriv h t) :
    Injective fun p : F × ℝ => e (p.1, h p.2) :=
  hinj.comp (injective_id.prodMap (Height.injective_of_deriv_pos hd))

/-- The parts of an injective collar over disjoint sets of heights are disjoint. -/
theorem disjoint_image_heights (hinj : Injective e) {S T : Set ℝ} (hST : Disjoint S T) :
    Disjoint (e '' {p | p.2 ∈ S}) (e '' {p | p.2 ∈ T}) := by
  refine (disjoint_image_iff hinj).2 (disjoint_left.2 fun p hp hp' => ?_)
  exact disjoint_left.1 hST hp hp'

/-- The image of a set under a collar followed by a change of heights with values in `S` lies
in the part of the collar over `S`. -/
theorem image_level_subset {h : ℝ → ℝ} {S : Set ℝ} (hS : ∀ t, h t ∈ S) (X : Set (F × ℝ)) :
    (fun p : F × ℝ => e (p.1, h p.2)) '' X ⊆ e '' {p | p.2 ∈ S} :=
  (image_subset_range _ _).trans (range_level_subset hS)

/-- The image of a push by a function with values less than `a` misses the part of the collar
over a set of heights which are at least `a`. -/
theorem disjoint_image_push (hinj : Injective e) {a : ℝ} (hφ : ∀ t, φ t < a) {S : Set ℝ}
    (hS : ∀ s ∈ S, a ≤ s) (X : Set M) :
    Disjoint (e '' {p | p.2 ∈ S}) (push e φ '' X) := by
  have h1 : e '' {p | p.2 ∈ S} ⊆ e '' {p | a ≤ p.2} := image_mono fun p hp => hS _ hp
  exact ((disjoint_range_push hinj hφ).mono (image_subset_range _ _) h1).symm

/-- The outer copy of the thickened surface in a collar `e`: the map `(x, t) ↦ e (x, 1 + e^t)`,
which carries `F × ℝ` onto the part of the collar above the height `1`. -/
def outer (e : F × ℝ → M) (p : F × ℝ) : M := e (p.1, lift p.2)

/-- The shrinking of `M` along a collar `e`: the point `e (x, t)` goes to `e (x, squeeze t)` and
the points outside the collar stay fixed.  The points `e (x, t)` with `t ≤ 0` stay fixed too, and
the image lies below the height `1` of the collar. -/
def shrink (e : F × ℝ → M) : M → M := push e squeeze

/-- The shrinking along a collar is injective. -/
theorem injective_shrink (hinj : Injective e) : Injective (shrink e) :=
  injective_push hinj strictMono_squeeze.injective

/-- The outer copy and the image of the shrinking are disjoint. -/
theorem disjoint_range_outer_shrink (hinj : Injective e) :
    Disjoint (range (outer e)) (range (shrink e)) :=
  ((disjoint_range_push hinj squeeze_lt_one).mono_right
    (range_level_subset (S := {s | 1 ≤ s}) fun t => (one_lt_lift t).le)).symm

end Push

section Proper

variable {F M : Type*} [TopologicalSpace F] [TopologicalSpace M] {e : F × ℝ → M}

/-- **A collar runs out of every compact set.**  Let `e` be an injective open map of `F × ℝ`
into `M` such that `e (F × [0, ∞))` is closed.  Then the heights of the collar points in a
compact subset of `M` are bounded above. -/
theorem exists_height_bound (hopen : IsOpenMap e) (hinj : Injective e)
    (hcl : IsClosed (e '' {p | 0 ≤ p.2})) {K : Set M} (hK : IsCompact K) :
    ∃ T : ℝ, ∀ p, e p ∈ K → p.2 < T := by
  by_contra hcon
  push Not at hcon
  choose p hpK hp using fun n : ℕ => hcon n
  obtain ⟨w, -, hw⟩ := hK.exists_mapClusterPt (f := atTop) (u := fun n => e (p n))
    (le_principal_iff.2 (mem_map.2 (Eventually.of_forall hpK)))
  have hwcl : w ∈ e '' {p | 0 ≤ p.2} := by
    rw [← hcl.closure_eq]
    refine mem_closure_iff_nhds.2 fun U hU => ?_
    obtain ⟨n, hn⟩ := (hw.frequently hU).exists
    exact ⟨e (p n), hn, p n, (Nat.cast_nonneg n).trans (hp n), rfl⟩
  obtain ⟨q, -, rfl⟩ := hwcl
  have hU : e '' {p | p.2 < q.2 + 1} ∈ 𝓝 (e q) :=
    (hopen _ (isOpen_lt continuous_snd continuous_const)).mem_nhds
      ⟨q, by simp, rfl⟩
  obtain ⟨n, hn, hn'⟩ := ((hw.frequently hU).and_eventually
    (eventually_gt_atTop ⌈q.2 + 1⌉₊)).exists
  obtain ⟨p', hp', hpe⟩ := hn
  rw [hinj hpe] at hp'
  have h1 : q.2 + 1 ≤ ⌈q.2 + 1⌉₊ := Nat.le_ceil _
  have h2 : (⌈q.2 + 1⌉₊ : ℝ) < n := by exact_mod_cast hn'
  have h3 := hp n
  have h4 : (p n).2 < q.2 + 1 := hp'
  linarith

end Proper

/-! ### Smoothness and orientation -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' ∞ M] {oF : Manifold.Orientation I F} {o : Manifold.Orientation I' M}
  {e : F × ℝ → M} {φ : ℝ → ℝ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [IsManifold I' ∞ M] in
/-- **Pushes form smooth families.**  Let `e` be an injective local diffeomorphism of `F × ℝ`
into `M` such that `e (F × [0, ∞))` is closed, and let `Φ` be a smooth function of two variables
with `Φ (u, t) = t` for `t ≤ 0`.  Then `(u, w) ↦ push e (Φ (u, ·)) w` is smooth. -/
theorem contMDiff_push_family (he : IsLocalDiffeomorph (I.prod 𝓘(ℝ, ℝ)) I' ∞ e)
    (hinj : Injective e) (hcl : IsClosed (e '' {p | 0 ≤ p.2})) {Φ : ℝ × ℝ → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (hid : ∀ u t, t ≤ 0 → Φ (u, t) = t) :
    ContMDiff (𝓘(ℝ, ℝ).prod I') I' ∞ fun q : ℝ × M => push e (fun t => Φ (q.1, t)) q.2 := by
  rintro ⟨u, w⟩
  by_cases hw : w ∈ range e
  · obtain ⟨p, rfl⟩ := hw
    have hp := he p
    have h1 : ContMDiffAt I' (I.prod 𝓘(ℝ, ℝ)) ∞ hp.localInverse (e p) :=
      hp.localInverse_contMDiffAt
    have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod I') (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun q : ℝ × M => hp.localInverse q.2) (u, e p) :=
      ContMDiffAt.comp (u, e p) h1 contMDiffAt_snd
    have h3 : ContMDiffAt (𝓘(ℝ, ℝ).prod I') 𝓘(ℝ, ℝ × ℝ) ∞
        (fun q : ℝ × M => (q.1, (hp.localInverse q.2).2)) (u, e p) :=
      ContMDiffAt.prodMk_space contMDiffAt_fst (contMDiffAt_snd.comp (u, e p) h2)
    have h4 : ContMDiffAt (𝓘(ℝ, ℝ).prod I') (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun q : ℝ × M => ((hp.localInverse q.2).1, Φ (q.1, (hp.localInverse q.2).2)))
        (u, e p) :=
      ContMDiffAt.prodMk (contMDiffAt_fst.comp (u, e p) h2)
        (hΦ.contMDiff.contMDiffAt.comp (u, e p) h3)
    have h5 : ContMDiffAt (𝓘(ℝ, ℝ).prod I') I' ∞
        (fun q : ℝ × M => e ((hp.localInverse q.2).1, Φ (q.1, (hp.localInverse q.2).2)))
        (u, e p) :=
      he.contMDiff.contMDiffAt.comp (u, e p) h4
    refine h5.congr_of_eventuallyEq ?_
    have hopen : IsOpen ((Prod.snd : ℝ × M → M) ⁻¹' hp.localInverse.source) :=
      hp.localInverse.open_source.preimage continuous_snd
    filter_upwards [hopen.mem_nhds (show (u, e p) ∈ Prod.snd ⁻¹' hp.localInverse.source from
      hp.localInverse_mem_source)] with q hq
    have h6 : e (hp.localInverse q.2) = q.2 := hp.localInverse_right_inv hq
    conv_lhs => rw [← h6]
    rw [push_apply hinj]
  · have hw' : w ∉ e '' {p | 0 ≤ p.2} := fun ⟨p, _, h⟩ => hw ⟨p, h⟩
    refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    have hopen : IsOpen ((Prod.snd : ℝ × M → M) ⁻¹' (e '' {p | 0 ≤ p.2})ᶜ) :=
      hcl.isOpen_compl.preimage continuous_snd
    filter_upwards [hopen.mem_nhds (show (u, w) ∈ Prod.snd ⁻¹' (e '' {p | 0 ≤ p.2})ᶜ from hw')]
      with q hq
    exact push_of_notMem_image hinj (fun t ht => hid q.1 t ht) hq


omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [IsManifold I' ∞ M] in
/-- The push by a smooth function which fixes the nonpositive half line is smooth. -/
theorem contMDiff_push (he : IsLocalDiffeomorph (I.prod 𝓘(ℝ, ℝ)) I' ∞ e) (hinj : Injective e)
    (hcl : IsClosed (e '' {p | 0 ≤ p.2})) (hφ : ContDiff ℝ ∞ φ) (hid : ∀ t, t ≤ 0 → φ t = t) :
    ContMDiff I' I' ∞ (push e φ) :=
  (contMDiff_push_family he hinj hcl (Φ := fun q => φ q.2) (hφ.comp contDiff_snd)
    fun _ t ht => hid t ht).comp (contMDiff_const (c := (0 : ℝ)).prodMk contMDiff_id)

/-- The push by a smooth function with positive derivative which fixes the nonpositive half line
preserves orientation, if the collar does. -/
theorem preserves_push (he : IsLocalDiffeomorph (I.prod 𝓘(ℝ, ℝ)) I' ∞ e) (hinj : Injective e)
    (ho : (thickenedOrientation oF).Preserves o e) (hcl : IsClosed (e '' {p | 0 ≤ p.2}))
    (hφ : ContDiff ℝ ∞ φ) (hd : ∀ t, 0 < deriv φ t) (hid : ∀ t, t ≤ 0 → φ t = t) :
    o.Preserves o (push e φ) := by
  intro w
  by_cases hw : w ∈ range e
  · obtain ⟨p, rfl⟩ := hw
    have hcomp : push e φ ∘ e = e ∘ Prod.map id φ := funext fun q => push_apply hinj φ q
    refine Manifold.Orientation.PreservesAt.of_comp_right (ho p) ?_
      ((contMDiff_push he hinj hcl hφ hid).mdifferentiableAt (by simp))
      (he.contMDiff.mdifferentiableAt (by simp))
    rw [hcomp]
    exact (ho _).comp
      (thickenedOrientation_preserves_prodMap_id oF (hφ.differentiable (by simp)) hd p)
      (he.contMDiff.mdifferentiableAt (by simp))
      ((Height.contMDiff_prodMap_id hφ).mdifferentiableAt (by simp))
  · have hw' : w ∉ e '' {p | 0 ≤ p.2} := fun ⟨p, _, h⟩ => hw ⟨p, h⟩
    refine o.preservesAt_of_eventuallyEq_id ?_
    filter_upwards [hcl.isOpen_compl.mem_nhds hw'] with w'' hw''
    exact push_of_notMem_image hinj hid hw''

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [IsManifold I' ∞ M] in
/-- A collar followed by a smooth change of heights is smooth. -/
theorem contMDiff_level (he : ContMDiff (I.prod 𝓘(ℝ, ℝ)) I' ∞ e) {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) :
    ContMDiff (I.prod 𝓘(ℝ, ℝ)) I' ∞ fun p : F × ℝ => e (p.1, h p.2) :=
  he.comp (Height.contMDiff_prodMap_id hh)

/-- A collar followed by a change of heights with positive derivative preserves orientation, if
the collar does. -/
theorem preserves_level (he : ContMDiff (I.prod 𝓘(ℝ, ℝ)) I' ∞ e)
    (ho : (thickenedOrientation oF).Preserves o e) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hd : ∀ t, 0 < deriv h t) :
    (thickenedOrientation oF).Preserves o fun p : F × ℝ => e (p.1, h p.2) := fun x =>
  (ho _).comp (thickenedOrientation_preserves_prodMap_id oF (hh.differentiable (by simp)) hd x)
    (he.mdifferentiableAt (by simp))
    ((Height.contMDiff_prodMap_id hh).mdifferentiableAt (by simp))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [IsManifold I' ∞ M] in
/-- The shrinking along a collar is smooth. -/
theorem contMDiff_shrink (he : IsLocalDiffeomorph (I.prod 𝓘(ℝ, ℝ)) I' ∞ e) (hinj : Injective e)
    (hcl : IsClosed (e '' {p | 0 ≤ p.2})) : ContMDiff I' I' ∞ (shrink e) :=
  contMDiff_push he hinj hcl contDiff_squeeze fun _ => squeeze_of_nonpos

/-- The shrinking along an orientation-preserving collar preserves orientation. -/
theorem preserves_shrink (he : IsLocalDiffeomorph (I.prod 𝓘(ℝ, ℝ)) I' ∞ e) (hinj : Injective e)
    (ho : (thickenedOrientation oF).Preserves o e) (hcl : IsClosed (e '' {p | 0 ≤ p.2})) :
    o.Preserves o (shrink e) :=
  preserves_push he hinj ho hcl contDiff_squeeze deriv_squeeze_pos fun _ => squeeze_of_nonpos

/-! ### The collar pairing -/

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The shrinking along a collar induces the identity of the skein module: it is joined to the
identity by the pushes along the straight line from the identity to the squeeze profile. -/
theorem map_shrink [T2Space M] (he : IsLocalDiffeomorph (I.prod 𝓘(ℝ, ℝ)) I' ∞ e)
    (hinj : Injective e)
    (ho : (thickenedOrientation oF).Preserves o e) (hcl : IsClosed (e '' {p | 0 ≤ p.2})) :
    SkeinModule.map o o R A (shrink e) = LinearMap.id := by
  have hid : ∀ u t : ℝ, t ≤ 0 → Height.mix id squeeze u t = t := fun u t ht => by
    rw [Height.mix, squeeze_of_nonpos ht]
    simp only [id]
    ring
  have hdiff : Differentiable ℝ squeeze := contDiff_squeeze.differentiable (by simp)
  have h := SkeinModule.map_eq_of_family (R := R) (A := A) (o := o) (o' := o)
    (G := fun u => push e (Height.mix id squeeze u))
    (contMDiff_push_family he hinj hcl (Φ := fun q => Height.mix id squeeze q.1 q.2)
      (Height.contDiff_mix contDiff_id contDiff_squeeze) hid)
    (fun u _ => injective_push hinj
      (Height.injective_mix differentiable_id hdiff Height.deriv_id_pos deriv_squeeze_pos u))
    (fun u _ => preserves_push he hinj ho hcl
      (Height.contDiff_mix_apply contDiff_id contDiff_squeeze u)
      (Height.deriv_mix_pos differentiable_id hdiff Height.deriv_id_pos deriv_squeeze_pos u)
      (hid u))
  have h0 : push e (Height.mix id squeeze 0) = id := by
    rw [show Height.mix id squeeze 0 = id from funext fun t => Height.mix_zero _ _ t]
    exact push_id hinj
  have h1 : push e (Height.mix id squeeze 1) = shrink e := by
    rw [show Height.mix id squeeze 1 = squeeze from funext fun t => Height.mix_one _ _ t]
    rfl
  rw [h0, h1, SkeinModule.map_id] at h
  exact h.symm


/-- Moving one part of a framed link along a collar, the rest being fixed: if the heights
`Height.mix h₀ h₁ u t` stay in a set `S` and the framed link `C` misses the part of the collar
over `S`, then the framed links `e (id × h₀) (L) ∪ C` and `e (id × h₁) (L) ∪ C` have the same
class. -/
theorem mk_eq_of_level_family (he : ContMDiff (I.prod 𝓘(ℝ, ℝ)) I' ∞ e) (hinj : Injective e)
    (ho : (thickenedOrientation oF).Preserves o e) {h₀ h₁ : ℝ → ℝ} (c0 : ContDiff ℝ ∞ h₀)
    (c1 : ContDiff ℝ ∞ h₁) (d0 : ∀ t, 0 < deriv h₀ t) (d1 : ∀ t, 0 < deriv h₁ t) {S : Set ℝ}
    (hS : ∀ u t, Height.mix h₀ h₁ u t ∈ S) {C : FramedLink I' M}
    (hC : Disjoint (e '' {p | p.2 ∈ S}) (C : Set M))
    (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) {K K' : FramedLink I' M}
    (hK : (K : Set M) =
      (fun p : F × ℝ => e (p.1, h₀ p.2)) '' (L : Set (F × ℝ)) ∪ (C : Set M))
    (hK' : (K' : Set M) =
      (fun p : F × ℝ => e (p.1, h₁ p.2)) '' (L : Set (F × ℝ)) ∪ (C : Set M)) :
    SkeinModule.mk o R A K = SkeinModule.mk o R A K' := by
  obtain ⟨m, c, hc, hCc⟩ := C.exists_bands
  have hCc : (C : Set M) = bandSet c := hCc
  have hd0 : Differentiable ℝ h₀ := c0.differentiable (by simp)
  have hd1 : Differentiable ℝ h₁ := c1.differentiable (by simp)
  have e0 : (fun p : F × ℝ => e (p.1, Height.mix h₀ h₁ 0 p.2)) = fun p => e (p.1, h₀ p.2) :=
    funext fun p => by rw [Height.mix_zero]
  have e1 : (fun p : F × ℝ => e (p.1, Height.mix h₀ h₁ 1 p.2)) = fun p => e (p.1, h₁ p.2) :=
    funext fun p => by rw [Height.mix_one]
  refine SkeinModule.mk_eq_of_isotopic o R A (FramedLink.BandIsotopic.isotopic
    (FramedLink.bandIsotopic_of_family_union (o := thickenedOrientation oF) (o' := o)
      (G := fun u (p : F × ℝ) => e (p.1, Height.mix h₀ h₁ u p.2)) ?_ ?_ ?_ hc ?_ L ?_ ?_))
  · exact he.comp (Height.contMDiff_family_const (Height.contDiff_mix c0 c1) contMDiff_id)
  · exact fun u _ => injective_level hinj (Height.deriv_mix_pos hd0 hd1 d0 d1 u)
  · exact fun u _ => preserves_level he ho (Height.contDiff_mix_apply c0 c1 u)
      (Height.deriv_mix_pos hd0 hd1 d0 d1 u)
  · intro u _
    rw [← hCc]
    exact hC.mono_left (range_level_subset (hS u))
  · rw [hK, hCc, e0]
  · rw [hK', hCc, e1]


/-- **Associativity of the collar action on framed links.**  Let `B` be the bilinear map sending
the classes of framed links `L₁` of `F × ℝ` and `L₂` of `M` to the class of the union of the
outer copy of `L₁` with the shrunk copy of `L₂`.  Then stacking two framed links of `F × ℝ` and
acting is the same as acting twice. -/
theorem bilinear_union_mul [T2Space F] [T2Space M] (he : IsLocalDiffeomorph (I.prod 𝓘(ℝ, ℝ)) I' ∞ e)
    (hinj : Injective e) (ho : (thickenedOrientation oF).Preserves o e)
    (hcl : IsClosed (e '' {p | 0 ≤ p.2}))
    {B : SkeinModule (thickenedOrientation oF) R A →ₗ[R] SkeinModule o R A →ₗ[R]
      SkeinModule o R A}
    (hB : ∀ (L₁ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (L₂ L : FramedLink I' M),
      (L : Set M) = outer e '' (L₁ : Set (F × ℝ)) ∪ shrink e '' (L₂ : Set M) →
        B (SkeinModule.mk (thickenedOrientation oF) R A L₁) (SkeinModule.mk o R A L₂) =
          SkeinModule.mk o R A L)
    (L₁ L₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (L₃ : FramedLink I' M) :
    B (SkeinModule.mk (thickenedOrientation oF) R A L₁ *
        SkeinModule.mk (thickenedOrientation oF) R A L₂) (SkeinModule.mk o R A L₃) =
      B (SkeinModule.mk (thickenedOrientation oF) R A L₁)
        (B (SkeinModule.mk (thickenedOrientation oF) R A L₂) (SkeinModule.mk o R A L₃)) := by
  have hec := he.contMDiff
  -- the height changes
  have hdl : Differentiable ℝ lift := contDiff_lift.differentiable (by simp)
  have hds : Differentiable ℝ squeeze := contDiff_squeeze.differentiable (by simp)
  have ca : ContDiff ℝ ∞ fun t => lift (Height.up t) := contDiff_lift.comp Height.contDiff_up
  have da : ∀ t, 0 < deriv (fun t => lift (Height.up t)) t :=
    deriv_comp_pos hdl Height.differentiable_up deriv_lift_pos Height.deriv_up_pos
  have cb : ContDiff ℝ ∞ fun t => lift (Height.down t) :=
    contDiff_lift.comp Height.contDiff_down
  have db : ∀ t, 0 < deriv (fun t => lift (Height.down t)) t :=
    deriv_comp_pos hdl Height.differentiable_down deriv_lift_pos Height.deriv_down_pos
  have cm : ContDiff ℝ ∞ fun t => squeeze (lift t) := contDiff_squeeze.comp contDiff_lift
  have dm : ∀ t, 0 < deriv (fun t => squeeze (lift t)) t :=
    deriv_comp_pos hds hdl deriv_squeeze_pos deriv_lift_pos
  have cs : ContDiff ℝ ∞ fun t => squeeze (squeeze t) := contDiff_squeeze.comp contDiff_squeeze
  have ds : ∀ t, 0 < deriv (fun t => squeeze (squeeze t)) t :=
    deriv_comp_pos hds hds deriv_squeeze_pos deriv_squeeze_pos
  have ids : ∀ t : ℝ, t ≤ 0 → squeeze (squeeze t) = t := fun t ht => by
    rw [squeeze_of_nonpos ht, squeeze_of_nonpos ht]
  have ss1 : ∀ t, squeeze (squeeze t) < squeeze 1 := fun t =>
    strictMono_squeeze (squeeze_lt_one t)
  have s1 : squeeze 1 < 1 := squeeze_lt_one 1
  -- the maps: the outer copy, the shrinking and the shrinking applied twice
  have htop : ContMDiff (I.prod 𝓘(ℝ, ℝ)) I' ∞ (outer e) := contMDiff_level hec contDiff_lift
  have htopinj : Injective (outer e) := injective_level hinj deriv_lift_pos
  have htopo : (thickenedOrientation oF).Preserves o (outer e) :=
    preserves_level hec ho contDiff_lift deriv_lift_pos
  have hj := contMDiff_shrink he hinj hcl
  have hjinj := injective_shrink (e := e) hinj
  have hjo := preserves_shrink he hinj ho hcl
  have hdisj := disjoint_range_outer_shrink (e := e) hinj
  have hjj : ContMDiff I' I' ∞ (push e fun t => squeeze (squeeze t)) :=
    contMDiff_push he hinj hcl cs ids
  have hjjinj : Injective (push e fun t => squeeze (squeeze t)) :=
    injective_push hinj (strictMono_squeeze.comp strictMono_squeeze).injective
  have hjjo : o.Preserves o (push e fun t => squeeze (squeeze t)) :=
    preserves_push he hinj ho hcl cs ds ids
  have hjjeq : ∀ w, shrink e (shrink e w) = push e (fun t => squeeze (squeeze t)) w :=
    fun w => push_push hinj squeeze squeeze w
  have hjtop : ∀ p : F × ℝ, shrink e (outer e p) = e (p.1, squeeze (lift p.2)) :=
    fun p => push_apply hinj squeeze (p.1, lift p.2)
  -- the three framed links of the statement
  obtain ⟨K₀, hK₀⟩ := FramedLink.exists_coe_eq_image_union_image htop htopinj htopo hj hjinj hjo
    hdisj (L₁.stack L₂) L₃
  obtain ⟨K₁, hK₁⟩ := FramedLink.exists_coe_eq_image_union_image htop htopinj htopo hj hjinj hjo
    hdisj L₂ L₃
  obtain ⟨K₂, hK₂⟩ := FramedLink.exists_coe_eq_image_union_image htop htopinj htopo hj hjinj hjo
    hdisj L₁ K₁
  rw [SkeinAlgebra.mk_mul_mk, hB _ _ K₀ hK₀, hB _ _ K₁ hK₁, hB _ _ K₂ hK₂]
  -- the parts of the collar used by the three pieces
  have ha2 : ∀ t, (2 : ℝ) < lift (Height.up t) := fun t => by
    have := Height.one_lt_up_up t
    change (2 : ℝ) < 1 + Height.up (Height.up t)
    linarith
  have hA₀ : (fun p : F × ℝ => e (p.1, lift (Height.up p.2))) '' (L₁ : Set (F × ℝ)) ⊆
      e '' {p | p.2 ∈ Ioi (2 : ℝ)} :=
    image_level_subset (h := fun t => lift (Height.up t)) (S := Ioi (2 : ℝ)) ha2 _
  have hJ : ∀ {S : Set ℝ}, (∀ s ∈ S, squeeze 1 ≤ s) →
      Disjoint (e '' {p | p.2 ∈ S}) (push e (fun t => squeeze (squeeze t)) '' (L₃ : Set M)) :=
    fun hS => disjoint_image_push hinj ss1 hS _
  have hM : (fun p : F × ℝ => e (p.1, squeeze (lift p.2))) '' (L₂ : Set (F × ℝ)) ⊆
      e '' {p | p.2 ∈ Ico (squeeze 1) 1} :=
    image_level_subset (h := fun t => squeeze (lift t)) (S := Ico (squeeze 1) 1)
      (fun t => ⟨(strictMono_squeeze (one_lt_lift t)).le, squeeze_lt_one _⟩) _
  -- step 1: the link of `M` is shrunk once more
  obtain ⟨K', hK'⟩ := FramedLink.exists_coe_eq_image_union_image htop htopinj htopo hjj hjjinj
    hjjo (((disjoint_range_push hinj (a := 1) fun t => (ss1 t).trans s1).mono_right
      (range_level_subset (S := {s | 1 ≤ s}) fun t => (one_lt_lift t).le)).symm)
    (L₁.stack L₂) L₃
  have step1 : SkeinModule.mk o R A K₀ = SkeinModule.mk o R A K' := by
    obtain ⟨m, c, hc, hCc⟩ := ((L₁.stack L₂).map (outer e) : FramedLink I' M).exists_bands
    have hCc : outer e '' ((L₁.stack L₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) : Set (F × ℝ)) =
        bandSet c := by
      rw [← FramedLink.coe_map htop htopinj htopo]
      exact hCc
    have hmix : ∀ u t : ℝ, t ≤ 0 → squeeze (Height.mix id squeeze u t) = t := fun u t ht => by
      have h1 : Height.mix id squeeze u t = t := by
        rw [Height.mix, squeeze_of_nonpos ht]
        simp only [id]
        ring
      rw [h1, squeeze_of_nonpos ht]
    have cmix : ∀ u, ContDiff ℝ ∞ fun t => squeeze (Height.mix id squeeze u t) := fun u =>
      contDiff_squeeze.comp (Height.contDiff_mix_apply contDiff_id contDiff_squeeze u)
    have dmix : ∀ u t, 0 < deriv (fun t => squeeze (Height.mix id squeeze u t)) t := fun u =>
      deriv_comp_pos hds
        ((Height.contDiff_mix_apply contDiff_id contDiff_squeeze u).differentiable (by simp))
        deriv_squeeze_pos
        (Height.deriv_mix_pos differentiable_id hds Height.deriv_id_pos deriv_squeeze_pos u)
    have e0 : push e (fun t => squeeze (Height.mix id squeeze 0 t)) = shrink e := by
      have : (fun t => squeeze (Height.mix id squeeze 0 t)) = squeeze :=
        funext fun t => by rw [Height.mix_zero]; rfl
      rw [this]
      rfl
    have e1 : push e (fun t => squeeze (Height.mix id squeeze 1 t)) =
        push e fun t => squeeze (squeeze t) := by
      have : (fun t => squeeze (Height.mix id squeeze 1 t)) = fun t => squeeze (squeeze t) :=
        funext fun t => by rw [Height.mix_one]
      rw [this]
    refine SkeinModule.mk_eq_of_isotopic o R A (FramedLink.BandIsotopic.isotopic
      (FramedLink.bandIsotopic_of_family_union (o := o) (o' := o)
        (G := fun u => push e fun t => squeeze (Height.mix id squeeze u t)) ?_ ?_ ?_ hc ?_ L₃
        ?_ ?_))
    · exact contMDiff_push_family he hinj hcl
        (Φ := fun q => squeeze (Height.mix id squeeze q.1 q.2))
        (contDiff_squeeze.comp (Height.contDiff_mix contDiff_id contDiff_squeeze)) hmix
    · exact fun u _ => injective_push hinj (Height.injective_of_deriv_pos (dmix u))
    · exact fun u _ => preserves_push he hinj ho hcl (cmix u) (dmix u) (hmix u)
    · intro u _
      rw [← hCc]
      exact ((disjoint_range_push hinj (a := 1) fun t => squeeze_lt_one _).mono_right
        ((image_subset_range _ _).trans
          (range_level_subset (S := {s | 1 ≤ s}) fun t => (one_lt_lift t).le)))
    · rw [hK₀, e0, hCc, union_comm]
    · rw [hK', e1, hCc, union_comm]
  -- step 2: the second link of the surface is moved below the height `1`
  obtain ⟨C₂, hC₂⟩ := FramedLink.exists_coe_eq_image_union_image
    (contMDiff_level hec ca) (injective_level hinj da) (preserves_level hec ho ca da) hjj hjjinj
    hjjo (((disjoint_range_push hinj (a := 1) fun t => (ss1 t).trans s1).mono_right
      (range_level_subset (h := fun t => lift (Height.up t)) (S := {s | 1 ≤ s}) fun t =>
        le_of_lt (lt_trans (by norm_num) (ha2 t)))).symm) L₁ L₃
  have hC₂d : Disjoint (e '' {p | p.2 ∈ Ioo (squeeze 1) 2}) (C₂ : Set M) := by
    rw [hC₂]
    refine Disjoint.union_right ?_ (hJ fun s hs => hs.1.le)
    have hd : Disjoint (Ioo (squeeze 1) 2) (Ioi (2 : ℝ)) :=
      disjoint_left.2 fun s hs hs' => absurd hs.2 (not_lt.2 (le_of_lt hs'))
    exact (disjoint_image_heights hinj hd).mono_right hA₀
  have hmid : ∀ u t, Height.mix (fun t => lift (Height.down t)) (fun t => squeeze (lift t)) u t ∈
      Ioo (squeeze 1) 2 := fun u t => by
    have hb0 : lift (Height.down t) < 2 := by
      have h1 : Real.exp (Height.down t) < 1 := Real.exp_lt_one_iff.2 (Height.down_neg t)
      have h2 : lift (Height.down t) = 1 + Real.exp (Height.down t) := rfl
      linarith
    have hb0' : squeeze 1 < lift (Height.down t) := s1.trans (one_lt_lift _)
    have hb1 : squeeze 1 < squeeze (lift t) := strictMono_squeeze (one_lt_lift t)
    have hb1' : squeeze (lift t) < 2 := (squeeze_lt_one _).trans (by norm_num)
    have l := Height.lt_mix (h₀ := fun t => lift (Height.down t))
      (h₁ := fun t => squeeze (lift t)) hb0' hb1 u
    have r := Height.mix_lt (h₀ := fun t => lift (Height.down t))
      (h₁ := fun t => squeeze (lift t)) hb0 hb1' u
    constructor
    · have : (1 - Real.smoothTransition u) * squeeze 1 + Real.smoothTransition u * squeeze 1 =
          squeeze 1 := by ring
      linarith
    · have : (1 - Real.smoothTransition u) * 2 + Real.smoothTransition u * 2 = 2 := by ring
      linarith
  have hK'' : (((L₂.map fun p : F × ℝ => e (p.1, squeeze (lift p.2)) : FramedLink I' M).union C₂
      : FramedLink I' M) : Set M) =
      (fun p : F × ℝ => e (p.1, squeeze (lift p.2))) '' (L₂ : Set (F × ℝ)) ∪ (C₂ : Set M) :=
    FramedLink.coe_map_union (contMDiff_level hec cm) (injective_level hinj dm)
      (preserves_level hec ho cm dm) L₂
      (hC₂d.mono_left (range_level_subset fun t => by
        have h := hmid 1 t
        rwa [Height.mix_one] at h))
  have step2 : SkeinModule.mk o R A K' = SkeinModule.mk o R A
      ((L₂.map fun p : F × ℝ => e (p.1, squeeze (lift p.2)) : FramedLink I' M).union C₂) := by
    refine mk_eq_of_level_family R A hec hinj ho cb cm db dm hmid hC₂d L₂ ?_ hK''
    rw [hK', hC₂, FramedLink.coe_stack, image_union, image_image, image_image]
    simp only [outer, Prod.map, id]
    rw [union_right_comm, union_comm]
  -- step 3: the first link of the surface is moved down to the outer copy
  obtain ⟨C₃, hC₃⟩ := FramedLink.exists_coe_eq_image_union_image
    (contMDiff_level hec cm) (injective_level hinj dm) (preserves_level hec ho cm dm) hjj hjjinj
    hjjo (((disjoint_range_push hinj (a := squeeze 1) ss1).mono_right
      (range_level_subset (S := {s | squeeze 1 ≤ s}) fun t =>
        (strictMono_squeeze (one_lt_lift t)).le)).symm) L₂ L₃
  have hC₃d : Disjoint (e '' {p | p.2 ∈ Ioi (1 : ℝ)}) (C₃ : Set M) := by
    rw [hC₃]
    refine Disjoint.union_right ?_ (hJ fun s hs => s1.le.trans (le_of_lt hs))
    have hd : Disjoint (Ioi (1 : ℝ)) (Ico (squeeze 1) 1) :=
      disjoint_left.2 fun s hs hs' => absurd hs'.2 (not_lt.2 (le_of_lt hs))
    exact (disjoint_image_heights hinj hd).mono_right hM
  have htopmix : ∀ u t, Height.mix (fun t => lift (Height.up t)) lift u t ∈ Ioi (1 : ℝ) :=
    fun u t => by
    have l := Height.lt_mix (h₀ := fun t => lift (Height.up t)) (h₁ := lift)
      (one_lt_lift (Height.up t)) (one_lt_lift t) u
    have : (1 - Real.smoothTransition u) * 1 + Real.smoothTransition u * 1 = 1 := by ring
    rw [mem_Ioi]
    linarith
  have step3 : SkeinModule.mk o R A
      ((L₂.map fun p : F × ℝ => e (p.1, squeeze (lift p.2)) : FramedLink I' M).union C₂) =
        SkeinModule.mk o R A K₂ := by
    refine mk_eq_of_level_family R A hec hinj ho ca contDiff_lift da deriv_lift_pos htopmix hC₃d
      L₁ ?_ ?_
    · rw [hK'', hC₂, hC₃, union_left_comm]
    · rw [hK₂, hK₁, hC₃, image_union, image_image, image_image]
      simp only [hjtop, hjjeq]
      rfl
  rw [step1, step2, step3]


/-- **The collar pairing exists.**  Let `e` be an injective orientation-preserving local
diffeomorphism of the thickened surface `F × ℝ` into `M` such that `e (F × [0, ∞))` is closed.
There is a bilinear map of skein modules sending the classes of a framed link `L₁` of `F × ℝ`
and a framed link `L₂` of `M` to the class of any framed link of `M` whose underlying set is the
union of the outer copy of `L₁` with the shrunk copy of `L₂`. -/
theorem exists_bilinear_collar [T2Space M] (he : IsLocalDiffeomorph (I.prod 𝓘(ℝ, ℝ)) I' ∞ e)
    (hinj : Injective e) (ho : (thickenedOrientation oF).Preserves o e)
    (hcl : IsClosed (e '' {p | 0 ≤ p.2})) :
    ∃ B : SkeinModule (thickenedOrientation oF) R A →ₗ[R] SkeinModule o R A →ₗ[R]
        SkeinModule o R A,
      ∀ (L₁ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (L₂ L : FramedLink I' M),
        (L : Set M) = outer e '' (L₁ : Set (F × ℝ)) ∪ shrink e '' (L₂ : Set M) →
          B (SkeinModule.mk (thickenedOrientation oF) R A L₁) (SkeinModule.mk o R A L₂) =
            SkeinModule.mk o R A L :=
  SkeinModule.exists_bilinear_union (R := R) (A := A)
    (contMDiff_level he.contMDiff contDiff_lift) (injective_level hinj deriv_lift_pos)
    (preserves_level he.contMDiff ho contDiff_lift deriv_lift_pos) (contMDiff_shrink he hinj hcl)
    (injective_shrink hinj) (preserves_shrink he hinj ho hcl) (disjoint_range_outer_shrink hinj)

/-- **The collar pairing is unique.**  Two bilinear maps with the values of the collar pairing
on the classes of framed links are equal. -/
theorem bilinear_collar_unique [T2Space M] (he : IsLocalDiffeomorph (I.prod 𝓘(ℝ, ℝ)) I' ∞ e)
    (hinj : Injective e) (ho : (thickenedOrientation oF).Preserves o e)
    (hcl : IsClosed (e '' {p | 0 ≤ p.2}))
    {B B' : SkeinModule (thickenedOrientation oF) R A →ₗ[R] SkeinModule o R A →ₗ[R]
      SkeinModule o R A}
    (hB : ∀ (L₁ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (L₂ L : FramedLink I' M),
      (L : Set M) = outer e '' (L₁ : Set (F × ℝ)) ∪ shrink e '' (L₂ : Set M) →
        B (SkeinModule.mk (thickenedOrientation oF) R A L₁) (SkeinModule.mk o R A L₂) =
          SkeinModule.mk o R A L)
    (hB' : ∀ (L₁ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (L₂ L : FramedLink I' M),
      (L : Set M) = outer e '' (L₁ : Set (F × ℝ)) ∪ shrink e '' (L₂ : Set M) →
        B' (SkeinModule.mk (thickenedOrientation oF) R A L₁) (SkeinModule.mk o R A L₂) =
          SkeinModule.mk o R A L) : B = B' := by
  refine SkeinModule.hom_ext (thickenedOrientation oF) R A fun L₁ =>
    SkeinModule.hom_ext o R A fun L₂ => ?_
  obtain ⟨L, hL⟩ := FramedLink.exists_coe_eq_image_union_image
    (contMDiff_level he.contMDiff contDiff_lift) (injective_level hinj deriv_lift_pos)
    (preserves_level he.contMDiff ho contDiff_lift deriv_lift_pos) (contMDiff_shrink he hinj hcl)
    (injective_shrink hinj) (preserves_shrink he hinj ho hcl) (disjoint_range_outer_shrink hinj)
    L₁ L₂
  exact (hB L₁ L₂ L hL).trans (hB' L₁ L₂ L hL).symm

/-- **The unit law.**  A bilinear map with the values of the collar pairing sends the unit of
the skein algebra, the class of the empty link, to the identity. -/
theorem bilinear_collar_one [T2Space F] [T2Space M]
    (he : IsLocalDiffeomorph (I.prod 𝓘(ℝ, ℝ)) I' ∞ e)
    (hinj : Injective e) (ho : (thickenedOrientation oF).Preserves o e)
    (hcl : IsClosed (e '' {p | 0 ≤ p.2}))
    {B : SkeinModule (thickenedOrientation oF) R A →ₗ[R] SkeinModule o R A →ₗ[R]
      SkeinModule o R A}
    (hB : ∀ (L₁ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (L₂ L : FramedLink I' M),
      (L : Set M) = outer e '' (L₁ : Set (F × ℝ)) ∪ shrink e '' (L₂ : Set M) →
        B (SkeinModule.mk (thickenedOrientation oF) R A L₁) (SkeinModule.mk o R A L₂) =
          SkeinModule.mk o R A L) : B 1 = LinearMap.id := by
  have hj := contMDiff_shrink he hinj hcl
  have hjinj := injective_shrink (e := e) hinj
  have hjo := preserves_shrink he hinj ho hcl
  refine SkeinModule.hom_ext o R A fun L => ?_
  rw [SkeinAlgebra.one_def, hB ∅ L (L.map (shrink e))
    (by rw [FramedLink.coe_map hj hjinj hjo, FramedLink.coe_empty, image_empty, empty_union]),
    ← SkeinModule.map_mk hj hjinj hjo, map_shrink R A he hinj ho hcl]

/-- **The product law.**  A bilinear map with the values of the collar pairing sends a product
of the skein algebra to the composite of the maps of the factors. -/
theorem bilinear_collar_mul [T2Space M] [T2Space F]
    (he : IsLocalDiffeomorph (I.prod 𝓘(ℝ, ℝ)) I' ∞ e)
    (hinj : Injective e) (ho : (thickenedOrientation oF).Preserves o e)
    (hcl : IsClosed (e '' {p | 0 ≤ p.2}))
    {B : SkeinModule (thickenedOrientation oF) R A →ₗ[R] SkeinModule o R A →ₗ[R]
      SkeinModule o R A}
    (hB : ∀ (L₁ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (L₂ L : FramedLink I' M),
      (L : Set M) = outer e '' (L₁ : Set (F × ℝ)) ∪ shrink e '' (L₂ : Set M) →
        B (SkeinModule.mk (thickenedOrientation oF) R A L₁) (SkeinModule.mk o R A L₂) =
          SkeinModule.mk o R A L)
    (x y : SkeinModule (thickenedOrientation oF) R A) : B (x * y) = (B x).comp (B y) := by
  refine SkeinModule.induction_on (thickenedOrientation oF) R A
    (p := fun x => ∀ y, B (x * y) = (B x).comp (B y)) x (fun L₁ y => ?_)
    (fun x₁ x₂ h₁ h₂ y => ?_) (fun r x₁ h₁ y => ?_) y
  · refine SkeinModule.induction_on (thickenedOrientation oF) R A
      (p := fun y => B (SkeinModule.mk (thickenedOrientation oF) R A L₁ * y) =
        (B (SkeinModule.mk (thickenedOrientation oF) R A L₁)).comp (B y)) y (fun L₂ => ?_)
      (fun y₁ y₂ h₁ h₂ => ?_) (fun r y₁ h₁ => ?_)
    · exact SkeinModule.hom_ext o R A fun L₃ =>
        bilinear_union_mul R A he hinj ho hcl hB L₁ L₂ L₃
    · rw [mul_add, map_add, h₁, h₂, map_add, LinearMap.comp_add]
    · rw [mul_smul_comm, map_smul, h₁, map_smul, LinearMap.comp_smul]
  · rw [add_mul, map_add, h₁, h₂, map_add, LinearMap.add_comp]
  · rw [smul_mul_assoc, map_smul, h₁, map_smul, LinearMap.smul_comp]

/-- **The collar action as a homomorphism of algebras.**  Exactly one homomorphism of algebras
from the skein algebra of `F` to the endomorphisms of the skein module of `M` sends the class of
a framed link `L₁` of `F × ℝ` to an endomorphism which carries the class of a framed link `L₂`
of `M` to the class of every framed link with underlying set `outer e (L₁) ∪ shrink e (L₂)`. -/
theorem existsUnique_algHom_collar [T2Space F] [T2Space M]
    (he : IsLocalDiffeomorph (I.prod 𝓘(ℝ, ℝ)) I' ∞ e)
    (hinj : Injective e) (ho : (thickenedOrientation oF).Preserves o e)
    (hcl : IsClosed (e '' {p | 0 ≤ p.2})) :
    ∃! φ : SkeinModule (thickenedOrientation oF) R A →ₐ[R] Module.End R (SkeinModule o R A),
      ∀ (L₁ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (L₂ L : FramedLink I' M),
        (L : Set M) = outer e '' (L₁ : Set (F × ℝ)) ∪ shrink e '' (L₂ : Set M) →
          φ (SkeinModule.mk (thickenedOrientation oF) R A L₁) (SkeinModule.mk o R A L₂) =
            SkeinModule.mk o R A L := by
  obtain ⟨B, hB⟩ := exists_bilinear_collar (oF := oF) (o := o) R A he hinj ho hcl
  refine ⟨AlgHom.ofLinearMap B (bilinear_collar_one R A he hinj ho hcl hB)
    (bilinear_collar_mul R A he hinj ho hcl hB), fun L₁ L₂ L hL => hB L₁ L₂ L hL,
    fun ψ hψ => AlgHom.toLinearMap_injective ?_⟩
  exact bilinear_collar_unique R A he hinj ho hcl (B := ψ.toLinearMap) hψ hB

/-- **The empty link of the manifold.**  A bilinear map with the values of the collar action
sends `x` and the class of the empty link of `M` to the image of `x` under the homomorphism
induced by the collar. -/
theorem bilinear_collar_empty [T2Space M] [IsManifold I' ∞ M]
    (he : ContMDiff (I.prod 𝓘(ℝ, ℝ)) I' ∞ e) (hinj : Injective e)
    (ho : (thickenedOrientation oF).Preserves o e)
    {B : SkeinModule (thickenedOrientation oF) R A →ₗ[R] SkeinModule o R A →ₗ[R]
      SkeinModule o R A}
    (hB : ∀ (L₁ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (L₂ L : FramedLink I' M),
      (L : Set M) = outer e '' (L₁ : Set (F × ℝ)) ∪ shrink e '' (L₂ : Set M) →
        B (SkeinModule.mk (thickenedOrientation oF) R A L₁) (SkeinModule.mk o R A L₂) =
          SkeinModule.mk o R A L)
    (x : SkeinModule (thickenedOrientation oF) R A) :
    B x (SkeinModule.mk o R A ∅) = SkeinModule.map (thickenedOrientation oF) o R A e x := by
  have htop : ContMDiff (I.prod 𝓘(ℝ, ℝ)) I' ∞ (outer e) := contMDiff_level he contDiff_lift
  have htopinj : Injective (outer e) := injective_level hinj deriv_lift_pos
  have htopo : (thickenedOrientation oF).Preserves o (outer e) :=
    preserves_level he ho contDiff_lift deriv_lift_pos
  refine LinearMap.congr_fun (SkeinModule.hom_ext (thickenedOrientation oF) R A
    (g := B.flip (SkeinModule.mk o R A ∅))
    (g' := SkeinModule.map (thickenedOrientation oF) o R A e) fun L₁ => ?_) x
  have h1 : ((L₁.map (outer e) : FramedLink I' M) : Set M) =
      outer e '' (L₁ : Set (F × ℝ)) := FramedLink.coe_map htop htopinj htopo L₁
  rw [LinearMap.flip_apply, hB L₁ ∅ (L₁.map (outer e))
    (by rw [h1, FramedLink.coe_empty, image_empty, union_empty]),
    SkeinModule.map_mk he hinj ho]
  refine mk_eq_of_level_family R A he hinj ho contDiff_lift contDiff_id deriv_lift_pos
    Height.deriv_id_pos (S := univ) (fun _ _ => mem_univ _) (C := ∅)
    (by rw [FramedLink.coe_empty]; exact disjoint_empty _) L₁ ?_ ?_
  · rw [h1, FramedLink.coe_empty, union_empty]
    rfl
  · rw [FramedLink.coe_map he hinj ho, FramedLink.coe_empty, union_empty]
    rfl

/-- **The collar of a thickened surface.**  For the identity of `F × ℝ`, a bilinear map with the
values of the collar action is the product of the skein algebra of `F`. -/
theorem bilinear_collar_id [T2Space F]
    {B : SkeinModule (thickenedOrientation oF) R A →ₗ[R]
      SkeinModule (thickenedOrientation oF) R A →ₗ[R] SkeinModule (thickenedOrientation oF) R A}
    (hB : ∀ (L₁ L₂ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)),
      (L : Set (F × ℝ)) = outer id '' (L₁ : Set (F × ℝ)) ∪ shrink id '' (L₂ : Set (F × ℝ)) →
        B (SkeinModule.mk (thickenedOrientation oF) R A L₁)
            (SkeinModule.mk (thickenedOrientation oF) R A L₂) =
          SkeinModule.mk (thickenedOrientation oF) R A L)
    (x y : SkeinModule (thickenedOrientation oF) R A) : B x y = x * y := by
  have hid : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ (id : F × ℝ → F × ℝ) := contMDiff_id
  have hinj : Injective (id : F × ℝ → F × ℝ) := injective_id
  have ho : (thickenedOrientation oF).Preserves (thickenedOrientation oF) (id : F × ℝ → F × ℝ) :=
    Manifold.Orientation.Preserves.id _
  have hshrink : shrink (id : F × ℝ → F × ℝ) = fun p => (p.1, squeeze p.2) :=
    funext fun p => push_apply hinj squeeze p
  refine LinearMap.congr_fun₂ (SkeinModule.hom_ext (thickenedOrientation oF) R A
    (g := B) (g' := SkeinAlgebra.mul oF R A) fun L₁ =>
      SkeinModule.hom_ext (thickenedOrientation oF) R A fun L₂ => ?_) x y
  -- the pieces
  have cl := contDiff_lift
  have dl := deriv_lift_pos
  have h1 : ((L₁.map (fun p : F × ℝ => (p.1, lift p.2)) : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
      Set (F × ℝ)) = (fun p : F × ℝ => (p.1, lift p.2)) '' (L₁ : Set (F × ℝ)) :=
    FramedLink.coe_map (contMDiff_level hid cl) (injective_level hinj dl)
      (preserves_level hid ho cl dl) L₁
  have h2 : ((L₂.map (fun p : F × ℝ => (p.1, Height.down p.2)) :
      FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) : Set (F × ℝ)) =
        (fun p : F × ℝ => (p.1, Height.down p.2)) '' (L₂ : Set (F × ℝ)) :=
    FramedLink.coe_map (contMDiff_level hid Height.contDiff_down)
      (injective_level hinj Height.deriv_down_pos)
      (preserves_level hid ho Height.contDiff_down Height.deriv_down_pos) L₂
  have hC₁ : Disjoint ((id : F × ℝ → F × ℝ) '' {p | p.2 ∈ Iio (1 : ℝ)})
      ((L₁.map (fun p : F × ℝ => (p.1, lift p.2)) : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
        Set (F × ℝ)) := by
    rw [h1]
    have hd : Disjoint (Iio (1 : ℝ)) (Ioi (1 : ℝ)) :=
      disjoint_left.2 fun s (hs : s < 1) (hs' : 1 < s) => lt_asymm hs hs'
    exact (disjoint_image_heights hinj hd).mono_right
      (image_level_subset (e := id) (h := lift) (S := Ioi (1 : ℝ)) one_lt_lift _)
  have hC₂ : Disjoint ((id : F × ℝ → F × ℝ) '' {p | p.2 ∈ Ioi (0 : ℝ)})
      ((L₂.map (fun p : F × ℝ => (p.1, Height.down p.2)) :
        FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) : Set (F × ℝ)) := by
    rw [h2]
    have hd : Disjoint (Ioi (0 : ℝ)) (Iio (0 : ℝ)) :=
      disjoint_left.2 fun s (hs : 0 < s) (hs' : s < 0) => lt_asymm hs hs'
    exact (disjoint_image_heights hinj hd).mono_right
      (image_level_subset (e := id) (h := Height.down) (S := Iio (0 : ℝ)) Height.down_neg _)
  have hm1 : ∀ u t, Height.mix squeeze Height.down u t ∈ Iio (1 : ℝ) := fun u t => by
    have r := Height.mix_lt (h₀ := squeeze) (h₁ := Height.down) (squeeze_lt_one t)
      ((Height.down_neg t).trans zero_lt_one) u
    have : (1 - Real.smoothTransition u) * 1 + Real.smoothTransition u * 1 = 1 := by ring
    rw [mem_Iio]
    linarith
  have hm2 : ∀ u t, Height.mix lift Height.up u t ∈ Ioi (0 : ℝ) := fun u t => by
    have l := Height.lt_mix (h₀ := lift) (h₁ := Height.up) (zero_lt_one.trans (one_lt_lift t))
      (Height.up_pos t) u
    have : (1 - Real.smoothTransition u) * 0 + Real.smoothTransition u * 0 = 0 := by ring
    rw [mem_Ioi]
    linarith
  -- the middle link: the first link high, the second link low
  have hK' := FramedLink.coe_map_union (contMDiff_level hid Height.contDiff_down)
    (injective_level hinj Height.deriv_down_pos)
    (preserves_level hid ho Height.contDiff_down Height.deriv_down_pos) L₂
    (L' := (L₁.map (fun p : F × ℝ => (p.1, lift p.2)) : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)))
    (hC₁.mono_left (range_level_subset (e := id) fun t => by
      have h := hm1 1 t
      rwa [Height.mix_one] at h))
  obtain ⟨K, hK⟩ := FramedLink.exists_coe_eq_image_union_image
    (contMDiff_level hid cl) (injective_level hinj dl) (preserves_level hid ho cl dl)
    (contMDiff_level hid contDiff_squeeze) (injective_level hinj deriv_squeeze_pos)
    (preserves_level hid ho contDiff_squeeze deriv_squeeze_pos)
    ((disjoint_image_heights hinj (S := Ioi (1 : ℝ)) (T := Iio (1 : ℝ))
      (disjoint_left.2 fun s (hs : 1 < s) (hs' : s < 1) => lt_asymm hs hs')).mono
      (range_level_subset (e := id) (h := lift) (S := Ioi (1 : ℝ)) one_lt_lift)
      (range_level_subset (e := id) (h := squeeze) (S := Iio (1 : ℝ)) squeeze_lt_one)) L₁ L₂
  rw [hB L₁ L₂ K (by rw [hK, hshrink]; rfl), SkeinAlgebra.mul_apply, SkeinAlgebra.mk_mul_mk]
  have step1 := mk_eq_of_level_family R A hid hinj ho contDiff_squeeze Height.contDiff_down
    deriv_squeeze_pos Height.deriv_down_pos hm1 hC₁ L₂ (K := K)
    (by rw [hK, h1, union_comm]; rfl) hK'
  have step2 := mk_eq_of_level_family R A hid hinj ho cl Height.contDiff_up dl
    Height.deriv_up_pos hm2 hC₂ L₁ (K' := L₁.stack L₂) (by rw [hK', h1, h2, union_comm]; rfl)
    (by rw [FramedLink.coe_stack, h2]; rfl)
  rw [step1, step2]

end Skein.Collar
