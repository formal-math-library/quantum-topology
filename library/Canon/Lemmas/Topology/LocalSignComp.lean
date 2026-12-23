/-
The local sign of a composite of planar local homeomorphisms.
-/
import Canon.Lemmas.Topology.PlanarSign

/-!
# The local sign is multiplicative

For injective continuous maps of open sets of the plane the local sign `Complex.localSign`
(`1` where the map has local degree one, `-1` where it has local degree minus one) is
multiplicative under composition.  The proof uses the continuous local inverse that invariance
of domain provides: an orientation-preserving factor of a composite can be cancelled, and two
orientation-reversing maps compose to an orientation-preserving one because each of them is an
orientation-preserving map composed with the complex conjugation.

## Main statements

* `Complex.exists_local_inverse_of_continuousOn_of_injOn`: an injective continuous map of an open
  set of the plane has a continuous local inverse at each point.
* `Complex.isOrientationPreservingAt_of_comp_left`,
  `Complex.isOrientationPreservingAt_of_comp_right`: if a composite and one of its factors
  preserve orientation, so does the other factor.
* `Complex.localSign_comp`: the local sign of a composite is the product of the local signs.
-/

open scoped ComplexConjugate
open Set Topology

namespace Complex

/-- An injective continuous map of an open set of the plane has, at each point of the set, a
local inverse that is continuous near the image of the point (invariance of domain). -/
theorem exists_local_inverse_of_continuousOn_of_injOn {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hc : ContinuousOn g U) (hi : InjOn g U) {x : ℂ} (hx : x ∈ U) :
    ∃ k : ℂ → ℂ, k (g x) = x ∧ (∀ᶠ z in 𝓝 (g x), ContinuousAt k z) ∧
      (∀ᶠ z in 𝓝 (g x), g (k z) = z) ∧ ∀ᶠ y in 𝓝 x, k (g y) = y := by
  have hleft : ∀ y ∈ U, Function.invFunOn g U (g y) = y := fun y hy =>
    hi.leftInvOn_invFunOn hy
  have hopen : IsOpen (g '' U) := isOpen_image_of_continuousOn_of_injOn hU hc hi
  have hmem : g '' U ∈ 𝓝 (g x) := hopen.mem_nhds (mem_image_of_mem g hx)
  refine ⟨Function.invFunOn g U, hleft x hx, ?_, ?_, ?_⟩
  · filter_upwards [hmem]
    rintro _ ⟨y, hy, rfl⟩
    rw [ContinuousAt, hleft y hy]
    intro N hN
    have hW : IsOpen (U ∩ interior N) := hU.inter isOpen_interior
    have hyW : y ∈ U ∩ interior N := ⟨hy, mem_interior_iff_mem_nhds.2 hN⟩
    have hgW : IsOpen (g '' (U ∩ interior N)) :=
      isOpen_image_of_continuousOn_of_injOn hW (hc.mono inter_subset_left)
        (hi.mono inter_subset_left)
    rw [Filter.mem_map]
    refine Filter.mem_of_superset (hgW.mem_nhds (mem_image_of_mem g hyW)) ?_
    rintro _ ⟨w, hw, rfl⟩
    rw [mem_preimage, hleft w hw.1]
    exact interior_subset hw.2
  · filter_upwards [hmem] with z hz
    exact Function.invFunOn_eq hz
  · filter_upwards [hU.mem_nhds hx] with y hy
    exact hleft y hy

/-- If a composite `k ∘ g` of continuous maps of the plane and its injective second factor `k`
preserve orientation, at `x` and at `g x`, then so does the first factor `g`. -/
theorem isOrientationPreservingAt_of_comp_left {g k : ℂ → ℂ} {V : Set ℂ} {x : ℂ}
    (hg : ContinuousAt g x) (hV : IsOpen V) (hk : ContinuousOn k V) (hki : InjOn k V)
    (hgx : g x ∈ V) (hkg : IsOrientationPreservingAt (k ∘ g) x)
    (hk' : IsOrientationPreservingAt k (g x)) : IsOrientationPreservingAt g x := by
  obtain ⟨l, hl, hlc, hkl, hlk⟩ := exists_local_inverse_of_continuousOn_of_injOn hV hk hki hgx
  have h1 : IsOrientationPreservingAt l (k (g x)) := hk'.of_leftInverse hl hlc hkl
  have h2 : IsOrientationPreservingAt (l ∘ (k ∘ g)) x := IsOrientationPreservingAt.comp h1 hkg
  refine h2.congr ?_
  filter_upwards [hg.eventually hlk] with y hy
  exact hy

/-- If a composite `k ∘ g` of maps of the plane and its first factor `g`, continuous and
injective on an open set, preserve orientation at `x`, then the second factor `k` preserves
orientation at `g x`. -/
theorem isOrientationPreservingAt_of_comp_right {g k : ℂ → ℂ} {U : Set ℂ} {x : ℂ}
    (hU : IsOpen U) (hg : ContinuousOn g U) (hgi : InjOn g U) (hx : x ∈ U)
    (hkg : IsOrientationPreservingAt (k ∘ g) x) (hg' : IsOrientationPreservingAt g x) :
    IsOrientationPreservingAt k (g x) := by
  obtain ⟨l, hl, hlc, hgl, -⟩ := exists_local_inverse_of_continuousOn_of_injOn hU hg hgi hx
  have h1 : IsOrientationPreservingAt l (g x) := hg'.of_leftInverse hl hlc hgl
  have h2 : IsOrientationPreservingAt ((k ∘ g) ∘ l) (g x) :=
    IsOrientationPreservingAt.comp (by rwa [hl]) h1
  refine h2.congr ?_
  filter_upwards [hgl] with z hz
  simp only [Function.comp_apply, hz]

/-- If the conjugate of a map `k` of the plane preserves orientation at `y`, then `k` composed
with the conjugation preserves orientation at the conjugate of `y`. -/
theorem isOrientationPreservingAt_comp_conj {k : ℂ → ℂ} {y : ℂ}
    (h : IsOrientationPreservingAt (fun z => conj (k z)) y) :
    IsOrientationPreservingAt (fun z => k (conj z)) (conj y) := by
  have h1 := h.conj conjCLE
  have e : (conjCLE ∘ (fun z => conj (k z)) ∘ conjCLE.symm) = fun z => k (conj z) := by
    funext z
    show conj (conj (k (conj z))) = k (conj z)
    rw [Complex.conj_conj]
  rwa [e] at h1

/-- **The local sign is multiplicative.**  For maps `g` and `k` of the plane that are continuous
and injective on open sets `U` and `V`, the local sign of `k ∘ g` at a point `x` of `U` with
`g x` in `V` is the product of the local sign of `k` at `g x` and the local sign of `g` at
`x`. -/
theorem localSign_comp {g k : ℂ → ℂ} {U V : Set ℂ} (hU : IsOpen U) (hg : ContinuousOn g U)
    (hgi : InjOn g U) (hV : IsOpen V) (hk : ContinuousOn k V) (hki : InjOn k V) {x : ℂ}
    (hx : x ∈ U) (hgx : g x ∈ V) :
    localSign (k ∘ g) x = localSign k (g x) * localSign g x := by
  unfold localSign
  by_cases h1 : IsOrientationPreservingAt g x <;>
    by_cases h2 : IsOrientationPreservingAt k (g x)
  · rw [if_pos h1, if_pos h2, if_pos (h2.comp h1)]
    norm_num
  · have h3 : ¬ IsOrientationPreservingAt (k ∘ g) x := fun h =>
      h2 (isOrientationPreservingAt_of_comp_right hU hg hgi hx h h1)
    rw [if_pos h1, if_neg h2, if_neg h3]
    norm_num
  · have h3 : ¬ IsOrientationPreservingAt (k ∘ g) x := fun h =>
      h1 (isOrientationPreservingAt_of_comp_left (hg.continuousAt (hU.mem_nhds hx)) hV hk hki
        hgx h h2)
    rw [if_neg h1, if_pos h2, if_neg h3]
    norm_num
  · have h1' := (isOrientationPreservingAt_or_conj hU hg hgi hx).resolve_left h1
    have h2' := (isOrientationPreservingAt_or_conj hV hk hki hgx).resolve_left h2
    have h3 : IsOrientationPreservingAt (k ∘ g) x := by
      have h4 := IsOrientationPreservingAt.comp (g := fun z => conj (g z))
        (k := fun z => k (conj z)) (x := x) (isOrientationPreservingAt_comp_conj h2') h1'
      have e : ((fun z => k (conj z)) ∘ fun z => conj (g z)) = k ∘ g := by
        funext z
        simp
      rwa [e] at h4
    rw [if_neg h1, if_neg h2, if_pos h3]
    norm_num

end Complex
