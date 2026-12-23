/-
Implanting self-maps of an open set of a vector space into a manifold along an injective local
diffeomorphism.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Implanting maps of an open set of a vector space along a parametrisation

Let `W` be an open set of a normed space `E'` and `q : E' → M` a map into a manifold which on `W`
is injective and a local diffeomorphism: `q` parametrises the open set `q '' W` of `M` by `W`.
A self-map `h` of `E'` defines a self-map of `M`: read `h` through `q` on `q '' W`, and take the
identity elsewhere.  If `h` is the identity outside a compact subset `C` of `W`, this map is as
smooth as `h`, also in families, and it is injective, or a local diffeomorphism, when `h` is.

Unlike `Manifold.implant`, the parametrisation is not defined on the whole vector space, so that
`W` may be, for instance, an open annulus of the plane.

## Main definitions and results

* `Manifold.isLocalDiffeomorphAt_invFunOn`: the inverse on an open set of an injective local
  diffeomorphism is a local diffeomorphism.
* `Manifold.implantOn q W h`: the implanted map.
* `Manifold.contMDiff_implantOn`: the implant of a smooth family of maps which are the identity
  outside a compact subset of `W` is smooth in the parameter and the point together, when `M` is
  Hausdorff.
* `Manifold.injective_implantOn`: the implant of an injective map is injective.
* `Manifold.isLocalDiffeomorphAt_implantOn`: the implant of a local diffeomorphism is a local
  diffeomorphism.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Manifold

section Defs

variable {M E' : Type*} [Nonempty E']

open Classical in
/-- The self-map of `M` which on the image of the set `W` under the parametrisation `q` reads as
the self-map `h` of the vector space, `q z ↦ q (h z)`, and which is the identity outside that
image. -/
def implantOn (q : E' → M) (W : Set E') (h : E' → E') (x : M) : M :=
  if x ∈ q '' W then q (h (invFunOn q W x)) else x

variable {q : E' → M} {W : Set E'}

/-- Outside the image of `W` the implanted map is the identity. -/
theorem implantOn_of_notMem (h : E' → E') {x : M} (hx : x ∉ q '' W) : implantOn q W h x = x :=
  if_neg hx

/-- At the image of a point of `W` the implanted map is the given map read through the
parametrisation. -/
theorem implantOn_apply (hinj : InjOn q W) (h : E' → E') {z : E'} (hz : z ∈ W) :
    implantOn q W h (q z) = q (h z) := by
  rw [implantOn, if_pos (mem_image_of_mem q hz), hinj.leftInvOn_invFunOn hz]

/-- The implant of a map which is the identity outside a subset `C` of `W` is the identity
outside the image of `C`. -/
theorem implantOn_of_notMem_image (hinj : InjOn q W) {C : Set E'} {h : E' → E'}
    (hh : ∀ z ∉ C, h z = z) {x : M} (hx : x ∉ q '' C) : implantOn q W h x = x := by
  by_cases hxW : x ∈ q '' W
  · obtain ⟨z, hz, rfl⟩ := hxW
    rw [implantOn_apply hinj h hz, hh z fun hzC => hx (mem_image_of_mem q hzC)]
  · exact implantOn_of_notMem h hxW

/-- The implant of the identity is the identity. -/
theorem implantOn_id (hinj : InjOn q W) (x : M) : implantOn q W (fun z => z) x = x :=
  implantOn_of_notMem_image (C := ∅) hinj (fun _ _ => rfl) (by simp)

/-- The implanted map carries the image of `W` into itself when the given map preserves `W`. -/
theorem implantOn_mem_image (hinj : InjOn q W) {h : E' → E'} (hW : MapsTo h W W) {x : M}
    (hx : x ∈ q '' W) : implantOn q W h x ∈ q '' W := by
  obtain ⟨z, hz, rfl⟩ := hx
  rw [implantOn_apply hinj h hz]
  exact mem_image_of_mem q (hW hz)

/-- The implant of an injective map which preserves `W` is injective. -/
theorem injective_implantOn (hinj : InjOn q W) {h : E' → E'} (hh : Injective h)
    (hW : MapsTo h W W) : Injective (implantOn q W h) := by
  intro x y hxy
  by_cases hx : x ∈ q '' W
  · have hy : y ∈ q '' W := by
      by_contra hy
      rw [implantOn_of_notMem h hy] at hxy
      exact hy (hxy ▸ implantOn_mem_image hinj hW hx)
    obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨z', hz', rfl⟩ := hy
    rw [implantOn_apply hinj h hz, implantOn_apply hinj h hz'] at hxy
    rw [hh (hinj (hW hz) (hW hz') hxy)]
  · have hy : y ∉ q '' W := by
      intro hy
      rw [implantOn_of_notMem h hx] at hxy
      exact hx (hxy ▸ implantOn_mem_image hinj hW hy)
    rwa [implantOn_of_notMem h hx, implantOn_of_notMem h hy] at hxy

end Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {q : E' → M} {W : Set E'}
  {n : WithTop ℕ∞}

/-- The image of an open set under a map which is a local diffeomorphism at its points is
open. -/
theorem isOpen_image_of_isLocalDiffeomorphAt (hW : IsOpen W)
    (hq : ∀ z ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, E') I n q z) : IsOpen (q '' W) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨Φ, hzΦ, hΦ⟩ := hq z hz
  have ho : IsOpen (Φ '' (Φ.source ∩ W)) :=
    Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source (Φ.open_source.inter hW)
      inter_subset_left
  refine mem_of_superset (ho.mem_nhds ⟨z, ⟨hzΦ, hz⟩, (hΦ hzΦ).symm⟩) ?_
  rintro _ ⟨z', ⟨hz'Φ, hz'⟩, rfl⟩
  exact ⟨z', hz', hΦ hz'Φ⟩

/-- The inverse on an open set `S` of a map between manifolds which is injective on `S` and a
local diffeomorphism at a point `x` of `S` is a local diffeomorphism at the image of `x`. -/
theorem isLocalDiffeomorphAt_invFunOn {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {J : ModelWithCorners ℝ E₂ H₂} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H₂ N] [Nonempty N] {f : N → M} {S : Set N}
    (hS : IsOpen S) (hinj : InjOn f S) {x : N} (hx : x ∈ S)
    (hf : IsLocalDiffeomorphAt J I n f x) : IsLocalDiffeomorphAt I J n (invFunOn f S) (f x) := by
  have hc : ContinuousAt hf.localInverse (f x) := hf.localInverse_contMDiffAt.continuousAt
  have hx' : hf.localInverse (f x) = x := hf.localInverse_left_inv hf.localInverse_mem_target
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq hf.localInverse_isLocalDiffeomorphAt ?_
  filter_upwards [hf.localInverse.open_source.mem_nhds hf.localInverse_mem_source,
    hc.preimage_mem_nhds (by rw [hx']; exact hS.mem_nhds hx)] with y hy1 hy2
  have h2 : f (hf.localInverse y) = y := hf.localInverse_right_inv hy1
  calc hf.localInverse y = invFunOn f S (f (hf.localInverse y)) :=
        (hinj.leftInvOn_invFunOn hy2).symm
    _ = invFunOn f S y := by rw [h2]

/-- Near the image of a point of `W` the implanted map is the given map read through the
parametrisation and its inverse on `W`. -/
theorem implantOn_eventuallyEq (hW : IsOpen W)
    (hq : ∀ z ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, E') I n q z) (h : E' → E') {x : M}
    (hx : x ∈ q '' W) : implantOn q W h =ᶠ[𝓝 x] fun y => q (h (invFunOn q W y)) := by
  filter_upwards [(isOpen_image_of_isLocalDiffeomorphAt hW hq).mem_nhds hx] with y hy
  rw [implantOn, if_pos hy]

variable [T2Space M]

/-- The image of a compact subset of `W` under the parametrisation is closed. -/
theorem isClosed_image_of_isLocalDiffeomorphAt
    (hq : ∀ z ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, E') I n q z) {C : Set E'} (hC : IsCompact C)
    (hCW : C ⊆ W) : IsClosed (q '' C) :=
  (hC.image_of_continuousOn fun z hz =>
    (hq z (hCW hz)).contMDiffAt.continuousAt.continuousWithinAt).isClosed

/-- The implant of a smooth family of self-maps of the vector space, each preserving `W` and each
the identity outside the compact subset `C` of `W`, is smooth in the parameter and the point
together. -/
theorem contMDiff_implantOn (hW : IsOpen W)
    (hq : ∀ z ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, E') I ∞ q z) (hinj : InjOn q W) {C : Set E'}
    (hC : IsCompact C) (hCW : C ⊆ W) {h : V × E' → E'} (hh : ContDiff ℝ ∞ h)
    (hid : ∀ v, ∀ z ∉ C, h (v, z) = z) (hmaps : ∀ v, ∀ z ∈ W, h (v, z) ∈ W) :
    ContMDiff (𝓘(ℝ, V).prod I) I ∞
      (fun p : V × M => implantOn q W (fun z => h (p.1, z)) p.2) := by
  have hCc : IsClosed (q '' C) := isClosed_image_of_isLocalDiffeomorphAt hq hC hCW
  have hWo : IsOpen (q '' W) := isOpen_image_of_isLocalDiffeomorphAt hW hq
  intro p
  by_cases hp : p.2 ∈ q '' W
  · obtain ⟨z, hz, hzp⟩ := hp
    have hmem : (univ : Set V) ×ˢ (q '' W) ∈ 𝓝 p :=
      (isOpen_univ.prod hWo).mem_nhds ⟨mem_univ _, z, hz, hzp⟩
    have hg : ContMDiffAt I 𝓘(ℝ, E') ∞ (invFunOn q W) p.2 := by
      rw [← hzp]
      exact (isLocalDiffeomorphAt_invFunOn hW hinj hz (hq z hz)).contMDiffAt
    have h1 : ContMDiffAt (𝓘(ℝ, V).prod I) 𝓘(ℝ, E') ∞ (fun r : V × M => invFunOn q W r.2) p :=
      hg.comp p contMDiffAt_snd
    have h2 : ContMDiffAt (𝓘(ℝ, V).prod I) 𝓘(ℝ, V × E') ∞
        (fun r : V × M => (r.1, invFunOn q W r.2)) p :=
      contMDiffAt_fst.prodMk_space h1
    have h3 : ContMDiffAt (𝓘(ℝ, V).prod I) 𝓘(ℝ, E') ∞
        (fun r : V × M => h (r.1, invFunOn q W r.2)) p :=
      hh.contMDiff.contMDiffAt.comp p h2
    have hzW : h (p.1, invFunOn q W p.2) ∈ W := by
      rw [← hzp, hinj.leftInvOn_invFunOn hz]
      exact hmaps p.1 z hz
    have h4 : ContMDiffAt (𝓘(ℝ, V).prod I) I ∞
        (fun r : V × M => q (h (r.1, invFunOn q W r.2))) p :=
      ContMDiffAt.comp p (hq _ hzW).contMDiffAt h3
    refine h4.congr_of_eventuallyEq ?_
    filter_upwards [hmem] with r hr
    rw [implantOn, if_pos hr.2]
  · have hp' : p.2 ∉ q '' C := fun ⟨z, hz, hzp⟩ => hp ⟨z, hCW hz, hzp⟩
    have hmem : (univ : Set V) ×ˢ (q '' C)ᶜ ∈ 𝓝 p :=
      (isOpen_univ.prod hCc.isOpen_compl).mem_nhds ⟨mem_univ _, hp'⟩
    refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [hmem] with r hr
    exact implantOn_of_notMem_image hinj (hid r.1) hr.2

/-- The implant of a map which is a local diffeomorphism at every point, preserves `W` and is
the identity outside the compact subset `C` of `W`, is a local diffeomorphism at every point. -/
theorem isLocalDiffeomorphAt_implantOn (hW : IsOpen W)
    (hq : ∀ z ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, E') I n q z) (hinj : InjOn q W) {C : Set E'}
    (hC : IsCompact C) (hCW : C ⊆ W) {h : E' → E'}
    (hh : ∀ z, IsLocalDiffeomorphAt 𝓘(ℝ, E') 𝓘(ℝ, E') n h z) (hid : ∀ z ∉ C, h z = z)
    (hmaps : MapsTo h W W) (x : M) : IsLocalDiffeomorphAt I I n (implantOn q W h) x := by
  by_cases hx : x ∈ q '' W
  · obtain ⟨z, hz, rfl⟩ := hx
    have h1 : IsLocalDiffeomorphAt I 𝓘(ℝ, E') n (invFunOn q W) (q z) :=
      isLocalDiffeomorphAt_invFunOn hW hinj hz (hq z hz)
    have hz' : invFunOn q W (q z) = z := hinj.leftInvOn_invFunOn hz
    have h2 : IsLocalDiffeomorphAt I 𝓘(ℝ, E') n (h ∘ invFunOn q W) (q z) :=
      IsLocalDiffeomorphAt.comp 𝓘(ℝ, E') E' h1 (g := h) (by rw [hz']; exact hh z)
    have h3 : IsLocalDiffeomorphAt I I n (q ∘ (h ∘ invFunOn q W)) (q z) :=
      IsLocalDiffeomorphAt.comp I M h2 (g := q) (by
        change IsLocalDiffeomorphAt 𝓘(ℝ, E') I n q (h (invFunOn q W (q z)))
        rw [hz']
        exact hq _ (hmaps hz))
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq h3 ?_
    exact (implantOn_eventuallyEq hW hq h (mem_image_of_mem q hz)).symm
  · have hx' : x ∉ q '' C := fun ⟨z, hz, hzx⟩ => hx ⟨z, hCW hz, hzx⟩
    have hCc : IsClosed (q '' C) := isClosed_image_of_isLocalDiffeomorphAt hq hC hCW
    have hid' : IsLocalDiffeomorphAt I I n (id : M → M) x :=
      (Diffeomorph.refl I M n).isLocalDiffeomorph x
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq hid' ?_
    filter_upwards [hCc.isOpen_compl.mem_nhds hx'] with y hy
    exact (implantOn_of_notMem_image hinj hid hy).symm

end Manifold
