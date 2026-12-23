/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.ImplantOn

/-!
# Implanting maps into a manifold along a parametrisation

Let `W` be an open set of a normed space `E'` and `q : E' → M` a map into a manifold which on `W`
is injective and a local diffeomorphism.  A map `G : E' → M` defines a self-map of `M`: the map
`q z ↦ G z` on `q '' W`, and the identity elsewhere.  If `G` agrees with `q` outside a compact
subset of `W`, this map is as smooth as `G`, also in families.

This is the form of `Manifold.implantOn` for maps which do not preserve the image of the
parametrisation: `Manifold.implantOn q W h = Manifold.implantMapOn q W (q ∘ h)`.

## Main definitions and results

* `Manifold.implantMapOn q W G`: the implanted map.
* `Manifold.contMDiff_implantMapOn`: the implant of a smooth family of maps which agree with the
  parametrisation outside a compact subset of `W` is smooth in the parameter and the point
  together, when `M` is Hausdorff.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Manifold

section Defs

variable {M E' : Type*} [Nonempty E']

open Classical in
/-- The self-map of `M` which on the image of the set `W` under the parametrisation `q` is the
map `G` read through the parametrisation, `q z ↦ G z`, and which is the identity outside that
image. -/
def implantMapOn (q : E' → M) (W : Set E') (G : E' → M) (x : M) : M :=
  if x ∈ q '' W then G (invFunOn q W x) else x

variable {q : E' → M} {W : Set E'}

/-- Outside the image of `W` the implanted map is the identity. -/
theorem implantMapOn_of_notMem (G : E' → M) {x : M} (hx : x ∉ q '' W) :
    implantMapOn q W G x = x :=
  if_neg hx

/-- At the image of a point of `W` the implanted map is the given map. -/
theorem implantMapOn_apply (hinj : InjOn q W) (G : E' → M) {z : E'} (hz : z ∈ W) :
    implantMapOn q W G (q z) = G z := by
  rw [implantMapOn, if_pos (mem_image_of_mem q hz), hinj.leftInvOn_invFunOn hz]

/-- The implant of a map which agrees with the parametrisation outside a subset `C` of `W` is
the identity outside the image of `C`. -/
theorem implantMapOn_of_notMem_image (hinj : InjOn q W) {C : Set E'} {G : E' → M}
    (hG : ∀ z ∈ W, z ∉ C → G z = q z) {x : M} (hx : x ∉ q '' C) : implantMapOn q W G x = x := by
  by_cases hxW : x ∈ q '' W
  · obtain ⟨z, hz, rfl⟩ := hxW
    rw [implantMapOn_apply hinj G hz, hG z hz fun hzC => hx (mem_image_of_mem q hzC)]
  · exact implantMapOn_of_notMem G hxW

/-- The implant of the parametrisation is the identity. -/
theorem implantMapOn_self (hinj : InjOn q W) (x : M) : implantMapOn q W q x = x :=
  implantMapOn_of_notMem_image (C := ∅) hinj (fun _ _ _ => rfl) (by simp)

end Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {q : E' → M} {W : Set E'}

/-- The implant of a family of maps which is smooth at the points of `W`, in the parameter and
the point together, and agrees with the parametrisation outside the compact subset `C` of `W`,
is smooth in the parameter and the point together. -/
theorem contMDiff_implantMapOn [T2Space M] (hW : IsOpen W)
    (hq : ∀ z ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, E') I ∞ q z) (hinj : InjOn q W) {C : Set E'}
    (hC : IsCompact C) (hCW : C ⊆ W) {G : V × E' → M}
    (hG : ∀ v, ∀ z ∈ W, ContMDiffAt 𝓘(ℝ, V × E') I ∞ G (v, z))
    (hid : ∀ v, ∀ z ∈ W, z ∉ C → G (v, z) = q z) :
    ContMDiff (𝓘(ℝ, V).prod I) I ∞
      (fun p : V × M => implantMapOn q W (fun z => G (p.1, z)) p.2) := by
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
    have hzW : invFunOn q W p.2 ∈ W := by
      rw [← hzp, hinj.leftInvOn_invFunOn hz]
      exact hz
    have h4 : ContMDiffAt (𝓘(ℝ, V).prod I) I ∞
        (fun r : V × M => G (r.1, invFunOn q W r.2)) p :=
      ContMDiffAt.comp p (hG p.1 _ hzW) h2
    refine h4.congr_of_eventuallyEq ?_
    filter_upwards [hmem] with r hr
    rw [implantMapOn, if_pos hr.2]
  · have hp' : p.2 ∉ q '' C := fun ⟨z, hz, hzp⟩ => hp ⟨z, hCW hz, hzp⟩
    have hmem : (univ : Set V) ×ˢ (q '' C)ᶜ ∈ 𝓝 p :=
      (isOpen_univ.prod hCc.isOpen_compl).mem_nhds ⟨mem_univ _, hp'⟩
    refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [hmem] with r hr
    exact implantMapOn_of_notMem_image hinj (hid r.1) hr.2

end Manifold
