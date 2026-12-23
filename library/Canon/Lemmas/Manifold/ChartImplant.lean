/-
Implanting self-maps of a vector space into a manifold along an open smooth parametrisation.
-/
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Implanting maps of a vector space along a parametrisation

Let `ψ : E' → M` be a smooth map of a normed space into a manifold with open image, and `g` a left
inverse of `ψ` which is smooth at the points of the image: `ψ` is the inverse of a chart of `M`
defined on the whole of `E'`.  A self-map `h` of `E'` defines a self-map of `M`: read `h` through
`ψ` on the image of `ψ`, and take the identity elsewhere.  If `h` is the identity outside a compact
set, this map is as smooth as `h`, and a smooth family of diffeomorphisms of `E'` which are the
identity outside one compact set gives a smooth family of diffeomorphisms of `M`.

## Main definitions and results

* `Manifold.implant ψ g h`: the implanted map.
* `Manifold.contMDiff_implant`: the implant of a smooth family of maps which are the identity
  outside a compact set is smooth in the parameter and the point together, when `M` is Hausdorff.
* `Manifold.exists_diffeomorph_implant`: the implants of a smooth family of maps with smooth
  inverses, the identity outside a compact set, form a smooth family of diffeomorphisms of `M`.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Manifold

section Defs

variable {M E' : Type*}

open Classical in
/-- The self-map of `M` which on the image of the parametrisation `ψ` reads as the self-map `h`
of the vector space, `ψ q ↦ ψ (h q)`, where `g` is the left inverse of `ψ`, and which is the
identity outside the image of `ψ`. -/
def implant (ψ : E' → M) (g : M → E') (h : E' → E') (x : M) : M :=
  if x ∈ range ψ then ψ (h (g x)) else x

variable {ψ : E' → M} {g : M → E'}

/-- On the image of the parametrisation the implanted map is the given map read through the
parametrisation and its left inverse. -/
theorem implant_of_mem (h : E' → E') {x : M} (hx : x ∈ range ψ) :
    implant ψ g h x = ψ (h (g x)) :=
  if_pos hx

/-- Outside the image of the parametrisation the implanted map is the identity. -/
theorem implant_of_notMem (h : E' → E') {x : M} (hx : x ∉ range ψ) : implant ψ g h x = x :=
  if_neg hx

/-- The implanted map at a point of the image of the parametrisation. -/
theorem implant_apply (hg : ∀ q, g (ψ q) = q) (h : E' → E') (q : E') :
    implant ψ g h (ψ q) = ψ (h q) := by
  rw [implant_of_mem h (mem_range_self q), hg]

/-- The implant of a map which is the identity outside a set `C` is the identity outside the
image of `C`. -/
theorem implant_of_notMem_image (hg : ∀ q, g (ψ q) = q) {C : Set E'} {h : E' → E'}
    (hh : ∀ q ∉ C, h q = q) {x : M} (hx : x ∉ ψ '' C) : implant ψ g h x = x := by
  by_cases hxr : x ∈ range ψ
  · obtain ⟨q, rfl⟩ := hxr
    rw [implant_apply hg, hh q fun hq => hx (mem_image_of_mem ψ hq)]
  · exact implant_of_notMem h hxr

/-- Implanting a map and then a left inverse of it gives the identity. -/
theorem implant_implant (hg : ∀ q, g (ψ q) = q) {h h' : E' → E'} (hinv : ∀ q, h' (h q) = q)
    (x : M) : implant ψ g h' (implant ψ g h x) = x := by
  by_cases hxr : x ∈ range ψ
  · obtain ⟨q, rfl⟩ := hxr
    rw [implant_apply hg, implant_apply hg, hinv]
  · rw [implant_of_notMem h hxr, implant_of_notMem h' hxr]

end Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ψ : E' → M} {g : M → E'}

/-- The implant of a smooth family of self-maps of the vector space, each the identity outside
the compact set `C`, is smooth in the parameter and the point together. -/
theorem contMDiff_implant [T2Space M] (hψ : ContMDiff 𝓘(ℝ, E') I ∞ ψ) (hr : IsOpen (range ψ))
    (hg : ∀ q, g (ψ q) = q) (hgs : ∀ x ∈ range ψ, ContMDiffAt I 𝓘(ℝ, E') ∞ g x) {C : Set E'}
    (hC : IsCompact C) {h : V × E' → E'} (hh : ContDiff ℝ ∞ h)
    (hid : ∀ v, ∀ q ∉ C, h (v, q) = q) :
    ContMDiff (𝓘(ℝ, V).prod I) I ∞
      (fun p : V × M => implant ψ g (fun q => h (p.1, q)) p.2) := by
  have hCc : IsClosed (ψ '' C) := (hC.image hψ.continuous).isClosed
  intro p
  by_cases hp : p.2 ∈ range ψ
  · have hmem : (univ : Set V) ×ˢ range ψ ∈ 𝓝 p :=
      (isOpen_univ.prod hr).mem_nhds ⟨mem_univ _, hp⟩
    have h1 : ContMDiffAt (𝓘(ℝ, V).prod I) 𝓘(ℝ, E') ∞ (fun q : V × M => g q.2) p :=
      (hgs p.2 hp).comp p contMDiffAt_snd
    have h2 : ContMDiffAt (𝓘(ℝ, V).prod I) 𝓘(ℝ, V × E') ∞ (fun q : V × M => (q.1, g q.2)) p :=
      contMDiffAt_fst.prodMk_space h1
    have h3 : ContMDiffAt (𝓘(ℝ, V).prod I) 𝓘(ℝ, E') ∞ (fun q : V × M => h (q.1, g q.2)) p :=
      hh.contMDiff.contMDiffAt.comp p h2
    have h4 : ContMDiffAt (𝓘(ℝ, V).prod I) I ∞ (fun q : V × M => ψ (h (q.1, g q.2))) p :=
      hψ.contMDiffAt.comp p h3
    refine h4.congr_of_eventuallyEq ?_
    filter_upwards [hmem] with q hq
    exact implant_of_mem _ hq.2
  · have hp' : p.2 ∉ ψ '' C := fun ⟨q, _, hq⟩ => hp ⟨q, hq⟩
    have hmem : (univ : Set V) ×ˢ (ψ '' C)ᶜ ∈ 𝓝 p :=
      (isOpen_univ.prod hCc.isOpen_compl).mem_nhds ⟨mem_univ _, hp'⟩
    refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [hmem] with q hq
    exact implant_of_notMem_image hg (hid q.1) hq.2

/-- **Implanting a family of diffeomorphisms.**  Let `ψ` be a smooth map of the vector space `E'`
into the Hausdorff manifold `M` with open image and with a left inverse `g` which is smooth on
the image.  Let `h (v, ·)` be a smooth family of self-maps of `E'`, each with a smooth inverse and
each the identity outside the compact set `C`.  Then the implanted maps form a smooth family of
diffeomorphisms of `M`. -/
theorem exists_diffeomorph_implant [T2Space M] (hψ : ContMDiff 𝓘(ℝ, E') I ∞ ψ)
    (hr : IsOpen (range ψ)) (hg : ∀ q, g (ψ q) = q)
    (hgs : ∀ x ∈ range ψ, ContMDiffAt I 𝓘(ℝ, E') ∞ g x) {C : Set E'} (hC : IsCompact C)
    {h : V × E' → E'} (hh : ContDiff ℝ ∞ h) (hid : ∀ v, ∀ q ∉ C, h (v, q) = q)
    (hinv : ∀ v, ∃ k : E' → E', ContDiff ℝ ∞ k ∧ LeftInverse k (fun q => h (v, q)) ∧
      RightInverse k (fun q => h (v, q))) :
    ∃ φ : V → M ≃ₘ⟮I, I⟯ M, ContMDiff (𝓘(ℝ, V).prod I) I ∞ (fun p : V × M => φ p.1 p.2) ∧
      ∀ v x, φ v x = implant ψ g (fun q => h (v, q)) x := by
  choose k hk hkl hkr using hinv
  have hkid : ∀ v, ∀ q ∉ C, k v q = q := fun v q hq => by
    have h1 : k v (h (v, q)) = q := hkl v q
    rwa [hid v q hq] at h1
  have hjoint := contMDiff_implant (I := I) hψ hr hg hgs hC hh hid
  have hto : ∀ v, ContMDiff I I ∞ (implant ψ g fun q => h (v, q)) := fun v =>
    hjoint.comp (contMDiff_const.prodMk contMDiff_id)
  have hinv' : ∀ v, ContMDiff I I ∞ (implant ψ g (k v)) := fun v => by
    have h1 := contMDiff_implant (I := I) (V := V) hψ hr hg hgs hC
      (h := fun p : V × E' => k v p.2) ((hk v).comp contDiff_snd) fun _ q hq => hkid v q hq
    exact h1.comp (contMDiff_const (c := (0 : V))|>.prodMk contMDiff_id)
  exact ⟨fun v =>
    { toFun := implant ψ g fun q => h (v, q)
      invFun := implant ψ g (k v)
      left_inv := implant_implant hg (hkl v)
      right_inv := implant_implant hg (hkr v)
      contMDiff_toFun := hto v
      contMDiff_invFun := hinv' v }, hjoint, fun _ _ => rfl⟩

end Manifold
