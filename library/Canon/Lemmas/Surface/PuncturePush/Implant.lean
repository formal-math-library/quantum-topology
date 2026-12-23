/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.CollaredDomain
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.SupportedDiffeomorph
import Canon.Lemmas.Surface.PuncturePush.Plane

/-!
# Pushing a manifold off a point of a box

A *box* in a manifold `M` is an open subset `W` with coordinates `g : W → (0, 3) × (-1, 1)`,
a diffeomorphism with inverse `c`, such that the image under `c` of the part
`(0, 2] × [-1 / 2, 1 / 2]` of the rectangle is closed in `M`.  The box is open towards `x = 0`:
there it runs out of the manifold, for instance into a puncture.

The pushes of the rectangle (`Surface.PuncturePush.push`), read in the box and continued by the
identity, are self-maps of `M` that depend smoothly on the time.  Each of them is injective
with invertible differential and preserves every orientation, the first one is the identity,
and the last one misses the point `c (1 / 4, 0)` of the box.

## Main definitions

* `Surface.PuncturePush.IsBox I W c g`: the hypotheses on a box.
* `Surface.PuncturePush.implant W c g t`: the push at time `t`, read in the box.

## Main statements

* `Surface.PuncturePush.IsBox.contMDiff_implant`: smoothness in the time and the point.
* `Surface.PuncturePush.IsBox.implant_injective`,
  `Surface.PuncturePush.IsBox.preserves_implant`: each push is injective and preserves
  orientation.
* `Surface.PuncturePush.IsBox.implant_zero`, `Surface.PuncturePush.IsBox.implant_one_ne`: the
  first push is the identity, the last one misses a point.
* `Surface.PuncturePush.IsBox.implant_of_notMem_core`: the pushes fix the points off the closed
  part of the box.
-/

open Set Function Filter
open scoped ContDiff Manifold Topology

noncomputable section

namespace Surface.PuncturePush

/-- The open rectangle `(0, 3) × (-1, 1)`, the domain of the coordinates of a box. -/
def rect : Set (ℝ × ℝ) :=
  Ioo 0 3 ×ˢ Ioo (-1) 1

/-- The part `(0, 2] × [-1 / 2, 1 / 2]` of the rectangle, off which the pushes are the
identity. -/
def core : Set (ℝ × ℝ) :=
  Ioc 0 2 ×ˢ Icc (-(1 / 2)) (1 / 2)

/-- The rectangle is open. -/
theorem isOpen_rect : IsOpen rect :=
  isOpen_Ioo.prod isOpen_Ioo

/-- The closed part lies in the rectangle. -/
theorem core_subset_rect : core ⊆ rect := by
  rintro y ⟨⟨h1, h2⟩, h3, h4⟩
  refine ⟨⟨h1, by linarith⟩, by linarith, by linarith⟩

/-- The point `(1 / 4, 0)` lies in the rectangle. -/
theorem quarter_mem_rect : ((1 / 4 : ℝ), (0 : ℝ)) ∈ rect :=
  ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩

/-- The time of a push, the smooth transition of the parameter, lies in `[0, 1]`. -/
theorem smoothTransition_mem_Icc (t : ℝ) : Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩

section Implant

variable {M : Type*}

open Classical in
/-- The push at time `t` read in a box: a point `z` of the box `W` goes to the point whose
coordinates are the push, at the time `Real.smoothTransition t`, of the coordinates of `z`, and
the other points stay where they are. -/
def implant (W : Set M) (c : ℝ × ℝ → M) (g : M → ℝ × ℝ) (t : ℝ) (z : M) : M :=
  if z ∈ W then c (push (Real.smoothTransition t) (g z)) else z

variable {W : Set M} {c : ℝ × ℝ → M} {g : M → ℝ × ℝ}

/-- The implanted push at a point of the box. -/
theorem implant_of_mem {z : M} (hz : z ∈ W) (t : ℝ) :
    implant W c g t z = c (push (Real.smoothTransition t) (g z)) :=
  if_pos hz

/-- The implanted push fixes the points outside the box. -/
theorem implant_of_notMem {z : M} (hz : z ∉ W) (t : ℝ) : implant W c g t z = z :=
  if_neg hz

end Implant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- The open subset `W` of the manifold `M` is a *box* with the coordinates `g` and the
parametrisation `c`: the maps `g : W → (0, 3) × (-1, 1)` and `c` in the other direction are
smooth and inverse to each other, and the image under `c` of the part
`(0, 2] × [-1 / 2, 1 / 2]` of the rectangle is closed in `M`. -/
structure IsBox (W : Set M) (c : ℝ × ℝ → M) (g : M → ℝ × ℝ) : Prop where
  isOpen : IsOpen W
  contMDiffOn_param : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ c rect
  contMDiffOn_coord : ContMDiffOn I 𝓘(ℝ, ℝ × ℝ) ∞ g W
  mapsTo_param : MapsTo c rect W
  mapsTo_coord : MapsTo g W rect
  left_inv : ∀ y ∈ rect, g (c y) = y
  right_inv : ∀ z ∈ W, c (g z) = z
  isClosed : IsClosed (c '' core)

variable {W : Set M} {c : ℝ × ℝ → M} {g : M → ℝ × ℝ}

namespace IsBox

/-- The closed part of a box lies in the box. -/
theorem image_core_subset (h : IsBox I W c g) : c '' core ⊆ W :=
  image_subset_iff.2 fun _ hy => h.mapsTo_param (core_subset_rect hy)

/-- The implanted pushes fix the points off the closed part of the box. -/
theorem implant_of_notMem_core (h : IsBox I W c g) (t : ℝ) {z : M} (hz : z ∉ c '' core) :
    implant W c g t z = z := by
  by_cases hW : z ∈ W
  · rw [implant_of_mem hW]
    have hg := h.mapsTo_coord hW
    have hn : g z ∉ Iio (2 : ℝ) ×ˢ Ioo (-(1 / 2) : ℝ) (1 / 2) := fun hc =>
      hz ⟨g z, ⟨⟨hg.1.1, hc.1.le⟩, hc.2.1.le, hc.2.2.le⟩, h.right_inv z hW⟩
    rw [push_of_notMem _ hn, h.right_inv z hW]
  · exact implant_of_notMem hW t

/-- The first implanted push is the identity. -/
theorem implant_zero (h : IsBox I W c g) (z : M) : implant W c g 0 z = z := by
  by_cases hW : z ∈ W
  · rw [implant_of_mem hW, Real.smoothTransition.zero, push_zero, h.right_inv z hW]
  · exact implant_of_notMem hW 0

/-- An implanted push maps the box to itself and its complement to itself. -/
theorem implant_mem_iff (h : IsBox I W c g) (t : ℝ) {z : M} :
    implant W c g t z ∈ W ↔ z ∈ W := by
  by_cases hW : z ∈ W
  · rw [implant_of_mem hW]
    exact iff_of_true
      (h.mapsTo_param (push_mem_rect (smoothTransition_mem_Icc t) (h.mapsTo_coord hW))) hW
  · rw [implant_of_notMem hW]

/-- Every implanted push is injective. -/
theorem implant_injective (h : IsBox I W c g) (t : ℝ) : Injective (implant W c g t) := by
  intro z z' hzz
  by_cases hW : z ∈ W
  · have hW' : z' ∈ W := by
      rw [← h.implant_mem_iff t, ← hzz, h.implant_mem_iff t]
      exact hW
    rw [implant_of_mem hW, implant_of_mem hW'] at hzz
    have h1 := push_mem_rect (smoothTransition_mem_Icc t) (h.mapsTo_coord hW)
    have h2 := push_mem_rect (smoothTransition_mem_Icc t) (h.mapsTo_coord hW')
    have h3 : push (Real.smoothTransition t) (g z) = push (Real.smoothTransition t) (g z') := by
      rw [← h.left_inv _ h1, hzz, h.left_inv _ h2]
    have h4 := push_injective (smoothTransition_mem_Icc t) h3
    rw [← h.right_inv z hW, h4, h.right_inv z' hW']
  · have hW' : z' ∉ W := by
      rw [← h.implant_mem_iff t, ← hzz, h.implant_mem_iff t]
      exact hW
    rwa [implant_of_notMem hW, implant_of_notMem hW'] at hzz

/-- The last implanted push misses the point `c (1 / 4, 0)` of the box. -/
theorem implant_one_ne (h : IsBox I W c g) (z : M) : implant W c g 1 z ≠ c (1 / 4, 0) := by
  intro hz
  by_cases hW : z ∈ W
  · rw [implant_of_mem hW, Real.smoothTransition.one] at hz
    have h1 := push_mem_rect (t := 1) ⟨zero_le_one, le_rfl⟩ (h.mapsTo_coord hW)
    have h3 : push 1 (g z) = (1 / 4, 0) := by
      rw [← h.left_inv _ h1, hz, h.left_inv _ quarter_mem_rect]
    exact push_one_ne (h.mapsTo_coord hW).1.1 h3
  · rw [implant_of_notMem hW] at hz
    exact hW (hz ▸ h.mapsTo_param quarter_mem_rect)

/-- The implanted pushes are smooth in the time and the point together. -/
theorem contMDiff_implant (h : IsBox I W c g) :
    ContMDiff (𝓘(ℝ).prod I) I ∞ fun p : ℝ × M => implant W c g p.1 p.2 := by
  intro p
  by_cases hW : p.2 ∈ W
  · have hmem : {q : ℝ × M | q.2 ∈ W} ∈ 𝓝 p :=
      (h.isOpen.preimage continuous_snd).mem_nhds hW
    have hev : (fun q : ℝ × M => implant W c g q.1 q.2) =ᶠ[𝓝 p]
        c ∘ fun q : ℝ × M => push (Real.smoothTransition q.1) (g q.2) :=
      Filter.eventually_of_mem hmem fun q (hq : q.2 ∈ W) => implant_of_mem hq q.1
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
    have hg : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ, ℝ × ℝ) ∞ (g ∘ Prod.snd) p :=
      ContMDiffAt.comp p (h.contMDiffOn_coord.contMDiffAt (h.isOpen.mem_nhds hW))
        contMDiffAt_snd
    have hτ : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Real.smoothTransition ∘ Prod.fst) p :=
      ContMDiffAt.comp p Real.smoothTransition.contDiff.contMDiff.contMDiffAt contMDiffAt_fst
    have hin : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ, ℝ × ℝ) ∞
        ((fun r : ℝ × ℝ × ℝ => push r.1 r.2) ∘
          fun q : ℝ × M => ((Real.smoothTransition ∘ Prod.fst) q, (g ∘ Prod.snd) q)) p :=
      ContMDiffAt.comp p contDiff_push.contMDiff.contMDiffAt (hτ.prodMk_space hg)
    have hc : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ c (push (Real.smoothTransition p.1) (g p.2)) :=
      h.contMDiffOn_param.contMDiffAt (isOpen_rect.mem_nhds
        (push_mem_rect (smoothTransition_mem_Icc _) (h.mapsTo_coord hW)))
    exact ContMDiffAt.comp p hc hin
  · have hz : p.2 ∉ c '' core := fun hc => hW (h.image_core_subset hc)
    have hmem : {q : ℝ × M | q.2 ∉ c '' core} ∈ 𝓝 p :=
      (h.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds hz
    have hev : (fun q : ℝ × M => implant W c g q.1 q.2) =ᶠ[𝓝 p] Prod.snd :=
      Filter.eventually_of_mem hmem fun q (hq : q.2 ∉ c '' core) =>
        h.implant_of_notMem_core q.1 hq
    exact contMDiffAt_snd.congr_of_eventuallyEq hev

/-- Every implanted push is smooth. -/
theorem contMDiff_implant_apply (h : IsBox I W c g) (t : ℝ) :
    ContMDiff I I ∞ (implant W c g t) :=
  h.contMDiff_implant.comp (contMDiff_const.prodMk contMDiff_id)

/-- The differential of an implanted push is invertible at the points of the box. -/
theorem bijective_mfderiv_implant (h : IsBox I W c g) (t : ℝ) {z : M} (hz : z ∈ W) :
    Bijective (mfderiv I I (implant W c g t) z) := by
  have hτ := smoothTransition_mem_Icc t
  have hy : g z ∈ rect := h.mapsTo_coord hz
  have hy' : push (Real.smoothTransition t) (g z) ∈ rect := push_mem_rect hτ hy
  have hgd : ∀ z' ∈ W, MDifferentiableAt I 𝓘(ℝ, ℝ × ℝ) g z' := fun z' hz' =>
    (h.contMDiffOn_coord.contMDiffAt (h.isOpen.mem_nhds hz')).mdifferentiableAt (by simp)
  have hcd : ∀ y ∈ rect, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I c y := fun y hy =>
    (h.contMDiffOn_param.contMDiffAt (isOpen_rect.mem_nhds hy)).mdifferentiableAt (by simp)
  have hgc : ∀ y ∈ rect, ∀ᶠ y' in 𝓝 y, g (c y') = y' := fun y hy =>
    Filter.eventually_of_mem (isOpen_rect.mem_nhds hy) h.left_inv
  have hcg : ∀ z' ∈ W, ∀ᶠ z'' in 𝓝 z', c (g z'') = z'' := fun z' hz' =>
    Filter.eventually_of_mem (h.isOpen.mem_nhds hz') h.right_inv
  have Bg : Bijective (mfderiv I 𝓘(ℝ, ℝ × ℝ) g z) :=
    Manifold.bijective_mfderiv_of_inverse (hgd z hz) (hcd _ hy) (hcg z hz) (hgc _ hy)
  have Bc : Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) I c (push (Real.smoothTransition t) (g z))) :=
    Manifold.bijective_mfderiv_of_inverse (hcd _ hy') (hgd _ (h.mapsTo_param hy')) (hgc _ hy')
      (hcg _ (h.mapsTo_param hy'))
  have hpd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (push (Real.smoothTransition t)) (g z) :=
    (contDiff_push_apply _).contMDiff.mdifferentiable (by simp) _
  have Bp : Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (push (Real.smoothTransition t)) (g z)) := by
    rw [mfderiv_eq_fderiv]
    exact bijective_fderiv_push hτ _
  have hev : implant W c g t =ᶠ[𝓝 z] c ∘ (push (Real.smoothTransition t) ∘ g) :=
    Filter.eventually_of_mem (h.isOpen.mem_nhds hz) fun z' hz' => implant_of_mem hz' t
  rw [hev.mfderiv_eq, mfderiv_comp z (hcd _ hy') (hpd.comp z (hgd z hz)),
    mfderiv_comp z hpd (hgd z hz)]
  exact Bc.comp (Bp.comp Bg)

/-- Every implanted push preserves every orientation of the manifold. -/
theorem preserves_implant [FiniteDimensional ℝ E] [IsManifold I ∞ M] (h : IsBox I W c g)
    (o : Manifold.Orientation I M) (t : ℝ) : o.Preserves o (implant W c g t) := by
  have hnear : ∀ z, z ∉ c '' core → o.PreservesAt o (implant W c g t) z := fun z hz =>
    o.preservesAt_of_eventuallyEq_id (Filter.eventually_of_mem
      (h.isClosed.isOpen_compl.mem_nhds hz) fun z' hz' => h.implant_of_notMem_core t hz')
  have hx₀ : ((5 / 2 : ℝ), (0 : ℝ)) ∈ rect :=
    ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  intro z
  by_cases hz : z ∈ W
  · have hpre : IsPreconnected W := by
      have hW : W = c '' rect :=
        subset_antisymm (fun z hz => ⟨g z, h.mapsTo_coord hz, h.right_inv z hz⟩)
          (image_subset_iff.2 h.mapsTo_param)
      rw [hW]
      exact ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected.image _
        h.contMDiffOn_param.continuousOn
    refine Manifold.Orientation.PreservesAt.of_isPreconnected hpre
      (fun z' _ => ((h.contMDiff_implant_apply t).contMDiffAt).of_le (by simp))
      (fun z' hz' => h.bijective_mfderiv_implant t hz') (h.mapsTo_param hx₀) (hnear _ ?_) hz
    rintro ⟨y, hy, hyx⟩
    have hy' : y = (5 / 2, 0) := by
      rw [← h.left_inv y (core_subset_rect hy), hyx, h.left_inv _ hx₀]
    rw [hy'] at hy
    have := hy.1.2
    norm_num at this
  · exact hnear z fun hc => hz (h.image_core_subset hc)

end IsBox

end Surface.PuncturePush
