/-
The twisted thickening of a mapping torus: a bundle of intervals over the mapping torus of a
diffeomorphism, whose monodromy reflects the interval.
-/
import Canon.Manifold.IBundle
import Canon.Manifold3.MappingTorus
import Canon.Lemmas.Manifold3.MappingTorus.Basic
import Canon.Lemmas.Manifold3.MappingTorus.Smooth
import Canon.Lemmas.Topology.MappingTorus.Bundle
import Canon.Lemmas.Manifold.IntervalBundle
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Bordism.Interval
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Surface.TorusOrientation

/-!
# The twisted thickening of a mapping torus

Let `f` be a diffeomorphism of a manifold `S`.  The map `(x, u) ↦ (f x, 1 - u)` is a
diffeomorphism of `S × [0, 1]`, the *twist* of `f`, and its mapping torus is a bundle of intervals
over the mapping torus of `f`: the class of `((x, u), t)` is sent to the class of `(x, t)`.  Going
once around the mapping torus reflects the interval, so the bundle is twisted; the points at
height `1/2` form its zero section.

When `f` reverses an orientation of `S`, the mapping torus of `f` is not orientable, while the
twist of `f` preserves the product orientation of `S × [0, 1]`, so that the thickening is
oriented: it is the orientable bundle of intervals over a non-orientable manifold.

## Main definitions

* `MappingTorusB.twist f`: the diffeomorphism `(x, u) ↦ (f x, 1 - u)` of `S × [0, 1]`.
* `MappingTorusB.thickeningProj f`, `MappingTorusB.thickeningZero f`: the projection of the
  mapping torus of the twist onto the mapping torus of `f`, and its zero section.
* `MappingTorusB.thickeningTriv f s`: the local trivialisation over the image of the strip
  `S × (s, s + 1)`.
* `Manifold.KleinSurface`, `Manifold.KleinThickening`: the Klein bottle, the mapping torus of the
  inversion of the circle, and its twisted thickening, with the projection
  `Manifold.KleinThickening.proj` and the orientation `Manifold.KleinThickening.orientation`.

## Main results

* `MappingTorusB.isIBundleWithZeroSection_thickening`: the projection and the zero section form a
  smooth bundle of intervals with zero section.
* `MappingTorusB.preserves_twist`: the twist of an orientation-reversing diffeomorphism preserves
  the product orientation.
* `MappingTorusB.thickeningProj_not_injective`: the projection is not injective.
* `MappingTorusB.not_isOrientable_of_reverses`: the mapping torus of a diffeomorphism which
  reverses an orientation of a connected manifold is not orientable.
* `Manifold.KleinThickening.isIBundleWithZeroSection`, `Manifold.KleinSurface.not_isOrientable`,
  `Manifold.KleinSurface.boundary_eq_empty`: the twisted thickening is a bundle of intervals over
  the Klein bottle, a closed surface which is not orientable.
-/

open scoped Manifold ContDiff Topology
open Set Bundle

noncomputable section

namespace MappingTorusB

section Topological

variable {X : Type*} [TopologicalSpace X] (φ : X ≃ₜ X)

/-- The part of the mapping torus of `φ` which is the image of the open strip
`X × (s, s + 1)`. -/
def stripSet (s : ℝ) : Set (MappingTorusB φ) :=
  mk φ '' {a : X × ℝ | a.2 ∈ Ioo s (s + 1)}

/-- The image of an open strip is open in the mapping torus. -/
theorem isOpen_stripSet (s : ℝ) : IsOpen (stripSet φ s) :=
  isOpenMap_mk φ _ (isOpen_Ioo.preimage continuous_snd)

/-- A point lies in the image of the open strip `X × (s, s + 1)` if and only if its
representative in the strip `X × [s, s + 1)` does not lie at the height `s`. -/
theorem mem_stripSet_iff {s : ℝ} {b : MappingTorusB φ} :
    b ∈ stripSet φ s ↔ ((isPresentation_mk φ).rep s b).2 ∈ Ioo s (s + 1) := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [(isPresentation_mk φ).rep_apply ⟨ha.1.le, ha.2⟩]
    exact ha
  · intro h
    exact ⟨_, h, (isPresentation_mk φ).apply_rep s b⟩

/-- Every point of the mapping torus lies in the image of some open strip. -/
theorem exists_mem_stripSet (b : MappingTorusB φ) : ∃ s : ℝ, b ∈ stripSet φ s := by
  obtain ⟨a, rfl⟩ := mk_surjective φ b
  exact ⟨a.2 - 1 / 2, a, ⟨by linarith, by linarith⟩, rfl⟩

end Topological

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The twist of a diffeomorphism `f` of `S`: the diffeomorphism `(x, u) ↦ (f x, 1 - u)` of
`S × [0, 1]`. -/
def twist (f : S ≃ₘ^∞⟮J, J⟯ S) :
    (S × unitInterval) ≃ₘ^∞⟮J.prod (𝓡∂ 1), J.prod (𝓡∂ 1)⟯ (S × unitInterval) :=
  f.prodCongr BordismB.intervalFlip

/-- The twist of `f` sends `(x, u)` to `(f x, 1 - u)`. -/
theorem twist_apply (f : S ≃ₘ^∞⟮J, J⟯ S) (a : S × unitInterval) :
    twist f a = (f a.1, unitInterval.symm a.2) :=
  rfl

/-- The projection of the mapping torus of the twist of `f` onto the mapping torus of `f`: the
class of `((x, u), t)` goes to the class of `(x, t)`. -/
def thickeningProj (f : S ≃ₘ^∞⟮J, J⟯ S) :
    MappingTorusB (twist f).toHomeomorph → MappingTorusB f.toHomeomorph :=
  lift (twist f).toHomeomorph
    (fun a : (S × unitInterval) × ℝ => mk f.toHomeomorph (a.1.1, a.2))
    fun a => mk_apply_add_one f.toHomeomorph a.1.1 a.2

/-- The projection sends the class of `((x, u), t)` to the class of `(x, t)`. -/
theorem thickeningProj_mk (f : S ≃ₘ^∞⟮J, J⟯ S) (a : (S × unitInterval) × ℝ) :
    thickeningProj f (mk (twist f).toHomeomorph a) = mk f.toHomeomorph (a.1.1, a.2) :=
  rfl

/-- The projection of the thickening is continuous. -/
theorem continuous_thickeningProj (f : S ≃ₘ^∞⟮J, J⟯ S) : Continuous (thickeningProj f) :=
  continuous_lift _ _ ((continuous_mk _).comp (by fun_prop))

/-- The zero section of the thickening: the class of `(x, t)` goes to the class of
`((x, 1/2), t)`. -/
def thickeningZero (f : S ≃ₘ^∞⟮J, J⟯ S) :
    MappingTorusB f.toHomeomorph → MappingTorusB (twist f).toHomeomorph :=
  lift f.toHomeomorph
    (fun b : S × ℝ => mk (twist f).toHomeomorph ((b.1, unitInterval.half), b.2))
    fun b => by
      have h := mk_apply_add_one (twist f).toHomeomorph (b.1, unitInterval.half) b.2
      have h2 : (twist f).toHomeomorph (b.1, unitInterval.half) =
          (f.toHomeomorph b.1, unitInterval.half) := by
        refine Prod.ext rfl (Subtype.ext ?_)
        change 1 - (1 / 2 : ℝ) = 1 / 2
        norm_num
      rw [h2] at h
      exact h

/-- The zero section sends the class of `(x, t)` to the class of `((x, 1/2), t)`. -/
theorem thickeningZero_mk (f : S ≃ₘ^∞⟮J, J⟯ S) (b : S × ℝ) :
    thickeningZero f (mk f.toHomeomorph b) =
      mk (twist f).toHomeomorph ((b.1, unitInterval.half), b.2) :=
  rfl

/-- The zero section is a section of the projection. -/
theorem thickeningProj_thickeningZero (f : S ≃ₘ^∞⟮J, J⟯ S) (b : MappingTorusB f.toHomeomorph) :
    thickeningProj f (thickeningZero f b) = b := by
  obtain ⟨a, rfl⟩ := mk_surjective _ b
  rfl

/-- The representative in a strip of the projection of a point is the projection of its
representative. -/
theorem rep_thickeningProj (f : S ≃ₘ^∞⟮J, J⟯ S) (s : ℝ)
    (m : MappingTorusB (twist f).toHomeomorph) :
    (isPresentation_mk f.toHomeomorph).rep s (thickeningProj f m) =
      (((isPresentation_mk (twist f).toHomeomorph).rep s m).1.1,
        ((isPresentation_mk (twist f).toHomeomorph).rep s m).2) := by
  have h1 := (isPresentation_mk (twist f).toHomeomorph).apply_rep s m
  have h2 := (isPresentation_mk (twist f).toHomeomorph).rep_mem s m
  nth_rewrite 1 [← h1]
  rw [thickeningProj_mk]
  exact (isPresentation_mk f.toHomeomorph).rep_apply h2

/-- The local trivialisation of the thickening over the image of the strip `S × (s, s + 1)`:
the class of `((x, u), t)` with `s < t < s + 1` goes to the class of `(x, t)` and the height
`u`. -/
def thickeningTriv (f : S ≃ₘ^∞⟮J, J⟯ S) (s : ℝ) :
    Trivialization unitInterval (thickeningProj f) where
  toFun m := (thickeningProj f m, ((isPresentation_mk (twist f).toHomeomorph).rep s m).1.2)
  invFun c := mk (twist f).toHomeomorph
    ((((isPresentation_mk f.toHomeomorph).rep s c.1).1, c.2),
      ((isPresentation_mk f.toHomeomorph).rep s c.1).2)
  source := thickeningProj f ⁻¹' stripSet f.toHomeomorph s
  target := stripSet f.toHomeomorph s ×ˢ univ
  map_source' m hm := ⟨hm, mem_univ _⟩
  map_target' c hc := by
    change thickeningProj f (mk (twist f).toHomeomorph _) ∈ stripSet f.toHomeomorph s
    rw [thickeningProj_mk]
    change mk f.toHomeomorph ((isPresentation_mk f.toHomeomorph).rep s c.1) ∈ _
    rw [(isPresentation_mk f.toHomeomorph).apply_rep]
    exact hc.1
  left_inv' m _ := by
    change mk (twist f).toHomeomorph
      ((((isPresentation_mk f.toHomeomorph).rep s (thickeningProj f m)).1, _),
        ((isPresentation_mk f.toHomeomorph).rep s (thickeningProj f m)).2) = m
    rw [rep_thickeningProj]
    exact (isPresentation_mk (twist f).toHomeomorph).apply_rep s m
  right_inv' c _ := by
    have h2 := (isPresentation_mk f.toHomeomorph).rep_mem s c.1
    have h3 : (isPresentation_mk (twist f).toHomeomorph).rep s
        (mk (twist f).toHomeomorph ((((isPresentation_mk f.toHomeomorph).rep s c.1).1, c.2),
          ((isPresentation_mk f.toHomeomorph).rep s c.1).2)) =
        ((((isPresentation_mk f.toHomeomorph).rep s c.1).1, c.2),
          ((isPresentation_mk f.toHomeomorph).rep s c.1).2) :=
      (isPresentation_mk (twist f).toHomeomorph).rep_apply h2
    refine Prod.ext ?_ ?_
    · change thickeningProj f (mk (twist f).toHomeomorph _) = c.1
      rw [thickeningProj_mk]
      exact (isPresentation_mk f.toHomeomorph).apply_rep s c.1
    · change ((isPresentation_mk (twist f).toHomeomorph).rep s _).1.2 = c.2
      rw [h3]
  open_source := (isOpen_stripSet _ s).preimage (continuous_thickeningProj f)
  open_target := (isOpen_stripSet _ s).prod isOpen_univ
  continuousOn_toFun := by
    intro m hm
    have hm' : thickeningProj f m ∈ stripSet f.toHomeomorph s := hm
    rw [mem_stripSet_iff, rep_thickeningProj] at hm'
    have hc := (isPresentation_mk (twist f).toHomeomorph).continuousAt_rep hm'
    rw [(isPresentation_mk (twist f).toHomeomorph).apply_rep] at hc
    exact ((continuous_thickeningProj f).continuousAt.prodMk
      ((continuous_snd.comp continuous_fst).continuousAt.comp hc)).continuousWithinAt
  continuousOn_invFun := by
    intro c hc
    have hc1 : c.1 ∈ stripSet f.toHomeomorph s := hc.1
    rw [mem_stripSet_iff] at hc1
    have hr := (isPresentation_mk f.toHomeomorph).continuousAt_rep hc1
    rw [(isPresentation_mk f.toHomeomorph).apply_rep] at hr
    have hr' : ContinuousAt (fun c : MappingTorusB f.toHomeomorph × unitInterval =>
        (isPresentation_mk f.toHomeomorph).rep s c.1) c :=
      hr.comp continuous_fst.continuousAt
    have hpair : ContinuousAt (fun c : MappingTorusB f.toHomeomorph × unitInterval =>
        ((((isPresentation_mk f.toHomeomorph).rep s c.1).1, c.2),
          ((isPresentation_mk f.toHomeomorph).rep s c.1).2)) c :=
      ((continuous_fst.continuousAt.comp hr').prodMk continuous_snd.continuousAt).prodMk
        (continuous_snd.continuousAt.comp hr')
    exact ((continuous_mk _).continuousAt.comp hpair).continuousWithinAt
  baseSet := stripSet f.toHomeomorph s
  open_baseSet := isOpen_stripSet _ s
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

/-- The base set of the local trivialisation is the image of the strip. -/
theorem baseSet_thickeningTriv (f : S ≃ₘ^∞⟮J, J⟯ S) (s : ℝ) :
    (thickeningTriv f s).baseSet = stripSet f.toHomeomorph s :=
  rfl

/-- The local trivialisation sends the class of `((x, u), t)` with `s ≤ t < s + 1` to the class
of `(x, t)` and the height `u`. -/
theorem thickeningTriv_mk (f : S ≃ₘ^∞⟮J, J⟯ S) {s : ℝ} {a : (S × unitInterval) × ℝ}
    (ha : a.2 ∈ Ico s (s + 1)) :
    thickeningTriv f s (mk (twist f).toHomeomorph a) = (mk f.toHomeomorph (a.1.1, a.2), a.1.2) := by
  change (thickeningProj f (mk _ a), ((isPresentation_mk (twist f).toHomeomorph).rep s _).1.2) = _
  rw [(isPresentation_mk (twist f).toHomeomorph).rep_apply ha, thickeningProj_mk]

/-- The inverse of the local trivialisation sends the class of `(x, t)` with `s ≤ t < s + 1` and
the height `u` to the class of `((x, u), t)`. -/
theorem thickeningTriv_symm_mk (f : S ≃ₘ^∞⟮J, J⟯ S) {s : ℝ} {b : S × ℝ}
    (hb : b.2 ∈ Ico s (s + 1)) (u : unitInterval) :
    (thickeningTriv f s).toOpenPartialHomeomorph.symm (mk f.toHomeomorph b, u) =
      mk (twist f).toHomeomorph ((b.1, u), b.2) := by
  change mk (twist f).toHomeomorph
    ((((isPresentation_mk f.toHomeomorph).rep s (mk f.toHomeomorph b)).1, u),
      ((isPresentation_mk f.toHomeomorph).rep s (mk f.toHomeomorph b)).2) = _
  rw [(isPresentation_mk f.toHomeomorph).rep_apply hb]

/-! ### Smoothness -/

section Smooth

variable [IsManifold J ∞ S]

/-- The projection of the thickening is smooth. -/
theorem contMDiff_thickeningProj (f : S ≃ₘ^∞⟮J, J⟯ S) :
    ContMDiff ((J.prod (𝓡∂ 1)).prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ)) ∞ (thickeningProj f) := by
  refine ((isLocalDiffeomorph_mk (twist f)).contMDiff_comp_iff (mk_surjective _)).1 ?_
  have h : thickeningProj f ∘ mk (twist f).toHomeomorph =
      mk f.toHomeomorph ∘ fun a : (S × unitInterval) × ℝ => (a.1.1, a.2) := rfl
  rw [h]
  exact (isLocalDiffeomorph_mk f).contMDiff.comp
    ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd)

/-- The local trivialisations of the thickening are smooth. -/
theorem contMDiffOn_thickeningTriv (f : S ≃ₘ^∞⟮J, J⟯ S) (s : ℝ) :
    ContMDiffOn ((J.prod (𝓡∂ 1)).prod 𝓘(ℝ, ℝ)) ((J.prod 𝓘(ℝ, ℝ)).prod (𝓡∂ 1)) ∞
      (thickeningTriv f s) (thickeningTriv f s).source := by
  intro m hm
  have hm' : thickeningProj f m ∈ stripSet f.toHomeomorph s := hm
  rw [mem_stripSet_iff, rep_thickeningProj] at hm'
  set a := (isPresentation_mk (twist f).toHomeomorph).rep s m with ha
  have hma : mk (twist f).toHomeomorph a = m :=
    (isPresentation_mk (twist f).toHomeomorph).apply_rep s m
  have hU : {a' : (S × unitInterval) × ℝ | a'.2 ∈ Ioo s (s + 1)} ∈ 𝓝 a :=
    (isOpen_Ioo.preimage continuous_snd).mem_nhds hm'
  have hG : ContMDiffAt ((J.prod (𝓡∂ 1)).prod 𝓘(ℝ, ℝ)) ((J.prod 𝓘(ℝ, ℝ)).prod (𝓡∂ 1)) ∞
      (fun a' : (S × unitInterval) × ℝ => (mk f.toHomeomorph (a'.1.1, a'.2), a'.1.2)) a :=
    (((isLocalDiffeomorph_mk f).contMDiff.comp
      ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_fst)).contMDiffAt
  have hcomp : ContMDiffAt ((J.prod (𝓡∂ 1)).prod 𝓘(ℝ, ℝ)) ((J.prod 𝓘(ℝ, ℝ)).prod (𝓡∂ 1)) ∞
      ((thickeningTriv f s : MappingTorusB (twist f).toHomeomorph →
        MappingTorusB f.toHomeomorph × unitInterval) ∘ mk (twist f).toHomeomorph) a := by
    refine hG.congr_of_eventuallyEq ?_
    filter_upwards [hU] with a' ha'
    exact thickeningTriv_mk f ⟨ha'.1.le, ha'.2⟩
  have h := ((isLocalDiffeomorph_mk (twist f)) a).contMDiffAt_comp_iff.1 hcomp
  rw [hma] at h
  exact h.contMDiffWithinAt

/-- The inverses of the local trivialisations of the thickening are smooth. -/
theorem contMDiffOn_thickeningTriv_symm (f : S ≃ₘ^∞⟮J, J⟯ S) (s : ℝ) :
    ContMDiffOn ((J.prod 𝓘(ℝ, ℝ)).prod (𝓡∂ 1)) ((J.prod (𝓡∂ 1)).prod 𝓘(ℝ, ℝ)) ∞
      (thickeningTriv f s).toOpenPartialHomeomorph.symm (thickeningTriv f s).target := by
  intro c hc
  have hc1 : c.1 ∈ stripSet f.toHomeomorph s := hc.1
  rw [mem_stripSet_iff] at hc1
  set b := (isPresentation_mk f.toHomeomorph).rep s c.1 with hb
  have hbc : mk f.toHomeomorph b = c.1 := (isPresentation_mk f.toHomeomorph).apply_rep s c.1
  have hU : {c' : (S × ℝ) × unitInterval | c'.1.2 ∈ Ioo s (s + 1)} ∈ 𝓝 (b, c.2) :=
    (isOpen_Ioo.preimage (continuous_snd.comp continuous_fst)).mem_nhds hc1
  have hG : ContMDiffAt ((J.prod 𝓘(ℝ, ℝ)).prod (𝓡∂ 1)) ((J.prod (𝓡∂ 1)).prod 𝓘(ℝ, ℝ)) ∞
      (fun c' : (S × ℝ) × unitInterval => mk (twist f).toHomeomorph ((c'.1.1, c'.2), c'.1.2))
      (b, c.2) :=
    ((isLocalDiffeomorph_mk (twist f)).contMDiff.comp
      (((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd).prodMk
        (contMDiff_snd.comp contMDiff_fst))).contMDiffAt
  have hQ : IsLocalDiffeomorphAt ((J.prod 𝓘(ℝ, ℝ)).prod (𝓡∂ 1)) ((J.prod 𝓘(ℝ, ℝ)).prod (𝓡∂ 1)) ∞
      (Prod.map (mk f.toHomeomorph) (id : unitInterval → unitInterval)) (b, c.2) :=
    ((isLocalDiffeomorph_mk f) b).prodMap
      ((Diffeomorph.refl (𝓡∂ 1) unitInterval ∞).isLocalDiffeomorph c.2)
  have hcomp : ContMDiffAt ((J.prod 𝓘(ℝ, ℝ)).prod (𝓡∂ 1)) ((J.prod (𝓡∂ 1)).prod 𝓘(ℝ, ℝ)) ∞
      (((thickeningTriv f s).toOpenPartialHomeomorph.symm :
          MappingTorusB f.toHomeomorph × unitInterval → MappingTorusB (twist f).toHomeomorph) ∘
        Prod.map (mk f.toHomeomorph) (id : unitInterval → unitInterval)) (b, c.2) := by
    refine hG.congr_of_eventuallyEq ?_
    filter_upwards [hU] with c' hc'
    exact thickeningTriv_symm_mk f ⟨hc'.1.le, hc'.2⟩ c'.2
  have h := hQ.contMDiffAt_comp_iff.1 hcomp
  have hcb : Prod.map (mk f.toHomeomorph) (id : unitInterval → unitInterval) (b, c.2) = c :=
    Prod.ext hbc rfl
  rw [hcb] at h
  exact h.contMDiffWithinAt

/-- **The thickening is a smooth bundle of intervals with zero section.**  The mapping torus of
the twist `(x, u) ↦ (f x, 1 - u)` of a diffeomorphism `f` of `S`, projected to the mapping torus
of `f`, is a smooth locally trivial bundle with fibre `[0, 1]`, and the classes of the points at
height `1/2` form its zero section. -/
theorem isIBundleWithZeroSection_thickening (f : S ≃ₘ^∞⟮J, J⟯ S) :
    Manifold.IsIBundleWithZeroSection ((J.prod (𝓡∂ 1)).prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ))
      (thickeningProj f) (thickeningZero f) := by
  intro b
  obtain ⟨s, hs⟩ := exists_mem_stripSet f.toHomeomorph b
  refine ⟨thickeningTriv f s, hs, contMDiffOn_thickeningTriv f s,
    contMDiffOn_thickeningTriv_symm f s, fun y hy => ⟨thickeningProj_thickeningZero f y, ?_⟩⟩
  obtain ⟨a, ha, rfl⟩ := hy
  rw [thickeningZero_mk, thickeningTriv_mk f (a := ((a.1, unitInterval.half), a.2)) ⟨ha.1.le, ha.2⟩]
  rfl

end Smooth

/-! ### The fibres and the orientation -/

/-- The projection of the thickening is not injective: the two ends of a fibre have the same
image. -/
theorem thickeningProj_not_injective [Nonempty S] (f : S ≃ₘ^∞⟮J, J⟯ S) :
    ¬ Function.Injective (thickeningProj f) := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty S›
  have h1 : mk (twist f).toHomeomorph ((x, (0 : unitInterval)), 0) =
      mk (twist f).toHomeomorph ((x, (1 : unitInterval)), 0) := h rfl
  have h2 := injOn_mk_strip (twist f).toHomeomorph (-1 / 2)
    (x₁ := ((x, (0 : unitInterval)), 0)) (x₂ := ((x, (1 : unitInterval)), 0))
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ h1
  have h3 : (0 : unitInterval) = 1 := congrArg (fun a : (S × unitInterval) × ℝ => a.1.2) h2
  exact zero_ne_one h3

/-- The twist `(x, u) ↦ (f x, 1 - u)` of a diffeomorphism `f` which reverses an orientation of
`S` preserves the product of that orientation with the standard orientation of the interval:
both factors are reversed. -/
theorem preserves_twist [FiniteDimensional ℝ E] [IsManifold J ∞ S]
    {oS : Manifold.Orientation J S} {f : S ≃ₘ^∞⟮J, J⟯ S} (hf : oS.Reverses oS f) :
    (oS.prod (Manifold.Orientation.icc 0 1)).Preserves
      (oS.prod (Manifold.Orientation.icc 0 1)) (twist f) := by
  have h := Manifold.Orientation.Preserves.prodMap hf BordismB.reverses_intervalFlip
    (f.mdifferentiable (by simp)) (BordismB.intervalFlip.mdifferentiable (by simp))
  rwa [Manifold.Orientation.neg_prod_neg] at h

/-- The mapping torus of a diffeomorphism which reverses an orientation of a connected manifold
is not orientable: an orientation of the mapping torus would pull back to the product
orientation of `S × ℝ` or to its opposite, and then the diffeomorphism would preserve the
orientation of `S`. -/
theorem not_isOrientable_of_reverses [FiniteDimensional ℝ E] [IsManifold J ∞ S]
    [ConnectedSpace S] (oS : Manifold.Orientation J S) (f : S ≃ₘ^∞⟮J, J⟯ S)
    (hf : oS.Reverses oS f) :
    ¬ Manifold.IsOrientableB (J.prod 𝓘(ℝ, ℝ)) (MappingTorusB f.toHomeomorph) := by
  rintro ⟨oM⟩
  obtain ⟨x⟩ : Nonempty S := inferInstance
  have hq := isLocalDiffeomorph_mk f
  have hc : ContMDiff (J.prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ)) 1 (mk f.toHomeomorph) :=
    hq.contMDiff.of_le (by simp)
  have hb : ∀ a, Function.Bijective
      (mfderiv (J.prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ)) (mk f.toHomeomorph) a) := fun a =>
    IsLocalDiffeomorphAt.bijective_mfderiv (hq a) (by simp)
  have key : ∀ o' : Manifold.Orientation (J.prod 𝓘(ℝ, ℝ)) (MappingTorusB f.toHomeomorph),
      ¬ (oS.prod Manifold3.realLine).Preserves o' (mk f.toHomeomorph) := fun o' h' =>
    ((Manifold3.isMappingTorusMap_iff.2 ⟨isPresentation_mk _, hq, h'⟩).preserves_self x).not_neg
      (hf x)
  have ho := Manifold.Orientation.preserves_comap oM _ hc hb
  rcases Manifold.Orientation.eq_or_eq_neg (oM.comap _ hc hb) (oS.prod Manifold3.realLine)
    with h | h
  · exact key oM (h ▸ ho)
  · refine key (-oM) ?_
    rw [← Manifold.Orientation.preserves_neg_neg_iff, Manifold.Orientation.neg_neg]
    exact h ▸ ho

end MappingTorusB

/-! ### The Klein bottle and its orientable thickening -/

namespace Manifold

open MappingTorusB

/-- The inversion `z ↦ z⁻¹` of the circle, a diffeomorphism. -/
def circleInversion : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle where
  toFun z := z⁻¹
  invFun z := z⁻¹
  left_inv z := inv_inv z
  right_inv z := inv_inv z
  contMDiff_toFun := contMDiff_id.inv
  contMDiff_invFun := contMDiff_id.inv

/-- The Klein bottle: the mapping torus of the inversion `z ↦ z⁻¹` of the circle, the quotient
of `S¹ × ℝ` by the identifications `(z, t) ∼ (z⁻¹, t + 1)`, charted over `ℝ¹ × ℝ`. -/
abbrev KleinSurface : Type :=
  MappingTorusB circleInversion.toHomeomorph

/-- The twisted thickening of the Klein bottle: the mapping torus of the diffeomorphism
`(z, u) ↦ (z⁻¹, 1 - u)` of the annulus `S¹ × [0, 1]`, a three-manifold with boundary. -/
abbrev KleinThickening : Type :=
  MappingTorusB (twist circleInversion).toHomeomorph

namespace KleinThickening

/-- The projection of the twisted thickening onto the Klein bottle: the class of `((z, u), t)`
goes to the class of `(z, t)`. -/
def proj : KleinThickening → KleinSurface :=
  thickeningProj circleInversion

/-- The zero section of the twisted thickening of the Klein bottle: the class of `(z, t)` goes
to the class of `((z, 1/2), t)`. -/
def zero : KleinSurface → KleinThickening :=
  thickeningZero circleInversion

/-- The twisted thickening is a smooth bundle of intervals over the Klein bottle, with zero
section. -/
theorem isIBundleWithZeroSection :
    IsIBundleWithZeroSection (((𝓡 1).prod (𝓡∂ 1)).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) proj zero :=
  isIBundleWithZeroSection_thickening _

/-- The inversion of the circle reverses the counterclockwise orientation. -/
theorem reverses_circleInversion :
    Surface.circleOrientation.Reverses Surface.circleOrientation circleInversion :=
  Surface.reverses_circleOrientation_inv

/-- The orientation of the twisted thickening of the Klein bottle to which the quotient map
carries the product of the counterclockwise orientation of the circle, the standard orientation
of the interval and the standard orientation of the line. -/
def orientation : Orientation (((𝓡 1).prod (𝓡∂ 1)).prod 𝓘(ℝ, ℝ)) KleinThickening :=
  (MappingTorusB.existsUnique_orientation (Surface.circleOrientation.prod (Orientation.icc 0 1))
    (twist circleInversion) (preserves_twist reverses_circleInversion)
    ((Module.Basis.singleton (Fin 1) ℝ).reindex
      (finCongr (Module.finrank_self ℝ).symm)).orientation).exists.choose

/-- The projection of the twisted thickening onto the Klein bottle is not injective. -/
theorem proj_not_injective : ¬ Function.Injective proj :=
  thickeningProj_not_injective _

/-- The model space of the twisted thickening of the Klein bottle has dimension three. -/
theorem finrank_model :
    Module.finrank ℝ ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ) = 3 := by
  simp

end KleinThickening

namespace KleinSurface

/-- The model space of the Klein bottle has dimension two. -/
theorem finrank_model : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℝ) = 2 := by
  simp

/-- The Klein bottle has no boundary. -/
theorem boundary_eq_empty : ((𝓡 1).prod 𝓘(ℝ, ℝ)).boundary KleinSurface = ∅ := by
  rw [← IsLocalDiffeomorph.image_boundary
      (MappingTorusB.isLocalDiffeomorph_mk circleInversion) (by simp)
      (MappingTorusB.mk_surjective _),
    ModelWithCorners.Boundaryless.boundary_eq_empty, image_empty]

/-- The Klein bottle is not orientable: its monodromy, the inversion of the circle, reverses
the orientation of the circle. -/
theorem not_isOrientable : ¬ IsOrientableB ((𝓡 1).prod 𝓘(ℝ, ℝ)) KleinSurface :=
  MappingTorusB.not_isOrientable_of_reverses Surface.circleOrientation circleInversion
    KleinThickening.reverses_circleInversion

end KleinSurface

end Manifold
