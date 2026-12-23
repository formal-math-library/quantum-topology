/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Covering.LocalCocycle
import Mathlib.Topology.MetricSpace.Pseudo.Real
import Mathlib.Topology.Subpath

/-!
# Cocycles given on the sheets of a closed map

A group-valued function of the pairs of points with one image under a closed map, with the
cocycle identity and constant near each such pair, gives a local cocycle on the image, and so a
transport along paths.

* `NormalSurfaces.Haken.IsSheetCocycle`: such a function.
* `NormalSurfaces.Haken.IsSheetCocycle.cocycle`: the local cocycle on the image.
* `NormalSurfaces.Haken.transportValue`: the transport of a local cocycle along a path.
* `NormalSurfaces.Haken.path_induction`: what holds for short paths and products holds for all.

This file contains lemmas and auxiliary definitions only.
-/

open Filter Topology Set
open scoped unitInterval

namespace NormalSurfaces.Haken

variable {X Y W : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group W]

/-- A property of paths that is unchanged by homotopies and kept by composition holds for all
paths as soon as it holds for the paths in some neighbourhood of each point. -/
theorem path_induction {P : ∀ ⦃u v : X⦄, Path u v → Prop}
    (hom : ∀ ⦃u v : X⦄ (γ γ' : Path u v), γ.Homotopic γ' → P γ → P γ')
    (htrans : ∀ ⦃u v w : X⦄ (γ : Path u v) (γ' : Path v w), P γ → P γ' → P (γ.trans γ'))
    (hloc : ∀ x : X, ∃ O ∈ 𝓝 x, ∀ ⦃u v : X⦄ (γ : Path u v), (∀ t, γ t ∈ O) → P γ)
    {u v : X} (γ : Path u v) : P γ := by
  have hev : ∀ t : I, ∀ᶠ s in 𝓝 t, P (γ.subpath t s) ∧ P (γ.subpath s t) := fun t => by
    obtain ⟨O, hO, h⟩ := hloc (γ t)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (γ.continuous.continuousAt.preimage_mem_nhds hO)
    filter_upwards [Metric.ball_mem_nhds t hε] with s hs
    have hd : ∀ r ∈ uIcc t s, γ r ∈ O := fun r hr => hball (Metric.mem_ball.2
      (lt_of_le_of_lt (by
        rw [Subtype.dist_eq, Subtype.dist_eq, dist_comm (r : ℝ), dist_comm (s : ℝ)]
        exact Real.dist_left_le_of_mem_uIcc ⟨by simpa using hr.1, by simpa using hr.2⟩) hs))
    constructor <;> refine h _ fun r => ?_
    · have := mem_range_self (f := γ.subpath t s) r
      rw [Path.range_subpath] at this
      obtain ⟨r', hr', he⟩ := this
      exact he ▸ hd r' hr'
    · have := mem_range_self (f := γ.subpath s t) r
      rw [Path.range_subpath, uIcc_comm] at this
      obtain ⟨r', hr', he⟩ := this
      exact he ▸ hd r' hr'
  let S : Set I := {t | P (γ.subpath 0 t)}
  have hiff : ∀ t, ∀ᶠ s in 𝓝 t, s ∈ S ↔ t ∈ S := fun t => by
    filter_upwards [hev t] with s hs
    exact ⟨fun e => hom _ _ ⟨Path.Homotopy.subpathTransSubpath γ 0 s t⟩ (htrans _ _ e hs.2),
      fun e => hom _ _ ⟨Path.Homotopy.subpathTransSubpath γ 0 t s⟩ (htrans _ _ e hs.1)⟩
  have hS : IsClopen S := ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun t ht => by
      filter_upwards [hiff t] with s hs using fun e => ht (hs.1 e)),
    isOpen_iff_mem_nhds.2 fun t ht => by
      filter_upwards [hiff t] with s hs using hs.2 ht⟩
  have h0 : (0 : I) ∈ S := (hev 0).self_of_nhds.1
  have h1 : (1 : I) ∈ S := hS.eq_univ ⟨0, h0⟩ ▸ mem_univ _
  have h1' : P (γ.cast γ.source γ.target) := Path.subpath_zero_one γ ▸ (h1 : P (γ.subpath 0 1))
  have key : ∀ {a b : X} (ha : a = u) (hb : b = v), P (γ.cast ha hb) → P γ := by
    intro a b ha hb h
    subst ha hb
    simpa using h
  exact key _ _ h1'

section Transport

variable {φ : X → X → W} (hφ : IsLocalCocycle φ)

/-- The element by which the lift of a path from the trivial element ends. -/
noncomputable def transportValue {x y : X} (γ : Path x y) : W :=
  (hφ.isCoveringMap.monodromy (.mk γ) ⟨⟨x, 1⟩, rfl⟩).1.value

/-- The transport of a composite path is the product. -/
theorem transportValue_trans {x y z : X} (γ : Path x y) (γ' : Path y z) :
    transportValue hφ (γ.trans γ') = transportValue hφ γ * transportValue hφ γ' := by
  unfold transportValue
  rw [Path.Homotopic.Quotient.mk_trans, IsCoveringMap.monodromy_trans_apply]
  generalize hp : hφ.isCoveringMap.monodromy (.mk γ) ⟨⟨x, 1⟩, rfl⟩ = p
  obtain ⟨⟨q, g⟩, hq⟩ := p
  obtain rfl : q = y := hq
  exact hφ.monodromy_mul_left _ g

/-- Homotopic paths have one transport. -/
theorem transportValue_homotopic {x y : X} {γ γ' : Path x y} (h : γ.Homotopic γ') :
    transportValue hφ γ = transportValue hφ γ' := by
  unfold transportValue
  rw [Path.Homotopic.Quotient.eq.mpr h]

/-- The transport of a constant path is trivial. -/
theorem transportValue_refl (x : X) : transportValue hφ (Path.refl x) = 1 := by
  unfold transportValue
  rw [Path.Homotopic.Quotient.mk_refl, IsCoveringMap.monodromy_refl]
  rfl

/-- Near every point the paths have as transport the difference of the cocycle from that point. -/
theorem exists_transportValue_eq (x : X) : ∃ O ∈ 𝓝 x, ∀ ⦃u v : X⦄ (γ : Path u v),
    (∀ t, γ t ∈ O) → transportValue hφ γ = (φ x u)⁻¹ * φ x v := by
  refine ⟨{y | ∀ᶠ z in 𝓝 y, φ x z = φ x y * φ y z}, hφ.trans x, fun u v γ hγ => ?_⟩
  have h := hφ.monodromy_mk γ (fun t => φ x (γ t))
    fun t => γ.continuous.continuousAt.eventually (hγ t)
  simp only [γ.source, γ.target] at h
  have h2 := hφ.monodromy_mul_left (Path.Homotopic.Quotient.mk γ) (φ x u)
  rw [h] at h2
  exact eq_inv_mul_of_mul_eq h2.symm

end Transport

/-- All points over the points near `x` lie near points over `x` under a closed map. -/
theorem eventually_fibre {q : Y → X} (hclosed : IsClosedMap q) {x : X} {M : Y → Set Y}
    (hM : ∀ a, q a = x → M a ∈ 𝓝 a) :
    ∀ᶠ y in 𝓝 x, ∀ b, q b = y → ∃ a, q a = x ∧ b ∈ M a := by
  have ho : IsOpen (⋃ a ∈ q ⁻¹' {x}, interior (M a)) :=
    isOpen_biUnion fun a _ => isOpen_interior
  have hx : x ∉ q '' (⋃ a ∈ q ⁻¹' {x}, interior (M a))ᶜ := by
    rintro ⟨b, hb, hbx⟩
    exact hb (mem_biUnion hbx (mem_interior_iff_mem_nhds.2 (hM b hbx)))
  filter_upwards [(hclosed _ ho.isClosed_compl).isOpen_compl.mem_nhds hx] with y hy b hb
  obtain ⟨a, ha, hab⟩ := mem_iUnion₂.1 (not_not.1 fun e => hy ⟨b, e, hb⟩)
  exact ⟨a, ha, interior_subset hab⟩

/-- A function of the pairs of points with one image that satisfies the cocycle identity and is
constant near each such pair. -/
structure IsSheetCocycle (q : Y → X) (c : Y → Y → W) : Prop where
  /-- The cocycle identity. -/
  mul : ∀ a b d, q a = q b → q b = q d → c a b * c b d = c a d
  /-- It is constant near each pair. -/
  eventually_eq : ∀ a b, q a = q b →
    ∀ᶠ p in 𝓝 a ×ˢ 𝓝 b, q p.1 = q p.2 → c p.1 p.2 = c a b

namespace IsSheetCocycle

variable {q : Y → X} {c : Y → Y → W} (h : IsSheetCocycle q c)

omit [TopologicalSpace X] in
include h in
/-- On a repeated point the value is trivial. -/
theorem self (a : Y) : c a a = 1 :=
  mul_eq_left.1 (h.mul a a a rfl rfl)

omit [TopologicalSpace X] in
include h in
/-- The value on the pair in the other order is the inverse. -/
theorem symm {a b : Y} (e : q a = q b) : c b a = (c a b)⁻¹ :=
  eq_inv_of_mul_eq_one_right ((h.mul a b a e e.symm).trans (h.self a))

variable (hfin : ∀ x, (q ⁻¹' {x}).Finite) (hsurj : Function.Surjective q)

omit [TopologicalSpace X] in
include h hfin in
/-- Neighbourhoods of the points over a point on which the values are those at the point. -/
theorem exists_sheets (x : X) : ∃ N : Y → Set Y, ∀ a, q a = x → N a ∈ 𝓝 a ∧
    ∀ b, q b = x → ∀ a' ∈ N a, ∀ b' ∈ N b, q a' = q b' → c a' b' = c a b := by
  classical
  have key : ∀ a b : Y, ∃ A ∈ 𝓝 a, ∃ B ∈ 𝓝 b, q a = q b →
      ∀ a' ∈ A, ∀ b' ∈ B, q a' = q b' → c a' b' = c a b := by
    intro a b
    by_cases e : q a = q b
    · obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 (h.eventually_eq a b e)
      exact ⟨A, hA, B, hB, fun _ a' ha' b' hb' => hAB (mk_mem_prod ha' hb')⟩
    · exact ⟨univ, univ_mem, univ, univ_mem, fun e' => absurd e' e⟩
  choose A hA B hB hAB using key
  refine ⟨fun a => ⋂ b ∈ q ⁻¹' {x}, A a b ∩ B b a, fun a ha => ⟨?_, ?_⟩⟩
  · exact (biInter_mem (hfin x)).2 fun b _ => inter_mem (hA a b) (hB b a)
  · intro b hb a' ha' b' hb'
    exact hAB a b (ha.trans hb.symm) a' (mem_iInter₂.1 ha' b hb).1 b' (mem_iInter₂.1 hb' a ha).2

/-- Neighbourhoods of the points over `x` on which the values are those at `x`. -/
noncomputable def sheet (x : X) : Y → Set Y :=
  (h.exists_sheets hfin x).choose

/-- The local cocycle on the image: the value from the chosen point over `x` to the point over
`x` in whose sheet the chosen point over `y` lies. -/
noncomputable def cocycle (x y : X) : W :=
  open Classical in
  if e : ∃ a, q a = x ∧ Function.surjInv hsurj y ∈ h.sheet hfin x a then
    c (Function.surjInv hsurj x) e.choose
  else 1

omit [TopologicalSpace X] in
/-- The value of the cocycle, from any sheet that holds the chosen point. -/
theorem cocycle_eq {x y : X} {a : Y} (ha : q a = x)
    (hy : Function.surjInv hsurj y ∈ h.sheet hfin x a) :
    h.cocycle hfin hsurj x y = c (Function.surjInv hsurj x) a := by
  have e : ∃ a, q a = x ∧ Function.surjInv hsurj y ∈ h.sheet hfin x a := ⟨a, ha, hy⟩
  rw [cocycle, dif_pos e]
  obtain ⟨h1, h2⟩ := e.choose_spec
  have hc := ((h.exists_sheets hfin x).choose_spec a ha).2 e.choose h1 _ hy _ h2 rfl
  rw [h.self] at hc
  rw [← h.mul _ a e.choose ((Function.surjInv_eq hsurj x).trans ha.symm) (ha.trans h1.symm), ← hc,
    mul_one]

variable (hclosed : IsClosedMap q)

include hclosed in
/-- Near `x` the cocycle is the value at the sheet of the chosen point, which can be taken in
given neighbourhoods. -/
theorem eventually_cocycle_eq {x : X} {M : Y → Set Y} (hM : ∀ a, q a = x → M a ∈ 𝓝 a) :
    ∀ᶠ y in 𝓝 x, ∃ a, q a = x ∧ Function.surjInv hsurj y ∈ M a ∧
      h.cocycle hfin hsurj x y = c (Function.surjInv hsurj x) a := by
  filter_upwards [eventually_fibre hclosed (M := fun a => M a ∩ h.sheet hfin x a)
    fun a ha => inter_mem (hM a ha) ((h.exists_sheets hfin x).choose_spec a ha).1] with y hy
  obtain ⟨a, ha, hm, hs⟩ := hy _ (Function.surjInv_eq hsurj y)
  exact ⟨a, ha, hm, h.cocycle_eq hfin hsurj ha hs⟩

include hclosed in
/-- **A sheet cocycle gives a local cocycle on the image.** -/
theorem isLocalCocycle : IsLocalCocycle (h.cocycle hfin hsurj) where
  self x := by
    rw [h.cocycle_eq hfin hsurj (Function.surjInv_eq hsurj x)
      (mem_of_mem_nhds ((h.exists_sheets hfin x).choose_spec _
        (Function.surjInv_eq hsurj x)).1), h.self]
  trans x := by
    have hN : ∀ a, q a = x → h.sheet hfin x a ∈ 𝓝 a := fun a ha =>
      ((h.exists_sheets hfin x).choose_spec a ha).1
    filter_upwards [eventually_fibre hclosed (M := fun a => interior (h.sheet hfin x a))
      fun a ha => interior_mem_nhds.2 (hN a ha),
      h.eventually_cocycle_eq hfin hsurj hclosed hN] with y hy hy'
    choose! A hAx hAm using hy
    obtain ⟨a, ha, hm, hxy⟩ := hy'
    filter_upwards [h.eventually_cocycle_eq hfin hsurj hclosed (x := y)
      (M := fun b => interior (h.sheet hfin x (A b)))
      fun b hb => isOpen_interior.mem_nhds (hAm b hb)] with z hz
    obtain ⟨b, hb, hzm, hyz⟩ := hz
    rw [hxy, hyz, h.cocycle_eq hfin hsurj (hAx b hb) (interior_subset hzm)]
    have hsy := Function.surjInv_eq hsurj y
    rw [((h.exists_sheets hfin x).choose_spec a ha).2 (A b) (hAx b hb) _ hm _
        (interior_subset (hAm b hb)) (hsy.trans hb.symm),
      h.mul _ _ _ ((Function.surjInv_eq hsurj x).trans ha.symm) (ha.trans (hAx b hb).symm)]

end IsSheetCocycle

end NormalSurfaces.Haken
