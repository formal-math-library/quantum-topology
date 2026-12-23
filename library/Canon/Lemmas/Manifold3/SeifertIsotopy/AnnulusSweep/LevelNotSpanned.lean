/-
A cabling annulus is not pushed below a level of its band.
-/
import Canon.Lemmas.GroupTheory.CommutingCoprod
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.LevelSplitting
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.NotSpanned

/-!
# A cabling annulus is not spanned below a level

A tube about the knot inside the tube of a band has, off the knot, the group of the small torus
of the band. That group is a free factor of the group of the side below without the knot, so it
is malnormal there, and no annulus there agrees with a cabling annulus on the rims and on an arc
across.

## Main results

* `Manifold3.SeifertIsotopy.surjective_map_tubeCoordinates`
* `Manifold3.SeifertIsotopy.CoreCollar.isNotSpanned`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology Metric FundamentalGroup Monoid
open scoped unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {X : Type*} [TopologicalSpace X] {e e' : ℂ × Circle → X} {K : Set X} {r : ℝ}

/-- The coordinates of a tube off its core on a part of it. -/
def tubeCoordinates (he : IsOpenEmbedding e) (hK : K = e '' {a | a.1 = 0}) {U : Set X}
    (hU : U ⊆ range e) : C(↥(U \ K), puncturedTorus) :=
  ⟨fun x => ⟨he.isEmbedding.toHomeomorph.symm ⟨x, hU x.2.1⟩, fun h0 => x.2.2 (hK.symm.subset
      ⟨_, h0, congrArg Subtype.val (he.isEmbedding.toHomeomorph.apply_symm_apply _)⟩)⟩,
    (he.isEmbedding.toHomeomorph.symm.continuous.comp
      (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩

/-- The tube takes the coordinates back to the point. -/
theorem apply_tubeCoordinates (he : IsOpenEmbedding e) (hK : K = e '' {a | a.1 = 0}) {U : Set X}
    (hU : U ⊆ range e) (x : ↥(U \ K)) : e (tubeCoordinates he hK hU x).1 = x :=
  congrArg Subtype.val (he.isEmbedding.toHomeomorph.apply_symm_apply _)

/-- A small tube off its core, read on the punctured solid torus. -/
def smallTube (he : IsOpenEmbedding e) (hK : K = e '' {a | a.1 = 0}) (hr : 0 < r) :
    C(puncturedTorus, ↥(e '' {c | ‖c.1‖ < r} \ K)) :=
  ⟨fun a => ⟨(offCore he hK (shrinkTorus hr a)).1,
      ⟨_, mem_ball_zero_iff.1 (discMap_mem_ball 0 hr a.1.1), rfl⟩,
      (offCore he hK (shrinkTorus hr a)).2⟩,
    (continuous_subtype_val.comp ((offCore he hK).comp (shrinkTorus hr)).continuous).subtype_mk _⟩

/-- A small tube off its core reaches every point. -/
theorem surjective_smallTube (he : IsOpenEmbedding e) (hK : K = e '' {a | a.1 = 0}) (hr : 0 < r) :
    Surjective (smallTube he hK hr) := by
  rintro ⟨x, ⟨c, hc, rfl⟩, hx⟩
  obtain ⟨z, hz⟩ : ∃ z, discMap 0 r z = c.1 :=
    ⟨(OpenPartialHomeomorph.univBall 0 r).symm c.1, by
      rw [discMap_eq_univBall 0 hr]
      exact OpenPartialHomeomorph.right_inv _ (by
        rw [OpenPartialHomeomorph.univBall_target 0 hr]
        exact mem_ball_zero_iff.2 hc)⟩
  have hz0 : z ≠ 0 := fun h =>
    hx (hK.symm.subset ⟨c, show c.1 = 0 by rw [← hz, h, discMap_zero], rfl⟩)
  exact ⟨⟨(z, c.2), hz0⟩, Subtype.ext (congrArg e (Prod.ext hz rfl))⟩

/-- **A small tube inside another one with its core** carries, off the core, the whole group. -/
theorem surjective_map_tubeCoordinates (he : IsOpenEmbedding e) (he' : IsOpenEmbedding e')
    (hK : K = e '' {a | a.1 = 0}) (hK' : K = e' '' {a | a.1 = 0}) (hr : 0 < r)
    (hU : e '' {c | ‖c.1‖ < r} ⊆ range e') (x : ↥(e '' {c | ‖c.1‖ < r} \ K)) :
    Surjective (FundamentalGroup.map (tubeCoordinates he' hK' hU) x) := by
  obtain ⟨a, rfl⟩ := surjective_smallTube he hK hr x
  -- the tube in the coordinates of the other one, over the whole solid torus
  have hmem : ∀ b : ℂ × Circle, e (discMap 0 r b.1, b.2) ∈ range e' := fun b =>
    hU ⟨_, mem_ball_zero_iff.1 (discMap_mem_ball 0 hr b.1), rfl⟩
  let φ : ℂ × Circle → ℂ × Circle := fun b => he'.isEmbedding.toHomeomorph.symm ⟨_, hmem b⟩
  have hφ : ∀ b, e' (φ b) = e (discMap 0 r b.1, b.2) := fun b =>
    congrArg Subtype.val (he'.isEmbedding.toHomeomorph.apply_symm_apply _)
  have hφe : IsOpenEmbedding φ := IsOpenEmbedding.of_comp _ he' <| by
    rw [show e' ∘ φ = e ∘ Prod.map (discMap 0 r) id from funext hφ]
    exact he.comp ((isOpenEmbedding_discMap 0 hr).prodMap IsOpenEmbedding.id)
  have hcore : ({b | b.1 = 0} : Set (ℂ × Circle)) = φ '' {b | b.1 = 0} := by
    ext ⟨z, v⟩
    constructor
    · rintro (rfl : z = 0)
      obtain ⟨⟨w₀, w⟩, hw, hwe⟩ := hK.subset (hK'.symm.subset ⟨((0 : ℂ), v), rfl, rfl⟩)
      obtain rfl : w₀ = 0 := hw
      exact ⟨(0, w), rfl, he'.injective (by rw [hφ, discMap_zero]; exact hwe)⟩
    · rintro ⟨⟨w₀, w⟩, hw, hwe⟩
      obtain rfl : w₀ = 0 := hw
      obtain ⟨b, hb, hbe⟩ := hK'.subset (hK.symm.subset ⟨((0 : ℂ), w), rfl, rfl⟩)
      rw [← hwe, he'.injective ((hφ (0, w)).trans ((by rw [discMap_zero] :
        e (discMap 0 r (0 : ℂ), w) = e (0, w)).trans hbe.symm))]
      exact hb
  obtain ⟨G, -, hG, hb, -⟩ := exists_tubeChange hφe IsOpenEmbedding.id hcore (image_id _).symm
  let j : C(↥({b : ℂ × Circle | b.1 = 0}ᶜ), puncturedTorus) :=
    ⟨fun b => ⟨b.1, b.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hG' : G.Homotopic ((tubeCoordinates he' hK' hU).comp (smallTube he hK hr)) :=
    (ContinuousMap.Homotopic.refl j).comp hG
  intro z
  obtain ⟨w, hw⟩ := (bijective_map_of_homotopic hG' (hb a)).2 z
  exact ⟨_, (map_comp_apply _ _ a w).symm.trans hw⟩

/-- A small tube off its core is path connected. -/
theorem isPathConnected_smallTube (he : IsOpenEmbedding e) (hK : K = e '' {a | a.1 = 0})
    (hr : 0 < r) : IsPathConnected (e '' {c | ‖c.1‖ < r} \ K) := by
  have : PathConnectedSpace puncturedTorus :=
    isPathConnected_iff_pathConnectedSpace.1 isPathConnected_puncturedTorus
  exact isPathConnected_iff_pathConnectedSpace.2
    ((surjective_smallTube he hK hr).pathConnectedSpace (smallTube he hK hr).continuous)

namespace CoreCollar

variable {M : Type} [TopologicalSpace M] {h : M → ℝ} {Θ : ℝ → M → M} {t δ s : ℝ}
  (C : CoreCollar h Θ t δ s) {u : ℝ}

/-- **Not spanned below a level.** When the lattice of the small torus is a factor of the group of
the side below without the knot, no annulus there agrees with a cabling annulus on the rims and on
an arc across. -/
theorem isNotSpanned (hu : s + C.η ≤ u) (hu' : u ≤ t + δ) {e : ℂ × Circle → M}
    (he : IsOpenEmbedding e) (hK : C.core = e '' {a | a.1 = 0}) {r : ℝ} (hr : 0 < r)
    (hU : e '' {c | ‖c.1‖ < r} ⊆ range C.tube)
    (Ψ : CoprodI CoprodI.LatticeFactor ≃*
      FundamentalGroup (C.collarBand hu hu').Rest (C.collarBand hu hu').restBase)
    (hΨ : ∀ x, Ψ (CoprodI.of (i := true) x) = FundamentalGroup.map (C.collarBand hu hu').boxMap
      boxBase (CollarBand.boxLattice x))
    {A : ℂ × ℝ → M} (hA : IsCablingAnnulus C.core (e '' {c | ‖c.1‖ < r}) A) :
    IsNotSpanned ({x | h x ≤ u} \ C.core) fun w => A (w, 0) := by
  have hUC : e '' {c | ‖c.1‖ < r} \ C.core ⊆ {x | h x ≤ u} \ C.core := fun x hx => by
    obtain ⟨a, rfl⟩ := hU hx.1
    exact ⟨((C.height_tube a).le.trans hu : h (C.tube a) ≤ u), hx.2⟩
  refine isNotSpanned_of_malnormal hA (fun x hx => hx.2) hUC (isPathConnected_smallTube he hK hr)
    fun x b l hb hl => ?_
  classical
  let D := C.collarBand hu hu'
  let E : C(D.Rest, ↥({x | h x ≤ u} \ C.core)) := C.restHomeo hu hu'
  let m : C(puncturedBox, ↥({x | h x ≤ u} \ C.core)) := E.comp D.boxMap
  let g := tubeCoordinates C.isOpenEmbedding_tube C.image_tube_core.symm hU
  let k := shrinkPuncturedBox.comp g
  have hi : ContinuousMap.inclusion hUC = m.comp k := ContinuousMap.ext fun y =>
    Subtype.ext ((C.box_shrinkBox hu hu' (g y).1).trans
      (apply_tubeCoordinates C.isOpenEmbedding_tube C.image_tube_core.symm hU y)).symm
  suffices key : ∀ i, i = m.comp k → ∀ (b : FundamentalGroup ↥(e '' {c | ‖c.1‖ < r} \ C.core) x)
      (l : FundamentalGroup ↥({x | h x ≤ u} \ C.core) (i x)), FundamentalGroup.map i x b ≠ 1 →
      l * FundamentalGroup.map i x b * l⁻¹ ∈ (FundamentalGroup.map i x).range →
      l ∈ (FundamentalGroup.map i x).range from key _ hi b l hb hl
  rintro _ rfl b l hb ⟨c, hc⟩
  have hk : Surjective (FundamentalGroup.map k x) := fun z => by
    obtain ⟨w, rfl⟩ := surjective_map_shrinkPuncturedBox (g x) z
    obtain ⟨w', rfl⟩ := surjective_map_tubeCoordinates he C.isOpenEmbedding_tube hK
      C.image_tube_core.symm hr hU x w
    exact ⟨w', map_comp_apply _ _ _ _⟩
  have : PathConnectedSpace puncturedBox :=
    isPathConnected_iff_pathConnectedSpace.1 isPathConnected_puncturedBox
  let p : Path boxBase (k x) := PathConnectedSpace.somePath _ _
  let Q : CoprodI CoprodI.LatticeFactor ≃*
      FundamentalGroup ↥({x | h x ≤ u} \ C.core) ((m.comp k) x) :=
    (Ψ.trans (MulEquiv.ofBijective _ (map_homeomorph_bijective (C.restHomeo hu hu')
      D.restBase))).trans (fundamentalGroupMulEquivOfPath (p.map m.continuous))
  let L : CoprodI.LatticeFactor true ≃* FundamentalGroup puncturedBox (k x) :=
    CollarBand.boxLattice.trans (fundamentalGroupMulEquivOfPath p)
  have hQ : ∀ y, Q (CoprodI.of (i := true) y) = FundamentalGroup.map m (k x) (L y) := fun y => by
    show fundamentalGroupMulEquivOfPath (p.map m.continuous)
      (FundamentalGroup.map E D.restBase (Ψ (CoprodI.of y))) = _
    rw [hΨ]
    refine (congrArg _ (map_comp_apply E D.boxMap boxBase _).symm).trans ?_
    exact (map_fundamentalGroupMulEquivOfPath m p _).symm
  have hrange : ∀ z, FundamentalGroup.map (m.comp k) x z =
      Q (CoprodI.of (i := true) (L.symm (FundamentalGroup.map k x z))) := fun z => by
    rw [hQ, L.apply_symm_apply]
    exact map_comp_apply m k x z
  rw [hrange] at hb hc
  have ha : L.symm (FundamentalGroup.map k x b) ≠ 1 := fun e₁ => hb (by rw [e₁]; simp)
  obtain ⟨d, hd⟩ := CoprodI.mem_range_of_of_conj_mem ha (z := Q.symm l)
    ⟨L.symm (FundamentalGroup.map k x c), Q.injective (by
      rw [map_mul, map_mul, map_inv, Q.apply_symm_apply, hc, hrange])⟩
  obtain ⟨z, hz⟩ := hk (L d)
  exact ⟨z, by rw [hrange, hz, L.symm_apply_apply, hd, Q.apply_symm_apply]⟩

end CoreCollar

end Manifold3.SeifertIsotopy

end
