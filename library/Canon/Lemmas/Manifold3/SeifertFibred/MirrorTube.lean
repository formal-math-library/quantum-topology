/-
Mirror images of fibred solid tori.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.PositiveMap
import Canon.Lemmas.Manifold3.SeifertFibred.TubeOfFibred

/-!
# Mirror images of fibred solid tori

A fibred solid torus of type `(p, α)` with its circle run through backwards is one of type
`(-p, α)`, positive for the reversed orientation.  It has the same core and the same boundary, and
relative to the same section its meridian is `α Q - β H` instead of `α Q + β H`.

## Main definitions

* `Manifold3.SeifertFibration.FibredTube.mirror`: the mirror image.

## Main results

* `Manifold3.SeifertFibration.FibredTube.isPositive_mirror_iff`: its orientation.
* `Manifold3.SeifertFibration.FibredTube.HasBoundaryPair.mirror`: its meridian.
* `Manifold3.SeifertFibration.IsTubeSystem.mirror`,
  `Manifold3.SeifertFibration.isSectionOff_mirror_iff`: the mirror images of a system of tubes.
-/

open Set
open scoped Manifold Topology

noncomputable section

namespace Manifold3.SeifertFibration

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M}

namespace FibredTube

variable (V : S.FibredTube)

/-- Inversion of the circle factor. -/
private def invCircle (X : Type*) [TopologicalSpace X] : X × Circle ≃ₜ X × Circle :=
  (Homeomorph.refl X).prodCongr (Homeomorph.inv Circle)

/-- Inversion of the circle does not change the image of a product set. -/
private theorem image_comp_invCircle {X Y : Type*} (f : X × Circle → Y) (P : X → Prop) :
    (fun x : X × Circle => f (x.1, x.2⁻¹)) '' {x | P x.1} = f '' {x | P x.1} :=
  Subset.antisymm (fun _ ⟨x, hx, h⟩ => ⟨(x.1, x.2⁻¹), hx, h⟩)
    fun _ ⟨x, hx, h⟩ => ⟨(x.1, x.2⁻¹), hx, by simpa using h⟩

/-- Inversion of the circle does not change the range. -/
private theorem range_comp_invCircle {X Y : Type*} (f : X × Circle → Y) :
    range (fun x : X × Circle => f (x.1, x.2⁻¹)) = range f := by
  simpa using image_comp_invCircle f fun _ => True

/-- The **mirror image** of a fibred solid torus: its circle is run through backwards. -/
def mirror : S.FibredTube where
  toFun x := V.toFun (x.1, x.2⁻¹)
  p := -V.p
  α := V.α
  isClosedEmbedding := V.isClosedEmbedding.comp (invCircle _).isClosedEmbedding
  isCoprime := V.isCoprime.neg_left
  α_pos := V.α_pos
  comap_fibres := by
    refine Setoid.ext fun x y => (V.rel_toFun_iff _ _).trans ?_
    rw [fibredSolidTorus_rel_iff]
    refine (Equiv.inv Circle).exists_congr fun θ => ?_
    simp only [Prod.ext_iff, Subtype.ext_iff, solidTorusAct_fst, solidTorusAct_snd, Equiv.inv_apply,
      inv_zpow', inv_eq_iff_eq_inv, mul_inv, inv_inv, zpow_neg]
  mem_range_of_rel := by
    rw [range_comp_invCircle V.toFun]
    exact V.mem_range_of_rel
  range_mem_nhdsSet := by
    rw [range_comp_invCircle V.toFun, image_comp_invCircle V.toFun fun x => (x : ℂ) = 0]
    exact V.range_mem_nhdsSet

/-- A fibred solid torus and its mirror image have the same range. -/
theorem range_mirror : range V.mirror.toFun = range V.toFun :=
  range_comp_invCircle V.toFun

/-- A fibred solid torus and its mirror image have the same core. -/
theorem core_mirror : V.mirror.core = V.core :=
  image_comp_invCircle V.toFun fun x => (x : ℂ) = 0

/-- A fibred solid torus and its mirror image have the same open part. -/
theorem openPart_mirror : V.mirror.openPart = V.openPart :=
  image_comp_invCircle V.toFun fun x => ‖(x : ℂ)‖ < 1

/-- The mirror image is positive for the reversed orientation when the tube is positive. -/
theorem isPositive_mirror_iff [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    {o : Manifold.Orientation (𝓡 3) M} : V.mirror.IsPositive (-o) ↔ V.IsPositive o := by
  rw [← isPositiveAt_openTube_iff, ← isPositiveAt_openTube_iff, isPositiveAt_neg_iff_inv]
  have h : V.mirror.openTube ∘ invTorus = V.openTube := funext fun a => by
    simp [openTube, mirror, invTorus, discCoord]
  rw [h]
  simp [invTorus]

/-- If the meridian of a tube is `α Q + β H`, that of its mirror image is `α Q - β H`. -/
theorem HasBoundaryPair.mirror {V : S.FibredTube} {σ : Set M} {β : ℤ}
    (h : V.HasBoundaryPair σ β) : V.mirror.HasBoundaryPair σ (-β) := by
  obtain ⟨c, a, d, hc, hr, hh, h1, h2, h3⟩ := h
  let e : C(Circle × Circle, Circle × Circle) := ⟨fun x => (x.1, x.2⁻¹), by fun_prop⟩
  refine ⟨e.comp c, a, -d, fun x y hxy => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hxy
    exact hc (Prod.ext h1 (inv_injective h2))
  · refine (congrArg range (funext fun t => ?_)).trans
      (hr.trans (congrArg _ (range_comp_invCircle V.boundaryPoint).symm))
    exact congrArg (fun w => V.boundaryPoint ((c t).1, w)) (inv_inv (c t).2)
  · have hp : e.comp ⟨fun t : Circle => (t ^ a, t ^ d), by fun_prop⟩ =
        ⟨fun t => (t ^ a, t ^ (-d)), by fun_prop⟩ :=
      ContinuousMap.ext fun t => Prod.ext (by simp [e]) (by simp [e])
    exact hp ▸ (ContinuousMap.Homotopic.refl e).comp hh
  · show a * (V.α : ℤ) - -d * -V.p = 1
    linear_combination h1
  · show (V.α : ℤ) * a + -β * -V.p = 1
    linear_combination h2
  · show (V.α : ℤ) * -d + -β * V.α = 0
    linear_combination -h3

end FibredTube

variable {r : ℕ} {V : Fin (r + 1) → S.FibredTube}

/-- The mirror images of a system of tubes. -/
theorem IsTubeSystem.mirror (hV : S.IsTubeSystem V) : S.IsTubeSystem fun i => (V i).mirror := by
  obtain ⟨hd, h0, h2, hc⟩ := hV
  refine ⟨fun i j hij => ?_, h0, h2, fun W hW => ?_⟩
  · simpa only [FibredTube.range_mirror] using hd hij
  · simpa only [FibredTube.core_mirror] using hc W hW

/-- The mirror images of the tubes have the same sections outside them. -/
theorem isSectionOff_mirror_iff {σ : Set M} :
    S.IsSectionOff (fun i => (V i).mirror) σ ↔ S.IsSectionOff V σ := by
  simp only [IsSectionOff, FibredTube.openPart_mirror]

end Manifold3.SeifertFibration
