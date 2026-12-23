/-
Moving points of the colour of all strands.
-/
import Canon.Lemmas.RibbonGraph.Lanes
import Canon.Lemmas.Skein.SLnCounit.EndRow

/-!
# Moving points of the colour of all strands

Lanes whose points have the colour of all strands and given directions.  If at every time their
second coordinates are in the order of the points, their diagram has an identity as value: the
first coordinates can be moved to the centre line.

## Main definitions

* `Skein.SLnCounit.colouredPoints`: the moving points.

## Main results

* `Skein.SLnCounit.presentedVal_colouredPoints_of_ordered`: the value when they keep their order.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

variable {R : Type u} [CommRing R] {n m : ℕ} (v : Rˣ)

/-- The moving points of lanes with the colour of all strands and the directions `k`, framed by
the first coordinate direction. -/
def colouredPoints (L : Lanes m) (k : Fin m → Bool) : MovingPoints (Fin m) (VectorCat R n v) :=
  { L.points (colour v) with dir := k }

/-- Their ends are rows. -/
theorem boundary_colouredPoints (L : Lanes m) (k : Fin m → Bool) {t : ℝ} {q : Fin m → ℝ}
    {hq : ∀ i, q i ∈ Ioo (0 : ℝ) 1} {hmono : StrictMono q} (h : ∀ i, L.pos i t = (1 / 2, q i)) :
    (endRow (R := R) (n := n) v k q hq hmono).pts = ((colouredPoints v L k).boundary t).pts :=
  congrArg range (funext fun i => by simp [colouredPoints, Lanes.points, Lanes.tracks, h])

variable {v}

/-- **Points that keep their order have an identity as value.** -/
theorem presentedVal_colouredPoints_of_ordered (L : Lanes m) (k : Fin m → Bool)
    (hord : ∀ t, StrictMono fun i => (L.pos i t).2)
    {q q' : Fin m → ℝ} {hq : ∀ i, q i ∈ Ioo (0 : ℝ) 1} {hmono : StrictMono q}
    {hq' : ∀ i, q' i ∈ Ioo (0 : ℝ) 1} {hmono' : StrictMono q'}
    (h0 : ∀ i, L.pos i 0 = (1 / 2, q i)) (h1 : ∀ i, L.pos i 1 = (1 / 2, q' i))
    {D : Diagram (endRow (R := R) (n := n) v k q hq hmono) (endRow v k q' hq' hmono')}
    (hD : D.figure = (colouredPoints v L k).figure) :
    D.presentedVal (VectorCat.isRibbon_twist v) isCentred_endRow isCentred_endRow =
      eqToHom (congrArg tensorList evalObj_endRow) := by
  have hθ := VectorCat.isRibbon_twist (R := R) (n := n) v
  obtain ⟨δ, hδ, hc⟩ := L.const_near
  -- the points moved to the centre line
  let M : Lanes m :=
    { pos := fun i t => (1 / 2, (L.pos i t).2)
      contDiff_pos := fun i => contDiff_const.prodMk (L.contDiff_pos i).snd
      pos_mem := fun i t => ⟨⟨by norm_num, by norm_num⟩, (L.pos_mem i t).2⟩
      pos_injective := fun i j t he => (hord t).injective (Prod.mk.inj he).2
      const_near := ⟨δ, hδ, fun i t => ⟨fun ht => by rw [(hc i t).1 ht],
        fun ht => by rw [(hc i t).2 ht]⟩⟩
      fst_zero := fun _ => rfl
      fst_one := fun _ => rfl }
  have hM0 : ∀ i, M.pos i 0 = (1 / 2, q i) := fun i => by simp [M, h0 i]
  have hM1 : ∀ i, M.pos i 1 = (1 / 2, q' i) := fun i => by simp [M, h1 i]
  obtain ⟨D', hD'⟩ := (colouredPoints v M k).exists_diagram _ _
    (boundary_colouredPoints v M k (hq := hq) (hmono := hmono) hM0)
    (boundary_colouredPoints v M k (hq := hq') (hmono := hmono') hM1)
  rw [MovingPoints.presentedVal_eq_of_homotopy hθ
    (fun i z => ((1 - z.1) * (L.pos i z.2).1 + z.1 * (1 / 2), (L.pos i z.2).2))
    (fun _ _ => ((1 : ℝ), (0 : ℝ)))
    (fun i => (((contDiff_const.sub contDiff_fst).mul ((L.contDiff_pos i).fst.comp
      contDiff_snd)).add (contDiff_fst.mul contDiff_const)).prodMk
      ((L.contDiff_pos i).snd.comp contDiff_snd))
    (fun _ => contDiff_const)
    (fun i u hu t => ⟨MovingPoints.combo_mem_Ioo (L.pos_mem i t).1 ⟨by norm_num, by norm_num⟩
      hu.1 hu.2, (L.pos_mem i t).2⟩)
    (fun _ _ _ _ => by simp)
    (fun i j u _ t he => (hord t).injective (Prod.mk.inj he).2)
    ⟨δ, hδ, fun i u _ t => ⟨fun ht => ⟨?_, rfl⟩, fun ht => ⟨?_, rfl⟩⟩⟩
    (colouredPoints v L k) (colouredPoints v M k) rfl rfl
    (fun i t => ⟨by simp [colouredPoints, Lanes.points, Lanes.tracks], rfl⟩)
    (fun i t => ⟨by simp [colouredPoints, Lanes.points, Lanes.tracks, M], rfl⟩)
    isCentred_endRow isCentred_endRow (boundary_colouredPoints v L k h0)
    (boundary_colouredPoints v L k h1) hD hD']
  · refine (isCentredEvaluation_presentedVal hθ).upright isCentred_endRow isCentred_endRow D' _
      evalObj_endRow (by rw [hD']; rfl) ?_
    rw [hD']
    rintro z ⟨i, s, -, x, hx, y, hy, w, rfl⟩
    have hd : (deriv (M.pos i) s).1 = 0 :=
      HasDerivAt.unique ((M.contDiff_pos i).differentiable (by simp) s).hasDerivAt.fst
        (hasDerivAt_const s _)
    refine ⟨rfl, ?_, ?_⟩
    · simp [MovingPoints.velocity, colouredPoints, outward_ne_zero, hx.ne']
    · simpa [MovingPoints.velocity, MovingPoints.normal, colouredPoints, Lanes.points,
      Lanes.tracks, hd] using hy
  · simp only [(hc i t).1 ht, L.fst_zero i, sub_zero, one_mul, zero_mul, add_zero]
    exact Prod.ext (by ring) rfl
  · simp only [(hc i t).2 ht, L.fst_one i, sub_zero, one_mul, zero_mul, add_zero]
    exact Prod.ext (by ring) rfl

end Skein.SLnCounit

end
