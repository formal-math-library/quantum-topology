/-
The plane map of the plumbing, after the squeeze of the plane onto the band and the strip, is
plumbing data.
-/
import Canon.Lemmas.Skein.Punctured.CrossSqueeze
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlumbingDescent
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlumbingInterior
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlumbingPlaneJacobian
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlumbingSeparated
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlumbingSmooth

/-!
# The plumbing data of the plane map

The plane map `Skein.TwicePuncturedDisc.Plumbing.planeMap` and the height
`Skein.TwicePuncturedDisc.Plumbing.planeHeight` have the required properties only on the union of
the horizontal band and the vertical strip.  The squeeze `Skein.Punctured.squeeze (5/76)` carries
the plane without the integer lattice into this union and is the identity on the cross of
half-width `1/76`.  This file proves that the composites with the squeeze, together with the
change of heights `Skein.TwicePuncturedDisc.Plumbing.level`, are plumbing data: they define a
smooth, injective, orientation-preserving map of the thickened once-punctured torus to the
thickened twice-punctured disc.

## Main results

* `Skein.TwicePuncturedDisc.Plumbing.isPlumbingData`: the plumbing data.
* `Skein.TwicePuncturedDisc.Plumbing.plumbingMap_proj_of_mem_cross`: the map of thickened surfaces
  at the points over the cross of half-width `1/76`, where the squeeze is the identity.
-/

open scoped ContDiff

namespace Skein.TwicePuncturedDisc.Plumbing

open Skein.Punctured

/-- The union of the vertical strips of half-width `1/30` and the horizontal bands of half-width
`1/4`, in terms of the distances of the coordinates to the nearest integers. -/
theorem mem_band_union_strip_of_lt {q : ℝ × ℝ}
    (h : 1 / 2 - 1 / 30 < |q.1 - round q.1| ∨ 1 / 2 - 1 / 4 < |q.2 - round q.2|) :
    q ∈ band ∪ strip := by
  rcases h with h | h
  · refine Or.inr (mem_strip.2 ?_)
    have h1 := abs_offInt_add_abs_offHalf q.1
    rw [offInt] at h1
    linarith
  · refine Or.inl (mem_band.2 ?_)
    have h1 := abs_offInt_add_abs_offHalf q.2
    rw [offInt] at h1
    linarith

/-- The squeeze onto the cross of half-width `5/76` carries the plane without the lattice into the
union of the band and the strip. -/
theorem squeeze_mem_band_union_strip {q : ℝ × ℝ} (hq : q ∉ lattice) :
    squeeze (5 / 76) q ∈ band ∪ strip :=
  mem_band_union_strip_of_lt
    (lt_abs_squeeze_sub_round (by norm_num) (by norm_num) (by norm_num) (by norm_num) hq)

/-- The cross of half-width `1/76` lies in the union of the band and the strip. -/
theorem mem_band_union_strip_of_mem_cross {q : ℝ × ℝ} (hq : q ∈ cross (1 / 76)) :
    q ∈ band ∪ strip := by
  refine mem_band_union_strip_of_lt (hq.imp (fun h => ?_) fun h => ?_) <;> linarith

/-- **The plumbing data of the plane map**: the plane map and the height of the plumbing, after
the squeeze of the plane without the lattice into the union of the band and the strip, and the
change of heights `level`, define a smooth, injective, orientation-preserving map of the
thickened once-punctured torus to the thickened twice-punctured disc. -/
theorem isPlumbingData :
    IsPlumbingData (planeMap ∘ squeeze (5 / 76)) (planeHeight ∘ squeeze (5 / 76)) level := by
  have hlat : ∀ n : ℝ × ℝ, n ∈ lattice → ∃ m k : ℤ, n = ((m : ℝ), (k : ℝ)) := by
    intro n hn
    obtain ⟨m, k, h1, h2⟩ := Cover.mem_lattice_iff_exists.1 hn
    exact ⟨m, k, Prod.ext h1 h2⟩
  refine IsPlumbingData.of_comp (U := band ∪ strip)
    (fun q hq => contDiffAt_squeeze (by norm_num) (by norm_num) hq)
    (fun q hq => squeeze_mem_band_union_strip hq) ?_
    (fun q hq => exists_hasFDerivAt_squeeze (by norm_num) (by norm_num) hq)
    (fun q q' hq hq' h => sub_mem_lattice_of_squeeze_sub_mem (by norm_num) hq hq' h)
    (fun p hp => contDiffAt_planeMap hp) (fun p hp => contDiffAt_planeHeight hp) ?_ ?_
    (fun p hp => planeMap_mem_interior hp) (fun p hp => det_fderiv_planeMap_pos hp)
    contDiff_level deriv_level_pos
    (fun p p' t t' hp hp' h1 h2 => sub_mem_lattice_of_planeMap_eq t t' hp hp' h1 h2)
  · intro q n _ hn
    obtain ⟨m, k, rfl⟩ := hlat n hn
    exact squeeze_add _ q m k
  · intro p n _ hn
    obtain ⟨m, k, rfl⟩ := hlat n hn
    exact planeMap_add p m k
  · intro p n _ hn
    obtain ⟨m, k, rfl⟩ := hlat n hn
    exact planeHeight_add p m k

/-- On the cross of half-width `1/76` the squeeze is the identity, so that the map of thickened
surfaces defined by the plumbing data sends the point at the height `t` over the point under `q`
to the point at the height `planeHeight q + level t` over `planeMap q`. -/
theorem plumbingMap_proj_of_mem_cross {q : ℝ × ℝ} (hq : q ∈ cross (1 / 76)) (t : ℝ) :
    plumbingMap (planeMap ∘ squeeze (5 / 76)) (planeHeight ∘ squeeze (5 / 76)) level (proj q, t) =
      (toDisc (planeMap q), planeHeight q + level t) := by
  have h1 : squeeze (5 / 76) q = q :=
    squeeze_eq_self (by norm_num) (by norm_num) (by convert hq using 2; norm_num)
  rw [isPlumbingData.plumbingMap_proj (not_mem_lattice_of_mem_cross (by norm_num) hq),
    Function.comp_apply, Function.comp_apply, h1]

end Skein.TwicePuncturedDisc.Plumbing
