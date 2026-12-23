/-
The general point of a split reductive group in a Borel subgroup.
-/
import Canon.Lemmas.StatementNotions.GenusOne.FlaggedPoints
import Canon.Lemmas.StatementNotions.GenusOne.TorusExpansion

/-!
# The general point with a flag

Lemmas only.  A point `y` of the Borel subgroup and a point `n` of the opposite unipotent subgroup
give the point `n y n⁻¹`, which keeps the flag of `n`.

## Main definitions

* `HopfAlgebra.CellDatum.lowerPt`, `HopfAlgebra.CellDatum.borelPt`: the points `n` and `y` with
  given coordinates.
* `HopfAlgebra.CellDatum.flagPt`: the point `n y n⁻¹`.
* `StatementNotions.GenusOne.torusGerm.point`: the general point of the torus near a given point.
-/

noncomputable section

open Multiplicative (ofAdd)

universe u

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) {R S : Type*} [CommRing R]
  [Algebra k R] [CommRing S] [Algebra k S]

/-- The point of the lower unipotent subgroup with the coordinates `a`. -/
def lowerPt (a : ι → R) : Points k H R :=
  (D.lneg.map fun i => D.x i (a i)).prod

/-- The point of the Borel subgroup with the coordinates `t` and `a`. -/
def borelPt (t : Multiplicative X →* R) (a : ι → R) : Points k H R :=
  D.tor t * (D.lpos.map fun i => D.x i (a i)).prod

/-- The general point in a Borel subgroup, with the coordinates `t` and `a`. -/
def flagPt (t : Multiplicative X →* R) (a : ι → R) : Points k H R :=
  D.lowerPt a * D.borelPt t a * (D.lowerPt a)⁻¹

/-- The points of the big cell. -/
theorem lowerPt_mul_borelPt (t : Multiplicative X →* R) (a : ι → R) :
    D.lowerPt a * D.borelPt t a = D.cellPt t a :=
  (mul_assoc _ _ _).symm

/-- Points of the lower unipotent subgroup are natural. -/
theorem map_lowerPt (φ : R →ₐ[k] S) (a : ι → R) :
    pointsMap k H φ (D.lowerPt a) = D.lowerPt fun i => φ (a i) := by
  rw [lowerPt, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ => D.map_x φ i (a i))

/-- Points of the Borel subgroup are natural. -/
theorem map_borelPt (φ : R →ₐ[k] S) (t : Multiplicative X →* R) (a : ι → R) :
    pointsMap k H φ (D.borelPt t a) = D.borelPt ((φ : R →* S).comp t) fun i => φ (a i) := by
  rw [borelPt, map_mul, D.map_tor, map_list_prod, List.map_map]
  exact congrArg (_ * ·) (congrArg List.prod (List.map_congr_left fun i _ => D.map_x φ i (a i)))

/-- Points with a flag are natural. -/
theorem map_flagPt (φ : R →ₐ[k] S) (t : Multiplicative X →* R) (a : ι → R) :
    pointsMap k H φ (D.flagPt t a) = D.flagPt ((φ : R →* S).comp t) fun i => φ (a i) := by
  rw [flagPt, map_mul, map_mul, map_inv, map_lowerPt, map_borelPt]
  rfl

variable {D} in
/-- The points with coordinates are members of the Borel subgroup. -/
theorem borelPt_mem_borel {b : D.P.Base} (hb : ∀ i ∈ D.lpos, b.IsPos i) (t : Multiplicative X →* R)
    (a : ι → R) : D.borelPt t a ∈ D.borel b R := by
  refine mul_mem (Subgroup.subset_closure (Or.inl ⟨t, rfl⟩)) (list_prod_mem fun g hg => ?_)
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hg
  exact Subgroup.subset_closure (Or.inr ⟨i, hb i hi, a i, rfl⟩)

end HopfAlgebra.CellDatum

/-- The general point of the torus near `t`, in coordinates whose `l`-th powers are those of the
torus. -/
def StatementNotions.GenusOne.torusGerm.point {k Λ : Type*} [Field k] [AddCommGroup Λ]
    (t : Multiplicative Λ →* kˣ) (l : ℕ) : Multiplicative Λ →* torusGerm k Λ :=
  (expand t l : _ →* _).comp (AddMonoidAlgebra.of k Λ)

end
