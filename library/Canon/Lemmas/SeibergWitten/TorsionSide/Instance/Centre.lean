/-
Centres of degrees: they exist on connected manifolds with torus ends and differ by even classes.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.Winding
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.DatumParity

/-!
# Centres of degrees

Twice the degree of a field of a datum is an integer, its parity does not depend on the datum or
on the field, and the degree is linear in the class of the map to the circle.  So twice the
degrees of one field are the coordinates of a centre; where there is a datum two centres differ
by an even class, and an even class added to a centre gives a centre.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.exists_isCentre`: existence.
* `SeibergWitten.TorsionSide.TorusManifold.IsCentre.exists_eq_add_two_nsmul`: uniqueness.
* `SeibergWitten.TorsionSide.TorusManifold.IsCentre.add_two_nsmul`: the converse.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory Module AlgebraicTopology

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold

open Cylinder

variable {P : TorusManifold}

/-- In another basis the coordinates of a class are the combinations of the old ones. -/
theorem coord_eq_sum {n n' : ℕ} (b : Basis (Fin n) ℤ P.H) (b₀ : Basis (Fin n') ℤ P.H) (j : Fin n)
    (z : P.H) : b.coord j z = ∑ l, b.coord j (b₀ l) * b₀.coord l z := by
  refine (congrArg (b.coord j) (b₀.sum_repr z).symm).trans ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun l _ => by
    rw [map_smul, smul_eq_mul, mul_comm, Basis.coord_apply b₀]

/-- The degree against a coordinate map in terms of a basis of another datum. -/
theorem Data.degree_circleMap_eq_sum [ConnectedSpace P.carrier] {n n' : ℕ}
    {b : Basis (Fin n) ℤ P.H} {b₀ : Basis (Fin n') ℤ P.H} (d : P.Data b) (d₀ : P.Data b₀)
    (j : Fin n) {u : P.Field} (hu : IsEndField d₀.isFrame d₀.endField u) :
    IsTuraevClass.degree P.orientation d₀.isFrame (d.circleMap j) u =
      ∑ l, (b.coord j (b₀ l) : ℝ) * d₀.degree u l := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) P.carrier
  have : PathConnectedSpace P.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨K, hK, hKd⟩ := d₀.exists_compact_direction hu
  have hK2 : ∀ x ∉ K, direction d₀.isFrame u x 2 = 0 := fun x hx => by
    rw [(hKd x hx).2]
    exact d₀.direction_two x (hKd x hx).1
  refine degree_eq_sum P.orientation d₀.isFrame d₀.orientation_eq d₀.isFrame hu.contMDiff
    hu.ne_zero hK hK2 d₀.contMDiff_circleMap d₀.isWindingHom_circleMap (d.contMDiff_circleMap j)
    (fun l => b.coord j (b₀ l)) ?_
  have hh : ∑ l, b.coord j (b₀ l) • (b₀.coord l).toAddMonoidHom.comp P.classMap =
      (b.coord j).toAddMonoidHom.comp P.classMap := by
    refine AddMonoidHom.ext fun y => ?_
    refine Eq.trans ?_ (coord_eq_sum b b₀ j (P.classMap y)).symm
    simp
  rw [hh]
  exact d.isWindingHom_circleMap j

/-- **A connected manifold with torus ends has a centre.** -/
theorem exists_isCentre (P : TorusManifold) [ConnectedSpace P.carrier] : ∃ m, P.IsCentre m := by
  classical
  by_cases h : ∃ (n : ℕ) (b : Basis (Fin n) ℤ P.H), Nonempty (P.Data b)
  swap
  · exact ⟨0, fun b d => absurd ⟨_, b, ⟨d⟩⟩ h⟩
  obtain ⟨n₀, b₀, ⟨d₀⟩⟩ := h
  have h₀ : IsEndField d₀.isFrame d₀.endField d₀.endField := d₀.isEndField
  choose k hk using fun l => d₀.exists_int_two_mul_degree h₀ (d₀.contMDiff_circleMap l)
    (d₀.isWindingHom_circleMap l).2.1
  refine ⟨∑ l, k l • b₀ l, fun {n} b d u hu j => ?_⟩
  obtain ⟨k', hk'⟩ := d.exists_int_degree_sub_degree d₀ hu h₀ (d.contMDiff_circleMap j)
    (d.isWindingHom_circleMap j).2.1
  refine ⟨k', ?_⟩
  rw [Data.degree_circleMap_eq_sum d d₀ j h₀] at hk'
  have hm : (b.coord j (∑ l, k l • b₀ l) : ℝ) / 2 =
      ∑ l, (b.coord j (b₀ l) : ℝ) * d₀.degree d₀.endField l := by
    rw [map_sum, Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_zsmul, zsmul_eq_mul, Int.cast_id, Int.cast_mul, ← hk l, Data.degree]
    ring
  rw [hm]
  show IsTuraevClass.degree P.orientation d.isFrame (d.circleMap j) u = _
  linarith

/-- **Centres differ by even classes** where there is a datum. -/
theorem IsCentre.exists_eq_add_two_nsmul {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.Data b)
    {m m' : P.H} (hm : P.IsCentre m) (hm' : P.IsCentre m') : ∃ s : P.H, m' = m + 2 • s := by
  choose k hk using hm b d d.endField d.isEndField
  choose k' hk' using hm' b d d.endField d.isEndField
  refine ⟨∑ j, (k j - k' j) • b j, b.ext_elem fun i => ?_⟩
  have h : (b.coord i m' : ℝ) = b.coord i m + 2 * (k i - k' i) := by
    linarith [hk i, hk' i]
  have h' : b.coord i m' = b.coord i m + 2 * (k i - k' i) := by exact_mod_cast h
  simpa [Basis.coord_apply, Finsupp.single_apply, two_mul, two_nsmul] using h'

/-- An even class added to a centre gives a centre. -/
theorem IsCentre.add_two_nsmul {m : P.H} (hm : P.IsCentre m) (s : P.H) :
    P.IsCentre (m + 2 • s) := fun b d u hu j => by
  obtain ⟨k, hk⟩ := hm b d u hu j
  refine ⟨k - b.coord j s, ?_⟩
  rw [hk, map_add, map_nsmul]
  push_cast [nsmul_eq_mul]
  ring

end SeibergWitten.TorsionSide.TorusManifold

end
