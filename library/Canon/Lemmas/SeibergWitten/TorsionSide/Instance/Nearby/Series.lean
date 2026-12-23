/-
The series of regular data from zeros which persist.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.Winding
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.ClosedPersists
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Counts
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Degree
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.SignRules

/-!
# The series from persisting zeros

Monopoles of two data of a piece whose fields have the same direction functions have the same
class, whatever the two frames are.  So when the zeros of a datum up to a level persist to the
nearby data with their directions and signs, and nothing else of a lower level appears there,
the series of the nearby data are that of the datum below that level.  Without ends the series
always persist.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.Data.relClass_mk_eq_of_direction_eq`: the classes.
* `SeibergWitten.TorsionSide.TorusManifold.Data.eventually_exists_mapSeries_eq_ite_of_persisted`:
  the series.
* `SeibergWitten.TorsionSide.TorusManifold.eventually_exists_chosenSign_series_eq_ite`: the
  persistence asked of the counts.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold MeasureTheory Module GroupRing

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold

open Cylinder

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H}

namespace Data

/-- **The degree is read from the direction function alone.** -/
theorem degree_eq_of_direction_eq [ConnectedSpace P.carrier] (d d' : P.Data b) {u u' : P.Field}
    (hu : IsEndField d.isFrame d.endField u) (hu' : IsEndField d'.isFrame d'.endField u')
    (h : direction d'.isFrame u' = direction d.isFrame u) (j : Fin n) :
    d'.degree u' j = d.degree u j := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) P.carrier
  have : PathConnectedSpace P.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨K, hK, hK2⟩ := d.exists_isCompact_direction_two hu
  have hK2' : ∀ x ∉ K, direction d'.isFrame u' x 2 = 0 := fun x hx => by rw [h]; exact hK2 x hx
  refine (Cylinder.degree_eq_of_isWindingHom P.orientation d.isFrame d.orientation_eq d'.isFrame
    hu'.contMDiff hu'.ne_zero hK hK2' (d'.contMDiff_circleMap j) (d.contMDiff_circleMap j)
    (d'.isWindingHom_circleMap j) (d.isWindingHom_circleMap j)).trans ?_
  show _ = IsTuraevClass.degree P.orientation d.isFrame (d.circleMap j) u
  rw [degree_eq_integral_of_horizontal P.orientation d.isFrame d.orientation_eq d'.isFrame
      (d.contMDiff_circleMap j) hu'.contMDiff hu'.ne_zero hK hK2',
    degree_eq_integral_of_horizontal P.orientation d.isFrame d.orientation_eq d.isFrame
      (d.contMDiff_circleMap j) hu.contMDiff hu.ne_zero hK hK2, h]

/-- **Monopoles with the same direction function have the same class.** -/
theorem relClass_mk_eq_of_direction_eq [ConnectedSpace P.carrier] (d d' : P.Data b) (m : P.H)
    (p : EndSolution d.isFrame d.endField d.form d.reference)
    (q : EndSolution d'.isFrame d'.endField d'.form d'.reference)
    (h : direction d'.isFrame q.1.1 = direction d.isFrame p.1.1) :
    d'.relClass m (Quot.mk _ q) = d.relClass m (Quot.mk _ p) := by
  simp only [relClass_mk, fieldClass, degree_eq_of_direction_eq d d' p.2.1 q.2.1 h]

/-- **The series from persisting zeros.**  For every class near that of the datum let a datum of
that class have, for each zero of level at most `k + 1` of the datum, a monopole with the
direction function of a representative and the sign of the zero, distinct zeros giving monopoles
which are not conjugate, and let all its zeros of level at most `k` be among these.  Below `k`
the series of the nearby data are that of the datum below `k + 1`. -/
theorem eventually_exists_mapSeries_eq_ite_of_persisted [ConnectedSpace P.carrier] (d : P.Data b)
    (m : P.H) {sgn : ∀ d : P.Data b, d.Zero → ℤ} {k : ℝ}
    (hpersist : ∀ᶠ x in 𝓝 d.periods, ∃ (d' : P.Data b)
      (g : {z : d.Zero // b.constr ℤ d.periods (d.relClass m z) ≤ k + 1} →
        EndSolution d'.isFrame d'.endField d'.form d'.reference),
      d'.periods = x ∧ Function.Injective (fun z => (Quot.mk _ (g z) : d'.Zero)) ∧
        (∀ z : d'.Zero, b.constr ℤ x (d'.relClass m z) ≤ k → ∃ i, Quot.mk _ (g i) = z) ∧
        ∀ i, (∃ p, Quot.mk _ p = i.1 ∧ direction d'.isFrame (g i).1.1 =
            direction d.isFrame p.1.1) ∧
          sgn d' (Quot.mk _ (g i)) = sgn d i.1) :
    ∀ᶠ x in 𝓝 d.periods, ∃ d' : P.Data b, d'.periods = x ∧ ∀ h, b.constr ℤ x h ≤ k →
      mapSeries (d'.relClass m) (sgn d') h =
        if b.constr ℤ d.periods h ≤ k + 1 then mapSeries (d.relClass m) (sgn d) h else 0 := by
  filter_upwards [hpersist] with x ⟨d', g, hx, hinj, hsurj, hg⟩
  refine ⟨d', hx, fun h hh => ?_⟩
  have hcls : ∀ i, d'.relClass m (Quot.mk _ (g i)) = d.relClass m i.1 := fun i => by
    obtain ⟨⟨p, hp, hdir⟩, -⟩ := hg i
    rw [← hp]
    exact d.relClass_mk_eq_of_direction_eq d' m p (g i) hdir
  have himage : d'.relClass m ⁻¹' {h} =
      (fun i => (Quot.mk _ (g i) : d'.Zero)) '' {i | d.relClass m i.1 = h} := by
    ext z
    refine ⟨fun (hz : d'.relClass m z = h) => ?_, ?_⟩
    · obtain ⟨i, rfl⟩ := hsurj z (hz.symm ▸ hh)
      exact ⟨i, (hcls i).symm.trans hz, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact (hcls i).trans hi
  unfold mapSeries
  rw [himage]
  refine ((finsum_mem_image hinj.injOn).trans
    (finsum_mem_congr rfl fun i _ => (hg i).2)).trans ?_
  split_ifs with hle
  · rw [← finsum_mem_image (f := sgn d) Subtype.val_injective.injOn]
    refine finsum_mem_congr (Set.ext fun z => ⟨?_, fun (hz : d.relClass m z = h) => ?_⟩)
      fun _ _ => rfl
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · exact ⟨⟨z, hz.symm ▸ hle⟩, hz, rfl⟩
  · exact finsum_mem_eq_zero_of_forall_eq_zero fun i (hi : d.relClass m i.1 = h) =>
      absurd (hi ▸ i.2) hle

end Data

/-- **The series of the signs against the chosen outward field persist**: on a piece without ends
always, and on a piece with ends where its zeros persist with their signs. -/
theorem eventually_exists_chosenSign_series_eq_ite (P : TorusManifold) [ConnectedSpace P.carrier]
    (hex : ∀ (P : TorusManifold), ConnectedSpace P.carrier →
      ∀ x : Fin (finrank ℤ P.H) → ℝ,
        (∀ i, ∃ g ∈ testClasses P i, P.basisH.constr ℤ x g ≠ 0) →
          ∃ d : P.Data P.basisH, d.periods = x)
    (m : P.H) (d : P.Data P.basisH) (k : ℝ)
    (hpersist : P.numEnds ≠ 0 → ∀ᶠ x in 𝓝 d.periods, ∃ (d' : P.Data P.basisH)
      (g : {z : d.Zero // P.basisH.constr ℤ d.periods (d.relClass m z) ≤ k + 1} →
        EndSolution d'.isFrame d'.endField d'.form d'.reference),
      d'.periods = x ∧ Function.Injective (fun z => (Quot.mk _ (g z) : d'.Zero)) ∧
        (∀ z : d'.Zero, P.basisH.constr ℤ x (d'.relClass m z) ≤ k → ∃ i, Quot.mk _ (g i) = z) ∧
        ∀ i, (∃ p, Quot.mk _ p = i.1 ∧ direction d'.isFrame (g i).1.1 =
            direction d.isFrame p.1.1) ∧
          d'.chosenSign (Quot.mk _ (g i)) = d.chosenSign i.1) :
    ∀ᶠ x in 𝓝 d.periods, ∃ d' : P.Data P.basisH, d'.periods = x ∧
      ∀ h, P.basisH.constr ℤ x h ≤ k → mapSeries (d'.relClass m) d'.chosenSign h =
        if P.basisH.constr ℤ d.periods h ≤ k + 1 then
          mapSeries (d.relClass m) d.chosenSign h else 0 := by
  by_cases hP : P.numEnds = 0
  · have := P.compactSpace_of_numEnds_eq_zero hP
    obtain ⟨ε, hε⟩ := exists_chosenSign_mk_eq (P := P) hP
    refine Data.eventually_exists_mapSeries_relClass_eq hP m
      (sgn := fun d => d.chosenSign) (ε := (ε : ℤ)) (fun d p c hc => hε d p c hc)
      (fun x hx => ?_) d k
    refine hex P inferInstance x fun i => ?_
    obtain _ | i := i
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
      exact ⟨P.basisH j, mem_univ _, by rw [Basis.constr_basis]; exact hj⟩
    · exact (Fin.cast hP i).elim0
  · exact d.eventually_exists_mapSeries_eq_ite_of_persisted m (hpersist hP)

end SeibergWitten.TorsionSide.TorusManifold

end
