/-
Finitely many tuples of monopoles of the pieces of a cut have the structure of a field.
-/
import Canon.Lemmas.GroupRing.ConeSeries.Tuples
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.CutSeries
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.TupleClass

/-!
# The tuples of one structure

The fields glued from tuples of monopoles of the pieces of a closed cut manifold have the shifted
sums of the classes of the tuples.  So when the classes of each piece are finite below every level,
finitely many tuples have fields homologous to a given one.

## Main results

* `SeibergWitten.TorsionSide.TorusCut.Neck.finite_setOf_homologous_tuples`: the finiteness.
-/

open scoped Manifold ContDiff
open Set Module Manifold

noncomputable section

namespace SeibergWitten.TorsionSide.TorusCut.Neck

open Cylinder

variable {M : TorusManifold} {ι : Type} [Fintype ι] {P : ι → TorusManifold} {C : TorusCut M P}
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} {d : ∀ a, (P a).Data (b a)} {r : ℝ}
  [∀ a, ConnectedSpace (P a).carrier] [CompactSpace M.carrier] [ConnectedSpace M.carrier]
  (N : C.Neck d)

/-- **Finitely many tuples have fields in one structure.** -/
theorem finite_setOf_homologous_tuples (h : C.IsMatched d r) (hM : M.numEnds = 0) {nM : ℕ}
    {bM : Basis (Fin nM) ℤ M.H} (dM : M.Data bM) {m : ∀ a, (P a).H}
    (hm : ∀ a, (P a).IsCentre (m a)) {mM : M.H} (hmM : M.IsCentre mM) {s : M.H}
    (hs : 2 • s + mM = ∑ a, TorusManifold.mapH (C.incl a) (m a)) {φ : M.H →+ ℤ}
    (hfinite : ∀ a k,
      {z | φ (TorusManifold.mapH (C.incl a) ((d a).relClass (m a) z)) ≤ k}.Finite)
    (p : ∀ a, (d a).Zero → EndSolution (d a).isFrame (d a).endField (d a).form (d a).reference)
    (hp : ∀ a z, Quot.mk _ (p a z) = z) {v : (∀ a, (d a).Zero) → M.Field}
    (hv : ∀ z, (ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, v z x⟩ : TangentBundle (𝓡 3) M.carrier)) ∧ ∀ x, v z x ≠ 0)
    (hvU : ∀ z, ∀ x ∈ C.seamRegion d 1,
      direction N.isFrame (v z) x = direction N.isFrame N.field x)
    (hvdir : ∀ z a x, direction N.isFrame (v z) (C.pushed d a x) =
      direction (N.isFrame_piece a) (p a (z a)).1.1 x)
    (u : M.Field) : {z | SmoothEulerStructure.Homologous (𝓡 3) (v z) u}.Finite := by
  rcases Set.eq_empty_or_nonempty {z | SmoothEulerStructure.Homologous (𝓡 3) (v z) u} with
    h0 | ⟨z₀, hz₀⟩
  · simp [h0]
  have hEF := fun z => dM.isEndField_of_numEnds_eq_zero hM (u := v z) (hv z).1 (hv z).2
  have hcls : ∀ z, dM.fieldClass mM (v z) =
      s + ∑ a, TorusManifold.mapH (C.incl a) ((d a).relClass (m a) (z a)) := fun z => by
    rw [N.fieldClass_eq_add_sum h hM dM hm hmM hs (hEF z)
      (fun x hx => (congrFun (hvU z x hx) 2).trans (N.isRotatedFlatRegion.direction_two x hx))
      (w := fun a => (p a (z a)).1.1) (fun a => (p a (z a)).2.1)
      (fun a x => (hvdir z a x).symm)]
    refine congrArg (s + ·) (Finset.sum_congr rfl fun a _ => ?_)
    rw [← TorusManifold.Data.relClass_mk, hp]
  refine (GroupRing.finite_setOf_sum_eq (R := ℤ) (φ := φ) (sgn := fun _ _ => 1)
    (fun a k => (hfinite a k).subset fun z hz => hz.2) (fun _ _ => isUnit_one)
    (∑ a, TorusManifold.mapH (C.incl a) ((d a).relClass (m a) (z₀ a)))).subset fun z hz => ?_
  refine add_left_cancel (a := s) ?_
  rw [← hcls, ← hcls]
  exact TorusManifold.Data.fieldClass_eq_of_homologous dM dM mM (hEF z) (hEF z₀)
    (hz.trans hz₀.symm)

end SeibergWitten.TorsionSide.TorusCut.Neck

end
