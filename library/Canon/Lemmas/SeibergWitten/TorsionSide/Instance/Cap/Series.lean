/-
The series of a closed piece from lists of monopoles by tuples.
-/
import Canon.Lemmas.GroupRing.ConeSeries.Tuples
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.Count

/-!
# The series of a closed piece as a series of tuples

Let finitely many families of classes be finite below a level, let every tuple have a field whose
class is the shifted sum of the classes, and let, in every structure, the monopoles of long necks
be listed by the tuples whose field lies in it, with the products of the signs.  Then the series
of the datum is the shifted series of the tuples.  The families are the monopoles of the pieces of
a cut manifold.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.Data.mapSeries_relClass_eq_tuples`: the series.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory Module GroupRing AddMonoidAlgebra

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold.Data

open Cylinder

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H}
  [CompactSpace P.carrier] [ConnectedSpace P.carrier] (d : P.Data b)

/-- **The series of a closed piece is the shifted series of tuples.**  The fields in `A` stand for
all structures; for each and all large `a` the form `η a` is off the wall, in the chamber of the
periods for first Betti number one, and the monopoles up to gauge are listed by the tuples whose
fields are homologous to it, with injective linearisations and `σ` times the product of the
signs. -/
theorem mapSeries_relClass_eq_tuples (hP : P.numEnds = 0) (m : P.H) {sgnM : d.Zero → ℤ} {ε σ : ℤ}
    (hsgn : ∀ (p : EndSolution d.isFrame d.endField d.form d.reference)
      (c : Configuration d.isFrame),
      (∀ᵐ x ∂frameVolume d.frame,
        c.1 x = (p.1.2 x, fun i => frameDeriv d.frame i p.1.2 x)) →
        sgnM (Quot.mk _ p) = ε * monopoleSign d.isFrame p.1.1 c)
    (hfin : ∀ k : ℝ, {z | b.constr ℤ d.periods (d.relClass m z) ≤ k}.Finite)
    {ι : Type*} [Fintype ι] {Z : ι → Type*} (cls : ∀ a, Z a → P.H) (sgn : ∀ a, Z a → ℤ)
    {φ : P.H →+ ℤ} (hfinite : ∀ a k, {z | φ (cls a z) ≤ k}.Finite) (s : P.H)
    (v : (∀ a, Z a) → P.Field) (hv : ∀ z, IsEndField d.isFrame d.endField (v z))
    (hvcls : ∀ z, d.fieldClass m (v z) = s + ∑ a, cls a (z a))
    {α : Type*} {l : Filter α} [l.NeBot] {e : α → Fin 3 → P.Field}
    {he : ∀ a, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e a) univ}
    (ho : ∀ a x, (((he a).toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = P.orientation.toFun x)
    {η : α → P.TwoForm} (A : Set P.Field)
    (hrep : ∀ u, IsEndField d.isFrame d.endField u →
      ∃ u' ∈ A, IsEndField d.isFrame d.endField u' ∧
        SmoothEulerStructure.Homologous (𝓡 3) u u')
    (hform : ∀ u ∈ A, IsEndField d.isFrame d.endField u → ∀ᶠ a in l,
      (∀ k, η a ∈ restrictedPerturbations (he a) u k) ∧
        (n = 1 → ∀ t : SingularHomology.integralH1 P.carrier,
          0 < ∑ j, (b.coord j (P.classMap t) : ℝ) * d.periods j →
            η a ∈ IsChamberInvariant.positiveChamber P.orientation (he a) u 0 t))
    (hlist : ∀ u ∈ A, IsEndField d.isFrame d.endField u → ∀ᶠ a in l,
      ∃ r : {z : ∀ a, Z a // SmoothEulerStructure.Homologous (𝓡 3) (v z) u} →
          Configuration (he a),
        (∀ z, IsMonopole (he a) u (η a) (r z) ∧
          Function.Injective (linearization (he a) u (fun x => ((r z).1 x).1.1)
            (fun x => ((r z).1 x).1.2)) ∧
          monopoleSign (he a) u (r z) = σ * ∏ i, sgn i (z.1 i)) ∧
        ∀ c, IsMonopole (he a) u (η a) c → ∃! z, GaugeEquivalent (he a) u c (r z)) :
    mapSeries (d.relClass m) sgnM =
      seriesAction (single s (ε * σ))
        (mapSeries (fun z : ∀ a, Z a => ∑ a, cls a (z a)) fun z => ∏ a, sgn a (z a)) := by
  classical
  funext h
  have hf : {z : ∀ a, Z a | s + ∑ a, cls a (z a) = h}.Finite :=
    (finite_setOf_sum_eq (R := ℤ) (φ := φ) (sgn := fun _ _ => 1)
      (fun a k => (hfinite a k).subset fun z hz => hz.2) (fun _ _ => isUnit_one) (h - s)).subset
      fun z hz => eq_sub_of_add_eq' hz
  let : Fintype {z : ∀ a, Z a // s + ∑ a, cls a (z a) = h} := hf.fintype
  rw [seriesAction_single_tuples_apply]
  refine d.mapSeries_relClass_eq_of_eventually hP m h hsgn
    ((hfin (b.constr ℤ d.periods h)).subset fun z (hz : d.relClass m z = h) =>
      (congrArg (b.constr ℤ d.periods) hz).le)
    (fun z : {z : ∀ a, Z a // s + ∑ a, cls a (z a) = h} => v z.1)
    (fun z => hv z.1) (fun z => (hvcls z.1).trans z.2) _ ho A
    (fun u hu _ => hrep u hu) hform fun u hu hu' huh => ?_
  filter_upwards [hlist u hu hu'] with a ⟨r, hr, hcov⟩
  let E : {z : {z : ∀ a, Z a // s + ∑ a, cls a (z a) = h} //
        SmoothEulerStructure.Homologous (𝓡 3) (v z.1) u} ≃
      {z : ∀ a, Z a // SmoothEulerStructure.Homologous (𝓡 3) (v z) u} :=
    { toFun := fun z => ⟨z.1.1, z.2⟩
      invFun := fun z => ⟨⟨z.1, (hvcls z.1).symm.trans
        ((fieldClass_eq_of_homologous d d m (hv z.1) hu' z.2).trans huh)⟩, z.2⟩
      left_inv := fun z => rfl
      right_inv := fun z => rfl }
  refine ⟨fun i => r (E i), fun i => hr (E i), fun c hc => ?_⟩
  obtain ⟨z, hz, huniq⟩ := hcov c hc
  exact ⟨E.symm z, by simpa using hz, fun i hi => E.eq_symm_apply.2 (huniq _ hi)⟩

end SeibergWitten.TorsionSide.TorusManifold.Data

end
