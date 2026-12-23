/-
The series of a closed piece over the Euler structures, from tuples on long necks.
-/
import Canon.Lemmas.GroupRing.ConeSeries.Tuples
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.Count
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.StructureCounts

/-!
# The series of the structures from tuples

Let an injection send the Euler structures of a closed manifold to a group, here first homology
with its torsion, let every tuple of monopoles of the pieces have a field whose structure goes to
the shifted sum of the classes, and let the monopoles of long necks be listed by the tuples.
Then the count of every structure is a coefficient of the series of the tuples, and with a
bijection this is the series of the invariants.  Together with
`GroupRing.seriesAction_prod_eq_of_tuples` this gives the filling equation of Turaev's theorem.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.Data.isMonopoleCount_eq_tuples`: the count.
* `SeibergWitten.TorsionSide.TorusManifold.Data.invariants_eq_of_isMonopoleCount`: the series of the
  invariants is the series with these counts.
-/

universe u

open scoped Manifold ContDiff
open Set Manifold Module MeasureTheory GroupRing AddMonoidAlgebra

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold.Data

open Cylinder

variable {P : TorusManifold} [CompactSpace P.carrier] [ConnectedSpace P.carrier]
  {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.Data b) {G : Type*} [AddCommGroup G]

/-- **The count of a structure from tuples.**  The fields in `A` stand for all structures; for
each and all large `a` the form `η a` is off the wall, in the chamber of the periods for first
Betti number one, and the monopoles up to gauge are listed by the tuples whose fields are
homologous to it, with injective linearisations and `σ` times the product of the signs.  Then
the count of every field is the coefficient of the shifted series of tuples at its structure. -/
theorem isMonopoleCount_eq_tuples (hP : P.numEnds = 0)
    (δ : SmoothEulerStructure (𝓡 3) P.carrier → G) (hδ : Function.Injective δ)
    {ι : Type*} [Fintype ι] {Z : ι → Type*} (cls : ∀ a, Z a → G) (sgn : ∀ a, Z a → ℤ)
    {φ : G →+ ℤ} (hfinite : ∀ a k, {z | φ (cls a z) ≤ k}.Finite) (s : G) {σ : ℤ}
    (v : (∀ a, Z a) → P.Field) (hv : ∀ z, IsEndField d.isFrame d.endField (v z))
    (hvcls : ∀ z, δ (SmoothEulerStructure.mk (v z)
      (isRelativeVectorField_of_contMDiff (hv z).contMDiff (hv z).ne_zero)) =
        s + ∑ a, cls a (z a))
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
        ∀ c, IsMonopole (he a) u (η a) c → ∃! z, GaugeEquivalent (he a) u c (r z))
    {u : P.Field} (hu : IsEndField d.isFrame d.endField u) :
    IsMonopoleCount d.isFrame u (d.form u)
      (seriesAction (single s σ)
        (mapSeries (fun z : ∀ a, Z a => ∑ a, cls a (z a)) fun z => ∏ a, sgn a (z a))
        (δ (SmoothEulerStructure.mk u
          (isRelativeVectorField_of_contMDiff hu.contMDiff hu.ne_zero)))) := by
  classical
  set h := δ (SmoothEulerStructure.mk u
    (isRelativeVectorField_of_contMDiff hu.contMDiff hu.ne_zero)) with hh
  have hf : {z : ∀ a, Z a | s + ∑ a, cls a (z a) = h}.Finite :=
    (finite_setOf_sum_eq (R := ℤ) (φ := φ) (sgn := fun _ _ => 1)
      (fun a k => (hfinite a k).subset fun z hz => hz.2) (fun _ _ => isUnit_one) (h - s)).subset
      fun z hz => eq_sub_of_add_eq' hz
  let : Fintype {z : ∀ a, Z a // s + ∑ a, cls a (z a) = h} := hf.fintype
  rw [seriesAction_single_tuples_apply, Finset.mul_sum]
  obtain ⟨u', hu'A, hu', huu'⟩ := hrep u hu
  obtain ⟨a, ⟨hη, hch⟩, r, hr, hcov⟩ := ((hform u' hu'A hu').and (hlist u' hu'A hu')).exists
  let E : {z : ∀ a, Z a // s + ∑ a, cls a (z a) = h} ≃
      {z : ∀ a, Z a // SmoothEulerStructure.Homologous (𝓡 3) (v z) u'} :=
    { toFun := fun z => ⟨z.1,
        SmoothEulerStructure.Homologous.trans (Quotient.exact (hδ ((hvcls z.1).trans z.2))) huu'⟩
      invFun := fun z => ⟨z.1, (hvcls z.1).symm.trans
        (congrArg δ (Quotient.sound (SmoothEulerStructure.Homologous.trans z.2 huu'.symm)))⟩
      left_inv := fun z => rfl
      right_inv := fun z => rfl }
  have hmain := d.isMonopoleCount_of_representatives hP hu ⟨hu'.contMDiff, hu'.ne_zero⟩ huu'
    (d.isSuitable_form hP hu 0) (ho a) hη hch (fun i => r (E i)) (fun i => (hr (E i)).1)
    (fun i => (hr (E i)).2.1) fun c hc => by
      obtain ⟨z, hz, huniq⟩ := hcov c hc
      exact ⟨E.symm z, by simpa using hz, fun i hi => E.eq_symm_apply.2 (huniq _ hi)⟩
  rwa [Finset.sum_congr rfl fun i _ => (hr (E i)).2.2] at hmain

omit [ConnectedSpace P.carrier] [AddCommGroup G] in
/-- **The monopoles by structure** have the series `ε` times any series with the counts. -/
theorem mapSeries_zeroStructure_eq_smul (hP : P.numEnds = 0)
    (δ : SmoothEulerStructure (𝓡 3) P.carrier ≃ G) {F : G → ℤ}
    (hF : ∀ (v : P.Field) (hv : IsEndField d.isFrame d.endField v),
      IsMonopoleCount d.isFrame v (d.form v) (F (δ (SmoothEulerStructure.mk v
        (isRelativeVectorField_of_contMDiff hv.contMDiff hv.ne_zero)))))
    {sgn : d.Zero → ℤ} {ε : ℤ}
    (hsgn : ∀ (p : EndSolution d.isFrame d.endField d.form d.reference)
      (c : Configuration d.isFrame),
      (∀ᵐ x ∂frameVolume d.frame,
        c.1 x = (p.1.2 x, fun i => frameDeriv d.frame i p.1.2 x)) →
        sgn (Quot.mk _ p) = ε * monopoleSign d.isFrame p.1.1 c) :
    mapSeries (fun z => δ (d.zeroStructure z)) sgn = ε • F := by
  funext a
  obtain ⟨v, hv₀, hv, hva⟩ := d.exists_isEndField_mk_eq hP (δ.symm a)
  have hS : SmoothEulerStructure.mk v
      (isRelativeVectorField_of_contMDiff hv.contMDiff hv.ne_zero) = δ.symm a := hva
  have ha := (d.finite_and_finsum_zeroStructure_eq hv (hF v hv) hsgn).2
  rw [hS, δ.apply_symm_apply] at ha
  refine (finsum_mem_congr (Set.ext fun z => ?_) fun _ _ => rfl).trans ha
  exact ⟨fun h => δ.eq_symm_apply.2 h, fun h => δ.eq_symm_apply.1 h⟩

section Manifold

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]
  {Ψ : SmoothEulerStructure (𝓡∂ 3) M ≃ SmoothEulerStructure (𝓡 3) P.carrier}

omit [ConnectedSpace P.carrier] [AddCommGroup G] in
/-- **The series of the invariants from a series with the counts.**  `hcount` is the output of
`finsum_zeroStructure_eq_of_isInvariant` or `finsum_zeroStructure_eq_of_hasStretchedCount`. -/
theorem invariants_eq_of_isMonopoleCount (hP : P.numEnds = 0)
    (δ : SmoothEulerStructure (𝓡∂ 3) M ≃ G) {F : G → ℤ}
    (hF : ∀ (v : P.Field) (hv : IsEndField d.isFrame d.endField v),
      IsMonopoleCount d.isFrame v (d.form v) (F (δ (Ψ.symm (SmoothEulerStructure.mk v
        (isRelativeVectorField_of_contMDiff hv.contMDiff hv.ne_zero))))))
    {SW : SmoothEulerStructure (𝓡∂ 3) M → ℤ} {sgn : d.Zero → ℤ} {ε : ℤ} (hε : ε ≠ 0)
    (hsgn : ∀ (p : EndSolution d.isFrame d.endField d.form d.reference)
      (c : Configuration d.isFrame),
      (∀ᵐ x ∂frameVolume d.frame,
        c.1 x = (p.1.2 x, fun i => frameDeriv d.frame i p.1.2 x)) →
        sgn (Quot.mk _ p) = ε * monopoleSign d.isFrame p.1.1 c)
    (hcount : ∀ S, ∑ᶠ z ∈ {z | d.zeroStructure z = Ψ S}, sgn z = ε * SW S) :
    (fun a => SW (δ.symm a)) = F :=
  funext fun a => mul_left_cancel₀ hε <| congrFun
    ((d.mapSeries_zeroStructure_eq δ hcount).symm.trans
      (d.mapSeries_zeroStructure_eq_smul hP (Ψ.symm.trans δ) hF hsgn)) a

end Manifold

end SeibergWitten.TorsionSide.TorusManifold.Data

end
