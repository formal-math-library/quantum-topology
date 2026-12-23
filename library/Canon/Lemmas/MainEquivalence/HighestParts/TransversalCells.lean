import Canon.Lemmas.LanglandsStatement.Satake.CellChart
import Canon.Lemmas.MainEquivalence.HighestParts.OrbitProduct
import Canon.Lemmas.MainEquivalence.HighestParts.TransversalCharts

/-!
# Schubert cells are transversal to those of Levi subgroups

## Main results

* `MainEquivalence.jetTranslation_restrict`: arcs of a closed subgroup translate lattices as their
  images in the whole group.
* `MainEquivalence.isTransversalPair_schubertCell`: the cell of `μ` is transversal to the cell of
  `μ` of a Levi subgroup.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement DerivedGeometry
open LanglandsStatement.MatrixRealisation SatakeTheory.Parabolic
open Grassmannian (ProductVariables)
open MvPolynomial hiding IsHomogeneous

namespace MainEquivalence

section Restriction

variable {k H L : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L]
  {φ : H →ₐc[k] L} (hφ : Function.Surjective φ) (σ : MatrixRealisation k H) {N : ℕ}

/-- The matrices of an arc on the slots. -/
theorem jetValue_jetPoint (h : ArcGroup k H k) (j : Fin σ.count) (p q : σ.Slots j N) :
    σ.jetValue N (ArcGroup.jetPoint h (2 * N)) j p q = if p.down.2 ≤ q.down.2 then
      PowerSeries.coeff (q.down.2.1 - p.down.2.1)
        (h.val.ofConv (σ.coeff j q.down.1 p.down.1)) else 0 := by
  simp only [jetValue, Matrix.map_apply, jetMatrix, Matrix.of_apply]
  split_ifs
  · exact ArcGroup.jetPoint_coordinate h ((Nat.sub_le _ _).trans_lt q.down.2.2) _
  · exact map_zero _

/-- An arc of a closed subgroup translates lattices as its image in the whole group does. -/
theorem jetTranslation_restrict (h : ArcGroup k L k) :
    ((σ.restrict hφ).jetTranslation N (ArcGroup.jetPoint h (2 * N))).hom =
      (σ.jetTranslation N (ArcGroup.jetPoint (Points.comap φ h) (2 * N))).hom := by
  have h₁ : (σ.restrict hφ).jetValue N (ArcGroup.jetPoint h (2 * N)) =
      σ.jetValue N (ArcGroup.jetPoint (Points.comap φ h) (2 * N)) :=
    funext fun j ↦ Matrix.ext fun p q ↦ (jetValue_jetPoint (σ.restrict hφ) h j p q).trans
      (jetValue_jetPoint σ (Points.comap φ h) j p q).symm
  change σ.linearTranslation N ((σ.restrict hφ).jetValue N _) _ = σ.linearTranslation N _ _
  congr 1

end Restriction

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {T : BorelTorus k H Λ} {l : Λ →+ ℤ} (hl : T.IsDominant l) {L : Type u} [CommRing L]
  [HopfAlgebra k L] [ConnectedSpace (PrimeSpectrum L)] (hM : IsReductive k L) {φ : H →ₐc[k] L}
  (hφ : Function.Surjective φ) (hker : RingHom.ker φ = fixedIdeal (innerAction T.torus) l)
  {T' : BorelTorus k L Λ} (hT : T'.torus.comp φ = T.torus)
  (hpos : T'.positiveRoots = {α ∈ T.positiveRoots | l α = 0}) (σ : MatrixRealisation k H) {N : ℕ}
  {μ : Λ →+ ℤ} (hμ : T.IsDominant μ) (hN : σ.IsBounded N (T.loopPoint μ)) {a : ℕ}
  (ha : (a : ℤ) = μ T.twoRho - μ T'.twoRho)

include hM hT hpos hμ

omit [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- Each point of the closure of a cell of a Levi subgroup specialises to a translate of some `t^ν`
by an arc of the subgroup. -/
theorem exists_specializes_translation {z : (σ.latticeAmbient N k).left}
    (hz : z ∈ closure ((σ.restrict hφ).schubertCell T' N μ)) :
    ∃ (ν : Λ →+ ℤ) (h : ArcGroup k L k), T'.IsDominant ν ∧ T'.DominanceLE ν μ ∧
      σ.IsBounded N (T.loopPoint ν) ∧
        z ⤳ (σ.jetTranslation N (ArcGroup.jetPoint (Points.comap φ h) (2 * N))).hom.left
          (σ.loopClosedPoint N (T.loopPoint ν)) := by
  have := jacobsonSpace_latticeAmbient σ (N := N)
  have hz' : z ∈ (σ.restrict hφ).schubertVariety T' N μ :=
    closure_minimal Set.sdiff_subset isClosed_closure hz
  obtain ⟨z₀, hz₀, hc⟩ := nonempty_inter_closedPoints (Set.singleton_nonempty z).closure
    isClosed_closure.isLocallyClosed
  have hzz : z ⤳ z₀ := specializes_iff_mem_closure.2 hz₀
  obtain ⟨g, ⟨hg, hgc⟩, hgz⟩ := ((σ.restrict hφ).schubertVariety_inter_closedPoints hM T'
    (closure_nonempty_iff.1 ⟨_, hz'⟩)).subset ⟨hzz.mem_closed isClosed_closure hz', hc⟩
  rw [T'.closure_arcOrbit_eq hM fun α hα ↦ hμ α (hpos.subset hα).1] at hgc
  obtain ⟨ν, ⟨hν, hνμ⟩, h, hh⟩ := Set.mem_iUnion₂.1 hgc
  have hb' := (σ.restrict hφ).isBounded_of_class_eq hM T' hh.symm hg
  have hb : (σ.restrict hφ).IsBounded N (T'.loopPoint ν) := by
    simpa [← mul_assoc] using (σ.restrict hφ).isBounded_toLoopGroup_mul hb' h⁻¹
  rw [isBounded_restrict_iff, comap_loopPoint hT] at hb
  refine ⟨ν, h, hν, hνμ, hb, ?_⟩
  rw [σ.jetTranslation_loopClosedPoint N _ fun j ↦ ((σ.isBounded_iff N).1 hb j).1,
    ← comap_loopPoint hT]
  refine (congrArg (z ⤳ ·) ?_).mp hzz
  rw [← hgz, ((σ.restrict hφ).loopClosedPoint_eq_iff_class hM T' hg hb').2 hh.symm,
    loopClosedPoint_restrict, map_mul]
  rfl

include hH hl hker hN ha


/-- **The Schubert cell of `μ` is transversal to that of a Levi subgroup.** -/
theorem isTransversalPair_schubertCell
    (hY : smoothSeparatedFiniteType k (σ.latticeAmbient N k)) :
    IsTransversalPair ⟨σ.latticeAmbient N k, hY⟩ (σ.schubertCell T N μ)
      ((σ.restrict hφ).schubertCell T' N μ) a := by
  intro z hz
  obtain ⟨ν, h, hν, hνμ, hb, hzz⟩ := exists_specializes_translation hM hφ hT hpos σ hμ (z := z) hz
  let F j := (FDComod.exists_weightFrame T.torus (σ.isComatrix j)).some
  have hJ := cellColumns_injective F ν N
  obtain ⟨p, e, g, he, hg, hprod⟩ := exists_orbitProduct hH hl hM hφ hker hT hpos σ hμ hN ha hν hνμ
    F hJ fun j p ↦ not_iff_not.1 (not_mem_range_cellColumns_iff F ν N)
  have hτ' := (σ.restrict hφ).preimage_jetTranslation_schubertCell T'
    ((σ.restrict hφ).preimage_ambientAction_schubertCell hM T' fun α hα ↦ hμ α (hpos.subset hα).1)
      (ArcGroup.jetPoint h (2 * N))
  rw [jetTranslation_restrict] at hτ'
  rw [loopClosedPoint_eq_centre F ν hb] at hzz
  exact exists_transversal_of_translation (Y := ⟨σ.latticeAmbient N k, hY⟩) _
    (σ.frameChart_hom N k hJ (weightSlotFrame F N))
    (σ.jetTranslation N (ArcGroup.jetPoint (Points.comap φ h) (2 * N)))
    (σ.isLocallyClosed_schubertCell T μ) ((σ.restrict hφ).isLocallyClosed_schubertCell T' μ)
    (σ.preimage_jetTranslation_schubertCell T (σ.preimage_ambientAction_schubertCell hH T hμ) _)
    hτ' he hg hprod hzz

end MainEquivalence

end
