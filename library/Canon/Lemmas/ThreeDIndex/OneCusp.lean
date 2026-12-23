/-
The 3D index of a triangulation with one cusp.
-/
import Canon.ThreeDIndex.Index

/-!
# The 3D index of a triangulation with one cusp

The index of a triangulation with any number of cusps is a sum over the classes of edge weights
modulo the cusp relations.  If there is one cusp, these relations are the constant weights, so every
class has one member that vanishes at a given edge.

## Main results

* `TuraevViro.GluedTetrahedra.IsOneCusped.mem_cuspLattice_iff`: the cusp relations.
* `TuraevViro.GluedTetrahedra.IsOneCusped.isThreeDIndex_iff_isIndexSum`: the index with one omitted
  edge is the sum over the classes.
-/

open HahnSeries

noncomputable section

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- On a triangulation with one cusp the cusp relations are the constant edge weights. -/
theorem IsOneCusped.mem_cuspLattice_iff (hT : T.IsOneCusped) (e₀ : T.Edge) {s : T.Edge → ℤ} :
    s ∈ T.cuspLattice ↔ ∀ e, s e = s e₀ := by
  classical
  obtain ⟨v, hv⟩ := hT.2.1
  have hone : ∀ h : T.Cusp, h = Quot.mk _ v := Quot.ind fun y => (Quot.eqvGen_sound (hv y)).symm
  have hc (h : T.Cusp) (e : T.Edge) : T.cuspIncidence h e = 2 := by
    induction e using Quot.ind with | mk x => ?_
    exact (congrArg Finset.card (Finset.filter_true_of_mem fun _ _ =>
      (hone _).trans (hone h).symm)).trans x.2.2
  have : Unique T.Cusp := ⟨⟨Quot.mk _ v⟩, hone⟩
  change (fun e => (s e : ℝ)) ∈ T.cuspRelationSpan ↔ _
  simp only [cuspRelationSpan, Set.range_unique, Submodule.mem_span_singleton, hc, funext_iff,
    Pi.smul_apply, smul_eq_mul]
  refine ⟨fun ⟨u, hu⟩ e => by exact_mod_cast (hu e).symm.trans (hu e₀), fun h =>
    ⟨(s e₀ : ℝ) / 2, fun e => ?_⟩⟩
  simp [h e]

/-- **The 3D index of a triangulation with one cusp** is its index as a triangulation with any
number of cusps: the sum over the classes of edge weights modulo the cusp relations. -/
theorem IsOneCusped.isThreeDIndex_iff_isIndexSum (hT : T.IsOneCusped) (ω : T.Tet → Fin 3 → ℤ)
    (I : LaurentSeries ℤ) : T.IsThreeDIndex ω I ↔ T.IsIndexSum ω I := by
  obtain ⟨v, -⟩ := hT.2.1
  let e₀ : T.Edge := T.edge v.1 ⟨{0, 1}, rfl⟩
  let f (k : T.Edge → ℤ) : {k : T.Edge → ℤ // k e₀ = 0} := ⟨fun e => k e + -k e₀, add_neg_cancel _⟩
  have hf (k : T.Edge → ℤ) : T.indexSummand ω (f k).1 = T.indexSummand ω k :=
    T.indexSummand_add_const ω k _ hT.2.2.1
  let φ : (T.Edge → ℤ) ⧸ T.cuspLattice ≃ {k : T.Edge → ℤ // k e₀ = 0} :=
    { toFun := Quotient.lift f fun k l hkl => Subtype.ext <| funext fun e => by
        have h := (hT.mem_cuspLattice_iff e₀).1 (QuotientAddGroup.leftRel_apply.1 hkl) e
        simp only [Pi.add_apply, Pi.neg_apply] at h
        simp only [f]
        linarith
      invFun := fun k => QuotientAddGroup.mk k.1
      left_inv := Quotient.ind fun k => QuotientAddGroup.eq.2 <|
        (hT.mem_cuspLattice_iff e₀).2 fun e => by simp [f]
      right_inv := fun k => Subtype.ext <| funext fun e => by simp [f, k.2] }
  rw [T.isThreeDIndex_iff hT e₀]
  refine ⟨fun ⟨s, hs, hI⟩ r hr => ⟨.Equiv φ.symm s, fun x => ?_, ?_⟩, fun h => ?_⟩
  · rw [SummableFamily.Equiv_toFun, hs, Equiv.symm_symm, ← hf (r x)]
    conv_lhs => rw [← hr x]
    rfl
  · rw [SummableFamily.hsum_equiv, hI]
  · obtain ⟨s, hs, hI⟩ := h (fun x => (φ x).1) fun x => φ.left_inv x
    refine ⟨.Equiv φ s, fun k => ?_, by rw [SummableFamily.hsum_equiv, hI]⟩
    rw [SummableFamily.Equiv_toFun, hs, Equiv.apply_symm_apply]

end TuraevViro.GluedTetrahedra
