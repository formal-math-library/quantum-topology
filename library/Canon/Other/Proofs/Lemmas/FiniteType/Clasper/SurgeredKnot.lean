import Canon.Other.Proofs.FiniteType.Clasper.Surgery
import Canon.Other.Proofs.Knot.KnotType
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Oval
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.CompCurve

/-!
# Knots carried by surgery on a clasper

A link that a clasper is for misses the link associated to the clasper, so the map of a tame
clasper carries a knot to a knot.

## Main results

* `Canon.GraphClasper.notMem_halfEdgeImage_hairpin`
* `Canon.GraphClasper.exists_knot_curve_eq_comp`
-/

noncomputable section

open Set Topology Module
open scoped Manifold ContDiff

namespace Canon.GraphClasper

open Clasper
open UnknotTube (V)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M}

/-- The associated link misses every set that the clasper is for. -/
theorem notMem_halfEdgeImage_hairpin {G : GraphClasper o} {γ : Set M} (h : G.IsFor γ)
    (i : Fin G.numEdges × Bool) {p : M} (hp : p ∈ G.halfEdgeImage i hairpin) : p ∉ γ := by
  have hbox : ∀ q ∈ hairpin, q ∈ slab ∧ 1 / 4 ≤ q 0 ^ 2 + q 1 ^ 2 := fun q hq => by
    have h0 := neg_three_half_le_of_mem hq
    have h1 : q 1 ^ 2 ≤ 1 := hq.2.1 ▸ profile_le_one _
    refine ⟨⟨⟨by linarith, hq.1⟩, ⟨by nlinarith, by nlinarith⟩, by simp [hq.2.2]⟩, ?_⟩
    rcases le_or_gt (q 0) (-1) with ha | ha
    · nlinarith [sq_nonneg (q 1)]
    · nlinarith [half_le_profile ha.le, hq.2.1, sq_nonneg (q 0)]
  rcases hp with ⟨_, ⟨q, hq, rfl⟩, rfl⟩ | ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  · intro hm
    set v := (G.endEquiv.symm i).1
    set j := (G.endEquiv.symm i).2
    have hreg := ((G.kind v).turn_mem j (hbox q hq).1 (hbox q hq).2).1
    by_cases hk : G.kind v = .diskLeaf
    · obtain ⟨P, hP, hmem⟩ := (h.2 v).1 hk
      have hj : Fin.castLE (G.kind v).numEnds_le j = 0 := Fin.ext <| by
        have hlt : (j : ℕ) < 1 := j.isLt.trans_eq (by rw [hk]; rfl)
        simp only [Fin.val_castLE, Fin.val_zero]
        omega
      have e : (G.kind v).turn j q = q := by
        ext k; simp [Constituent.turn_eq, nodeTurn, hj]
      rw [e] at hm hreg
      obtain ⟨⟨hl, -⟩, hb, hb'⟩ := hP _ ((hmem q (hbox q hq).1).1 hm)
      have := hq.2.1
      rw [profile_eq_one hl.le] at this
      nlinarith
    · exact disjoint_left.1 ((h.2 v).2 hk) ⟨_, hreg, rfl⟩ hm
  · exact disjoint_left.1 (h.1 i.1)
      ⟨_, mem_iUnion.2 ⟨i.2, q, (hbox q hq).1, rfl⟩, rfl⟩

/-- The map of a tame clasper in space carries each knot that the clasper is for to a knot. -/
theorem exists_knot_curve_eq_comp {G : GraphClasper (standardOrientation 3)} {ψ : V → V}
    (h : G.IsTamingMap ψ) (K : Knot) (hK : G.IsFor (range K.curve)) :
    ∃ K' : Knot, K'.curve = ψ ∘ K.curve := by
  obtain ⟨τ, σ, ⟨-, hτ⟩, hg, -⟩ := h
  refine K.exists_curve_eq_comp hg.isOpen_compl_core
    (fun p hp => (contMDiffAt_iff_contDiffAt.1 (hg.contMDiffOn.contMDiffAt
      (hg.isOpen_compl_core.mem_nhds hp))).contDiffWithinAt)
    hg.injOn (fun p hp => ?_) ?_
  · have := (bijective_differential (hg.isLocalDiffeomorphAt hp) (by simp)).1
    rwa [differential, mfderiv_eq_fderiv] at this
  · rintro _ ⟨t, rfl⟩ hm
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    exact notMem_halfEdgeImage_hairpin hK i ((hτ i).2.1 ▸ hi) (mem_range_self t)

end Canon.GraphClasper

end
