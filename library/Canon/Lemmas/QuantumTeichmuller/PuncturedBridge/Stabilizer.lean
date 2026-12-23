/-
The stabilisers of the cusps of a lifted triangulation of a punctured surface.
-/
import Canon.Lemmas.FareySet.EnclosingLoop
import Canon.Lemmas.QuantumTeichmuller.PuncturedBridge.Vertices

/-!
# The stabilisers of the cusps over a punctured surface

On the Farey set of a surface of type `(g, 0, p)` every cusp lies over a puncture: the corners
round it move forward in the order cut at the cusp and repeat after one period up to the group,
so an element other than the identity fixes the cusp, and the stabiliser is infinite cyclic.
There are finitely many cusps up to the group, one for each vertex of the surface.

## Main results

* `FareySet.IdealTriangulation.IsPatternUnder.exists_stabilizer_eq_zpowers`.
* `FareySet.IdealTriangulation.IsPatternUnder.finite_orbits`.
-/

namespace FareySet

namespace IdealTriangulation

open Surface.IdealRealization

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {n : ℕ}
  {T : IdealTriangulation G p cusp ι} {T₀ : Surface.IdealTriangulation S (Fin n) ι}
  {π : C × C × C → Fin n × Fin 3}

/-- **The stabiliser of a cusp over a punctured surface is infinite cyclic.** -/
theorem IsPatternUnder.exists_stabilizer_eq_zpowers (h : T.IsPatternUnder T₀ π) (v : C) :
    ∃ g : G, MulAction.stabilizer G v = Subgroup.zpowers g ∧ ∀ n : ℤ, g ^ n = 1 → n = 0 := by
  have := T.isFareyAction
  obtain ⟨x, y, hc⟩ : ∃ x y, IsCorner T.label v x y := by
    obtain ⟨a, b, c, hc, hv⟩ := exists_isCorner_of_cusp T.not_crosses T.finite_crosses
      T.exists_crosses T.exists_three v
    rcases hv with rfl | rfl | rfl
    exacts [⟨_, _, hc⟩, ⟨_, _, hc.rotate⟩, ⟨_, _, hc.rotate.rotate⟩]
  obtain ⟨w, k, hw0, -, hkv, hw, -, hper⟩ := h.exists_periodic_fan hc
  have hk : k ≠ 1 := by
    rintro rfl
    obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw v
    have hmono : StrictMono w := strictMono_nat_of_lt_succ fun i => by
      have h1 := (hw i).1
      have := hbot (w i)
      have := hbot (w (i + 1))
      simp only [hL] at h1
      grind
    have h0 := hmono.injective ((hper 0 zero_le_one).trans (one_smul G (w 0)))
    rw [zero_add] at h0
    exact (Function.minimalPeriod_pos_of_mem_periodicPts
      ((Equiv.injective _).mem_periodicPts _)).ne' h0
  obtain ⟨g, hg⟩ := T.exists_turnsOnce hc.2.1 ⟨k, hk, hkv⟩
  refine ⟨g, ?_, fun m hm => ?_⟩
  · refine le_antisymm (fun j hj => ?_) ((Subgroup.zpowers_le).2 hg.smul_eq)
    obtain ⟨m, rfl⟩ := hg.eq_zpow j hj
    exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers g) m
  · by_contra hm0
    have hg1 : g = 1 := by
      obtain ⟨j, rfl | rfl⟩ := m.eq_nat_or_neg
      · exact T.eq_one_of_pow_eq_one g j (by simpa using hm0) (by simpa using hm)
      · exact T.eq_one_of_pow_eq_one g j (by simpa using hm0) (by simpa using hm)
    have h1 := hg.sbtw
    rw [hg1, one_smul] at h1
    exact sbtw_irrefl_right h1

/-- **Finitely many cusps up to the group.** -/
theorem IsPatternUnder.finite_orbits (h : T.IsPatternUnder T₀ π) :
    Finite (MulAction.orbitRel.Quotient G C) := by
  obtain ⟨vtx, -, -, hiff⟩ := h.exists_vertexMap
  have : Finite (Quot (Surface.CornerGlued T₀.side)) :=
    Finite.of_surjective (Quot.mk _) Quot.exists_rep
  refine Finite.of_injective (Quotient.lift vtx fun a b hab => ?_) ?_
  · obtain ⟨g, hg⟩ := hab
    exact ((hiff b a).2 ⟨g, hg⟩).symm
  · rintro ⟨a⟩ ⟨b⟩ hab
    obtain ⟨g, hg⟩ := (hiff b a).1 (Eq.symm hab)
    exact Quotient.sound ⟨g, hg⟩

end IdealTriangulation

end FareySet
