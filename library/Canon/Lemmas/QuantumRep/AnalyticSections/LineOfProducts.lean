/-
A line bundle given by the products of its sections with those of another one.
-/
import Canon.Lemmas.QuantumRep.AnalyticSections.Ampleness
import Canon.Lemmas.FurtherProofs.BundleQuotient.RatioBundle
import Canon.Lemmas.FurtherProofs.TwistedModuli.IrreducibleParts

/-!
# A line bundle given by products of sections

Let `S` and `T` be sets of functions on the circle bundle over the moduli space, each without a
common zero, such as the sections of a holomorphic line bundle and those of its inverse.  If the
products `s t` are values of sections of an algebraic line bundle, then the functions in `S` have
the ratios of the sections of another one.

## Main results

* `QuantumRep.SUn.QuantumModuli.IsAnalyticLine.exists_line_of_products`: the line bundle.
-/

open AlgebraicGeometry CategoryTheory Scheme.Modules Scheme.ValuedPoints
open StatementNotions StatementNotions.SchemePoints QuantumRep.AnalyticSections FlatConnection
open scoped MatrixGroups

noncomputable section

namespace QuantumRep.SUn.QuantumModuli.IsAnalyticLine

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {hh : IsTeichmullerPoint h} {X : Over (Spec (CommRingCat.of ℂ))} {M : X.left.Modules} {m : ℕ+}

/-- **The line bundle whose sections have the ratios of the functions in `S`.** -/
theorem exists_line_of_products [LocallyOfFiniteType X.hom] [IsReduced X.left]
    {x : Q.Total → analyticPoints X} (hx : Function.Surjective x) (hM : M.IsInvertible)
    {w : ∀ {W : X.left.Opens}, Γ(M, W) → Q.Total → ℂ} (hw : Q.IsAnalyticLine h hh x M m w)
    {S T : Set (Q.Total → ℂ)} (hST : ∀ (s : S) (t : T), ∃ a : Γ(M, ⊤), w a = s.1 * t.1)
    (hS : ∀ p, ∃ s ∈ S, s p ≠ 0) (hT : ∀ p, ∃ t ∈ T, t p ≠ 0) :
    ∃ (N : X.left.Modules) (σ : S × T → Γ(N, ⊤)), N.IsInvertible ∧
      ∀ (i : S × T) (p : Q.Total), i.1.1 p ≠ 0 → i.2.1 p ≠ 0 → ∃ W : X.left.Opens,
        x p ∈ pointsIn W ∧ IsGenerator N (N.res (le_top : W ≤ ⊤) (σ i)) ∧
          ∀ j : S × T, ∃ f : Γ(X.left, W),
            N.res (le_top : W ≤ ⊤) (σ j) = f • N.res (le_top : W ≤ ⊤) (σ i) ∧
              evalOrZero f (x p) * i.1.1 p = j.1.1 p := by
  choose A hA using hST
  let U (i : S × T) : X.left.Opens := nonvanishingLocus M (A i.1 i.2)
  have hgen (i : S × T) : IsGenerator M (M.res (le_top : U i ≤ ⊤) (A i.1 i.2)) :=
    isGenerator_res_nonvanishingLocus hM _
  have hU (i : S × T) (p : Q.Total) : x p ∈ pointsIn (U i) ↔ i.1.1 p ≠ 0 ∧ i.2.1 p ≠ 0 := by
    have h1 := (hw.apply_eq_zero_iff hM (A i.1 i.2) p).trans
      (Checks.AmpleSections.pullbackSec_eq_zero_iff hM (x p).1 _)
    rw [hA, Pi.mul_apply, mul_eq_zero, apply_closedPoint] at h1
    rw [mem_pointsIn_iff, ← not_iff_not, ← h1, not_and_or, not_not, not_not]
  have hcov (y : X.left) : ∃ i, y ∈ U i := by
    by_contra! hy
    obtain ⟨q, hq⟩ := TwistedModuli.exists_basePoint_mem (⨆ i, U i).2.isClosed_compl.isLocallyClosed
      ⟨y, fun h => (TopologicalSpace.Opens.mem_iSup.1 h).elim hy⟩
    obtain ⟨p, rfl⟩ := hx q
    obtain ⟨s, hs, hsp⟩ := hS p
    obtain ⟨t, ht, htp⟩ := hT p
    exact hq (TopologicalSpace.Opens.mem_iSup.2
      ⟨(⟨s, hs⟩, ⟨t, ht⟩), mem_pointsIn_iff.1 ((hU _ p).2 ⟨hsp, htp⟩)⟩)
  -- the ratios of the functions in `S`
  have hr (i j : S × T) := (hgen i _ le_rfl).2 (M.res (le_top : U i ≤ ⊤) (A j.1 i.2))
  choose r hr using hr
  have hv {i : S × T} (j : S × T) {p : Q.Total} (hp : x p ∈ pointsIn (U i)) :
      evalOrZero (r i j) (x p) * i.1.1 p = j.1.1 p := by
    have h1 := value_eq_mul hw.smul le_top le_rfl (hr i j) hp
    rw [hw.res _ _ hp, hA, hA, Pi.mul_apply, Pi.mul_apply, ← mul_assoc] at h1
    exact (mul_right_cancel₀ ((hU i p).1 hp).2 h1).symm
  obtain ⟨N, σ, hN, hσ⟩ := exists_sections_of_ratio_type hcov r (fun i => by
      refine eq_of_evalOrZero_eq fun q hq => ?_
      obtain ⟨p, rfl⟩ := hx q
      rw [evalOrZero_of_mem 1 hq, map_one]
      exact mul_right_cancel₀ ((hU i p).1 hq).1 ((hv i hq).trans (one_mul _).symm))
    fun i j l => by
      refine eq_of_evalOrZero_eq fun q hq => ?_
      obtain ⟨p, rfl⟩ := hx q
      have hi := pointsIn_mono inf_le_left hq
      have hj := pointsIn_mono inf_le_right hq
      rw [evalOrZero_mul _ _ hq, evalOrZero_res _ _ hq, evalOrZero_res _ _ hq,
        evalOrZero_res _ _ hq]
      refine mul_right_cancel₀ ((hU i p).1 hi).1 ?_
      rw [hv l hi, mul_right_comm, hv j hi, mul_comm, hv l hj]
  exact ⟨N, σ, hN, fun i p hs ht => ⟨U i, (hU i p).2 ⟨hs, ht⟩, (hσ i).1, fun j =>
    ⟨r i j, (hσ i).2 j, hv j ((hU i p).2 ⟨hs, ht⟩)⟩⟩⟩

end QuantumRep.SUn.QuantumModuli.IsAnalyticLine
