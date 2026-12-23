import Canon.Lemmas.SatakeTheory.CasselmanShalika.MovedArcs
import Canon.Lemmas.SatakeTheory.PointWindow.LocalLoops

/-!
# Orders and far cocharacters

The translations in the closure of an orbit are finitely many, and their values at `2ρ` are bounded.
Far in the dominant chamber there are cocharacters for finitely many orbits at once.

## Main results

* `SatakeTheory.twoRho_lt_of_grassmannianPoint_mem`: values at `2ρ` of the translations in the closure
  of an orbit.
* `SatakeTheory.twoRho_eq_of_grassmannianPoint_neg_mem`: the values of inverse loops.
* `SatakeTheory.exists_forall_isFar`: cocharacters far in the dominant chamber.
-/

noncomputable section

universe u

open AlgebraicGeometry HopfAlgebra LanglandsStatement PositiveGradedBialgebra
open SatakeTheory.OneLabel (HasLevel)

namespace SatakeTheory

attribute [local instance] zariskiTopologyPoints

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X} (hH : IsReductive k H) {κ μ ν : X →+ ℤ}

include hH

/-- Other translations in the closure of the orbit of `t^ν` have smaller values at `2ρ`. -/
theorem twoRho_lt_of_grassmannianPoint_mem (hν : P.IsDominant ν) (hne : μ ≠ ν)
    (h : P.grassmannianPoint μ ∈ closure (P.arcOrbit ν)) : μ P.twoRho < ν P.twoRho :=
  (P.twoRho_le_of_grassmannianPoint_mem hH hν h).lt_of_ne
    (P.twoRho_ne_of_dominanceLE hH (P.dominanceLE_of_grassmannianPoint_mem hH hν h) hne).1

/-- The value at `2ρ` is at least that of the lowest translation. -/
theorem twoRho_le_of_grassmannianPoint_neg_mem (hν : P.IsDominant ν)
    (h : P.grassmannianPoint (-κ) ∈ closure (P.arcOrbit ν)) : κ P.twoRho ≤ ν P.twoRho := by
  obtain ⟨d, hd, -⟩ := (P.semiInfiniteOrbit_inter_closure_arcOrbit hH (-κ) hν).2 h
  rw [AddMonoidHom.add_apply, AddMonoidHom.neg_apply] at hd
  omega

/-- The inverse of the loop `t^κ` is in the orbit of `t^ν` only if their values at `2ρ` agree. -/
theorem twoRho_eq_of_grassmannianPoint_neg_mem (hκ : P.IsDominant κ) (hν : P.IsDominant ν)
    (h : P.grassmannianPoint (-κ) ∈ P.arcOrbit ν) : κ P.twoRho = ν P.twoRho := by
  refine (twoRho_le_of_grassmannianPoint_neg_mem hH hν (subset_closure h)).antisymm
    (twoRho_le_of_grassmannianPoint_neg_mem hH hκ (subset_closure ?_))
  have h₀ : P.loopPoint 0 = 1 :=
    (mul_eq_left (a := P.loopPoint 0)).1 (by rw [← P.loopPoint_add, add_zero])
  have h₁ (l : X →+ ℤ) : P.loopPoint (-l) = (P.loopPoint l)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← P.loopPoint_add, neg_add_cancel, h₀])
  obtain ⟨g, hg⟩ := h
  obtain ⟨a, ha⟩ := loopQuotientPoint_ground_eq_iff.1 hg
  refine ⟨a, loopQuotientPoint_ground_eq_iff.2 ⟨g, ?_⟩⟩
  rw [ha, h₁, h₁]
  group

/-- The closure of an orbit contains finitely many translations. -/
theorem finite_setOf_grassmannianPoint_mem (hν : P.IsDominant ν) :
    {μ | P.grassmannianPoint μ ∈ closure (P.arcOrbit ν)}.Finite :=
  P.finite_setOf_grassmannianPoint_mem_closure hH (fun _ h => P.closure_arcOrbit_eq hH h) hν

/-- **Far in the dominant chamber** moved arcs reach all points of finitely many orbits. -/
theorem exists_forall_isFar (P : BorelTorus k H X) [P.radical.IsHopfIdeal k]
    (ρ : MatrixRealisation k H) {S : Set ((X →+ ℤ) × (X →+ ℤ))} (hS : S.Finite)
    {T : Set (X →+ ℤ)} (hT : T.Finite) (ν : X →+ ℤ) :
    ∃ l : X →+ ℤ, P.IsDominant l ∧ (∀ α ∈ P.simpleRoots, 0 < l α) ∧ (∀ p ∈ S, P.IsFar l p.1 p.2) ∧
      ∀ μ ∈ T, P.IsDominant (l + μ) ∧ P.IsFar (l + μ) (-μ) ν := by
  classical
  have := hH.1
  choose d hd using fun p : (X →+ ℤ) × (X →+ ℤ) => exists_isFar (P := P) hH ρ p.1 p.2
  obtain ⟨D, hD⟩ := ((hS.union (hT.image fun μ => (-μ, ν))).image d).bddAbove
  obtain ⟨c, hc⟩ := (hT.image2 (fun μ α => -μ α) P.finite_positiveRoots).bddAbove
  obtain ⟨deg, -, hdeg, -⟩ := P.exists_isPositiveGrading_radical hH
  set n := |D| + |c| + 1
  have hn (α) (hα : α ∈ P.positiveRoots) : n ≤ (n • deg) α :=
    le_mul_of_one_le_right (by positivity) (hdeg α hα)
  have hT' (μ) (hμ : μ ∈ T) (α) (hα : α ∈ P.positiveRoots) : |D| < (n • deg + μ) α := by
    have h₁ := hn α hα
    have h₂ : -μ α ≤ c := hc (Set.mem_image2_of_mem hμ hα)
    rw [AddMonoidHom.add_apply]
    linarith [le_abs_self c]
  refine ⟨n • deg, fun α hα => ?_, fun α hα => ?_, fun p hp => hd p _ fun α hα => ?_, fun μ hμ =>
    ⟨fun α hα => (abs_nonneg D).trans (hT' μ hμ α hα).le, hd (-μ, ν) _ fun α hα => ?_⟩⟩
  · exact (by positivity : 0 ≤ n).trans (hn α hα)
  · exact (by positivity : 0 < n).trans_le (hn α (P.simpleRoots_subset hα))
  · exact ((hD ⟨p, .inl hp, rfl⟩).trans (le_abs_self D)).trans (by linarith [hn α hα, abs_nonneg c])
  · exact ((hD ⟨_, .inr ⟨μ, hμ, rfl⟩, rfl⟩).trans (le_abs_self D)).trans (hT' μ hμ α hα).le

omit hH [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- Moved arcs have a common level for finitely many cocharacters. -/
theorem exists_forall_hasLevel_movedArc (P : BorelTorus k H X) [P.radical.IsHopfIdeal k]
    (ρ : MatrixRealisation k H) (l : X →+ ℤ) {T : Set (X →+ ℤ)} (hT : T.Finite) :
    ∃ n₀, ∀ N, n₀ ≤ N → ∀ μ ∈ T, ∀ (R : CommAlgCat.{u} k)
      (n : Points k (H ⧸ P.radical) (PowerSeries R)), HasLevel ρ N (P.movedArc l μ n) := by
  choose N hN using exists_hasLevel_movedArc P ρ l
  obtain ⟨n₀, h⟩ := (hT.image N).bddAbove
  exact ⟨n₀, fun M hM μ hμ R n => (hN μ R n).mono ((h (Set.mem_image_of_mem _ hμ)).trans hM)⟩

end SatakeTheory

end
