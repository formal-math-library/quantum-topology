/-
Admissible pointed diagrams and the finite sets of points that filter their hat complexes.
-/
import Canon.Lemmas.FloerAnalysis.Diag.Regions
import Canon.Lemmas.FloerAnalysis.HAT.DiagramLevels
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.AdmissibleWeights

/-!
# Admissible diagrams and filtering points

Periodic domains enter the theory of a pointed Heegaard diagram twice.  The diagram is admissible
when no such domain without negative coefficients avoids the basepoints, apart from zero; and a
finite set of points filters the hat complex when the total over the points of every periodic
domain that avoids the basepoints is zero.  Neither property implies the other, but they are
related: a diagram is admissible exactly when some set of points with a member in every region
filters.  The numbers of the points in the regions are positive areas for which periodic domains
have signed area zero.

## Main results

* `SharedLemmasB.AdmissibleMarkings.isAdmissible_iff_exists_vanishesOnPeriodic`: this equivalence.
-/

open Set HeegaardFloer FloerAnalysis
open Manifold3 (circleSet IsPeriodicDomain)

namespace SharedLemmasB.AdmissibleMarkings

/-- Finitely many positive rational numbers become positive integers when they are multiplied with
a suitable number. -/
theorem exists_nat_eq_mul {ι : Type*} [Fintype ι] {ξ : ι → ℚ} (hξ : ∀ i, 0 < ξ i) :
    ∃ (N : ℚ) (n : ι → ℕ), (∀ i, n i ≠ 0) ∧ ∀ i, (n i : ℚ) = N * ξ i := by
  classical
  refine ⟨∏ j, ((ξ j).den : ℚ), fun i => (ξ i).num.toNat * ∏ j ∈ Finset.univ.erase i, (ξ j).den,
    fun i => mul_ne_zero ?_ (Finset.prod_ne_zero_iff.2 fun j _ => (ξ j).den_nz), fun i => ?_⟩
  · have := Rat.num_pos.2 (hξ i)
    omega
  · have h1 : (((ξ i).num.toNat : ℕ) : ℚ) = (ξ i).num := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.2 (hξ i).le)
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    push_cast
    rw [h1, ← Rat.mul_den_eq_num]
    ring

variable (D : PointedDiagram)

/-- Every region of a diagram has infinitely many points. -/
theorem infinite_region {C : Set D.Surface} (hC : IsClosed C) {y : D.Surface} (hy : y ∉ C) :
    (connectedComponentIn Cᶜ y).Infinite := by
  have := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  exact (infinite_of_mem_nhds _ ((chartAt ℂ y).image_mem_nhds (mem_chart_source ℂ y)
    (hC.isOpen_compl.connectedComponentIn.mem_nhds (mem_connectedComponentIn hy)))).of_image _

/-- **Admissible diagrams and filtering points.**  A pointed diagram is admissible exactly when
some finite set of points with a member in every region filters its hat complex. -/
theorem isAdmissible_iff_exists_vanishesOnPeriodic :
    D.IsAdmissible ↔ ∃ z : Finset D.Surface,
      MeetsEveryRegion (range ∘ D.lower) (range ∘ D.upper) (z : Set D.Surface) ∧
        D.VanishesOnPeriodic z := by
  classical
  have hCeq : (⋃ k, (range ∘ D.lower) k ∪ (range ∘ D.upper) k) =
      circleSet D.lower ∪ circleSet D.upper := iUnion_union_distrib _ _
  have hClosed : IsClosed (circleSet D.lower ∪ circleSet D.upper) :=
    (isClosed_iUnion_of_finite fun i => (D.isClosed_circles i).1).union
      (isClosed_iUnion_of_finite fun i => (D.isClosed_circles i).2)
  simp only [MeetsEveryRegion, hCeq]
  set C : Set D.Surface := circleSet D.lower ∪ circleSet D.upper with hCdef
  have huniv : (univ : Set D.Surface) \ C = Cᶜ := (compl_eq_univ_sdiff C).symm
  constructor
  · intro hadm
    obtain ⟨B, hBfin, -, hBC, hB⟩ := Diag.exists_finite_meetsEveryRegion D.isCurveFamily_lower
      D.isCurveFamily_upper D.crosses (finite_empty (α := D.Surface)) (empty_disjoint _)
    simp only [MeetsEveryRegion, hCeq] at hB
    have hBC : Disjoint B C := hCeq ▸ hBC
    let Reg := {R : Set D.Surface // ∃ y ∉ C, R = connectedComponentIn Cᶜ y}
    have hfin : Finite Reg := by
      have := hBfin.to_subtype
      refine Finite.of_surjective (fun b : B => (⟨connectedComponentIn Cᶜ b, b,
        disjoint_left.1 hBC b.2, rfl⟩ : Reg)) ?_
      rintro ⟨_, y, hy, rfl⟩
      obtain ⟨z, hz, hzy⟩ := hB y hy
      exact ⟨⟨z, hz⟩, Subtype.ext (connectedComponentIn_eq hzy).symm⟩
    have := Fintype.ofFinite Reg
    choose y hyC hyR using fun R : Reg => R.2
    have hmem : ∀ R : Reg, y R ∈ R.1 := fun R => (hyR R).symm ▸ mem_connectedComponentIn (hyC R)
    have hval : ∀ {φ : D.Surface → ℤ}, IsPeriodicDomain univ (circleSet D.lower)
        (circleSet D.upper) (range D.w) φ → ∀ (R : Reg), ∀ x ∈ R.1, φ x = φ (y R) :=
      fun hφ R x hx => hφ.1 (y R) (huniv ▸ hyC R) x (huniv ▸ hyR R ▸ hx)
    let L : AddSubgroup (Reg → ℤ) :=
      { carrier := {v | ∃ φ : D.Surface → ℤ, IsPeriodicDomain univ (circleSet D.lower)
          (circleSet D.upper) (range D.w) φ ∧ ∀ R, v R = φ (y R)}
        zero_mem' := ⟨_, SpinAdmissible.isPeriodicDomain_zero, fun _ => rfl⟩
        add_mem' := by
          rintro v v' ⟨φ, hφ, hv⟩ ⟨ψ, hψ, hv'⟩
          exact ⟨_, SpinAdmissible.isPeriodicDomain_add hφ hψ, fun R => by simp [hv R, hv' R]⟩
        neg_mem' := by
          rintro v ⟨φ, hφ, hv⟩
          exact ⟨_, isPeriodicDomain_neg hφ, fun R => by simp [hv R]⟩ }
    obtain ⟨ξ, hξ, h0⟩ := SpinAdmissible.exists_pos_weights (L := L) fun v ⟨φ, hφ, hv⟩ hpos => by
      refine funext fun R => (hv R).trans (hadm φ hφ (fun x hx => ?_) _ (huniv ▸ hyC R))
      have hx' : x ∉ C := by rwa [huniv] at hx
      have := hval hφ ⟨_, x, hx', rfl⟩ x (mem_connectedComponentIn hx')
      rw [this, ← hv]
      exact hpos _
    obtain ⟨N, n, hn, hnξ⟩ := exists_nat_eq_mul hξ
    choose t ht htn using fun R : Reg =>
      ((hyR R).symm ▸ infinite_region D hClosed (hyC R) : R.1.Infinite).exists_subset_card_eq (n R)
    have hdisj : ∀ R R' : Reg, ∀ x, x ∈ R.1 → x ∈ R'.1 → R = R' := fun R R' x hx hx' =>
      Subtype.ext <| by
        rw [hyR] at hx hx' ⊢
        rw [hyR R', connectedComponentIn_eq hx, connectedComponentIn_eq hx']
    refine ⟨Finset.univ.biUnion t, fun x hx => ?_, fun P hP => ?_⟩
    · obtain ⟨p, hp⟩ := Finset.card_pos.1
        (Nat.pos_of_ne_zero ((htn ⟨_, x, hx, rfl⟩).symm ▸ hn ⟨_, x, hx, rfl⟩))
      exact ⟨p, Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hp⟩), ht _ hp⟩
    · rw [Finset.sum_biUnion fun R _ R' _ hne => Finset.disjoint_left.2 fun x hx hx' =>
        hne (hdisj R R' x (ht R hx) (ht R' hx'))]
      have h1 : ∀ R : Reg, ∑ p ∈ t R, P p = n R * P (y R) := fun R => by
        rw [Finset.sum_congr rfl fun p hp => hval hP R p (ht R hp), Finset.sum_const, htn,
          nsmul_eq_mul]
      have h2 : ∑ R, (n R : ℚ) * (P (y R) : ℚ) = 0 := by
        simp only [hnξ, mul_assoc, ← Finset.mul_sum]
        rw [h0 (fun R => P (y R)) ⟨P, hP, fun _ => rfl⟩, mul_zero]
      simp only [h1]
      exact_mod_cast h2
  · rintro ⟨z, hz, hvan⟩ φ hφ hpos y hy
    rw [huniv] at hpos hy
    have hoff : ∀ p ∈ z, p ∈ Cᶜ := fun p hp => hvan.mem_offCurves hp
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun p hp => hpos p (hoff p hp)).1 (hvan φ hφ)
    obtain ⟨p, hp, hpy⟩ := hz y hy
    have := hφ.1 y (huniv ▸ hy) p (huniv ▸ hpy)
    rw [← this, hzero p hp]

end SharedLemmasB.AdmissibleMarkings
