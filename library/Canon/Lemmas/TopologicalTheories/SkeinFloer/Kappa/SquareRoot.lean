/-
Logarithms and square roots of functions on SL₂(ℂ).
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.SL2Cohomology
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Separation.Lemmas

/-!
# Logarithms on `SL₂(ℂ)`

`SL₂(ℂ)` is simply connected and locally path connected, so a continuous function on it without
zeros has a continuous logarithm, hence a square root.  If the function is invariant under right
multiplication by an element of finite order, or by a connected set containing one, so are the
logarithm and the square root.  For an orbit `SL₂(ℂ)/H` with `H` connected or `{±1}` this gives a
square root on the orbit.

## Main results

* `FarTopology.SkeinFloer.exists_log_sl`: the logarithm.
* `FarTopology.SkeinFloer.exists_sqrt_sl`: the square root and its invariance.
-/

open Matrix Topology
open scoped MatrixGroups

namespace FarTopology.SkeinFloer

/-- `SL₂(ℂ)` is simply connected. -/
theorem simplyConnectedSpace_sl : SimplyConnectedSpace SL(2, ℂ) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_sl_sphere
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  exact e.simplyConnectedSpace

/-- `SL₂(ℂ)` is locally path connected: it is a retract of the invertible matrices. -/
theorem locallyPathConnectedSpace_sl : LocallyPathConnectedSpace SL(2, ℂ) := by
  have : LocallyPathConnectedSpace (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (LocallyPathConnectedSpace (Fin 2 → Fin 2 → ℂ))
  have := (isOpen_ne_fun (continuous_id.matrix_det (R := ℂ) (n := Fin 2)) continuous_const :
    IsOpen {M : Matrix (Fin 2) (Fin 2) ℂ | M.det ≠ 0}).locallyPathConnectedSpace
  let r : {M : Matrix (Fin 2) (Fin 2) ℂ | M.det ≠ 0} → SL(2, ℂ) := fun M =>
    ⟨!![M.1 0 0 / M.1.det, M.1 0 1; M.1 1 0 / M.1.det, M.1 1 1], by
      have := M.2
      rw [det_fin_two_of, div_mul_eq_mul_div, mul_div_assoc', ← sub_div,
        ← det_fin_two, div_self this]⟩
  let s : SL(2, ℂ) → {M : Matrix (Fin 2) (Fin 2) ℂ | M.det ≠ 0} := fun g =>
    ⟨g.1, by simp⟩
  have hr : Continuous r := by
    refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
    have hd : Continuous fun M : {M : Matrix (Fin 2) (Fin 2) ℂ | M.det ≠ 0} => M.1.det :=
      continuous_subtype_val.matrix_det
    have he : ∀ i j, Continuous fun M : {M : Matrix (Fin 2) (Fin 2) ℂ | M.det ≠ 0} => M.1 i j :=
      fun i j => continuous_subtype_val.matrix_elem i j
    fin_cases i <;> fin_cases j
    · exact (he 0 0).div hd fun M => M.2
    · exact he 0 1
    · exact (he 1 0).div hd fun M => M.2
    · exact he 1 1
  have hs : Continuous s := continuous_subtype_val.subtype_mk _
  have hrs : r ∘ s = id := funext fun g => Subtype.ext <| by
    change (!![g.1 0 0 / g.1.det, g.1 0 1; g.1 1 0 / g.1.det, g.1 1 1] : Matrix _ _ ℂ) = g.1
    rw [g.det_coe, div_one, div_one]
    exact (eta_fin_two g.1).symm
  exact (IsQuotientMap.of_comp hs hr (hrs.symm ▸ IsQuotientMap.id)).locallyPathConnectedSpace

/-- **The logarithm.** A continuous function without zeros on `SL₂(ℂ)` has one; it is invariant
under right multiplication by every element of finite order, and every preconnected set
containing one, that leaves the function invariant. -/
theorem exists_log_sl {F : SL(2, ℂ) → ℂ} (hF : Continuous F) (h0 : ∀ g, F g ≠ 0) :
    ∃ L : SL(2, ℂ) → ℂ, Continuous L ∧ (∀ g, Complex.exp (L g) = F g) ∧
      (∀ h, IsOfFinOrder h → (∀ g, F (g * h) = F g) → ∀ g, L (g * h) = L g) ∧
      ∀ S : Set SL(2, ℂ), IsPreconnected S → 1 ∈ S → (∀ g, ∀ h ∈ S, F (g * h) = F g) →
        ∀ g, ∀ h ∈ S, L (g * h) = L g := by
  have := simplyConnectedSpace_sl
  have := locallyPathConnectedSpace_sl
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (⟨F, hF⟩ : C(SL(2, ℂ), ℂ)) (a₀ := 1) (e₀ := Complex.log (F 1)) (Complex.exp_log (h0 1))
    fun a => h0 a
  have hexp : ∀ g, Complex.exp (L g) = F g := fun g => congrFun hL g
  -- the difference of two logarithms takes values in a countable set
  have hint : ∀ g g', F g' = F g →
      L g' - L g ∈ Set.range fun n : ℤ => (n : ℂ) * (2 * Real.pi * Complex.I) := fun g g' h => by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((hexp g').trans (h.trans (hexp g).symm))
    exact ⟨n, by rw [hn, add_sub_cancel_left]⟩
  have hconst : ∀ {X : Type} [TopologicalSpace X] (S : Set X) (φ : X → ℂ), IsPreconnected S →
      ContinuousOn φ S → φ '' S ⊆ Set.range (fun n : ℤ => (n : ℂ) * (2 * Real.pi * Complex.I)) →
      ∀ x ∈ S, ∀ y ∈ S, φ x = φ y := fun S φ hS hφ hsub x hx y hy =>
    Set.Countable.isTotallyDisconnected (Set.countable_range _) _ hsub (hS.image φ hφ) ⟨x, hx, rfl⟩
      ⟨y, hy, rfl⟩
  refine ⟨L, L.continuous, hexp, fun h hh hFh g => ?_, fun S hS h1 hFS g h hh => ?_⟩
  · -- the difference is a constant, and vanishes after finitely many steps
    have hc : ∀ x, L (x * h) - L x = L (g * h) - L g := fun x =>
      hconst Set.univ (fun x => L (x * h) - L x) isPreconnected_univ
        (((L.continuous.comp (continuous_id.mul continuous_const)).sub L.continuous).continuousOn)
        (by rintro _ ⟨y, -, rfl⟩; exact hint y (y * h) (hFh y)) x trivial g trivial
    obtain ⟨N, hN, hN1⟩ := isOfFinOrder_iff_pow_eq_one.1 hh
    have hpow : ∀ j : ℕ, L (g * h ^ j) - L g = j * (L (g * h) - L g) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have := hc (g * h ^ j)
        rw [pow_succ, ← mul_assoc, Nat.cast_succ]
        linear_combination this + ih
    have := hpow N
    rw [hN1, mul_one, sub_self] at this
    exact sub_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left (Nat.cast_ne_zero.2 hN.ne'))
  · have := hconst S (fun h => L (g * h) - L g) hS
      ((L.continuous.comp (continuous_const.mul continuous_id)).sub continuous_const).continuousOn
      (by rintro _ ⟨y, hy, rfl⟩; exact hint g (g * y) (hFS g y hy)) h hh 1 h1
    simpa [sub_eq_zero] using this

/-- **The square root.** A continuous function without zeros on `SL₂(ℂ)` has one; it is invariant
under right multiplication by every element of finite order, and every preconnected set
containing one, that leaves the function invariant. -/
theorem exists_sqrt_sl {F : SL(2, ℂ) → ℂ} (hF : Continuous F) (h0 : ∀ g, F g ≠ 0) :
    ∃ s : SL(2, ℂ) → ℂ, Continuous s ∧ (∀ g, s g ^ 2 = F g) ∧
      (∀ h, IsOfFinOrder h → (∀ g, F (g * h) = F g) → ∀ g, s (g * h) = s g) ∧
      ∀ S : Set SL(2, ℂ), IsPreconnected S → 1 ∈ S → (∀ g, ∀ h ∈ S, F (g * h) = F g) →
        ∀ g, ∀ h ∈ S, s (g * h) = s g := by
  obtain ⟨L, hLc, hL, hfin, hconn⟩ := exists_log_sl hF h0
  refine ⟨fun g => Complex.exp (L g / 2), by fun_prop, fun g => ?_,
    fun h hh hFh g => by simp [hfin h hh hFh g],
    fun S hS h1 hFS g h hh => by simp [hconn S hS h1 hFS g h hh]⟩
  rw [← Complex.exp_nat_mul, ← hL g]
  push_cast
  ring_nf

end FarTopology.SkeinFloer
