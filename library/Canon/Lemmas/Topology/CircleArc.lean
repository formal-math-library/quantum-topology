/-
The arc complementary to an arc of a circle.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Complementary arcs

An injective path on a topological circle is the image of an increasing angle, so what remains
of the circle when the open middle of the path is taken out is again a parametrised arc.

## Main results

* `Topology.exists_arc_compl`: the complementary arc, with its ends.
-/

open Set Function

noncomputable section

namespace Topology

/-- Up to a homeomorphism of the circle, an injective line in it has an increasing angle. -/
theorem exists_increasing_angle {M : Type*} [TopologicalSpace M] {K : Set M} (e : K ≃ₜ Circle)
    {l : ℝ → M} (hl : Continuous l) (hi : Injective l) (hK : ∀ u, l u ∈ K) :
    ∃ (e' : K ≃ₜ Circle) (θ : ℝ → ℝ), Continuous θ ∧ StrictMono θ ∧
      ∀ u, e' ⟨l u, hK u⟩ = Circle.exp (θ u) := by
  let f : C(ℝ, Circle) := ⟨fun u => e ⟨l u, hK u⟩, e.continuous.comp (hl.subtype_mk _)⟩
  obtain ⟨t₀, ht₀⟩ := Circle.exp_surjective (f 0)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f
    (a₀ := (0 : ℝ)) (e₀ := t₀) ht₀
  have hF' : ∀ u, Circle.exp (F u) = e ⟨l u, hK u⟩ := fun u => congrFun hF u
  have hFi : Injective F := fun u v h => hi (congrArg Subtype.val
    (e.injective (((hF' u).symm.trans (congrArg Circle.exp h)).trans (hF' v))))
  rcases F.continuous.strictMono_of_inj hFi with hm | ha
  · exact ⟨e, F, F.continuous, hm, fun u => (hF' u).symm⟩
  · refine ⟨e.trans (Homeomorph.inv Circle), fun u => -F u, F.continuous.neg, ha.neg, fun u => ?_⟩
    simp [hF']

/-- **The complementary arc.** -/
theorem exists_arc_compl {M : Type*} [TopologicalSpace M] {K : Set M} (e : K ≃ₜ Circle)
    {l : ℝ → M} (hl : Continuous l) (hi : Injective l) (hK : ∀ u, l u ∈ K) :
    ∃ P : ℝ → M, ContinuousOn P (Icc 1 3) ∧ InjOn P (Icc 1 3) ∧ P 1 = l 1 ∧ P 3 = l (-1) ∧
      P '' Icc 1 3 = K \ l '' Ioo (-1) 1 := by
  obtain ⟨e', θ, hθc, hθ, hθe⟩ := exists_increasing_angle e hl hi hK
  have hπ := Real.two_pi_pos
  set g : ℝ → M := fun r => (e'.symm (Circle.exp r) : M) with hg
  have hgc : Continuous g :=
    continuous_subtype_val.comp (e'.symm.continuous.comp Circle.exp.continuous)
  have hgθ : ∀ u, g (θ u) = l u := fun u => by
    simp only [hg, ← hθe u]
    simp
  have hgp : ∀ r, g (r + 2 * Real.pi) = g r := fun r => by rw [hg]; simp
  have hgeq : ∀ r s, g r = g s → ∃ k : ℤ, r = s + k * (2 * Real.pi) := fun r s h =>
    Circle.exp_eq_exp.1 (e'.symm.injective (Subtype.ext h))
  have hclose : ∀ r s, |r - s| < 2 * Real.pi → g r = g s → r = s := fun r s hrs h => by
    obtain ⟨k, hk⟩ := hgeq r s h
    rw [hk, add_sub_cancel_left, abs_mul, abs_of_pos hπ] at hrs
    have : |k| < 1 := by
      exact_mod_cast (mul_lt_iff_lt_one_left hπ).1 hrs
    rw [hk, Int.abs_lt_one_iff.1 this]
    simp
  have hwin : θ 1 < θ (-1) + 2 * Real.pi := by
    by_contra! h
    obtain ⟨u, hu, hue⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num) hθc.continuousOn
      (show θ (-1) + 2 * Real.pi ∈ Icc (θ (-1)) (θ 1) from ⟨by linarith, h⟩)
    have : u = -1 := hi (by rw [← hgθ, hue, hgp, hgθ])
    rw [this] at hue
    linarith
  set a := θ 1 with ha
  set b := θ (-1) + 2 * Real.pi with hb
  have hab : θ (-1) < a := hθ (by norm_num)
  set A : ℝ → ℝ := fun s => a + (s - 1) / 2 * (b - a) with hA
  have hAs : ∀ {s}, s ∈ Icc (1 : ℝ) 3 → A s ∈ Icc a b := fun {s} hs => by
    constructor <;> simp only [hA] <;> nlinarith [hs.1, hs.2]
  refine ⟨fun s => g (A s), ((hgc.comp (by fun_prop)).continuousOn), fun s hs t ht h => ?_, ?_, ?_,
    ?_⟩
  · have h' : A s = A t := hclose _ _ (by
      have h1 := hAs hs
      have h2 := hAs ht
      rw [abs_lt]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]) h
    simp only [hA] at h'
    nlinarith
  · simp [hA, ha, hgθ]
  · show g (A 3) = _
    rw [show A 3 = b by simp only [hA]; ring, hb, hgp, hgθ]
  refine Subset.antisymm ?_ fun q hq => ?_
  · rintro _ ⟨s, hs, rfl⟩
    refine ⟨(e'.symm _).2, ?_⟩
    rintro ⟨u, hu, he⟩
    have h1 := hAs hs
    have h2 : θ (-1) < θ u ∧ θ u < a := ⟨hθ hu.1, hθ hu.2⟩
    have h3 : θ u = A s := hclose _ _ (by
      rw [abs_lt]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]) ((hgθ u).trans he)
    linarith [h1.1, h2.2]
  obtain ⟨t, ht⟩ := Circle.exp_surjective (e' ⟨q, hq.1⟩)
  set r := toIcoMod hπ (θ (-1)) t with hr
  have hgr : g r = q := by
    rw [hg]
    simp only [hr, toIcoMod, zsmul_eq_mul, Circle.periodic_exp.sub_int_mul_eq, ht,
      e'.symm_apply_apply]
  have hr' : r ∈ Ico (θ (-1)) b := toIcoMod_mem_Ico hπ (θ (-1)) t
  have hmk : ∀ r' ∈ Icc a b, g r' = q → q ∈ (fun s => g (A s)) '' Icc 1 3 := fun r' h1 h2 => by
    refine ⟨1 + 2 * ((r' - a) / (b - a)), ⟨?_, ?_⟩, ?_⟩
    · have := div_nonneg (show 0 ≤ r' - a by linarith [h1.1]) (show 0 ≤ b - a by linarith)
      linarith
    · have := (div_le_one (show 0 < b - a by linarith)).2 (show r' - a ≤ b - a by linarith [h1.2])
      linarith
    · show g (A _) = q
      rw [show A (1 + 2 * ((r' - a) / (b - a))) = r' by
        have : b - a ≠ 0 := by linarith
        simp only [hA]; field_simp; ring, h2]
  rcases le_or_gt a r with h | h
  · exact hmk r ⟨h, hr'.2.le⟩ hgr
  rcases hr'.1.eq_or_lt with h0 | h0
  · refine hmk b ⟨hwin.le, le_rfl⟩ ?_
    rw [hb, hgp, h0, hgr]
  obtain ⟨u, hu, hue⟩ := intermediate_value_Ioo (show (-1 : ℝ) ≤ 1 by norm_num) hθc.continuousOn
    (show r ∈ Ioo (θ (-1)) (θ 1) from ⟨h0, h⟩)
  exact absurd ⟨u, hu, by rw [← hgr, ← hue, hgθ]⟩ hq.2

end Topology
