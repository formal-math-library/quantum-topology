/-
Homeomorphisms that move points along parallel lines.
-/
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Moving points along parallel lines

A continuous map of `Y × ℝ` over `Y` which is increasing and onto on each line is a homeomorphism.
Finitely many homeomorphisms that move points only in disjoint sets make up one homeomorphism.

## Main results

* `StatementNotions.StateSurfaceGuts.exists_homeomorph_of_strictMono`
* `StatementNotions.StateSurfaceGuts.exists_homeomorph_of_disjoint`
-/

open Set Filter Topology

namespace StatementNotions.StateSurfaceGuts

/-- A continuous family of increasing maps of the line onto itself is a homeomorphism. -/
theorem exists_homeomorph_of_strictMono {Y : Type*} [TopologicalSpace Y] {f : Y → ℝ → ℝ}
    (hf : Continuous fun p : Y × ℝ => f p.1 p.2) (hm : ∀ y, StrictMono (f y))
    (hs : ∀ y, Function.Surjective (f y)) :
    ∃ h : Y × ℝ ≃ₜ Y × ℝ, ∀ p, h p = (p.1, f p.1 p.2) := by
  choose g hg using hs
  have hgf : ∀ y t, g y (f y t) = t := fun y t => (hm y).injective (hg y _)
  refine ⟨{ toFun := fun p => (p.1, f p.1 p.2)
            invFun := fun p => (p.1, g p.1 p.2)
            left_inv := fun p => by simp [hgf]
            right_inv := fun p => by simp [hg]
            continuous_toFun := continuous_fst.prodMk hf
            continuous_invFun := continuous_fst.prodMk ?_ }, fun p => rfl⟩
  refine continuous_iff_continuousAt.2 fun ⟨y, t⟩ =>
    tendsto_order.2 ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have h : f y x < t := by simpa [hg] using hm y hx
    have hc : Continuous fun p : Y × ℝ => f p.1 x :=
      hf.comp (continuous_fst.prodMk continuous_const)
    filter_upwards [hc.continuousAt.eventually_lt (continuous_snd.continuousAt (x := (y, t))) h]
      with p hp
    exact (hm p.1).lt_iff_lt.1 (by simpa [hg] using hp)
  · have h : t < f y x := by simpa [hg] using hm y hx
    have hc : Continuous fun p : Y × ℝ => f p.1 x :=
      hf.comp (continuous_fst.prodMk continuous_const)
    filter_upwards [(continuous_snd.continuousAt (x := (y, t))).eventually_lt hc.continuousAt h]
      with p hp
    exact (hm p.1).lt_iff_lt.1 (by simpa [hg] using hp)

/-- An increasing continuous map which stays within a bounded distance of the identity is onto. -/
theorem surjective_of_abs_sub_le {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (h : ∀ t, |f t - t| ≤ C) : Function.Surjective f := fun t => by
  have h1 := abs_le.1 (h (t - C))
  have h2 := abs_le.1 (h (t + C))
  have hC : 0 ≤ C := (abs_nonneg _).trans (h t)
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (show t - C ≤ t + C by linarith) hf.continuousOn
    (show t ∈ Icc (f (t - C)) (f (t + C)) from ⟨by linarith [h1.2], by linarith [h2.1]⟩)
  exact ⟨x, hx⟩

/-- **Finitely many homeomorphisms with disjoint supports** make up one, which is each of them on
its support and the identity elsewhere. -/
theorem exists_homeomorph_of_disjoint {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {U : ι → Set X} (hU : Pairwise fun i j => Disjoint (U i) (U j)) (h : ι → X ≃ₜ X)
    (hh : ∀ i, ∀ x ∉ U i, h i x = x) :
    ∃ g : X ≃ₜ X, (∀ i, ∀ x ∈ U i, g x = h i x) ∧ ∀ x, (∀ i, x ∉ U i) → g x = x := by
  classical
  have := Fintype.ofFinite ι
  have hmaps : ∀ i, ∀ x ∈ U i, h i x ∈ U i := fun i x hx => by
    by_contra hn
    exact hn (by rwa [(h i).injective (hh i _ hn)])
  suffices H : ∀ S : Finset ι, ∃ g : X ≃ₜ X, (∀ i ∈ S, ∀ x ∈ U i, g x = h i x) ∧
      ∀ x, (∀ i ∈ S, x ∉ U i) → g x = x by
    obtain ⟨g, h1, h2⟩ := H Finset.univ
    exact ⟨g, fun i => h1 i (Finset.mem_univ i), fun x hx => h2 x fun i _ => hx i⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨Homeomorph.refl X, by simp, fun _ _ => rfl⟩
  | insert i S hi ih =>
    obtain ⟨g, h1, h2⟩ := ih
    have hne : ∀ j ∈ S, ∀ x ∈ U j, x ∉ U i := fun j hj x hx hx' =>
      disjoint_left.1 (hU (show j ≠ i by rintro rfl; exact hi hj)) hx hx'
    refine ⟨g.trans (h i), fun j hj x hx => ?_, fun x hx => ?_⟩
    · rw [Homeomorph.trans_apply]
      rcases Finset.mem_insert.1 hj with rfl | hj
      · rw [h2 x fun k hk hxk => hne k hk x hxk hx]
      · rw [h1 j hj x hx, hh i _ (hne j hj _ (hmaps j x hx))]
    · rw [Homeomorph.trans_apply, h2 x fun k hk => hx k (Finset.mem_insert_of_mem hk),
        hh i x (hx i (Finset.mem_insert_self i S))]

end StatementNotions.StateSurfaceGuts
