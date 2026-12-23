/-
The region between a level of one function and a level of another one deforms onto each level.
-/
import Canon.Lemmas.RegularNeighbourhood.SublevelFlow
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# The region between levels of two functions

Let `W` be the region `{f ≤ c, b ≤ g}` between a level of `f` and a level of `g`, where the second
one lies in `{f ≤ c}`, and let both functions have no critical points on slightly larger regions.
The flow of `f` moves `W` up to the level `f = c`, perhaps leaving `W`, and the flow of `g` returns
what has left it.  So the level `f = c` is a strong deformation retract of `W`, and by symmetry the
level `g = b` is one too.  So every component of `W` contains one component of each level, and these
carry its fundamental group.

## Main results

* `ComparisonTheorems.RegularNeighbourhood.exists_deformation`: the deformation.
* `ComparisonTheorems.RegularNeighbourhood.isConnected_component_inter_and_bijective_map`: the components.
-/

open Set Function Filter Topology
open scoped ContDiff unitInterval

noncomputable section

namespace ComparisonTheorems.RegularNeighbourhood

section Deformation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The upper level is a strong deformation retract of the region between the levels.** -/
theorem exists_deformation {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {a c b' b : ℝ} (hKf : IsCompact (f ⁻¹' Icc a c))
    (hf' : ∀ x, f x ∈ Icc a c → fderiv ℝ f x ≠ 0) (hKg : IsCompact (g ⁻¹' Icc b' b))
    (hg' : ∀ x, g x ∈ Icc b' b → fderiv ℝ g x ≠ 0) (h1 : ∀ x, b ≤ g x → a ≤ f x)
    (h2 : ∀ x, a ≤ f x → b' ≤ g x) (h3 : ∀ x, g x = b → f x ≤ c) (h4 : ∀ x, f x = c → b ≤ g x) :
    ∃ h : I × E → E, Continuous h ∧ (∀ t x, f x = c → h (t, x) = x) ∧
      ∀ x, f x ≤ c → b ≤ g x → h (0, x) = x ∧ f (h (1, x)) = c ∧
        ∀ t, f (h (t, x)) ≤ c ∧ b ≤ g (h (t, x)) := by
  obtain ⟨Θ, hΘ, -, -, hΘf⟩ := exists_levelFlow hf hKf isOpen_univ (subset_univ _) hf'
  obtain ⟨Ψ, hΨ, -, -, hΨg⟩ := exists_levelFlow hg hKg isOpen_univ (subset_univ _) hg'
  have hΘ0 : ∀ x, Θ 0 x = x := hΘ.2.1
  have hΨ0 : ∀ x, Ψ 0 x = x := hΨ.2.1
  -- the retraction to the region
  let R : E → E := fun x => Ψ (max 0 (b - g x)) x
  have hRc : Continuous R := hΨ.1.continuous.comp
    ((continuous_const.max (continuous_const.sub hg.continuous)).prodMk continuous_id)
  have hR1 : ∀ x, b ≤ g x → R x = x := fun x hx => by
    simp only [R, max_eq_left (sub_nonpos.2 hx), hΨ0]
  have hR2 : ∀ x, a ≤ f x → f x ≤ c → f (R x) ≤ c ∧ b ≤ g (R x) := fun x hx hx' => by
    rcases le_total b (g x) with h | h
    · rw [hR1 x h]
      exact ⟨hx', h⟩
    · have h5 : g (R x) = b := by
        simp only [R, max_eq_right (sub_nonneg.2 h)]
        rw [hΨg x _ ⟨h2 x hx, h⟩ (by rw [add_sub_cancel]; exact ⟨(h2 x hx).trans h, le_rfl⟩),
          add_sub_cancel]
      exact ⟨h3 _ h5, h5.ge⟩
  -- the push to the level
  let D : I × E → E := fun p => Θ (p.1 * (c - f p.2)) p.2
  have hfc := hf.continuous
  have hDc : Continuous D := hΘ.1.continuous.comp
    (by fun_prop : Continuous fun p : I × E => ((p.1 : ℝ) * (c - f p.2), p.2))
  have hD : ∀ t x, a ≤ f x → f x ≤ c → f (D (t, x)) = f x + t * (c - f x) := fun t x hx hx' => by
    have h5 : 0 ≤ (t : ℝ) * (c - f x) := mul_nonneg t.2.1 (by linarith)
    have h6 : (t : ℝ) * (c - f x) ≤ c - f x := mul_le_of_le_one_left (by linarith) t.2.2
    exact hΘf x _ ⟨hx, hx'⟩ ⟨by linarith, by linarith⟩
  refine ⟨R ∘ D, hRc.comp hDc, fun t x hx => ?_, fun x hx hx' => ⟨?_, ?_, fun t => ?_⟩⟩
  · have : D (t, x) = x := by simp only [D, hx, sub_self, mul_zero, hΘ0]
    rw [comp_apply, this, hR1 x (h4 x hx)]
  · have : D (0, x) = x := by simp only [D, Icc.coe_zero, zero_mul, hΘ0]
    rw [comp_apply, this, hR1 x hx']
  · have h5 : f (D (1, x)) = c := by
      rw [hD 1 x (h1 x hx') hx, Icc.coe_one, one_mul, add_sub_cancel]
    rw [comp_apply, hR1 _ (h4 _ h5), h5]
  · have h5 := hD t x (h1 x hx') hx
    have h6 : 0 ≤ (t : ℝ) * (c - f x) := mul_nonneg t.2.1 (by linarith)
    have h7 : (t : ℝ) * (c - f x) ≤ c - f x := mul_le_of_le_one_left (by linarith) t.2.2
    exact hR2 _ (by linarith [h1 x hx']) (by linarith)

end Deformation

section Component

variable {X : Type*} [TopologicalSpace X] {W S : Set X} {h : I × X → X}

/-- A deformation of a set within itself keeps its components. -/
theorem deformation_mem_component (hc : Continuous h) (h0 : ∀ x ∈ W, h (0, x) = x)
    (hW : ∀ t, ∀ x ∈ W, h (t, x) ∈ W) {x₀ x : X} (hx : x ∈ connectedComponentIn W x₀) (t : I) :
    h (t, x) ∈ connectedComponentIn W x₀ := by
  have hxW : x ∈ W := connectedComponentIn_subset _ _ hx
  have h1 : IsPreconnected (range fun s : I => h (s, x)) :=
    isPreconnected_range (hc.comp (.prodMk_left x))
  rw [connectedComponentIn_eq hx]
  exact h1.subset_connectedComponentIn ⟨0, h0 x hxW⟩
    (range_subset_iff.2 fun s => hW s x hxW) ⟨t, rfl⟩

/-- **Components of a set and of a strong deformation retract.**  If `S` is a strong deformation
retract of `W`, then every component of `W` meets `S` in a connected set, which carries its
fundamental group. -/
theorem isConnected_component_inter_and_bijective_map (hc : Continuous h)
    (h0 : ∀ x ∈ W, h (0, x) = x) (hW : ∀ t, ∀ x ∈ W, h (t, x) ∈ W) (h1 : ∀ x ∈ W, h (1, x) ∈ S)
    (hS : ∀ t, ∀ x ∈ S, h (t, x) = x) {x₀ : X} (hx₀ : x₀ ∈ W) :
    IsConnected (connectedComponentIn W x₀ ∩ S) ∧
      ∀ p, Bijective (FundamentalGroup.map (ContinuousMap.inclusion
        (inter_subset_left : connectedComponentIn W x₀ ∩ S ⊆ connectedComponentIn W x₀)) p) := by
  set C := connectedComponentIn W x₀
  have hCW : C ⊆ W := connectedComponentIn_subset _ _
  have hC : ∀ t, ∀ x ∈ C, h (t, x) ∈ C := fun t x hx => deformation_mem_component hc h0 hW hx t
  constructor
  · have h2 : (fun x => h (1, x)) '' C = C ∩ S := by
      refine Subset.antisymm ?_ fun x hx => ⟨x, hx.1, hS 1 x hx.2⟩
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨hC 1 x hx, h1 x (hCW hx)⟩
    rw [← h2]
    exact (isConnected_connectedComponentIn_iff.2 hx₀).image _
      (hc.comp (.prodMk_right 1)).continuousOn
  · let i : C(↥(C ∩ S), ↥C) := ContinuousMap.inclusion inter_subset_left
    let r : C(↥C, ↥(C ∩ S)) := ⟨fun x => ⟨h (1, x), hC 1 x x.2, h1 x (hCW x.2)⟩,
      (hc.comp (by fun_prop)).subtype_mk _⟩
    have hir : (i.comp r).Homotopic (ContinuousMap.id _) := by
      refine ContinuousMap.Homotopic.symm ⟨⟨⟨fun p => ⟨h (p.1, p.2), hC p.1 p.2 p.2.2⟩,
        (hc.comp (by fun_prop)).subtype_mk _⟩, fun x => Subtype.ext (h0 x (hCW x.2)),
        fun x => rfl⟩⟩
    have hri : r.comp i = ContinuousMap.id _ :=
      ContinuousMap.ext fun x => Subtype.ext (hS 1 x x.2.2)
    let e : ContinuousMap.HomotopyEquiv ↥(C ∩ S) ↥C := ⟨i, r, hri ▸ .refl _, hir⟩
    let F := (FundamentalGroupoidFunctor.equivOfHomotopyEquiv e).functor
    exact fun p => ⟨fun _ _ h => F.map_injective h, fun b => F.map_surjective b⟩

end Component

end ComparisonTheorems.RegularNeighbourhood
