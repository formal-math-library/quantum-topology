/-
Only zero vacua have a sewn series summing to zero.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.Asymptotic
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.SewingTensors

/-!
# Sewing is injective

On a curve with a further point on each component let vacua be given, one for each label at the
node.  If for all small parameters and all tensors their sewn series sum to zero, then at the
least exponent the leading terms of those of them which are not zero cancel, and so all are zero.

## Main results

* `FarTopology.ConformalBlocks.eq_zero_of_hasSum_sewingTensor`.
-/

noncomputable section

open scoped TensorProduct Manifold Topology
open BordismB CFT ModularFunctor

namespace FarTopology.ConformalBlocks

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {S S' : MarkedSurface} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {m : ℕ}

/-- **Sewing is injective.**  When each component has a further point, vacua whose series against
the sewing elements sum to zero for all small parameters on all compatible tensors are zero. -/
theorem eq_zero_of_hasSum_sewingTensor (G : S.Glueing p q g S') (γ : SewingFamily hN K)
    (hγ : ∀ a, IsSewingElements hN a.weight (LabelSet.dual a).weight (γ a))
    (c : PointedCurve S m)
    (hp : ∀ x, ∃ k, c.point (Sum.inr k) ∈ connectedComponent (α := S.surface.carrier) x)
    (l : S'.points → LevelLabel hN K)
    (Ψ : ∀ μ, Module.Dual ℂ
      (StateSpace hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) m))
    (hΨ : ∀ μ, Ψ μ ∈ vacua hN c (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))))
    (h : ∀ (u' : ∀ i, slModule hN
        (pointWeight (m := m) hN (labelWeight (MarkedSurface.Labeled.mk S' l)) i))
      (u : ∀ μ i, slModule hN
        (pointWeight hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) i)),
      (∀ μ (y : S'.points) (x : S.points) (hx : G.collapse y = x),
        moduleCast hN
          (w' := pointWeight (m := m) hN (labelWeight (MarkedSurface.Labeled.mk S' l)) (Sum.inl y))
          (congrArg LevelLabel.weight (G.label_collapse l μ y x hx)) (u μ (Sum.inl x)) =
            u' (Sum.inl y)) →
      (∀ μ k, u μ (Sum.inr k) = u' (Sum.inr k)) →
        ∀ᶠ t in 𝓝[>] (0 : ℝ), HasSum (fun i : LevelLabel hN K × ℕ =>
          Ψ i.1 (sewingTensor G γ l i.1 i.2 (u i.1)) *
            ((t ^ (conformalWeight i.1.weight + i.2) : ℝ) : ℂ)) 0) :
    ∀ μ, Ψ μ = 0 := by
  classical
  have := Fintype.ofFinite (LevelLabel hN K)
  set e : LevelLabel hN K × ℕ → ℝ := fun i => conformalWeight i.1.weight + i.2 with he
  have hfin : ∀ E, {i | e i < E}.Finite := fun E => by
    obtain ⟨B, hB⟩ := Finite.exists_le fun μ : LevelLabel hN K => ⌈E - conformalWeight μ.weight⌉₊
    refine (Set.finite_univ.prod (Set.finite_Iio B)).subset fun i hi => ⟨Set.mem_univ _, ?_⟩
    have h1 : (i.2 : ℝ) < E - conformalWeight i.1.weight := by
      simp only [he, Set.mem_ofPred_eq] at hi
      linarith
    exact_mod_cast h1.trans_le ((Nat.le_ceil _).trans (Nat.cast_le.2 (hB i.1)))
  by_contra hne
  push Not at hne
  obtain ⟨μ, hμ⟩ := hne
  obtain ⟨μ₀, hμ₀, hmin⟩ := Finset.exists_min_image
    ({ν | Ψ ν ≠ 0} : Finset (LevelLabel hN K)) (fun ν => conformalWeight ν.weight) ⟨μ, by simpa⟩
  set E := conformalWeight μ₀.weight
  set s : Finset (LevelLabel hN K) := {ν | Ψ ν ≠ 0 ∧ conformalWeight ν.weight = E} with hs
  refine (Finset.mem_filter.1 hμ₀).2 (eq_zero_of_sum_sewingTensor_zero G γ hγ c hp l Ψ hΨ s
    (fun u' u hu hk => ?_) μ₀ (by simpa [hs, E] using hμ₀))
  have hFfin : {i | e i = E}.Finite := (hfin (E + 1)).subset fun i (hi : e i = E) =>
    show e i < E + 1 by rw [hi]; exact lt_add_one E
  set F : Finset (LevelLabel hN K × ℕ) := hFfin.toFinset with hF
  have hmemF : ∀ i, i ∈ F ↔ conformalWeight i.1.weight + i.2 = E := fun i => hFfin.mem_toFinset
  have hsub : s.image (fun ν => (ν, 0)) ⊆ F := fun i hi => by
    obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.1 hi
    rw [hmemF, Nat.cast_zero, add_zero]
    exact (Finset.mem_filter.1 hν).2.2
  have hrest : ∀ i ∈ F, i ∉ s.image (fun ν => (ν, 0)) →
      Ψ i.1 (sewingTensor G γ l i.1 i.2 (u i.1)) = 0 := fun i hi hi' => by
    suffices h0 : Ψ i.1 = 0 by rw [h0, LinearMap.zero_apply]
    by_contra h0
    have h1 := (hmemF i).1 hi
    have h2 := hmin i.1 (by simpa using h0)
    have h3 : (i.2 : ℝ) = 0 :=
      le_antisymm (by linarith) (Nat.cast_nonneg _)
    refine hi' (Finset.mem_image.2 ⟨i.1, ?_, Prod.ext rfl (Nat.cast_eq_zero.1 h3).symm⟩)
    simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨h0, by linarith⟩
  have h0 := sum_coeff_eq_zero_of_hasSum
    (a := fun i : LevelLabel hN K × ℕ => Ψ i.1 (sewingTensor G γ l i.1 i.2 (u i.1)))
    hfin (h u' u hu hk) E F hmemF
  rw [← Finset.sum_subset hsub hrest, Finset.sum_image fun a _ b _ hab => congrArg Prod.fst hab]
    at h0
  exact h0

end FarTopology.ConformalBlocks
