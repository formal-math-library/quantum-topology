/-
Cayley graphs of cobounded proper actions on hyperbolic spaces are coarsely simply connected.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.Cut
import Canon.Lemmas.LowDimensionalTopology.Lerf.FiniteRelators
import Mathlib.Data.Finset.Max

/-!
# Coarse simple connectivity from relators

If the relators of a symmetric finite generating set are generated normally by finitely many, a
mod 2 label of the edges of the Cayley graph that sums to zero on short closed walks is a
coboundary: the free group acts on the product of the group and `ZMod 2` by steps, and the
relators act trivially.

## Main results

* `LowDimensionalTopology.exists_isSimplyConnectedWithin`: from finitely many relators.
* `LowDimensionalTopology.exists_isSimplyConnectedWithin_of_orbit`: from a cobounded proper action.
-/

namespace LowDimensionalTopology

variable {K : Type*} [Group K]

/-- The sum along a concatenated walk. -/
theorem walkSum_append (f : K → K → ZMod 2) (l l' : List K) (g : K) :
    walkSum f (l ++ l') g = walkSum f l g + walkSum f l' (endPoint l g) := by
  induction l generalizing g with
  | nil => simp [walkSum, endPoint]
  | cons s l ih => simp [walkSum, endPoint, ih, add_assoc]

/-- **Coarse simple connectivity.** A symmetric finite generating set with finitely many relators
is simply connected within some length. -/
theorem exists_isSimplyConnectedWithin {S : Finset K} (hsymm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set K) = ⊤)
    {R : Set (FreeGroup S)} (hR : R.Finite)
    (hker : Subgroup.normalClosure R = (FreeGroup.lift ((↑) : S → K)).ker) :
    ∃ ρ, IsSimplyConnectedWithin S ρ := by
  classical
  let step : (K → K → ZMod 2) → FreeGroup S →* Equiv.Perm (K × ZMod 2) := fun f =>
    FreeGroup.lift fun s : S =>
      { toFun := fun p => (s * p.1, p.2 + f s p.1)
        invFun := fun p => ((s : K)⁻¹ * p.1, p.2 - f s ((s : K)⁻¹ * p.1))
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
  -- every word acts as a walk, when back and forth along an edge sums to zero
  have hwalk : ∀ w, ∃ l : List K, (∀ x ∈ l, x ∈ S) ∧ ∀ f : K → K → ZMod 2,
      (∀ s ∈ S, ∀ g, f s g + f s⁻¹ (s * g) = 0) →
      ∀ p, step f w p = (endPoint l p.1, p.2 + walkSum f l p.1) := by
    intro w
    induction w using FreeGroup.induction_on with
    | C1 => exact ⟨[], by simp, fun f _ p => by simp [step, endPoint, walkSum]⟩
    | of s =>
      exact ⟨[(s : K)], by simp, fun f _ p => by simp [step, endPoint, walkSum]⟩
    | inv_of s _ =>
      refine ⟨[(s : K)⁻¹], by simpa using hsymm s s.2, fun f hf p => ?_⟩
      have := hf _ (hsymm s s.2) p.1
      rw [inv_inv] at this
      rw [map_inv, Equiv.Perm.inv_def, FreeGroup.lift_apply_of]
      show ((s : K)⁻¹ * p.1, p.2 - f s ((s : K)⁻¹ * p.1)) = _
      simp only [endPoint, walkSum, add_zero, Prod.mk.injEq, true_and]
      rw [eq_neg_of_add_eq_zero_left this, sub_eq_add_neg]
    | mul a b iha ihb =>
      obtain ⟨la, hla, ha⟩ := iha
      obtain ⟨lb, hlb, hb⟩ := ihb
      refine ⟨lb ++ la, fun x hx => (List.mem_append.1 hx).elim (hlb x) (hla x), fun f hf p => ?_⟩
      rw [map_mul, Equiv.Perm.mul_apply, hb f hf, ha f hf, endPoint_append, walkSum_append,
        add_assoc]
  choose word hword hact using hwalk
  have hend : ∀ w, endPoint (word w) 1 = FreeGroup.lift ((↑) : S → K) w := fun w => by
    have h0 := congrArg Prod.fst (hact w (fun _ _ => 0) (fun _ _ _ => add_zero 0) (1, 0))
    simp only at h0
    rw [← h0]
    clear h0
    suffices ∀ p, (step (fun _ _ => 0) w p).1 = FreeGroup.lift ((↑) : S → K) w * p.1 by
      simpa using this (1, 0)
    induction w using FreeGroup.induction_on with
    | C1 => simp [step]
    | of s => simp [step]
    | inv_of s _ => intro p; simp [step, Equiv.Perm.inv_def]
    | mul a b iha ihb => intro p; rw [map_mul, map_mul, Equiv.Perm.mul_apply, iha, ihb, mul_assoc]
  refine ⟨max 2 (hR.toFinset.sup fun w => (word w).length), fun f hf => ?_⟩
  have hback : ∀ s ∈ S, ∀ g, f s g + f s⁻¹ (s * g) = 0 := fun s hs g => by
    simpa [walkSum] using hf [s, s⁻¹] (by simp [hs, hsymm s hs]) (le_max_left _ _)
      (by simp [endPoint]) g
  have hle : (FreeGroup.lift ((↑) : S → K)).ker ≤ (step f).ker := by
    rw [← hker]
    refine Subgroup.normalClosure_le_normal fun w hw => Equiv.ext fun p => ?_
    have h1 : endPoint (word w) 1 = 1 := by
      rw [hend]
      exact MonoidHom.mem_ker.1 (hker ▸ Subgroup.subset_normalClosure hw)
    rw [hact w f hback, hf _ (hword w)
      ((Finset.le_sup (f := fun w => (word w).length) (hR.mem_toFinset.2 hw)).trans
        (le_max_right _ _)) h1, add_zero, ← one_mul p.1, endPoint_mul_right, h1]
    simp
  have hsurj : Function.Surjective (FreeGroup.lift ((↑) : S → K)) := by
    rw [← MonoidHom.range_eq_top, FreeGroup.range_lift_eq_closure, Subtype.range_coe_subtype]
    exact hgen
  choose σ hσ using hsurj
  refine ⟨fun g => walkSum f (word (σ g)) 1, fun s hs g => ?_⟩
  have heq : step f (σ (s * g)) = step f (FreeGroup.of ⟨s, hs⟩ * σ g) := by
    rw [← inv_mul_eq_one, ← map_inv, ← map_mul]
    exact hle (by simp [MonoidHom.mem_ker, hσ])
  have := congrArg Prod.snd (Equiv.ext_iff.1 heq (1, 0))
  rw [map_mul, Equiv.Perm.mul_apply, hact (σ (s * g)) f hback, hact (σ g) f hback] at this
  simp only [hend, hσ] at this
  simpa [step] using this

/-- A group with a cobounded proper action on a geodesic space with the four-point condition is
coarsely simply connected for each symmetric finite generating set. -/
theorem exists_isSimplyConnectedWithin_of_orbit {X : Type*} [PseudoMetricSpace X]
    (φ : K →* (X ≃ᵢ X)) {o : X} {δ : ℝ}
    (hδ : ∀ x y z w : X, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ) (hδ0 : 0 ≤ δ)
    (hseg : ∀ a b : X, ∃ g : ℝ → X, g 0 = a ∧ g (dist a b) = b ∧
      ∀ s ∈ Set.Icc 0 (dist a b), ∀ t ∈ Set.Icc 0 (dist a b), dist (g s) (g t) = |s - t|)
    {D : ℝ} (hD : ∀ x : X, ∃ g : K, dist x (φ g o) ≤ D)
    (hfin : ∀ r : ℝ, {g : K | dist o (φ g o) ≤ r}.Finite)
    {S : Finset K} (hsymm : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set K) = ⊤) :
    ∃ ρ, IsSimplyConnectedWithin S ρ := by
  obtain ⟨R, hR, hker⟩ := exists_finite_relators_of_orbit φ hδ hδ0 hseg hD hfin
    ((↑) : S → K) (by rw [Subtype.range_coe_subtype]; exact hgen)
  exact exists_isSimplyConnectedWithin hsymm hgen hR hker

end LowDimensionalTopology
