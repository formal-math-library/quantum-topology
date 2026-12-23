/-
Local chain maps of augmentation zero are locally null-homotopic.
-/
import Canon.Lemmas.TopologicalTheories.Rho.Duality.LocalAcyclicity
import Canon.Lemmas.TopologicalFour.LTwoSignature.NerveCohomology

/-!
# Local chain maps into singular chains

A chain map from the complex of tuples of a fine nerve to the singular chains that sends every
tuple to a chain near it and has augmentation zero on every vertex is null-homotopic by a
homotopy that also stays near, in any bounded range of degrees.

## Main results

* `FarTopology.Rho.Duality.exists_local_homotopy`: the null-homotopy.
-/

open Finsupp SingularSubdivision TopologicalFour.LTwo

noncomputable section

namespace FarTopology.Rho.Duality

variable {X : Type} [MetricSpace X]

/-- `f` sends every tuple of degree at most `L` to a chain within `δ` of it. -/
def IsLocalFamily {ε : ℝ} (N : Nerve X ε) (δ : ℝ) (L s : ℕ)
    (f : ∀ l, (N.Tuple l →₀ ℤ) →ₗ[ℤ] SChain X (l + s)) : Prop :=
  ∀ l ≤ L, ∀ w : N.Tuple l, IsNear (N.tuplePos w) δ (f l (single w 1))

/-- The image of the boundary of a tuple under a local family is near the tuple. -/
theorem isNear_comp_tupleBdry {ε : ℝ} (N : Nerve X ε) {δ : ℝ} {l n : ℕ}
    {g : (N.Tuple l →₀ ℤ) →ₗ[ℤ] SChain X n}
    (hg : ∀ v : N.Tuple l, IsNear (N.tuplePos v) δ (g (single v 1))) (w : N.Tuple (l + 1)) :
    IsNear (N.tuplePos w) (ε + δ) (g (N.tupleBdry l (single w 1))) := by
  rw [linearMap_apply_eq_sum g]
  refine smallSupp_sum _ _ fun v hv => SmallSupp.zsmul ((hg v).mono ?_) _
  rw [dist_comm]
  exact add_le_add_left (N.dist_le_of_mem_tupleBdry hv) δ |>.trans_eq (by ring)

/-- **The carrier theorem.**  For every radius `η` and degree `L` there is a radius `δ` such that
a chain map from the tuples of a nerve of scale at most `δ` to singular chains, local for `δ` and
of augmentation zero, is null-homotopic up to degree `L` by a homotopy local for `η`. -/
theorem exists_local_homotopy [CompactSpace X] {d : ℕ}
    (hX : ∀ x : X, ∃ Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin d)), x ∈ Φ.source)
    (L : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ (ε : ℝ) (N : Nerve X ε) (f : ∀ l, (N.Tuple l →₀ ℤ) →ₗ[ℤ] SChain X l),
      0 < ε → ε ≤ δ → IsLocalFamily N δ L 0 f →
      (∀ l < L, ∀ w : N.Tuple (l + 1),
        sbdry X l (f (l + 1) (single w 1)) = f l (N.tupleBdry l (single w 1))) →
      (∀ w : N.Tuple 0, ((f 0 (single w 1)).sum fun _ a => a) = 0) →
      ∃ H : ∀ l, (N.Tuple l →₀ ℤ) →ₗ[ℤ] SChain X (l + 1),
        IsLocalFamily N η L 1 H ∧
        (∀ w : N.Tuple 0, sbdry X 0 (H 0 (single w 1)) = f 0 (single w 1)) ∧
        ∀ l < L, ∀ w : N.Tuple (l + 1),
          sbdry X (l + 1) (H (l + 1) (single w 1)) + H l (N.tupleBdry l (single w 1)) =
            f (l + 1) (single w 1) := by
  induction L generalizing η with
  | zero =>
    obtain ⟨δ, hδ, hb⟩ := exists_radius_bounds hX hη
    refine ⟨δ, hδ, fun ε N f _ _ hf _ haug => ?_⟩
    choose b hbn hbe using fun w : N.Tuple 0 =>
      hb _ 0 _ (hf 0 le_rfl w) (fun _ => haug w) fun m h => absurd h (Nat.succ_ne_zero m).symm
    refine ⟨fun l => match l with
      | 0 => linearCombination ℤ b
      | _ + 1 => 0, fun l hl w => ?_, fun w => ?_, fun l hl => absurd hl (Nat.not_lt_zero l)⟩
    · obtain rfl := Nat.le_zero.1 hl
      simpa using hbn w
    · simpa using hbe w
  | succ L ih =>
    obtain ⟨δ₁, hδ₁, hb⟩ := exists_radius_bounds hX hη
    obtain ⟨δ₂, hδ₂, hH⟩ := ih (lt_min hη (half_pos hδ₁))
    refine ⟨min δ₂ (δ₁ / 2), lt_min hδ₂ (half_pos hδ₁), fun ε N f hε hεδ hf hchain haug => ?_⟩
    have hεδ₁ : ε ≤ δ₁ / 2 := hεδ.trans (min_le_right _ _)
    obtain ⟨H, hHn, hH0, hHs⟩ := hH ε N f hε (hεδ.trans (min_le_left _ _))
      (fun l hl w => (hf l (hl.trans L.le_succ) w).mono (by simp))
      (fun l hl => hchain l (hl.trans L.lt_succ_self)) haug
    set g : N.Tuple (L + 1) → SChain X (L + 1) := fun w =>
      f (L + 1) (single w 1) - H L (N.tupleBdry L (single w 1)) with hg
    have hcyc : ∀ w, sbdry X L (g w) = 0 := fun w => by
      rw [hg, map_sub, hchain L L.lt_succ_self w]
      cases L with
      | zero =>
        have h : sbdry X 0 ∘ₗ H 0 = f 0 :=
          Finsupp.lhom_ext' fun v => LinearMap.ext_ring (by simpa using hH0 v)
        have h' := LinearMap.congr_fun h (N.tupleBdry 0 (single w 1))
        simp only [LinearMap.comp_apply] at h'
        rw [h', sub_self]
      | succ L =>
        have h : sbdry X (L + 1) ∘ₗ H (L + 1) + H L ∘ₗ N.tupleBdry L = f (L + 1) :=
          Finsupp.lhom_ext' fun v => LinearMap.ext_ring (by simpa using hHs L L.lt_succ_self v)
        rw [← h]
        simp [Nerve.tupleBdry_tupleBdry]
    have hgn : ∀ w, IsNear (N.tuplePos w) δ₁ (g w) := fun w => by
      refine SmallSupp.sub ((hf (L + 1) le_rfl w).mono ?_)
        ((isNear_comp_tupleBdry N (hHn L le_rfl) w).mono ?_)
      · simp only [dist_self, zero_add]
        exact (min_le_right _ _).trans (half_le_self hδ₁.le)
      · simp only [dist_self, zero_add]
        linarith [min_le_right η (δ₁ / 2)]
    choose b hbn hbe using fun w =>
      hb _ (L + 1) (g w) (hgn w) (fun h => absurd h (Nat.succ_ne_zero L))
        fun m h => by
          obtain rfl := Nat.succ.inj h
          exact hcyc w
    refine ⟨Function.update H (L + 1) (linearCombination ℤ b), fun l hl w => ?_, fun w => ?_,
      fun l hl w => ?_⟩
    · rcases hl.lt_or_eq with hl' | rfl
      · rw [Function.update_of_ne hl'.ne]
        exact (hHn l (Nat.lt_succ_iff.1 hl') w).mono (by simp)
      · rw [Function.update_self]
        simpa using hbn w
    · rw [Function.update_of_ne (Nat.succ_ne_zero L).symm]
      exact hH0 w
    · rw [Function.update_of_ne (show l ≠ L + 1 by omega)]
      rcases (Nat.lt_succ_iff.1 hl).lt_or_eq with hl' | rfl
      · rw [Function.update_of_ne (show l + 1 ≠ L + 1 by omega)]
        exact hHs l hl' w
      · rw [Function.update_self, linearCombination_single, one_smul, hbe w, hg]
        exact sub_add_cancel _ _

end FarTopology.Rho.Duality

end
