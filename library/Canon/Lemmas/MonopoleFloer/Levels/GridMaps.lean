/-
Maps between complexes of clusters along ways in a convex set.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ClusterMaps
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# Maps of clusters along ways

Complexes of clusters belong to stops, which lie in a convex set like the vertices of a grid.  Maps
lead from stop to near stop.  If two steps in a row are determined by their ends, up to a homotopy
that does not raise the action, then so are all ways.  On clusters of one generator such maps are
equal.

## Main definitions

* `MonopoleFloer.AreFilteredHomotopic`: maps which agree up to such a homotopy.
* `MonopoleFloer.IsWay`: composites of steps.
* `MonopoleFloer.IsGrid`: steps between near stops that depend on their ends only.

## Main results

* `MonopoleFloer.AreFilteredHomotopic.apply_eq`: clusters of one generator.
* `MonopoleFloer.IsGrid.areFilteredHomotopic_of_isWay`: ways with the same ends.
-/

open Finsupp

noncomputable section

namespace MonopoleFloer

section Homotopies

variable {Λ G G' : Type*} {A : Λ → ℝ} {a : ℝ} {lab : G → Λ} {lab' : G' → Λ} {deg : G → ℤ}
  {deg' : G' → ℤ} {D : (G →₀ ℤ) →ₗ[ℤ] (G →₀ ℤ)} {D' : (G' →₀ ℤ) →ₗ[ℤ] (G' →₀ ℤ)}
  {F F' : (G →₀ ℤ) →ₗ[ℤ] (G' →₀ ℤ)}

/-- The maps `F` and `F'` agree up to a homotopy that does not raise the action, on the generators
of action at most `a`. -/
def AreFilteredHomotopic (A : Λ → ℝ) (a : ℝ) (lab : G → Λ) (lab' : G' → Λ)
    (D : (G →₀ ℤ) →ₗ[ℤ] (G →₀ ℤ)) (D' : (G' →₀ ℤ) →ₗ[ℤ] (G' →₀ ℤ))
    (F F' : (G →₀ ℤ) →ₗ[ℤ] (G' →₀ ℤ)) : Prop :=
  ∃ K : (G →₀ ℤ) →ₗ[ℤ] (G' →₀ ℤ), IsFilteredMap A a lab lab' K ∧
    ∀ g, A (lab g) ≤ a →
      F (single g 1) = F' (single g 1) + (D' (K (single g 1)) + K (D (single g 1)))

namespace AreFilteredHomotopic

/-- **On clusters of one generator** maps which agree up to a homotopy are equal. -/
theorem apply_eq (h : AreFilteredHomotopic A a lab lab' D D' F F')
    (hD : IsClusterMap A a lab deg lab deg (-1) D)
    (hD' : IsClusterMap A a lab' deg' lab' deg' (-1) D') {g : G} {g' : G'} (hg : A (lab g) ≤ a)
    (h1 : ∀ h, lab h = lab g → h = g) (h2 : ∀ h, lab' h = lab g ↔ h = g') :
    F (single g 1) g' = F' (single g 1) g' := by
  obtain ⟨K, hK, h⟩ := h
  have hl : lab' g' = lab g := (h2 g').2 rfl
  have h3 : D' (K (single g 1)) g' = 0 := apply_eq_zero_of_forall fun g₁ h3 => by
    by_contra h4
    have h5 := hK g hg g₁ h3
    obtain ⟨h6, h7⟩ | ⟨h6, -⟩ := hD' g₁ (h5.trans hg) g' h4
    · rw [(h2 g₁).1 (h6.symm.trans hl)] at h7
      omega
    · exact (h6.trans_le h5).ne (congrArg A hl)
  have h4 : K (D (single g 1)) g' = 0 := apply_eq_zero_of_forall fun g₁ h3 => by
    by_contra h4
    obtain ⟨h6, h7⟩ | ⟨h6, -⟩ := hD g hg g₁ h3
    · rw [h1 g₁ h6] at h7
      omega
    · exact ((hK g₁ (h6.le.trans hg) g' h4).trans_lt h6).ne (congrArg A hl)
  rw [h g hg, Finsupp.add_apply, Finsupp.add_apply, h3, h4, add_zero, add_zero]

variable {G'' : Type*} {lab'' : G'' → Λ} {D'' : (G'' →₀ ℤ) →ₗ[ℤ] (G'' →₀ ℤ)}
  {F'' : (G →₀ ℤ) →ₗ[ℤ] (G' →₀ ℤ)}

/-- Maps which agree with the same map. -/
theorem trans (h : AreFilteredHomotopic A a lab lab' D D' F F')
    (h' : AreFilteredHomotopic A a lab lab' D D' F' F'') :
    AreFilteredHomotopic A a lab lab' D D' F F'' := by
  obtain ⟨K, hK, h⟩ := h
  obtain ⟨K', hK', h'⟩ := h'
  refine ⟨K + K', fun g hg g' h0 => ?_, fun g hg => ?_⟩
  · by_contra h1
    have h2 : K (single g 1) g' = 0 := by_contra fun h2 => h1 (hK g hg g' h2)
    have h3 : K' (single g 1) g' = 0 := by_contra fun h3 => h1 (hK' g hg g' h3)
    exact h0 (by simp [h2, h3])
  · rw [h g hg, h' g hg, LinearMap.add_apply, LinearMap.add_apply, map_add]
    abel

/-- The other order. -/
theorem symm (h : AreFilteredHomotopic A a lab lab' D D' F F') :
    AreFilteredHomotopic A a lab lab' D D' F' F := by
  obtain ⟨K, hK, h⟩ := h
  refine ⟨-K, fun g hg g' h0 => hK g hg g' fun h1 => h0 (by simp [h1]), fun g hg => ?_⟩
  rw [h g hg, LinearMap.neg_apply, LinearMap.neg_apply, map_neg]
  abel

/-- Compositions with a map behind. -/
theorem comp_left (h : AreFilteredHomotopic A a lab lab' D D' F F')
    {P : (G' →₀ ℤ) →ₗ[ℤ] (G'' →₀ ℤ)} (hP : IsFilteredMap A a lab' lab'' P)
    (hPD : ∀ g, A (lab' g) ≤ a → D'' (P (single g 1)) = P (D' (single g 1))) :
    AreFilteredHomotopic A a lab lab'' D D'' (P ∘ₗ F) (P ∘ₗ F') := by
  obtain ⟨K, hK, h⟩ := h
  refine ⟨P ∘ₗ K, hK.comp hP, fun g hg => ?_⟩
  have h1 := hK.congr (X := D'' ∘ₗ P) (Y := P ∘ₗ D') hPD hg
  simp only [LinearMap.comp_apply] at h1 ⊢
  rw [h g hg, h1, map_add, map_add]

/-- Compositions with a map in front. -/
theorem comp_right (h : AreFilteredHomotopic A a lab lab' D D' F F')
    {P : (G'' →₀ ℤ) →ₗ[ℤ] (G →₀ ℤ)} (hP : IsFilteredMap A a lab'' lab P)
    (hPD : ∀ g, A (lab'' g) ≤ a → D (P (single g 1)) = P (D'' (single g 1))) :
    AreFilteredHomotopic A a lab'' lab' D'' D' (F ∘ₗ P) (F' ∘ₗ P) := by
  obtain ⟨K, hK, h⟩ := h
  refine ⟨K ∘ₗ P, hP.comp hK, fun g hg => ?_⟩
  have h1 := hP.congr (X := F) (Y := F' + (D' ∘ₗ K + K ∘ₗ D)) h hg
  simp only [LinearMap.comp_apply, LinearMap.add_apply] at h1 ⊢
  rw [h1, hPD g hg]

end AreFilteredHomotopic

end Homotopies

section Ways

variable {N Λ : Type*} {G : N → Type*} {A : Λ → ℝ} {a : ℝ} {lab : ∀ n, G n → Λ}
  {D : ∀ n, (G n →₀ ℤ) →ₗ[ℤ] (G n →₀ ℤ)} {n₀ n : N}

/-- The map `F` from the stop `n₀` to the stop `n` is a composite of steps. -/
inductive IsWay (S : ∀ n n', ((G n →₀ ℤ) →ₗ[ℤ] (G n' →₀ ℤ)) → Prop) (n₀ : N) :
    ∀ n, ((G n₀ →₀ ℤ) →ₗ[ℤ] (G n →₀ ℤ)) → Prop
  | refl : IsWay S n₀ n₀ .id
  | comp {n n' F F'} : IsWay S n₀ n F → S n n' F' → IsWay S n₀ n' (F' ∘ₗ F)

variable {V : Type*} [NormedAddCommGroup V] {pt : N → V} {δ : ℝ}
  {S : ∀ n n', ((G n →₀ ℤ) →ₗ[ℤ] (G n' →₀ ℤ)) → Prop}

/-- The steps `S` lead from stops to near stops.  Two steps in a row are determined by their ends,
up to a homotopy that does not raise the action, and steps from a stop to itself are trivial. -/
structure IsGrid (A : Λ → ℝ) (a : ℝ) (lab : ∀ n, G n → Λ) (D : ∀ n, (G n →₀ ℤ) →ₗ[ℤ] (G n →₀ ℤ))
    (pt : N → V) (δ : ℝ) (S : ∀ n n', ((G n →₀ ℤ) →ₗ[ℤ] (G n' →₀ ℤ)) → Prop) : Prop where
  isFilteredMap {n n' F} : S n n' F → IsFilteredMap A a (lab n) (lab n') F
  map_eq {n n' F} : S n n' F → ∀ g, A (lab n g) ≤ a → D n' (F (single g 1)) = F (D n (single g 1))
  exists_step {n n'} : dist (pt n) (pt n') ≤ 3 * δ → ∃ F, S n n' F
  areFilteredHomotopic_id {n F} : S n n F →
    AreFilteredHomotopic A a (lab n) (lab n) (D n) (D n) F .id
  areFilteredHomotopic {n m m' n' F F' H H'} : S n m F → S m n' F' → S n m' H → S m' n' H' →
    AreFilteredHomotopic A a (lab n) (lab n') (D n) (D n') (F' ∘ₗ F) (H' ∘ₗ H)

namespace IsGrid

/-- Two steps in a row and one step. -/
private theorem triangle (h : IsGrid A a lab D pt δ S) (hδ : 0 < δ) {n m n' : N} {F F' H}
    (h1 : S n m F) (h2 : S m n' F') (h3 : S n n' H) :
    AreFilteredHomotopic A a (lab n) (lab n') (D n) (D n') (F' ∘ₗ F) H := by
  obtain ⟨J, hJ⟩ := h.exists_step (n := n) (n' := n) ((dist_self _).trans_le (by positivity))
  exact (h.areFilteredHomotopic h1 h2 hJ h3).trans
    ((h.areFilteredHomotopic_id hJ).comp_left (h.isFilteredMap h3) (h.map_eq h3))

variable [NormedSpace ℝ V]

/-- The composite `F` of `k + 1` steps leads to the stop `n` near the segment from the first stop to
the point `x`.  Near `x` there are stops which are reached by `M + 1` steps. -/
private def IsRay (S : ∀ n n', ((G n →₀ ℤ) →ₗ[ℤ] (G n' →₀ ℤ)) → Prop) (pt : N → V) (δ : ℝ) (M : ℕ)
    (n₀ : N) (x : V) : ℕ → ∀ n, ((G n₀ →₀ ℤ) →ₗ[ℤ] (G n →₀ ℤ)) → Prop
  | 0, n, F => dist (pt n) (pt n₀) ≤ δ ∧ S n₀ n F
  | k + 1, n, F => dist (pt n) (AffineMap.lineMap (pt n₀) x ((k + 1 : ℕ) / M : ℝ)) ≤ δ ∧
      ∃ m F₁ F₂, IsRay S pt δ M n₀ x k m F₁ ∧ S m n F₂ ∧ F = F₂ ∘ₗ F₁

variable {x x' : V} {M k : ℕ} {F : (G n₀ →₀ ℤ) →ₗ[ℤ] (G n →₀ ℤ)}

private theorem IsRay.dist_le (h : IsRay S pt δ M n₀ x k n F) :
    dist (pt n) (AffineMap.lineMap (pt n₀) x (k / M : ℝ)) ≤ δ := by
  cases k with
  | zero => simpa using h.1
  | succ k => exact h.1

variable (h : IsGrid A a lab D pt δ S)
include h

private theorem isFilteredMap_of_isRay (hF : IsRay S pt δ M n₀ x k n F) :
    IsFilteredMap A a (lab n₀) (lab n) F ∧
      ∀ g, A (lab n₀ g) ≤ a → D n (F (single g 1)) = F (D n₀ (single g 1)) := by
  induction k generalizing n with
  | zero => exact ⟨h.isFilteredMap hF.2, h.map_eq hF.2⟩
  | succ k ih =>
    obtain ⟨-, m, F₁, F₂, h1, h2, rfl⟩ := hF
    refine ⟨(ih h1).1.comp (h.isFilteredMap h2), fun g hg => ?_⟩
    have h3 := (ih h1).1.congr (X := D n ∘ₗ F₂) (Y := F₂ ∘ₗ D m) (h.map_eq h2) hg
    exact h3.trans (congrArg F₂ ((ih h1).2 g hg))

variable (hδ : 0 < δ)
include hδ

/-- There are rays to all points of convex sets with enough stops. -/
private theorem exists_isRay {C : Set V} (hC : Convex ℝ C) (hd : ∀ x ∈ C, ∃ n, dist (pt n) x ≤ δ)
    (h0 : pt n₀ ∈ C) (hx : x ∈ C) (hM : dist (pt n₀) x ≤ M * δ) (hk : k ≤ M)
    (hn : dist (pt n) (AffineMap.lineMap (pt n₀) x (k / M : ℝ)) ≤ δ) :
    ∃ F, IsRay S pt δ M n₀ x k n F := by
  induction k generalizing n with
  | zero =>
    have h1 : dist (pt n) (pt n₀) ≤ δ := by simpa using hn
    obtain ⟨F, hF⟩ := h.exists_step (n := n₀) (n' := n) (by rw [dist_comm]; linarith)
    exact ⟨F, h1, hF⟩
  | succ k ih =>
    have hM0 : (0 : ℝ) < M := by exact_mod_cast (Nat.succ_pos k).trans_le hk
    have hk' : (k : ℝ) ≤ M := by exact_mod_cast (Nat.le_succ k).trans hk
    obtain ⟨m, hm⟩ := hd (AffineMap.lineMap (pt n₀) x (k / M : ℝ))
      (hC.lineMap_mem h0 hx ⟨by positivity, div_le_one_of_le₀ hk' hM0.le⟩)
    obtain ⟨F₁, h1⟩ := ih ((Nat.le_succ k).trans hk) hm
    have h2 : dist (AffineMap.lineMap (pt n₀) x (k / M : ℝ))
        (AffineMap.lineMap (pt n₀) x ((k + 1 : ℕ) / M : ℝ)) ≤ δ := by
      rw [dist_lineMap_lineMap, Real.dist_eq, Nat.cast_add, Nat.cast_one, ← sub_div,
        sub_add_cancel_left, abs_div, abs_neg, abs_one, abs_of_pos hM0, div_mul_eq_mul_div, one_mul,
        div_le_iff₀ hM0]
      linarith
    obtain ⟨F₂, h3⟩ := h.exists_step (n := m) (n' := n) (by
      have h4 := dist_triangle4_right (pt m) (pt n) (AffineMap.lineMap (pt n₀) x (k / M : ℝ))
        (AffineMap.lineMap (pt n₀) x ((k + 1 : ℕ) / M : ℝ))
      linarith)
    exact ⟨_, hn, m, F₁, F₂, h1, h3, rfl⟩

/-- Rays to neighbouring points. -/
private theorem areFilteredHomotopic_of_isRay {n' F' P} (hx : dist x x' ≤ δ) (hk : k ≤ M)
    (hF : IsRay S pt δ M n₀ x k n F) (hF' : IsRay S pt δ M n₀ x' k n' F') (hP : S n n' P) :
    AreFilteredHomotopic A a (lab n₀) (lab n') (D n₀) (D n') (P ∘ₗ F) F' := by
  induction k generalizing n n' with
  | zero => exact h.triangle hδ hF.2 hP hF'.2
  | succ k ih =>
    obtain ⟨-, m, F₁, F₂, h1, h2, rfl⟩ := hF
    obtain ⟨-, m', F₁', F₂', h1', h2', rfl⟩ := hF'
    have hk' := (Nat.le_succ k).trans hk
    have h3 : dist (AffineMap.lineMap (pt n₀) x (k / M : ℝ))
        (AffineMap.lineMap (pt n₀) x' (k / M : ℝ)) ≤ δ := by
      have h4 : |(k : ℝ) / M| ≤ 1 := by
        rw [abs_of_nonneg (by positivity)]
        exact div_le_one_of_le₀ (by exact_mod_cast hk') M.cast_nonneg
      rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module', dist_add_right,
        dist_smul₀, dist_sub_right, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left dist_nonneg h4).trans hx
    obtain ⟨Q, hQ⟩ := h.exists_step (n := m) (n' := m') (by
      have h4 := dist_triangle4_right (pt m) (pt m') (AffineMap.lineMap (pt n₀) x (k / M : ℝ))
        (AffineMap.lineMap (pt n₀) x' (k / M : ℝ))
      linarith [h1.dist_le, h1'.dist_le])
    have h5 := h.isFilteredMap_of_isRay h1
    exact ((h.areFilteredHomotopic h2 hP hQ h2').comp_right h5.1 h5.2).trans
      ((ih hk' h1 h1' hQ).comp_left (h.isFilteredMap h2') (h.map_eq h2'))

/-- Rays near the first stop. -/
private theorem areFilteredHomotopic_of_isRay_self (hF : IsRay S pt δ M n₀ (pt n₀) k n F) {P}
    (hP : S n₀ n P) : AreFilteredHomotopic A a (lab n₀) (lab n) (D n₀) (D n) F P := by
  induction k generalizing n with
  | zero =>
    obtain ⟨J, hJ⟩ := h.exists_step (n := n₀) (n' := n₀) ((dist_self _).trans_le (by positivity))
    exact (h.triangle hδ hJ hF.2 hF.2).symm.trans (h.triangle hδ hJ hF.2 hP)
  | succ k ih =>
    obtain ⟨-, m, F₁, F₂, h1, h2, rfl⟩ := hF
    have h3 := h1.dist_le
    rw [AffineMap.lineMap_same_apply] at h3
    obtain ⟨Q, hQ⟩ := h.exists_step (n := n₀) (n' := m) (by rw [dist_comm]; linarith)
    exact ((ih h1 hQ).comp_left (h.isFilteredMap h2) (h.map_eq h2)).trans (h.triangle hδ hQ h2 hP)

/-- **Ways with the same ends** have the same map, up to a homotopy that does not raise the action,
if there are stops near all points of a convex set. -/
theorem areFilteredHomotopic_of_isWay {C : Set V} (hC : Convex ℝ C) (hb : Bornology.IsBounded C)
    (hpt : ∀ n, pt n ∈ C) (hd : ∀ x ∈ C, ∃ n, dist (pt n) x ≤ δ) {F'}
    (hF : IsWay (fun n n' F => dist (pt n) (pt n') ≤ δ ∧ S n n' F) n₀ n F)
    (hF' : IsWay (fun n n' F => dist (pt n) (pt n') ≤ δ ∧ S n n' F) n₀ n F') :
    AreFilteredHomotopic A a (lab n₀) (lab n) (D n₀) (D n) F F' := by
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℕ, 0 < M ∧ ∀ x ∈ C, dist (pt n₀) x ≤ M * δ := by
    obtain ⟨r, hr⟩ := hb.subset_closedBall (pt n₀)
    obtain ⟨M, hM⟩ := exists_nat_ge (r / δ)
    refine ⟨M + 1, M.succ_pos, fun x hx => ?_⟩
    rw [dist_comm]
    refine (Metric.mem_closedBall.1 (hr hx)).trans (((div_le_iff₀ hδ).1 hM).trans ?_)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast M.le_succ) hδ.le
  have h1 (n : N) : dist (pt n) (AffineMap.lineMap (pt n₀) (pt n) (M / M : ℝ)) ≤ δ := by
    rw [div_self (by positivity), AffineMap.lineMap_apply_one, dist_self]
    exact hδ.le
  have h2 {n F} (hF : IsWay (fun n n' F => dist (pt n) (pt n') ≤ δ ∧ S n n' F) n₀ n F) {R}
      (hR : IsRay S pt δ M n₀ (pt n) M n R) :
      AreFilteredHomotopic A a (lab n₀) (lab n) (D n₀) (D n) F R := by
    induction hF with
    | refl =>
      obtain ⟨J, hJ⟩ := h.exists_step (n := n₀) (n' := n₀) ((dist_self _).trans_le (by positivity))
      exact ((h.areFilteredHomotopic_of_isRay_self hδ hR hJ).trans
        (h.areFilteredHomotopic_id hJ)).symm
    | @comp m n F F' _ hF' ih =>
      obtain ⟨Q, hQ⟩ := h.exists_isRay hδ hC hd (hpt n₀) (hpt m) (hM _ (hpt m)) le_rfl (h1 m)
      exact ((ih hQ).comp_left (h.isFilteredMap hF'.2) (h.map_eq hF'.2)).trans
        (h.areFilteredHomotopic_of_isRay hδ hF'.1 le_rfl hQ hR hF'.2)
  obtain ⟨R, hR⟩ := h.exists_isRay hδ hC hd (hpt n₀) (hpt n) (hM _ (hpt n)) le_rfl (h1 n)
  exact (h2 hF hR).trans (h2 hF' hR).symm

end IsGrid

end Ways

end MonopoleFloer
