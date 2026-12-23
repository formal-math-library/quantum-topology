/-
Bounded cuts of the core from convex sets near hulls with small frontiers.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.HullProduct

/-!
# Cuts of the core from hulls

For every `n` let `P n` be a set of hyperbolic 3-space that is invariant under the shifted
subgroup of index `n`, convex under betweenness, and within `η` of the hull of the orbit of the
first `n + 1` powers of `t`. If the shifted subgroups are quasiconvex and linearly many cosets
come near each frontier, every finite part of the core lies in a cut with boundedly many exits.

## Main results

* `LowDimensionalTopology.finite_nearCosets_of_hull`
* `LowDimensionalTopology.exists_core_cuts_of_hulls`
-/

open Metric Metric.FourPoint Set Hyperbolic Hyperbolic.UpperHalfSpace

namespace LowDimensionalTopology

variable {G Q : Type*} [Group G] [Group Q] {φ : G →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
  {o : UpperHalfSpace}

/-- Only finitely many cosets of a quasiconvex subgroup are near a nonempty set close to the hull
of its orbit of finitely many points. -/
theorem finite_nearCosets_of_hull
    {D₀ : ℝ} (hD₀ : ∀ x : UpperHalfSpace, ∃ g : G, dist x (φ g o) ≤ D₀)
    (hfin : ∀ r : ℝ, {g : G | dist o (φ g o) ≤ r}.Finite) {S : Set G} (hS : S.Finite)
    (hgen : Subgroup.closure S = ⊤) {A : Subgroup G} (hA : A.IsQuasiconvex S) {t : G} {n : ℕ}
    {P : Set UpperHalfSpace} (hne : P.Nonempty) {η : ℝ}
    (hhull : ∀ x ∈ P, ∃ y, dist x y ≤ η ∧ klein y ∈ closure (convexHull ℝ (klein ''
      ((fun g => φ g o) '' {g | ∃ b ∈ A, ∃ i ≤ n, g = b * t ^ i})))) (r : ℝ) :
    (nearCosets φ o A P r).Finite := by
  have hseg : ∀ p q : UpperHalfSpace, ∃ f : ℝ → UpperHalfSpace, f 0 = p ∧ f (dist p q) = q ∧
      ∀ s ∈ Icc 0 (dist p q), ∀ u ∈ Icc 0 (dist p q), dist (f s) (f u) = |s - u| := fun p q =>
    let ⟨f, h0, h1, h⟩ := exists_segment p q
    ⟨f, h0, h1, fun s _ u _ => h s u⟩
  obtain ⟨R, hR⟩ := exists_segment_near_orbit (o := o) dist_add_dist_le_max (by norm_num) hseg
    hD₀ hfin hS hgen hA
  obtain ⟨d, hd⟩ := ((finite_Iic n).image fun i => dist (φ (t ^ i) o) o).bddAbove
  refine finite_nearCosets hfin hne (R := 14 + η + 2 * d + 6 + R) (fun x hx => ?_) _
  obtain ⟨y, hxy, hy⟩ := hhull x hx
  obtain ⟨_, ⟨_, ⟨b, hb, i, hi, rfl⟩, rfl⟩, _, ⟨_, ⟨c, hc, j, hj, rfl⟩, rfl⟩, h⟩ :=
    exists_product_le_of_mem_closure_convexHull hy
  simp only [map_mul, IsometryEquiv.mul_apply] at h
  exact exists_near_orbit_of_product_le dist_add_dist_le_max hseg hR hb hc
    (hd ⟨i, hi, rfl⟩) (hd ⟨j, hj, rfl⟩)
    ((product_le_product_add_dist x y _ _).trans (by linarith))

/-- **Cuts of the core from hulls.**  Sets near the hulls of the shifted subgroups with linearly
many cosets near the frontiers give cuts with boundedly many exits. -/
theorem exists_core_cuts_of_hulls
    {D₀ : ℝ} (hD₀ : ∀ x : UpperHalfSpace, ∃ g : G, dist x (φ g o) ≤ D₀)
    (hfin : ∀ r : ℝ, {g : G | dist o (φ g o) ≤ r}.Finite) (S : Finset G)
    (hgen : Subgroup.closure (S : Set G) = ⊤) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ s ∈ S, dist o (φ s o) ≤ L) (χ : G →* Q) {H : Subgroup G} {t : G} {B : Finset G}
    (hB : (B : Set G) ⊆ H ⊓ χ.ker) (hH : H = Subgroup.closure (insert t (B : Set G)))
    (hinj : Function.Injective fun j : ℤ => χ t ^ j)
    (hqc : ∀ n, (shifted (B : Set G) t n).IsQuasiconvex (S : Set G))
    {a : G} (ha : a ∈ H ⊓ χ.ker) {C : ℝ} (hC : 0 ≤ C)
    (hax : ∀ n : ℕ, product o (φ (a ^ n) o) (φ (a ^ n)⁻¹ o) ≤ C)
    (hfar : ∀ r : ℝ, ∃ n : ℕ, r ≤ dist o (φ (a ^ n) o)) {D : ℝ} (hD : 0 ≤ D) {η : ℝ}
    (P : ℕ → Set UpperHalfSpace) (horb : ∀ n, orbitPoints φ o (shifted (B : Set G) t n) ⊆ P n)
    (hinv : ∀ n, ∀ g ∈ shifted (B : Set G) t n, φ g '' P n = P n)
    (hconv : ∀ n, ∀ p ∈ P n, ∀ q ∈ P n, ∀ u, dist p u + dist u q = dist p q → u ∈ P n)
    (hhull : ∀ n, ∀ x ∈ P n, ∃ y, dist x y ≤ η ∧ klein y ∈ closure (convexHull ℝ (klein ''
      ((fun g => φ g o) '' {g | ∃ b ∈ shifted (B : Set G) t n, ∃ i ≤ n, g = b * t ^ i}))))
    {κ : ℕ} (hcount : ∀ n, ∀ T : Finset G,
      Set.InjOn (fun g : G => (g : G ⧸ shifted (B : Set G) t n)) T →
      (∀ g ∈ T, infDist (φ g⁻¹ o) (frontier (P n)) ≤ D + 12 + L) → T.card ≤ κ * (n + 1))
    (F : Finset G) (hF : ∀ g ∈ F, IsCorePoint φ o (H ⊓ χ.ker) D (φ g⁻¹ o)) :
    ∃ Ω : Set (G ⧸ H), Ω.Finite ∧ (∀ g ∈ F, (g : G ⧸ H) ∈ Ω) ∧
      Ω ⊆ coreCosets φ o H (H ⊓ χ.ker) (14 + η + (D + 12) + 1 + C + 12) ∧
      (exits S Ω).ncard ≤ 4 * (S.card * κ) := by
  classical
  have hseg : ∀ p q : UpperHalfSpace, ∃ f : ℝ → UpperHalfSpace, f 0 = p ∧ f (dist p q) = q ∧
      ∀ s ∈ Icc 0 (dist p q), ∀ u ∈ Icc 0 (dist p q), dist (f s) (f u) = |s - u| := fun p q =>
    let ⟨f, h0, h1, h⟩ := exists_segment p q
    ⟨f, h0, h1, fun s _ u _ => h s u⟩
  have hle : ∀ n, shifted (B : Set G) t n ≤ H := fun n =>
    (shifted_le χ hB (hH ▸ Subgroup.subset_closure (mem_insert _ _)) n).trans inf_le_left
  have hne : ∀ n, (P n).Nonempty := fun n => ⟨φ 1 o, horb n ⟨1, one_mem _, rfl⟩⟩
  have hbetween : ∀ n, ∀ x ∈ P n, ∃ g ∈ H, ∃ k ∈ H, product x (φ g o) (φ k o) ≤ 14 + η := by
    intro n x hx
    obtain ⟨y, hxy, hy⟩ := hhull n x hx
    have ht : t ∈ H := hH ▸ Subgroup.subset_closure (mem_insert _ _)
    obtain ⟨_, ⟨_, ⟨b, hb, i, -, rfl⟩, rfl⟩, _, ⟨_, ⟨c, hc, j, -, rfl⟩, rfl⟩, h⟩ :=
      exists_product_le_of_mem_closure_convexHull hy
    exact ⟨b * t ^ i, mul_mem (hle n hb) (pow_mem ht i), c * t ^ j,
      mul_mem (hle n hc) (pow_mem ht j),
      (product_le_product_add_dist x y _ _).trans (by linarith)⟩
  have hfinite : ∀ n, (nearCosets φ o (shifted (B : Set G) t n) (P n) (D + 12)).Finite := fun n =>
    finite_nearCosets_of_hull hD₀ hfin S.finite_toSet hgen (hqc n) (hne n) (hhull n) _
  refine exists_core_cuts dist_add_dist_le_max (by norm_num) χ hB hH hinj S (D := D)
    (κ := S.card * κ) (fun n => (hfinite n).toFinset) (fun n => ?_) (fun n => ?_)
    (fun n g hg => ?_) F hF
  · rw [Set.Finite.coe_toFinset]
    refine (deepCosets_subset_nearCosets dist_add_dist_le_max hseg (horb n) (hconv n)).trans
      (le_of_eq ?_)
    congr 1
    ring
  · rw [Set.Finite.coe_toFinset, mul_assoc]
    exact ncard_exits_nearCosets_le hseg (hinv n) (hne n) (by linarith) (hfinite n) S hL0 hL
      (hcount n)
  · rw [Set.Finite.mem_toFinset] at hg
    have h := mem_coreCosets_of_mem_nearCosets (A₀ := H ⊓ χ.ker) dist_add_dist_le_max
      (by norm_num) (hinv n) (hne n) (hbetween n)
      (fun k hk b hb => ⟨H.mul_mem (H.mul_mem hk hb.1) (H.inv_mem hk),
        χ.normal_ker.conj_mem b hb.2 k⟩)
      ha hC hax hfar hg
    norm_num at h
    exact h

end LowDimensionalTopology
