/-
The coarse convex core of a subgroup of an isometry group.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.DeepBetween
import Canon.Lemmas.Hyperbolic.VirtualProperties.WordHyperbolic.SvarcMilnor
import Mathlib.GroupTheory.Finiteness

/-!
# Core points of a subgroup

Let `G` act by isometries on a space with the four-point condition.  A core point of a subgroup
`A` is a point that is deep between the orbit points of a finitely generated subgroup of `A`.

If `A` is normalised by `H` and has an element with a quasi-axis, every point between two orbit
points of `H` is a core point of `A`.  Hence `H` is quasiconvex as soon as the core points of `A`
in the orbit of `G` lie in finitely many cosets of `H`.

## Main results

* `LowDimensionalTopology.IsCorePoint.of_product_le`: points between orbit points of `H` are core points.
* `LowDimensionalTopology.DeepBetween.conj`: conjugation moves deep points, the bound growing by `δ`.
* `LowDimensionalTopology.isQuasiconvex_of_finite_core`: the criterion of quasiconvexity.
-/

open Metric.FourPoint Set

namespace LowDimensionalTopology

variable {G X : Type*} [Group G] [PseudoMetricSpace X] {φ : G →* (X ≃ᵢ X)} {o : X} {δ : ℝ}

/-- The orbit of `o` under a subgroup. -/
def orbitPoints (φ : G →* (X ≃ᵢ X)) (o : X) (B : Subgroup G) : Set X :=
  (fun g => φ g o) '' B

/-- A core point of `A`: a point deep between the orbit points of a finitely generated subgroup
of `A`. -/
def IsCorePoint (φ : G →* (X ≃ᵢ X)) (o : X) (A : Subgroup G) (D : ℝ) (x : X) : Prop :=
  ∃ B ≤ A, B.FG ∧ DeepBetween (orbitPoints φ o B) D x

/-- An element `g` carries a deep point for `B` to a deep point for every subgroup containing
`g B g⁻¹`, the bound growing by `δ`. -/
theorem DeepBetween.conj
    (hδ : ∀ x y z w : X, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ)
    (hδ0 : 0 ≤ δ) {B B' : Subgroup G} {D : ℝ} {x : X} {g : G}
    (hg : ∀ b ∈ B, g * b * g⁻¹ ∈ B') (h : DeepBetween (orbitPoints φ o B) D x) :
    DeepBetween (orbitPoints φ o B') (D + δ) (φ g x) := by
  refine (h.map (φ g).isometry).shift hδ hδ0 (d := dist o (φ g⁻¹ o)) ?_
  rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
  refine ⟨_, ⟨g * b * g⁻¹, hg b hb, rfl⟩, le_of_eq ?_⟩
  simp only [map_mul, IsometryEquiv.mul_apply, IsometryEquiv.dist_eq]

/-- A point between two orbit points of `H` is a core point of a subgroup that `H` normalises
and that has an element `a` whose orbit has a quasi-axis. -/
theorem IsCorePoint.of_product_le
    (hδ : ∀ x y z w : X, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ)
    (hδ0 : 0 ≤ δ) {A H : Subgroup G} (hA : ∀ h ∈ H, ∀ a ∈ A, h * a * h⁻¹ ∈ A) {a : G} (ha : a ∈ A)
    {C : ℝ} (hC : 0 ≤ C) (hax : ∀ n : ℕ, product o (φ (a ^ n) o) (φ (a ^ n)⁻¹ o) ≤ C)
    (hfar : ∀ r : ℝ, ∃ n : ℕ, r ≤ dist o (φ (a ^ n) o)) {h k : G} (hh : h ∈ H) (hk : k ∈ H)
    {D : ℝ} {x : X} (hx : product x (φ h o) (φ k o) ≤ D) :
    IsCorePoint φ o A (D + C + 2 * δ) x := by
  classical
  have hpow : ∀ (g : G) (n : ℕ) (b : G), b = a ^ n ∨ b = (a ^ n)⁻¹ →
      g * b * g⁻¹ ∈ Subgroup.zpowers (g * a * g⁻¹) := by
    rintro g n b (rfl | rfl)
    · rw [← conj_pow]
      exact pow_mem (Subgroup.mem_zpowers _) n
    · rw [← conj_inv, ← conj_pow]
      exact inv_mem (pow_mem (Subgroup.mem_zpowers _) n)
  refine ⟨Subgroup.closure {h * a * h⁻¹, k * a * k⁻¹}, ?_,
    ⟨{h * a * h⁻¹, k * a * k⁻¹}, by rw [Finset.coe_insert, Finset.coe_singleton]⟩, ?_⟩
  · rw [Subgroup.closure_le, insert_subset_iff, singleton_subset_iff]
    exact ⟨hA h hh a ha, hA k hk a ha⟩
  set P : Set X := {y | ∃ n : ℕ, ∃ b, (b = a ^ n ∨ b = (a ^ n)⁻¹) ∧
    (y = φ (h * b) o ∨ y = φ (k * b) o)}
  have hP : DeepBetween P (D + C + δ) x := by
    intro N
    obtain ⟨n, hn⟩ := hfar ((N : ℝ) + dist x (φ h o) + dist x (φ k o))
    have hinv : dist o (φ (a ^ n)⁻¹ o) = dist o (φ (a ^ n) o) := by
      have e := Group.dist_orbit_eq φ o (a ^ n) 1
      rw [mul_one, map_one, IsometryEquiv.coe_one, id_eq, dist_comm] at e
      exact e.symm
    have hprod : ∀ g : G, product (φ g o) (φ (g * a ^ n) o) (φ (g * (a ^ n)⁻¹) o) ≤ C := by
      intro g
      simp only [product, map_mul, IsometryEquiv.mul_apply, IsometryEquiv.dist_eq]
      exact hax n
    have hfar' : ∀ b, b = a ^ n ∨ b = (a ^ n)⁻¹ → ∀ g, g = h ∨ g = k →
        (N : ℝ) ≤ dist x (φ (g * b) o) := by
      intro b hb g hg
      have h1 : dist (φ g o) (φ (g * b) o) = dist o (φ (a ^ n) o) := by
        rw [map_mul, IsometryEquiv.mul_apply, IsometryEquiv.dist_eq]
        rcases hb with rfl | rfl
        exacts [rfl, hinv]
      have h2 := dist_triangle (φ g o) x (φ (g * b) o)
      have h3 := dist_comm x (φ g o)
      have h4 : 0 ≤ dist x (φ h o) := dist_nonneg
      have h5 : 0 ≤ dist x (φ k o) := dist_nonneg
      rcases hg with rfl | rfl <;> linarith
    rcases product_le_of_four_ends hδ hδ0 hx (hprod h) (hprod k) hC with h1 | h1 | h1
    · exact ⟨_, ⟨n, _, Or.inl rfl, Or.inl rfl⟩, _, ⟨n, _, Or.inr rfl, Or.inl rfl⟩,
        hfar' _ (Or.inl rfl) h (Or.inl rfl), hfar' _ (Or.inr rfl) h (Or.inl rfl), h1⟩
    · exact ⟨_, ⟨n, _, Or.inl rfl, Or.inl rfl⟩, _, ⟨n, _, Or.inl rfl, Or.inr rfl⟩,
        hfar' _ (Or.inl rfl) h (Or.inl rfl), hfar' _ (Or.inl rfl) k (Or.inr rfl), h1⟩
    · exact ⟨_, ⟨n, _, Or.inl rfl, Or.inr rfl⟩, _, ⟨n, _, Or.inr rfl, Or.inr rfl⟩,
        hfar' _ (Or.inl rfl) k (Or.inr rfl), hfar' _ (Or.inr rfl) k (Or.inr rfl), h1⟩
  have hshift := hP.shift hδ hδ0
    (A' := orbitPoints φ o (Subgroup.closure {h * a * h⁻¹, k * a * k⁻¹}))
    (d := dist o (φ h⁻¹ o) + dist o (φ k⁻¹ o)) ?_
  · exact hshift.mono Subset.rfl (by linarith)
  rintro _ ⟨n, b, hb, rfl | rfl⟩
  · refine ⟨_, ⟨h * b * h⁻¹, Subgroup.zpowers_le.2 (Subgroup.subset_closure
      (mem_insert (h * a * h⁻¹) _))
      (hpow h n b hb), rfl⟩, ?_⟩
    simp only [map_mul, IsometryEquiv.mul_apply, IsometryEquiv.dist_eq]
    exact le_add_of_nonneg_right dist_nonneg
  · refine ⟨_, ⟨k * b * k⁻¹, Subgroup.zpowers_le.2
      (Subgroup.subset_closure (mem_insert_of_mem _ (mem_singleton (k * a * k⁻¹))))
      (hpow k n b hb), rfl⟩, ?_⟩
    simp only [map_mul, IsometryEquiv.mul_apply, IsometryEquiv.dist_eq]
    exact le_add_of_nonneg_left dist_nonneg

/-- If the core points in the orbit of a cobounded action lie in finitely many cosets of `H`, and
every point between two orbit points of `H` is a core point, then `H` is quasiconvex.  The point
of the coset `g H` is `g⁻¹ o`. -/
theorem isQuasiconvex_of_finite_core
    (hδ : ∀ x y z w : X, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ)
    (hδ0 : 0 ≤ δ)
    (hseg : ∀ a b : X, ∃ g : ℝ → X, g 0 = a ∧ g (dist a b) = b ∧
      ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist (g s) (g t) = |s - t|)
    {D₀ : ℝ} (hD₀ : ∀ x : X, ∃ g : G, dist x (φ g o) ≤ D₀)
    (hfin : ∀ r : ℝ, {g : G | dist o (φ g o) ≤ r}.Finite)
    {S : Set G} (hS : S.Finite) (hgen : Subgroup.closure S = ⊤) {H : Subgroup G} {P : X → Prop}
    (hP : ∀ h ∈ H, ∀ k ∈ H, ∀ g : G, product (φ g o) (φ h o) (φ k o) ≤ D₀ → P (φ g o))
    (hfinite : {q : G ⧸ H | ∃ g : G, (g : G ⧸ H) = q ∧ P (φ g⁻¹ o)}.Finite) :
    H.IsQuasiconvex S := by
  obtain ⟨R, hR⟩ := (hfinite.image fun q => dist (φ q.out⁻¹ o) o).bddAbove
  refine Subgroup.isQuasiconvex_of_orbit φ hδ hδ0 hseg hD₀ hfin hS hgen (K := D₀ + R)
    fun a ha b hb f hf0 hf1 hf t ht => ?_
  obtain ⟨g, hg⟩ := hD₀ (f t)
  have hprod : product (φ g o) (φ a o) (φ b o) ≤ D₀ := by
    set L := dist (φ a o) (φ b o) with hL
    have e1 : dist (φ a o) (f t) = t := by
      rw [← hf0, hf 0 ⟨le_rfl, dist_nonneg⟩ t ht, zero_sub, abs_neg, abs_of_nonneg ht.1]
    have e2 : dist (f t) (φ b o) = L - t := by
      conv_lhs => rw [← hf1]
      rw [hf t ht _ ⟨dist_nonneg, le_rfl⟩, abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]
    simp only [product]
    linarith [dist_triangle (φ g o) (f t) (φ a o), dist_triangle (φ g o) (f t) (φ b o),
      dist_comm (φ g o) (f t), dist_comm (f t) (φ a o)]
  set q : G ⧸ H := QuotientGroup.mk g⁻¹ with hq
  have hmem : q ∈ {q : G ⧸ H | ∃ g : G, (g : G ⧸ H) = q ∧ P (φ g⁻¹ o)} :=
    ⟨g⁻¹, rfl, by rw [inv_inv]; exact hP a ha b hb g hprod⟩
  obtain ⟨c, hc⟩ : ∃ c : H, q.out = g⁻¹ * c := QuotientGroup.mk_out_eq_mul H g⁻¹
  refine ⟨c, c.2, ?_⟩
  have h1 : dist (φ g o) (φ (c : G) o) = dist (φ q.out⁻¹ o) o := by
    have e1 := Group.dist_orbit_eq φ o g (c : G)
    have e2 := Group.dist_orbit_eq φ o q.out⁻¹ 1
    rw [inv_inv, mul_one, map_one, IsometryEquiv.coe_one, id_eq] at e2
    rw [e1, e2, hc]
  have h2 := hR ⟨q, hmem, rfl⟩
  simp only at h2
  linarith [dist_triangle (f t) (φ g o) (φ (c : G) o)]

end LowDimensionalTopology
