/-
The cosets near a convex invariant set and their exits.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.CoreCuts
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Cosets near an invariant set

For a subgroup `A` and an `A`-invariant set `P`, the cosets whose point is within `r` of `P` are
finitely many when `P` stays near the orbit of `A`, contain the deep cosets when `P` is convex
under betweenness, and their exits are at most the number of steps times the number of cosets
near the frontier of `P`.

## Main results

* `LowDimensionalTopology.deepCosets_subset_nearCosets`, `LowDimensionalTopology.finite_nearCosets`
* `LowDimensionalTopology.ncard_exits_nearCosets_le`
* `LowDimensionalTopology.mem_coreCosets_of_mem_nearCosets`
-/

open Metric Metric.FourPoint Set

namespace LowDimensionalTopology

variable {G X : Type*} [Group G] [PseudoMetricSpace X] {φ : G →* (X ≃ᵢ X)} {o : X} {δ : ℝ}

/-- The cosets of `A` whose point is within `r` of `P`. -/
def nearCosets (φ : G →* (X ≃ᵢ X)) (o : X) (A : Subgroup G) (P : Set X) (r : ℝ) : Set (G ⧸ A) :=
  {q | ∃ g : G, (g : G ⧸ A) = q ∧ infDist (φ g⁻¹ o) P ≤ r}

/-- The distance to an invariant set does not depend on the representative of the coset. -/
theorem mk_mem_nearCosets_iff {A : Subgroup G} {P : Set X} (hP : ∀ a ∈ A, φ a '' P = P) {r : ℝ}
    {g : G} : (g : G ⧸ A) ∈ nearCosets φ o A P r ↔ infDist (φ g⁻¹ o) P ≤ r := by
  refine ⟨fun ⟨g', h, hd⟩ => ?_, fun h => ⟨g, rfl, h⟩⟩
  have ha : g⁻¹ * g' ∈ A := QuotientGroup.eq.1 h.symm
  have e : φ g⁻¹ o = φ (g⁻¹ * g') (φ g'⁻¹ o) := by
    rw [← IsometryEquiv.mul_apply, ← map_mul, mul_inv_cancel_right]
  conv_lhs => rw [e, ← hP _ ha]
  rwa [infDist_image (φ _).isometry]

/-- Moving the base point of a Gromov product by `d` changes it by at most `d`. -/
theorem product_le_product_add_dist (x y a b : X) :
    product x a b ≤ product y a b + dist x y := by
  simp only [product]
  linarith [dist_triangle x y a, dist_triangle x y b]

/-- A set that is convex under betweenness and contains the orbit is near every deep coset. -/
theorem deepCosets_subset_nearCosets
    (hδ : ∀ x y z w : X, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ)
    (hseg : ∀ a b : X, ∃ g : ℝ → X, g 0 = a ∧ g (dist a b) = b ∧
      ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist (g s) (g t) = |s - t|)
    {A : Subgroup G} {P : Set X} (horb : orbitPoints φ o A ⊆ P)
    (hconv : ∀ a ∈ P, ∀ b ∈ P, ∀ u, dist a u + dist u b = dist a b → u ∈ P) {D : ℝ} :
    deepCosets φ o A D ⊆ nearCosets φ o A P (D + δ) := by
  rintro _ ⟨g, rfl, hdeep⟩
  obtain ⟨a, ha, b, hb, -, -, hp⟩ := hdeep 0
  obtain ⟨f, hf0, hf1, hf⟩ := hseg a b
  obtain ⟨t, ht, htd⟩ := exists_dist_le_product hδ (φ g⁻¹ o) a b hf0 hf1 hf
  refine ⟨g, rfl, (infDist_le_dist_of_mem ?_).trans (htd.trans (by linarith))⟩
  refine hconv a (horb ha) b (horb hb) _ ?_
  have e1 := hf 0 ⟨le_rfl, dist_nonneg⟩ t ht
  have e2 := hf t ht _ ⟨dist_nonneg, le_rfl⟩
  rw [hf0, zero_sub, abs_neg, abs_of_nonneg ht.1] at e1
  rw [hf1, abs_sub_comm, abs_of_nonneg (by linarith [ht.2])] at e2
  rw [e1, e2]
  ring

/-- Only finitely many cosets are near a nonempty set that stays near the orbit. -/
theorem finite_nearCosets (hfin : ∀ r : ℝ, {g : G | dist o (φ g o) ≤ r}.Finite)
    {A : Subgroup G} {P : Set X} (hne : P.Nonempty) {R : ℝ}
    (hR : ∀ x ∈ P, ∃ a ∈ A, dist x (φ a o) ≤ R) (r : ℝ) :
    (nearCosets φ o A P r).Finite := by
  refine ((hfin (r + 1 + R)).image fun g : G => (g : G ⧸ A)).subset ?_
  rintro _ ⟨g, rfl, hd⟩
  obtain ⟨x, hx, hxd⟩ := (infDist_lt_iff hne).1 (show infDist (φ g⁻¹ o) P < r + 1 by linarith)
  obtain ⟨a, ha, hax⟩ := hR x hx
  refine ⟨g * a, ?_, QuotientGroup.eq.2 (by simpa using inv_mem ha)⟩
  have h1 := Group.dist_orbit_eq φ o g⁻¹ a
  rw [inv_inv] at h1
  rw [Set.mem_ofPred_eq, ← h1]
  linarith [dist_triangle (φ g⁻¹ o) x (φ a o)]

/-- A segment from a point of a set to a point outside it gives a point of the frontier near
either end. -/
theorem infDist_frontier_le_dist
    (hseg : ∀ a b : X, ∃ g : ℝ → X, g 0 = a ∧ g (dist a b) = b ∧
      ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist (g s) (g t) = |s - t|)
    {P : Set X} {x y : X} (h : x ∈ P ∧ y ∉ P ∨ x ∉ P ∧ y ∈ P) :
    infDist x (frontier P) ≤ dist x y := by
  obtain ⟨f, hf0, hf1, hf⟩ := hseg x y
  have hcont : ContinuousOn f (Icc 0 (dist x y)) :=
    Metric.continuousOn_iff.2 fun b hb ε hε => ⟨ε, hε, fun a ha hab => by
      rw [hf a ha b hb]; exact hab⟩
  have hconn := (isPreconnected_Icc (a := (0 : ℝ)) (b := dist x y)).image f hcont
  have hx : x ∈ f '' Icc 0 (dist x y) := ⟨0, ⟨le_rfl, dist_nonneg⟩, hf0⟩
  have hy : y ∈ f '' Icc 0 (dist x y) := ⟨_, ⟨dist_nonneg, le_rfl⟩, hf1⟩
  obtain ⟨z, ⟨s, hs, rfl⟩, hz⟩ : ((f '' Icc 0 (dist x y)) ∩ frontier P).Nonempty := by
    by_contra hno
    rw [not_nonempty_iff_eq_empty] at hno
    have hout : ∀ p ∈ f '' Icc 0 (dist x y), p ∉ frontier P := fun p hp hpf =>
      notMem_empty p (hno ▸ ⟨hp, hpf⟩)
    have hin : ∀ p ∈ f '' Icc 0 (dist x y), p ∈ P → p ∈ interior P := fun p hp h1 =>
      by_contra fun h2 => hout p hp ⟨subset_closure h1, h2⟩
    have hex : ∀ p ∈ f '' Icc 0 (dist x y), p ∉ P → p ∈ interior Pᶜ := fun p hp h1 => by
      rw [interior_compl]
      exact fun h2 => hout p hp ⟨h2, fun h3 => h1 (interior_subset h3)⟩
    have hcover : f '' Icc 0 (dist x y) ⊆ interior P ∪ interior Pᶜ := fun p hp => by
      by_cases h1 : p ∈ P
      exacts [Or.inl (hin p hp h1), Or.inr (hex p hp h1)]
    have key : ∀ p ∈ f '' Icc 0 (dist x y), ∀ q ∈ f '' Icc 0 (dist x y), p ∈ P → q ∉ P → False := by
      intro p hp q hq h1 h2
      obtain ⟨w, -, hw1, hw2⟩ := hconn _ _ isOpen_interior isOpen_interior hcover
        ⟨p, hp, hin p hp h1⟩ ⟨q, hq, hex q hq h2⟩
      exact interior_subset hw2 (interior_subset hw1)
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact key x hx y hy h1 h2
    · exact key y hy x hx h2 h1
  refine (infDist_le_dist_of_mem hz).trans ?_
  have e := hf 0 ⟨le_rfl, dist_nonneg⟩ s hs
  rw [hf0, zero_sub, abs_neg, abs_of_nonneg hs.1] at e
  rw [e]
  exact hs.2

/-- The exits of the cosets near an invariant set are at most the number of steps times the
number of cosets near its frontier. -/
theorem ncard_exits_nearCosets_le
    (hseg : ∀ a b : X, ∃ g : ℝ → X, g 0 = a ∧ g (dist a b) = b ∧
      ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist (g s) (g t) = |s - t|)
    {A : Subgroup G} {P : Set X} (hP : ∀ a ∈ A, φ a '' P = P) (hne : P.Nonempty) {r : ℝ}
    (hr : 0 ≤ r) (hfinite : (nearCosets φ o A P r).Finite) (S : Finset G) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ s ∈ S, dist o (φ s o) ≤ L) {N : ℕ}
    (hN : ∀ T : Finset G, Set.InjOn (fun g : G => (g : G ⧸ A)) T →
      (∀ g ∈ T, infDist (φ g⁻¹ o) (frontier P) ≤ r + L) → T.card ≤ N) :
    (exits S (nearCosets φ o A P r)).ncard ≤ S.card * N := by
  classical
  set E := (finite_exits S hfinite).toFinset with hE
  set Q := E.image Prod.snd
  have hfront : ∀ q ∈ Q, infDist (φ q.out⁻¹ o) (frontier P) ≤ r + L := by
    intro q hq
    obtain ⟨⟨s, q'⟩, he, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨hs, hin, hout⟩ := (Set.Finite.mem_toFinset _).1 he
    simp only at hs hin hout ⊢
    set g := q'.out
    set x := φ g⁻¹ o with hx
    rw [← q'.out_eq', mk_mem_nearCosets_iff hP] at hin
    rw [← q'.out_eq', MulAction.Quotient.smul_mk, smul_eq_mul,
      mk_mem_nearCosets_iff hP] at hout
    by_cases hxP : x ∈ P
    · set y := φ (s * g)⁻¹ o
      have hy : y ∉ P := fun h => hout (by rw [infDist_zero_of_mem h]; exact hr)
      refine (infDist_frontier_le_dist hseg (Or.inl ⟨hxP, hy⟩)).trans ?_
      have e := Group.dist_orbit_eq φ o (s * g)⁻¹ g⁻¹
      rw [inv_inv, mul_inv_cancel_right, dist_comm] at e
      rw [e]
      linarith [hL s hs]
    · refine le_trans ((le_infDist hne).2 fun p hp => ?_) (hin.trans (le_add_of_nonneg_right hL0))
      exact infDist_frontier_le_dist hseg (Or.inr ⟨hxP, hp⟩)
  have hQ : Q.card ≤ N := by
    rw [← Finset.card_image_of_injective Q (f := Quotient.out) Quotient.out_injective]
    refine hN _ ?_ ?_
    · intro a ha b hb hab
      obtain ⟨qa, -, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨qb, -, rfl⟩ := Finset.mem_image.1 hb
      simp only [QuotientGroup.out_eq'] at hab
      rw [hab]
    · intro g hg
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hg
      exact hfront q hq
  have hsub : E ⊆ S ×ˢ Q := fun e he => Finset.mem_product.2
    ⟨((Set.Finite.mem_toFinset _).1 he).1, Finset.mem_image_of_mem _ he⟩
  calc (exits S (nearCosets φ o A P r)).ncard = E.card := Set.ncard_eq_toFinset_card _ _
    _ ≤ (S ×ˢ Q).card := Finset.card_le_card hsub
    _ = S.card * Q.card := Finset.card_product _ _
    _ ≤ S.card * N := Nat.mul_le_mul_left _ hQ

/-- If every point of `P` lies between two orbit points of `H`, the cosets near `P` project into
the core of every subgroup normalised by `H` that has an element with a quasi-axis. -/
theorem mem_coreCosets_of_mem_nearCosets
    (hδ : ∀ x y z w : X, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ)
    (hδ0 : 0 ≤ δ) {A A₀ H : Subgroup G} {P : Set X} (hP : ∀ a ∈ A, φ a '' P = P)
    (hne : P.Nonempty) {c : ℝ}
    (hc : ∀ x ∈ P, ∃ h ∈ H, ∃ k ∈ H, product x (φ h o) (φ k o) ≤ c)
    (hA₀ : ∀ h ∈ H, ∀ a ∈ A₀, h * a * h⁻¹ ∈ A₀) {a : G} (ha : a ∈ A₀) {C : ℝ} (hC : 0 ≤ C)
    (hax : ∀ n : ℕ, product o (φ (a ^ n) o) (φ (a ^ n)⁻¹ o) ≤ C)
    (hfar : ∀ t : ℝ, ∃ n : ℕ, t ≤ dist o (φ (a ^ n) o)) {r : ℝ} {g : G}
    (hg : (g : G ⧸ A) ∈ nearCosets φ o A P r) :
    (g : G ⧸ H) ∈ coreCosets φ o H A₀ (c + r + 1 + C + 2 * δ) := by
  rw [mk_mem_nearCosets_iff hP] at hg
  obtain ⟨x, hx, hxd⟩ := (infDist_lt_iff hne).1 (show infDist (φ g⁻¹ o) P < r + 1 by linarith)
  obtain ⟨h, hh, k, hk, hp⟩ := hc x hx
  refine ⟨g, rfl, IsCorePoint.of_product_le hδ hδ0 hA₀ ha hC hax hfar hh hk ?_⟩
  exact (product_le_product_add_dist _ x _ _).trans (by linarith)

end LowDimensionalTopology
