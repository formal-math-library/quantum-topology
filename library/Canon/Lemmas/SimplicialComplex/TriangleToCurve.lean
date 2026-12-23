/-
No piecewise linear injection of a triangle into a curve: a complex with a face of three vertices
has no injective piecewise linear map into the polyhedron of a complex with finitely many faces
of at most two vertices each, in particular into that of a combinatorial `1`-manifold.
-/
import Canon.Lemmas.SimplicialComplex.Points
import Canon.Lemmas.SimplicialComplex.TriangleBoundaryCircle
import Mathlib.Analysis.Convex.Between
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Module

open Set

namespace Geometry.SimplicialComplex

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- The polyhedron of the boundary of the standard `1`-simplex is finite: it consists of the two
vertices. -/
theorem finite_space_stdSimplexBoundary_one : (stdSimplexBoundary 1).space.Finite := by
  refine (Set.toFinite {Finsupp.single (0 : Fin 2) (1 : ℝ), Finsupp.single 1 1}).subset
    fun y hy => ?_
  obtain ⟨-, h1, k, hk⟩ := (mem_space_stdSimplexBoundary_iff 1 y).1 hy
  rw [Fin.sum_univ_two] at h1
  fin_cases k
  · refine Or.inr (Finsupp.ext fun i => ?_)
    have h : y 1 = 1 := by
      have hk' : y 0 = 0 := hk
      rw [hk', zero_add] at h1
      exact h1
    fin_cases i
    · exact (show y 0 = 0 from hk).trans (by simp)
    · exact h.trans (by simp)
  · refine Or.inl (Finsupp.ext fun i => ?_)
    have h : y 0 = 1 := by
      have hk' : y 1 = 0 := hk
      rw [hk', add_zero] at h1
      exact h1
    fin_cases i
    · exact h.trans (by simp)
    · exact (show y 1 = 0 from hk).trans (by simp)

/-- The faces of a combinatorial `1`-manifold have at most two vertices: the link of a vertex of
a face with three vertices would contain a segment, and the link is a pair of points. -/
theorem IsCombinatorialManifold.card_le_two [DecidableEq F] {K : SimplicialComplex ℝ F}
    (hK : K.IsCombinatorialManifold 1) {u : Finset F} (hu : u ∈ K.faces) : u.card ≤ 2 := by
  by_contra hcard
  obtain ⟨v, hv, p, hp, q, hq, hvp, hvq, hpq⟩ := Finset.two_lt_card.1 (not_le.1 hcard)
  have hvK : v ∈ K.vertices :=
    K.down_closed hu (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  have hsphere : (K.link {v}).IsCombinatorialSphere 0 := hK.2 v hvK
  obtain ⟨e⟩ := hsphere
  have hfin : (K.link {v}).space.Finite :=
    Set.finite_coe_iff.1 (@Finite.of_equiv _ _
      (Set.finite_coe_iff.2 finite_space_stdSimplexBoundary_one) e.toEquiv.symm)
  have hpe : p ∈ u.erase v := Finset.mem_erase.2 ⟨hvp.symm, hp⟩
  have hqe : q ∈ u.erase v := Finset.mem_erase.2 ⟨hvq.symm, hq⟩
  refine infinite_space_of_mem_faces_of_ne (K := K.link {v}) (s := u.erase v) ?_ hpe hqe hpq hfin
  refine ⟨K.down_closed hu (Finset.erase_subset _ _) ⟨p, hpe⟩, ?_, ?_⟩
  · exact Finset.disjoint_singleton_left.2 (Finset.notMem_erase v u)
  · rw [Finset.singleton_union, Finset.insert_erase hv]
    exact hu

/-- Three points of the convex hull of at most two points are collinear. -/
theorem collinear_of_mem_convexHull_of_card_le_two {u : Finset F} (hu : u.card ≤ 2) {x y z : F}
    (hx : x ∈ convexHull ℝ (u : Set F)) (hy : y ∈ convexHull ℝ (u : Set F))
    (hz : z ∈ convexHull ℝ (u : Set F)) : Collinear ℝ ({x, y, z} : Set F) := by
  classical
  obtain ⟨p, hp⟩ : u.Nonempty := by
    rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ)]
    exact ⟨x, hx⟩
  obtain ⟨q, hq⟩ : ∃ q, (u : Set F) ⊆ {p, q} := by
    by_cases hne : (u.erase p).Nonempty
    · obtain ⟨q, hq⟩ := hne
      refine ⟨q, fun r hr => ?_⟩
      by_cases hrp : r = p
      · exact Or.inl hrp
      · have hcard : (u.erase p).card ≤ 1 := by
          rw [Finset.card_erase_of_mem hp]
          omega
        exact Or.inr (Finset.card_le_one.1 hcard r (Finset.mem_erase.2 ⟨hrp, hr⟩) q hq)
    · refine ⟨p, fun r hr => Or.inl ?_⟩
      by_contra hrp
      exact hne ⟨r, Finset.mem_erase.2 ⟨hrp, hr⟩⟩
  have hsub : convexHull ℝ (u : Set F) ⊆ line[ℝ, p, q] :=
    (convexHull_mono hq).trans (convexHull_subset_affineSpan _)
  exact collinear_triple_of_mem_affineSpan_pair (hsub hx) (hsub hy) (hsub hz)

/-- A complex `L` with a face of three vertices has no injective piecewise linear map into the
polyhedron of a complex `K` with finitely many faces, each of at most two vertices. On the
triangle, take `2 m + 1` points of a parabola, `m` the number of pairs of a face of the
subdivision and a face of `K`: three of them lie in one face of the subdivision with images in
one face of `K`; the images are collinear, so one is between the other two, and as the map is
affine there and injective the same holds for the three points of the parabola. -/
theorem not_isPLMap_of_injective_of_card_le_two {L : SimplicialComplex ℝ E}
    {K : SimplicialComplex ℝ F} (hKfin : K.faces.Finite) (hK : ∀ u ∈ K.faces, u.card ≤ 2)
    {f : L.space → K.space} (hf : Function.Injective f) {t : Finset E} (ht : t ∈ L.faces)
    (htc : t.card = 3) : ¬ L.IsPLMap fun y => (f y : F) := by
  classical
  rintro ⟨-, T, hT, hTL, hg⟩
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 htc
  have hind : AffineIndependent ℝ ![a, b, c] := by
    have hmem : ∀ i : Fin 3, ![a, b, c] i ∈ ({a, b, c} : Finset E) := by
      intro i
      fin_cases i <;> simp
    have hinj : Function.Injective fun i : Fin 3 =>
        (⟨![a, b, c] i, hmem i⟩ : (({a, b, c} : Finset E) : Type _)) := by
      intro i j hij
      have h : ![a, b, c] i = ![a, b, c] j := congrArg Subtype.val hij
      fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp_all)
    exact (L.indep ht).comp_embedding ⟨_, hinj⟩
  have inj : ∀ w1 w2 : Fin 3 → ℝ, ∑ i, w1 i = 1 → ∑ i, w2 i = 1 →
      w1 0 • a + w1 1 • b + w1 2 • c = w2 0 • a + w2 1 • b + w2 2 • c → w1 = w2 := by
    intro w1 w2 h1 h2 h
    refine (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ _).1 hind w1 w2 h1 h2 ?_
    rw [Finset.affineCombination_eq_linear_combination _ _ _ h1,
      Finset.affineCombination_eq_linear_combination _ _ _ h2, Fin.sum_univ_three,
      Fin.sum_univ_three]
    exact h
  set P : ℝ → E := fun τ => (1 - τ - τ ^ 2) • a + τ • b + τ ^ 2 • c with hPdef
  have hP : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 / 2 →
      P τ ∈ convexHull ℝ ((({a, b, c} : Finset E)) : Set E) := by
    intro τ h0 h1
    have h := (convex_convexHull ℝ ((({a, b, c} : Finset E)) : Set E)).sum_mem
      (t := Finset.univ) (w := ![1 - τ - τ ^ 2, τ, τ ^ 2]) (z := ![a, b, c]) ?_ ?_ ?_
    · rw [Fin.sum_univ_three] at h
      exact h
    · intro i _
      fin_cases i
      · show 0 ≤ 1 - τ - τ ^ 2
        nlinarith
      · exact h0
      · exact sq_nonneg τ
    · rw [Fin.sum_univ_three]
      show 1 - τ - τ ^ 2 + τ + τ ^ 2 = 1
      ring
    · intro i _
      refine subset_convexHull ℝ _ ?_
      fin_cases i <;> simp
  have hbtw : ∀ τ₁ τ₂ τ₃ : ℝ, Wbtw ℝ (P τ₁) (P τ₂) (P τ₃) → τ₂ = τ₁ ∨ τ₂ = τ₃ := by
    rintro τ₁ τ₂ τ₃ ⟨θ, -, hθ⟩
    rw [AffineMap.lineMap_apply_module] at hθ
    have h := inj ![1 - τ₂ - τ₂ ^ 2, τ₂, τ₂ ^ 2]
      ![(1 - θ) * (1 - τ₁ - τ₁ ^ 2) + θ * (1 - τ₃ - τ₃ ^ 2), (1 - θ) * τ₁ + θ * τ₃,
        (1 - θ) * τ₁ ^ 2 + θ * τ₃ ^ 2]
      (by rw [Fin.sum_univ_three]; show 1 - τ₂ - τ₂ ^ 2 + τ₂ + τ₂ ^ 2 = 1; ring)
      (by
        rw [Fin.sum_univ_three]
        show (1 - θ) * (1 - τ₁ - τ₁ ^ 2) + θ * (1 - τ₃ - τ₃ ^ 2) + ((1 - θ) * τ₁ + θ * τ₃) +
          ((1 - θ) * τ₁ ^ 2 + θ * τ₃ ^ 2) = 1
        ring)
      (by
        show (1 - τ₂ - τ₂ ^ 2) • a + τ₂ • b + τ₂ ^ 2 • c =
          ((1 - θ) * (1 - τ₁ - τ₁ ^ 2) + θ * (1 - τ₃ - τ₃ ^ 2)) • a +
            ((1 - θ) * τ₁ + θ * τ₃) • b + ((1 - θ) * τ₁ ^ 2 + θ * τ₃ ^ 2) • c
        refine Eq.trans hθ.symm ?_
        simp only [hPdef]
        module)
    have e1 : τ₂ = (1 - θ) * τ₁ + θ * τ₃ := congrFun h 1
    have e2 : τ₂ ^ 2 = (1 - θ) * τ₁ ^ 2 + θ * τ₃ ^ 2 := congrFun h 2
    have key : θ * (1 - θ) * (τ₁ - τ₃) ^ 2 = 0 := by
      rw [e1] at e2
      linear_combination (-1 : ℝ) * e2
    rcases mul_eq_zero.1 key with h' | h'
    · rcases mul_eq_zero.1 h' with h'' | h''
      · refine Or.inl ?_
        rw [e1, h'']
        ring
      · refine Or.inr ?_
        have hθ1 : θ = 1 := by linarith
        rw [e1, hθ1]
        ring
    · refine Or.inl ?_
      have h13 : τ₁ = τ₃ := by
        have := pow_eq_zero_iff (two_ne_zero) |>.1 h'
        linarith
      rw [e1, ← h13]
      ring
  let S : Finset (Finset E × Finset F) := hT.toFinset ×ˢ hKfin.toFinset
  let n : ℕ := 2 * S.card + 1
  have hn : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  let τ : ℕ → ℝ := fun k => (k : ℝ) / (2 * (n : ℝ))
  have hτ0 : ∀ k, 0 ≤ τ k := fun k => div_nonneg (Nat.cast_nonneg k) hn.le
  have hτ1 : ∀ k, k < n → τ k ≤ 1 / 2 := by
    intro k hk
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk.le
    rw [div_le_div_iff₀ hn two_pos]
    linarith
  have hτinj : ∀ k l, τ k = τ l → k = l := by
    intro k l h
    have h' : (k : ℝ) = l := (div_left_inj' hn.ne').1 h
    exact_mod_cast h'
  have hmem : ∀ k, k < n → P (τ k) ∈ L.space := fun k hk =>
    L.convexHull_subset_space ht (hP _ (hτ0 k) (hτ1 k hk))
  have hex : ∀ k, ∃ p : Finset E × Finset F, k < n → p ∈ S ∧
      P (τ k) ∈ convexHull ℝ (p.1 : Set E) ∧
      ∀ hx : P (τ k) ∈ L.space, (f ⟨P (τ k), hx⟩ : F) ∈ convexHull ℝ (p.2 : Set F) := by
    intro k
    by_cases hk : k < n
    · have hx := hmem k hk
      obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 (hTL ▸ hx)
      obtain ⟨u, hu, hfu⟩ := mem_space_iff.1 (f ⟨_, hx⟩).2
      exact ⟨(s, u), fun _ => ⟨Finset.mem_product.2
        ⟨hT.mem_toFinset.2 hs, hKfin.mem_toFinset.2 hu⟩, hxs, fun _ => hfu⟩⟩
    · exact ⟨(∅, ∅), fun h => absurd h hk⟩
  choose Q hQ using hex
  obtain ⟨p, hpS, hp⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := Finset.range n) (t := S) (f := Q) (n := 2)
    (fun k hk => (hQ k (Finset.mem_range.1 hk)).1) (by rw [Finset.card_range]; omega)
  obtain ⟨k₁, hk₁, k₂, hk₂, k₃, hk₃, h12, h13, h23⟩ := Finset.two_lt_card.1 hp
  simp only [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂ hk₃
  obtain ⟨s, u⟩ := p
  have hsT : s ∈ T.faces := hT.mem_toFinset.1 (Finset.mem_product.1 hpS).1
  have huK : u ∈ K.faces := hKfin.mem_toFinset.1 (Finset.mem_product.1 hpS).2
  obtain ⟨g, hgs⟩ := hg s hsT
  have hs : ∀ k, k < n → Q k = (s, u) → P (τ k) ∈ convexHull ℝ (s : Set E) := by
    intro k hk hQk
    have h := (hQ k hk).2.1
    rw [hQk] at h
    exact h
  have hu : ∀ k, k < n → Q k = (s, u) → g (P (τ k)) ∈ convexHull ℝ (u : Set F) := by
    intro k hk hQk
    have h := (hQ k hk).2.2 (hmem k hk)
    rw [hQk] at h
    rw [← hgs ⟨_, hmem k hk⟩ (hs k hk hQk)]
    exact h
  have key : ∀ i j l : ℕ, i < n → j < n → l < n → j ≠ i → j ≠ l →
      P (τ i) ∈ convexHull ℝ (s : Set E) → P (τ j) ∈ convexHull ℝ (s : Set E) →
      P (τ l) ∈ convexHull ℝ (s : Set E) →
      Wbtw ℝ (g (P (τ i))) (g (P (τ j))) (g (P (τ l))) → False := by
    rintro i j l hi hj hl hji hjl hsi hsj hsl ⟨θ, hθ, hθe⟩
    have hyseg : AffineMap.lineMap (P (τ i)) (P (τ l)) θ ∈ segment ℝ (P (τ i)) (P (τ l)) := by
      rw [← affineSegment_eq_segment]
      exact ⟨θ, hθ, rfl⟩
    have hys : AffineMap.lineMap (P (τ i)) (P (τ l)) θ ∈ convexHull ℝ (s : Set E) :=
      (convex_convexHull ℝ _).segment_subset hsi hsl hyseg
    have hyL : AffineMap.lineMap (P (τ i)) (P (τ l)) θ ∈ L.space :=
      L.convexHull_subset_space ht ((convex_convexHull ℝ _).segment_subset
        (hP _ (hτ0 i) (hτ1 i hi)) (hP _ (hτ0 l) (hτ1 l hl)) hyseg)
    have hgy : g (AffineMap.lineMap (P (τ i)) (P (τ l)) θ) = g (P (τ j)) := by
      rw [AffineMap.apply_lineMap]
      exact hθe
    have hfeq : f ⟨_, hyL⟩ = f ⟨P (τ j), hmem j hj⟩ :=
      Subtype.ext ((hgs ⟨_, hyL⟩ hys).trans (hgy.trans (hgs ⟨_, hmem j hj⟩ hsj).symm))
    have hyeq : AffineMap.lineMap (P (τ i)) (P (τ l)) θ = P (τ j) :=
      congrArg Subtype.val (hf hfeq)
    rcases hbtw (τ i) (τ j) (τ l) ⟨θ, hθ, hyeq⟩ with h | h
    · exact hji (hτinj _ _ h)
    · exact hjl (hτinj _ _ h)
  have hcol := collinear_of_mem_convexHull_of_card_le_two (hK u huK) (hu k₁ hk₁.1 hk₁.2)
    (hu k₂ hk₂.1 hk₂.2) (hu k₃ hk₃.1 hk₃.2)
  rcases hcol.wbtw_or_wbtw_or_wbtw with h | h | h
  · exact key k₁ k₂ k₃ hk₁.1 hk₂.1 hk₃.1 (Ne.symm h12) h23 (hs k₁ hk₁.1 hk₁.2)
      (hs k₂ hk₂.1 hk₂.2) (hs k₃ hk₃.1 hk₃.2) h
  · exact key k₂ k₃ k₁ hk₂.1 hk₃.1 hk₁.1 (Ne.symm h23) (Ne.symm h13) (hs k₂ hk₂.1 hk₂.2)
      (hs k₃ hk₃.1 hk₃.2) (hs k₁ hk₁.1 hk₁.2) h
  · exact key k₃ k₁ k₂ hk₃.1 hk₁.1 hk₂.1 h13 h12 (hs k₃ hk₃.1 hk₃.2)
      (hs k₁ hk₁.1 hk₁.2) (hs k₂ hk₂.1 hk₂.2) h

/-- A complex `L` with a face of three vertices has no injective piecewise linear map into the
polyhedron of a combinatorial `1`-manifold. -/
theorem not_isPLMap_of_injective_of_isCombinatorialManifold_one [DecidableEq F]
    {L : SimplicialComplex ℝ E} {K : SimplicialComplex ℝ F} (hK : K.IsCombinatorialManifold 1)
    {f : L.space → K.space} (hf : Function.Injective f) {t : Finset E} (ht : t ∈ L.faces)
    (htc : t.card = 3) : ¬ L.IsPLMap fun y => (f y : F) :=
  not_isPLMap_of_injective_of_card_le_two hK.1 (fun _ hu => hK.card_le_two hu) hf ht htc

/-- The polyhedron of a complex `L` with a face of three vertices and the polyhedron of a
combinatorial `1`-manifold `K` have no common homeomorphic image `Y` for which the composite
`|L| ≃ Y ≃ |K|` is piecewise linear on `L`. -/
theorem not_isPLMap_of_isCombinatorialManifold_one [TopologicalSpace E] [TopologicalSpace F]
    [DecidableEq F] (L : SimplicialComplex ℝ E) (K : SimplicialComplex ℝ F)
    (hK : K.IsCombinatorialManifold 1) {Y : Type*} [TopologicalSpace Y] (hL : L.space ≃ₜ Y)
    (h : K.space ≃ₜ Y) {t : Finset E} (ht : t ∈ L.faces) (htc : t.card = 3) :
    ¬ L.IsPLMap fun y => (h.symm (hL y) : F) :=
  not_isPLMap_of_injective_of_isCombinatorialManifold_one hK
    (f := fun y => h.symm (hL y)) (h.symm.injective.comp hL.injective) ht htc

end Geometry.SimplicialComplex
