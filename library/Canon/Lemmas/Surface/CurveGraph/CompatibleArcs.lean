/-
Compatible arcs on a surface group in the modular group bound regions with hyperbolic monodromy.
-/
import Canon.Lemmas.FareySet.ArcSystem
import Canon.Lemmas.Surface.CurveGraph.Axis
import Canon.Lemmas.Surface.CurveGraph.ModularChains
import Canon.Lemmas.Surface.CurveGraph.PuncturedSquare

/-!
# Boundary chains of one arc and of two compatible arcs

Let `Γ` uniformise a surface of genus `g` with `n` punctures, `3 g + n ≥ 5`. An arc has a boundary
chain with hyperbolic monodromy. So have two compatible arcs, except for two loops which cut the
twice-punctured torus into a square round the other puncture; then a spoke of the square keeps
given boundary chains of the two arcs.

* `Surface.IsModularSurfaceGroup.exists_chain_singleton`, `exists_chain_or_arc`.
-/

open scoped MatrixGroups
open FareySet FareySet.Modular

namespace Surface

variable {Γ : Subgroup SL(2, ℤ)}

variable (h : IsModularSurfaceGroup Γ) {g n : ℕ} (hidx : Γ.index = 6 * (2 * g + n - 2))
  (hn : 0 < n) (hgn : 5 ≤ 3 * g + n)
include h hidx hn hgn

/-- Without a hyperbolic chain at most two arcs are a punctured square and the surface has
index `12`. -/
theorem exists_puncturedRegions [IsFareyAction (deckGroup Γ) Cusp]
    {A : Set (ArcOrbit Cusp (deckGroup Γ))} (hA : A.Pairwise ArcOrbit.Compatible)
    (hfin : A.Finite) (hcard : A.ncard ≤ 2) (hne : A.Nonempty)
    (hno : ¬ ∃ (z : ℤ → Cusp) (γ : SL(2, ℤ)) (m : ℤ), IsBoundaryChain A z ∧ γ ∈ Γ ∧
      2 < |γ 0 0 + γ 1 1| ∧ m ≠ 0 ∧ ∀ i, z (i + m) = γ • z i) :
    ∃ E : Equiv.Perm (familyLifts A),
      (∀ s : familyLifts A, IsNext A (s : Cusp × Cusp) (E s : Cusp × Cusp)) ∧
        (∀ (k : deckGroup Γ) (s : familyLifts A), E (k • s) = k • E s) ∧
          Nat.card (OrientedArcs A) = 4 ∧ Γ.index = 12 ∧
            ∀ s, ∃ c, IsPuncturedChain A (chainOf E s) c := by
  obtain ⟨E, hE, hsmul⟩ := exists_nextPerm h.isCusped hfin
  obtain ⟨_, T₀, hT₀⟩ := h.exists_triangulation
  obtain ⟨T, -, hT⟩ := T₀.exists_subset_arcs hA
  have hAT : ∀ s, IsFamilyLift A s → T.IsEdge s(s.1, s.2) := by
    rintro s ⟨q, hq, hs⟩
    obtain ⟨t, ht, he⟩ := hT hq
    obtain ⟨k, e⟩ := Quotient.exact (ht.trans hs.symm)
    rw [← e]
    exact (T.isEdge_map_smul_iff k).2 he
  have hedges : Nat.card T.OrientedEdges = Γ.index := by
    rw [← hT₀, IdealTriangulation.card_orientedEdges, IdealTriangulation.card_orientedEdges]
  obtain ⟨q, hq⟩ := hne
  obtain ⟨s, hs⟩ := exists_isLift q
  have hfix : ∀ (z : ℤ → Cusp) (k : ℤ) (γ : deckGroup Γ), IsBoundaryChain A z → 0 < k →
      (∀ i, z (i + k) = γ • z i) → ∃ c : Cusp, γ • c = c := fun z k γ hz hk hper => by
    by_contra! hc
    obtain ⟨δ, hδ, htr, e⟩ := h.exists_two_lt_abs_trace γ hc
    exact hno ⟨z, δ, k, hz, hδ, htr, hk.ne', fun i => (hper i).trans (e _)⟩
  obtain ⟨h4, h12, hp⟩ := exists_isPuncturedChain T hA hfin hcard ⟨s, q, hq, hs⟩ hAT
    (fun a b hab => isInnerPair_cusp a b hab a b rfl) hasTranslations
    (by omega) hfix E hE hsmul
  exact ⟨E, hE, hsmul, h4, hedges ▸ h12, hp⟩

/-- **One arc.** An arc has a boundary chain with hyperbolic monodromy. -/
theorem IsModularSurfaceGroup.exists_chain_singleton (a : ArcOrbit Cusp (deckGroup Γ)) :
    ∃ (z : ℤ → Cusp) (γ : SL(2, ℤ)) (m : ℤ), IsBoundaryChain {a} z ∧ γ ∈ Γ ∧
      2 < |γ 0 0 + γ 1 1| ∧ m ≠ 0 ∧ ∀ i, z (i + m) = γ • z i := by
  have := h.isFareyAction
  by_contra hno
  obtain ⟨-, -, -, h4, -, -⟩ := exists_puncturedRegions h hidx hn hgn
    (Set.pairwise_singleton a _) (Set.finite_singleton a) (by simp) (Set.singleton_nonempty a) hno
  have := card_orientedArcs_le (Set.finite_singleton a)
  rw [Set.ncard_singleton] at this
  omega

/-- **Two compatible arcs.** Either they have a boundary chain with hyperbolic monodromy, or, for
given boundary chains of each, an arc compatible with both keeps the two chains. -/
theorem IsModularSurfaceGroup.exists_chain_or_arc
    (horbits : Nat.card (CuspOrbit Cusp (deckGroup Γ)) = n)
    (a b : ArcOrbit Cusp (deckGroup Γ)) (hab : ArcOrbit.Compatible a b) :
    (∃ (z : ℤ → Cusp) (γ : SL(2, ℤ)) (m : ℤ), IsBoundaryChain {a, b} z ∧ γ ∈ Γ ∧
      2 < |γ 0 0 + γ 1 1| ∧ m ≠ 0 ∧ ∀ i, z (i + m) = γ • z i) ∨ ∀ z w, IsBoundaryChain {a} z → IsBoundaryChain {b} w →
      ∃ e, ArcOrbit.Compatible a e ∧ ArcOrbit.Compatible b e ∧ IsBoundaryChain {a, e} z ∧
        IsBoundaryChain {b, e} w := by
  have := h.isFareyAction
  refine or_iff_not_imp_left.2 fun hno z w hz hw => ?_
  have hfin : ({a, b} : Set (ArcOrbit Cusp (deckGroup Γ))).Finite := Set.toFinite _
  have hA : ({a, b} : Set (ArcOrbit Cusp (deckGroup Γ))).Pairwise ArcOrbit.Compatible := by
    simp only [Set.pairwise_pair]
    exact fun _ => ⟨hab, hab.symm⟩
  have hcard : ({a, b} : Set (ArcOrbit Cusp (deckGroup Γ))).ncard ≤ 2 :=
    (Set.ncard_insert_le _ _).trans (by simp)
  obtain ⟨E, hE, hsmul, h4, h12, hp⟩ :=
    exists_puncturedRegions h hidx hn hgn hA hfin hcard (Set.insert_nonempty a _) hno
  have hne : a ≠ b := by
    rintro rfl
    have := card_orientedArcs_le hfin
    have e : ({a, a} : Set (ArcOrbit Cusp (deckGroup Γ))).ncard = 1 := by simp
    omega
  have hn2 : n ≤ 2 := by omega
  have horb : ∀ x y t : Cusp, (∃ k : deckGroup Γ, k • x = y) ∨ (∃ k : deckGroup Γ, k • x = t) ∨
      ∃ k : deckGroup Γ, k • y = t := fun x y t => by
    have : Finite (CuspOrbit Cusp (deckGroup Γ)) :=
      Nat.finite_of_card_ne_zero (by rw [horbits]; omega)
    by_contra! hc
    obtain ⟨h1, h2, h3⟩ := hc
    have key : ∀ {u v : Cusp}, (∀ k : deckGroup Γ, k • u ≠ v) →
        (CuspOrbit.mk u : CuspOrbit Cusp (deckGroup Γ)) ≠ CuspOrbit.mk v := fun hne e => by
      obtain ⟨k, hk⟩ := CuspOrbit.mk_eq_mk_iff.1 e
      exact hne k⁻¹ (inv_smul_eq_iff.2 hk.symm)
    have := Set.ncard_le_card
      ({CuspOrbit.mk x, CuspOrbit.mk y, CuspOrbit.mk t} : Set (CuspOrbit Cusp (deckGroup Γ)))
    rw [horbits, Set.ncard_eq_three.2 ⟨_, _, _, key h1, key h2, key h3, rfl⟩] at this
    omega
  exact PuncturedSquare.exists_avoiding_arc
    { compatible := hA
      finite := hfin
      card := h4
      isNext := hE
      smul := hsmul
      punctured := hp
      translations := hasTranslations
      inner := isInnerPair_cusp
      orbits := horb }
    (Set.mem_insert a _) (Set.mem_insert_of_mem a rfl) hne hz hw

end Surface
