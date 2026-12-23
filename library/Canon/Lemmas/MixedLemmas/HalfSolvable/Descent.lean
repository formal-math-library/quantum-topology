/-
Closed cochains of bounded height on an infinite cyclic covering.
-/
import Canon.Lemmas.CassonGordon.CyclicCoverBound.CohomologyWang
import Canon.Lemmas.Duality.DualityDirected
import Canon.Lemmas.Duality.UniversalCoefficient
import Canon.Lemmas.MixedLemmas.HalfSolvable.Translates

/-!
# Descent

Let `α i` be closed cochains of bounded height on an infinite cyclic covering `E → X`, and `l i`
cycles of `E` on which all translates of the `α i` vanish.  Suppose that the projection of every
cycle on which all these translates vanish is rationally homologous to a combination of those of the
`l i`.  Then a closed cochain of bounded height which vanishes on the translates of the `l i`
vanishes on these cycles too, so it is, up to a coboundary, a sum of translates of the `α i`.

For a cycle `Z` on which the translates of the `α i` vanish, a multiple of `Z` is homologous to a
combination of the `l i` plus `t u - u`, and the translates of the `α i` vanish on `u` too.  So the
values of `ω` on the translates of `Z` form a finite sequence which is the difference sequence of a
shorter one of the same kind: they are all zero.

## Main results

* `MixedLemmas.HalfSolvable.IsTurnHeight.linearCombination_eq_zero`: the values on cycles.
* `MixedLemmas.HalfSolvable.IsTurnHeight.exists_eq_translateSum_add`: the combination.
-/

open AlgebraicTopology CategoryTheory CyclicCovering Opposite Set Simplicial

noncomputable section

namespace MixedLemmas.HalfSolvable

/-- A finite sequence vanishes where it begins to be constant. -/
theorem apply_eq_zero_of_forall_ge {f : ℤ →₀ ℚ} {k : ℤ} (h : ∀ j ≥ k, f (j + 1) = f j) :
    f k = 0 := by
  obtain ⟨j, hj, hjf⟩ := (Set.Ici_infinite k).exists_notMem_finset f.support
  rw [← Finsupp.notMem_support_iff.1 hjf]
  exact Int.leInduction (motive := fun j _ => f k = f j) rfl
    (fun j hj ih => ih.trans (h j hj).symm) j hj

/-- A finite sequence vanishes where it ceases to be constant. -/
theorem apply_eq_zero_of_forall_lt {f : ℤ →₀ ℚ} {k : ℤ} (h : ∀ j < k, f (j + 1) = f j) :
    f k = 0 := by
  obtain ⟨j, hj, hjf⟩ := (Set.Iic_infinite k).exists_notMem_finset f.support
  rw [← Finsupp.notMem_support_iff.1 hjf]
  exact Int.leInductionDown (motive := fun j _ => f k = f j) rfl (fun j hj ih => ih.trans (by
    rw [← h (j - 1) (by omega), sub_add_cancel])) j hj

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] [AddAction ℤ E] {p : E → X}
  (hp : IsAddQuotientCoveringMap p ℤ) {n : ℕ}

/-- A cycle of the covering space whose image in the base is a boundary is, up to a boundary, of the
form `t u - u` for a cycle `u` and the deck transformation `t`. -/
theorem exists_boundary_eq_sub_deck_sub {c : singularChain E n}
    (hc : singularChainBoundary E n c = 0) {B : singularChain X (n + 1)}
    (hB : singularChainBoundary X (n + 1) B = singularChainPush n (proj hp) c) :
    ∃ (B' : singularChain E (n + 1)) (u : singularChain E n), singularChainBoundary E n u = 0 ∧
      singularChainBoundary E (n + 1) B' = c - (singularChainPush n (deck hp 1) u - u) := by
  obtain ⟨B', rfl⟩ := Finsupp.mapDomain_surjective (M := ℤ)
    (CassonGordon.surjective_singularSimplexMap_proj hp (n := n + 1)) B
  let b : singularChain E n := singularChainBoundary E (n + 1) B'
  obtain ⟨u, hu⟩ := Finsupp.exists_eq_mapDomain_act_sub_of_mapDomain_eq_zero
    (fun j => singularSimplexMap n (deck hp j)) (CassonGordon.singularSimplexMap_deck_add hp)
    (CassonGordon.singularSimplexMap_deck_zero hp)
    (CassonGordon.surjective_singularSimplexMap_proj hp)
    (fun σ τ h => (CassonGordon.existsUnique_deck_of_proj_eq hp h.symm).exists.imp
      fun _ h => h.symm) (c - b) (by
      have h1 := singularChainBoundary_singularChainPush (n + 1) (proj hp) B'
      have h2 : singularChainPush n (proj hp) (c - b) = 0 := by
        rw [map_sub, ← hB, sub_eq_zero]
        exact h1
      exact h2)
  refine ⟨B', u, ?_, ?_⟩
  · have h1 : singularChainBoundary E n (c - b) = singularChainPush (n - 1) (deck hp 1)
        (singularChainBoundary E n u) - singularChainBoundary E n u := by
      rw [← singularChainBoundary_singularChainPush, ← map_sub]
      exact congrArg _ hu
    rw [map_sub, hc, singularChainBoundary_comp_apply, sub_zero] at h1
    exact Finsupp.eq_zero_of_mapDomain_act_eq (fun j => singularSimplexMap (n - 1) (deck hp j))
      (CassonGordon.singularSimplexMap_deck_add hp) (CassonGordon.singularSimplexMap_deck_zero hp)
      (fun j σ h => (CassonGordon.existsUnique_deck_of_proj_eq hp rfl).unique h
        (CassonGordon.singularSimplexMap_deck_zero hp σ)) _ (sub_eq_zero.1 h1.symm)
  · change b = c - _
    rw [show singularChainPush n (deck hp 1) u - u = _ from hu.symm, sub_sub_cancel]

variable {θ : C(E, ℝ)} (hθ : IsTurnHeight θ) {K : Set E} (hK : Bornology.IsBounded (θ '' K))

include hθ hK in
/-- The values of a cochain of bounded height on the translates of a chain form a finite sequence,
which depends linearly on the chain. -/
theorem IsTurnHeight.exists_values {φ : singularCochain E ℚ n} (hφ : IsVanishingOn φ Kᶜ) :
    ∃ v : singularChain E n →ₗ[ℤ] (ℤ →₀ ℚ),
      (∀ A k, v A k = Finsupp.linearCombination ℤ φ (singularChainPush n (deck hp k) A)) ∧
      ∀ c A, Finsupp.linearCombination ℤ (translateSum hp c φ) A =
        Finsupp.linearCombination ℚ c (v A) := by
  let w : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌ → ℤ →₀ ℚ := fun σ =>
    Finsupp.ofSupportFinite (fun k => φ (singularSimplexMap n (deck hp k) σ))
      (hθ.finite_setOf_ne_zero hp hK hφ σ)
  refine ⟨Finsupp.linearCombination ℤ w, fun A k => ?_, fun c A => ?_⟩
  · rw [linearCombination_singularChainPush]
    exact Finsupp.apply_linearCombination ℤ (Finsupp.lapply k) w A
  · rw [show translateSum hp c φ = Finsupp.linearCombination ℚ c ∘ w from funext fun σ => ?_]
    · exact (Finsupp.apply_linearCombination ℤ
        ((Finsupp.linearCombination ℚ c).restrictScalars ℤ) w A).symm
    · rw [Function.comp_apply, Finsupp.linearCombination_apply]
      exact (finsum_eq_sum_of_support_subset (s := (w σ).support) _ fun k hk =>
        Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hk)).trans
          (Finset.sum_congr rfl fun k _ => mul_comm _ _)

include hθ hK in
/-- If all translates of a cochain vanish on a chain, so do their combinations. -/
theorem IsTurnHeight.linearCombination_translateSum_eq_zero {φ : singularCochain E ℚ n}
    (hφ : IsVanishingOn φ Kᶜ) {A : singularChain E n}
    (hA : ∀ k, Finsupp.linearCombination ℤ φ (singularChainPush n (deck hp k) A) = 0)
    (c : ℤ → ℚ) : Finsupp.linearCombination ℤ (translateSum hp c φ) A = 0 := by
  obtain ⟨v, hv, hv'⟩ := hθ.exists_values hp hK hφ
  rw [hv', show v A = 0 from Finsupp.ext fun k => (hv A k).trans (hA k), map_zero]

variable {m : ℕ} {α : Fin m → singularCochain E ℚ (n + 1)} (hα : ∀ i, IsVanishingOn (α i) Kᶜ)

include hθ hK hα in
/-- A cochain which vanishes on the cycles on which all translates of the `α i` vanish is, up to a
coboundary, a sum of translates of the `α i`. -/
theorem IsTurnHeight.exists_eq_translateSum_add {ω : singularCochain E ℚ (n + 1)}
    (h : ∀ Z, singularChainBoundary E (n + 1) Z = 0 →
      (∀ i k, Finsupp.linearCombination ℤ (α i) (singularChainPush (n + 1) (deck hp k) Z) = 0) →
      Finsupp.linearCombination ℤ ω Z = 0) :
    ∃ (c : Fin m → ℤ → ℚ) (ζ : singularCochain E ℚ n),
      ω = ∑ i, translateSum hp (c i) (α i) + singularCoboundary ℚ E ℚ n ζ := by
  choose v hv hv' using fun i => hθ.exists_values hp hK (hα i)
  -- on cycles, `ω` is a function of the values of the translates
  obtain ⟨e, he⟩ := exists_linearMap_comp_eq_of_ker_le (Module.Baer.of_divisible ℚ)
    ((LinearMap.pi v).domRestrict (LinearMap.ker (singularChainBoundary E (n + 1))))
    ((Finsupp.linearCombination ℤ ω).domRestrict _) fun Z hZ => h Z.1 Z.2 fun i k => by
      rw [← hv]
      exact DFunLike.congr_fun (congrFun hZ i) k
  obtain ⟨c, hc⟩ := exists_eq_sum_linearCombination e
  have h1 : ω - ∑ i, translateSum hp (c i) (α i) ∈ coboundariesOn univ (n + 1) :=
    mem_coboundariesOn_of_forall_linearCombination_eq_zero fun Z _ hZ => by
      have h1 := LinearMap.congr_fun he ⟨Z, hZ⟩
      rw [LinearMap.comp_apply, hc] at h1
      rw [← Finsupp.bilinearCombination_apply (S := ℤ) ℤ, map_sub, map_sum, LinearMap.sub_apply,
        LinearMap.sum_apply, sub_eq_zero]
      exact h1.symm.trans (Finset.sum_congr rfl fun i _ => (hv' i _ Z).symm)
  obtain ⟨ζ, hζ⟩ := mem_coboundariesOn_succ.1 h1
  rw [isVanishingOn_univ_iff, sub_sub, sub_eq_zero] at hζ
  exact ⟨c, ζ, hζ⟩

variable (hα' : ∀ i, singularCoboundary ℚ E ℚ (n + 1) (α i) = 0)
  {l : Fin m → singularChain E (n + 1)}
  (hl : ∀ i, singularChainBoundary E (n + 1) (l i) = 0)
  (hαl : ∀ i j k,
    Finsupp.linearCombination ℤ (α i) (singularChainPush (n + 1) (deck hp k) (l j)) = 0)
  (hspan : ∀ Z, singularChainBoundary E (n + 1) Z = 0 →
    (∀ i k, Finsupp.linearCombination ℤ (α i) (singularChainPush (n + 1) (deck hp k) Z) = 0) →
    ∃ N : ℤ, N ≠ 0 ∧ ∃ (a : Fin m → ℤ) (B : singularChain X (n + 2)),
      singularChainBoundary X (n + 2) B =
        singularChainPush (n + 1) (proj hp) (N • Z - ∑ i, a i • l i))
  {ω : singularCochain E ℚ (n + 1)} (hω : IsVanishingOn ω Kᶜ)
  (hω' : singularCoboundary ℚ E ℚ (n + 1) ω = 0)
  (hωl : ∀ i k, Finsupp.linearCombination ℤ ω (singularChainPush (n + 1) (deck hp k) (l i)) = 0)

include hθ hK hα hα' hl hαl hspan hω hω' hωl

/-- **Descent.**  The cochain `ω` vanishes on the cycles on which all translates of the `α i`
vanish. -/
theorem IsTurnHeight.linearCombination_eq_zero {Z : singularChain E (n + 1)}
    (hZ : singularChainBoundary E (n + 1) Z = 0)
    (hαZ : ∀ i k,
      Finsupp.linearCombination ℤ (α i) (singularChainPush (n + 1) (deck hp k) Z) = 0) :
    Finsupp.linearCombination ℤ ω Z = 0 := by
  choose v hv _ using fun i => hθ.exists_values hp hK (hα i)
  obtain ⟨w, hw, -⟩ := hθ.exists_values hp hK hω
  -- induction over the length of the sequence of values
  have key : ∀ (r : ℕ) (q : ℤ) Z, singularChainBoundary E (n + 1) Z = 0 → (∀ i, v i Z = 0) →
      (∀ k, w Z k ≠ 0 → q ≤ k ∧ k < q + r) → w Z = 0 := by
    intro r
    induction r with
    | zero =>
      intro q Z _ _ h
      ext k
      by_contra hk
      have := h k hk
      omega
    | succ r ih =>
      intro q Z hZ hvZ h
      obtain ⟨N, hN, a, B, hB⟩ := hspan Z hZ fun i k => by rw [← hv, hvZ, Finsupp.zero_apply]
      obtain ⟨B', u, hu, hB'⟩ := exists_boundary_eq_sub_deck_sub hp (by
        rw [map_sub, map_zsmul, hZ, smul_zero, map_sum, zero_sub, neg_eq_zero]
        exact Finset.sum_eq_zero fun i _ => by rw [map_zsmul, hl, smul_zero]) hB
      -- the values on `Z` are the differences of those on `u`
      have rel : ∀ φ : singularCochain E ℚ (n + 1), singularCoboundary ℚ E ℚ (n + 1) φ = 0 →
          ∀ V : singularChain E (n + 1) →ₗ[ℤ] (ℤ →₀ ℚ), (∀ A k, V A k =
            Finsupp.linearCombination ℤ φ (singularChainPush (n + 1) (deck hp k) A)) →
          (∀ i, V (l i) = 0) → ∀ k, N * V Z k = V u (k + 1) - V u k := by
        intro φ hφ V hV hVl k
        have h1 : V (singularChainBoundary E (n + 2) B') k = 0 := by
          have h := linearCombination_singularCoboundary_eq (R := ℚ) (n + 1) φ
            (singularChainPush (n + 2) (deck hp k) B')
          rw [hφ, Finsupp.linearCombination_zero, singularChainBoundary_singularChainPush] at h
          exact (hV _ k).trans h.symm
        have h2 : V (singularChainPush (n + 1) (deck hp 1) u) k = V u (k + 1) := by
          rw [hV, hV, ← singularChainPush_comp]
          congr 3
          exact ContinuousMap.ext fun x => (add_vadd k 1 x).symm
        rw [hB', map_sub, map_sub, map_sub, map_zsmul, map_sum] at h1
        simp only [map_zsmul, hVl, smul_zero, Finset.sum_const_zero, sub_zero, Finsupp.sub_apply,
          Finsupp.smul_apply, h2] at h1
        rw [← sub_eq_zero, ← h1, zsmul_eq_mul]
      have hvu : ∀ i, v i u = 0 := fun i => Finsupp.ext fun k =>
        apply_eq_zero_of_forall_ge fun j _ => by
          have h1 := rel (α i) (hα' i) (v i) (hv i) (fun j => Finsupp.ext fun k => by
            rw [hv, hαl, Finsupp.zero_apply]) j
          rwa [hvZ, Finsupp.zero_apply, mul_zero, eq_comm, sub_eq_zero] at h1
      have hw0 := rel ω hω' w hw fun j => Finsupp.ext fun k => by rw [hw, hωl, Finsupp.zero_apply]
      have hstep : ∀ j, (j < q ∨ q + (r + 1) ≤ j) → w u (j + 1) = w u j := fun j hj => by
        have h1 : w Z j = 0 := by
          by_contra h0
          have := h j h0
          push_cast at this
          omega
        rw [← sub_eq_zero, ← hw0, h1, mul_zero]
      have hwu : w u = 0 := ih (q + 1) u hu hvu fun k hk => by
        by_contra hno
        refine hk ?_
        rcases lt_or_ge k (q + 1) with hlt | hge
        · exact apply_eq_zero_of_forall_lt fun j hj => hstep j (by omega)
        · exact apply_eq_zero_of_forall_ge fun j hj => hstep j (by omega)
      ext k
      have h1 := hw0 k
      rw [hwu, Finsupp.zero_apply, Finsupp.zero_apply, sub_zero, mul_eq_zero] at h1
      exact h1.resolve_left (Int.cast_ne_zero.2 hN)
  have h1 := key (2 * (w Z).support.sup Int.natAbs + 1) (-((w Z).support.sup Int.natAbs : ℕ)) Z
    hZ (fun i => Finsupp.ext fun k => by rw [hv, hαZ, Finsupp.zero_apply]) fun k hk => by
      have := Finset.le_sup (f := Int.natAbs) (Finsupp.mem_support_iff.2 hk)
      push_cast
      omega
  have h2 := hw Z 0
  rw [h1, linearCombination_singularChainPush, show ω ∘ singularSimplexMap _ (deck hp 0) = ω from
    funext fun σ => congrArg ω (CassonGordon.singularSimplexMap_deck_zero hp σ)] at h2
  exact h2.symm

end MixedLemmas.HalfSolvable
