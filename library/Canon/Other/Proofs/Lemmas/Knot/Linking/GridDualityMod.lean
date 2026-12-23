import Canon.Other.Proofs.Lemmas.Knot.Linking.GridDuality
import Canon.Other.Proofs.Lemmas.Topology.ShortEdgeCocycle
import Mathlib.Data.ZMod.Basic

/-!
# Linking realises the homomorphisms of first homology to cyclic groups

For a compact set `F` in space with small simply connected neighbourhoods and path-connected
complement, every homomorphism from the abelianised fundamental group of `F` to `ℤ / m` is the
linking modulo `m` with some class of the complement. The class is carried by the cycle of the
dual grid that is dual to the coboundary of lifted values on short edges.

## Main results

* `Canon.exists_linkingWith_eq_zmod`
-/

noncomputable section

open Set
open scoped Topology unitInterval

namespace Canon

open GridPolygon GridChains GaussIntegral in
/-- **Duality by linking, modulo `m`.** Every homomorphism from the abelianised fundamental
group of a compact set with small simply connected neighbourhoods to `ℤ / m` is the linking
modulo `m` with some class of the path-connected complement. -/
theorem exists_linkingWith_eq_zmod {F : Set (EuclideanSpace ℝ (Fin 3))} (hF : IsCompact F)
    (hM : IsPathConnected Fᶜ) (x₀ : ↥Fᶜ) [PathConnectedSpace ↥F]
    (hsc : ∀ x : ↥F, ∀ O ∈ 𝓝 x, ∃ U ⊆ O, IsOpen U ∧ x ∈ U ∧ IsSimplyConnected U) (y₀ : ↥F)
    {m : ℕ} (c : AbelianizedFundamentalGroup ↥F y₀ →+ ZMod m) :
    ∃ z : AbelianizedFundamentalGroup ↥Fᶜ x₀, ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3))
      (hγ : ContDiff ℝ 1 γ) (hγp : Function.Periodic γ 1) (hγF : ∀ s, γ s ∈ F)
      (P : Path y₀ y₀), (∀ t : I, (P t : EuclideanSpace ℝ (Fin 3)) = γ t) →
      ((linkingWith hγ hγp ⟨Subtype.val, continuous_subtype_val⟩
        (ne_of_mem_of_mem_compl hγF) x₀ z : ℤ) : ZMod m) =
          c (abelianizedClass (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk P))) := by
  classical
  have : CompactSpace ↥F := isCompact_iff_compactSpace.1 hF
  obtain ⟨η, s, hη, hcoc, hloop⟩ := exists_shortEdgeCocycle hsc y₀
  set h := η / 200 with hh'
  have hh : 0 < h := by positivity
  -- each lattice point near `F` gets a point of `F`, each short edge its value
  set near := fun v => ∃ x ∈ F, dist (gridPoint h v) x < 30 * h with hnear
  let A : (Fin 3 → ℤ) → ↥F := fun v =>
    if hv : near v then ⟨hv.choose, hv.choose_spec.1⟩ else y₀
  have hA : ∀ v, near v → dist (gridPoint h v) (A v) < 30 * h := fun v hv => by
    simp only [A, dif_pos hv]
    exact hv.choose_spec.2
  let τ : (Fin 3 → ℤ) → (Fin 3 → ℤ) → ZMod m := fun v u => c (s (A v) (A u))
  have hA2 : ∀ v u, near v → near u → dist (gridPoint h v) (gridPoint h u) < 100 * h →
      dist (A v) (A u) < η := fun v u hv hu hd => by
    rw [Subtype.dist_eq]
    linarith [dist_triangle4 (A v : EuclideanSpace ℝ (Fin 3)) (gridPoint h v) (gridPoint h u) (A u),
      hA v hv, hA u hu, dist_comm (A v : EuclideanSpace ℝ (Fin 3)) (gridPoint h v)]
  set k₀ : Edge → ℤ := fun e => if near e.1 then (ZMod.cast (τ e.1 (e.1 + step e.2)) : ℤ) else 0
    with hk₀
  let k : Edge →₀ ℤ := Finsupp.ofSupportFinite k₀
    (((finite_near hF hh (30 * h)).prod finite_univ).subset fun e he =>
      ⟨by by_contra hn; exact he (by simp only [hk₀]; exact if_neg hn), mem_univ _⟩)
  have hk : ∀ v r, near v → ((k (v, r) : ℤ) : ZMod m) = τ v (v + step r) := fun v r hv => by
    rw [show k (v, r) = k₀ (v, r) from rfl]
    simp only [hk₀, if_pos hv, ZMod.intCast_zmod_cast]
  have hsb := dist_gridPoint_step_le hh
  have hfar : ∀ a b, ¬(m : ℤ) ∣ dualCycle k (a, b) → ∀ x ∈ F,
      ∀ y ∈ segment ℝ (dualPoint h a) (dualPoint h (a + step b)), 16 * h ≤ dist y x := by
    intro a b hne x hx y hy
    set v := a + step b with hv
    by_contra hlt
    have hclose : dist (gridPoint h v) x < 20 * h := by
      linarith [dist_triangle (gridPoint h v) y x, not_le.1 hlt, dist_gridPoint_dualSeg_le hh hy]
    refine hne ((ZMod.intCast_zmod_eq_zero_iff_dvd _ m).1 ?_)
    rw [dualCycle_apply, ← hv]
    set i := b + 1
    set j := b + 2
    have d1 : ∀ r, dist (gridPoint h (v + step r)) x < 22 * h := fun r => by
      linarith [dist_triangle (gridPoint h (v + step r)) (gridPoint h v) x, hsb v r]
    have d2 : dist (gridPoint h (v + step i + step j)) x < 24 * h := by
      linarith [dist_triangle (gridPoint h (v + step i + step j)) (gridPoint h (v + step i)) x,
        hsb (v + step i) j, d1 i]
    have n0 : near v := ⟨x, hx, by linarith⟩
    have n1 : ∀ r, near (v + step r) := fun r => ⟨x, hx, by linarith [d1 r]⟩
    have n2 : near (v + step i + step j) := ⟨x, hx, by linarith⟩
    have close : ∀ {u u'}, near u → near u' → dist (gridPoint h u) x < 24 * h →
        dist (gridPoint h u') x < 24 * h → dist (A u) (A u') < η := fun {u u'} hu hu' h1 h2 =>
      hA2 _ _ hu hu' (by linarith [dist_triangle_right (gridPoint h u) (gridPoint h u') x])
    have tri : ∀ r, dist (gridPoint h (v + step r)) x < 24 * h →
        τ v (v + step r) + τ (v + step r) (v + step i + step j) = τ v (v + step i + step j) :=
      fun r hr => by
        simp only [τ, ← map_add]
        rw [hcoc _ _ _ (close n0 (n1 r) (by linarith) hr) (close n0 n2 (by linarith) d2)
          (close (n1 r) n2 hr d2)]
    have ti := tri i (by linarith [d1 i])
    have tj := tri j (by linarith [d1 j])
    simp only [squareSum, Int.cast_add, Int.cast_sub, hk _ _ n0, hk _ _ (n1 _)]
    rw [show v + step j + step i = v + step i + step j by abel]
    linear_combination ti - tj
  obtain ⟨z, hz⟩ := exists_class_dualCycle hM x₀ hh k m hfar
  refine ⟨z, fun γ hγ hγp hγF P hP => ?_⟩
  obtain ⟨N, w, hN, hwp, hwstep, hwclose, hpclose⟩ := exists_gridWalk hγ.continuous hγp hh
  have hnearw : ∀ n, near (w n) := fun n => by
    obtain ⟨t, ht⟩ := hwclose n
    exact ⟨γ t, hγF t, by linarith⟩
  -- the values of the chain on the steps of the walk
  choose r hr using hwstep
  let f : ℤ → ℤ := fun n => if w (n + 1) = w n then 0 else
    if w (n + 1) = w n + step (r n) then k (w n, r n) else -k (w (n + 1), r n)
  have hf : ∀ n, ∃ r, (w (n + 1) = w n ∧ (f n : ℝ) = 0) ∨
      (w (n + 1) = w n + step r ∧ (f n : ℝ) = k (w n, r)) ∨
      (w n = w (n + 1) + step r ∧ (f n : ℝ) = -k (w (n + 1), r)) := fun n => by
    refine ⟨r n, ?_⟩
    by_cases h1 : w (n + 1) = w n
    · exact Or.inl ⟨h1, by simp [f, h1]⟩
    by_cases h2 : w (n + 1) = w n + step (r n)
    · exact Or.inr (Or.inl ⟨h2, by simp only [f, if_neg h1, if_pos h2]⟩)
    · exact Or.inr (Or.inr ⟨((hr n).resolve_left h1).resolve_left h2,
        by simp only [f, if_neg h1, if_neg h2, Int.cast_neg]⟩)
  have hdstep : ∀ n, dist (gridPoint h (w n)) (gridPoint h (w (n + 1))) ≤ 2 * h := fun n => by
    rcases hr n with e | e | e
    · rw [e, dist_self]; positivity
    · rw [e, dist_comm]; exact hsb _ _
    · rw [e]; exact hsb _ _
  have hfτ : ∀ n, (f n : ZMod m) = τ (w n) (w (n + 1)) := fun n => by
    have hd : dist (A (w n)) (A (w (n + 1))) < η :=
      hA2 _ _ (hnearw n) (hnearw _) (by linarith [hdstep n])
    have hd' : dist (A (w (n + 1))) (A (w n)) < η := by rwa [dist_comm]
    have hz : ∀ a : ↥F, s a a = 0 := fun a => by
      simpa using hcoc a a a (by simpa using hη) (by simpa using hη) (by simpa using hη)
    by_cases h1 : w (n + 1) = w n
    · simp [f, h1, τ, hz]
    by_cases h2 : w (n + 1) = w n + step (r n)
    · simp only [f, if_neg h1, if_pos h2]
      rw [hk _ _ (hnearw n), ← h2]
    · have h3 := ((hr n).resolve_left h1).resolve_left h2
      simp only [f, if_neg h1, if_neg h2]
      rw [Int.cast_neg, hk _ _ (hnearw _), ← h3]
      simp only [τ]
      rw [neg_eq_iff_add_eq_zero, ← map_add,
        hcoc _ _ _ hd' (by simpa using hη) hd, hz, map_zero]
  have hlk := hz γ hγ hγp hγF _ (contDiff_polygon N fun n => gridPoint h (w n))
    (periodic_polygon fun n => by simp only [hwp n]) hpclose
    (fun a b y hy => polygon_ne_dualSeg hh (fun n => ⟨r n, hr n⟩) hy)
    (∑ j ∈ Finset.range N, f j)
    (by rw [sum_dualCycle_eq_sum hh k hN hwp (fun n => (f n : ℝ)) hf, Int.cast_sum])
  refine ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).2 hlk).symm.trans ?_
  -- compare the walk with the points of the loop at the same times
  let G : ℕ → ↥F := fun j => ⟨γ ((j : ℝ) / N), hγF _⟩
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hvert : ∀ j : ℕ, dist (gridPoint h (w j)) (G j : EuclideanSpace ℝ (Fin 3)) ≤ 6 * h :=
    fun j => by
      have e := polygon_piece hN (fun n => gridPoint h (w n)) j (s := 0)
        (left_mem_Icc.2 zero_le_one)
      simp only [add_zero, Int.cast_natCast, segPath_zero] at e
      rw [← e]
      exact hpclose _
  have hAG : ∀ j : ℕ, dist (A (w j)) (G j) < 36 * h := fun j => by
    rw [Subtype.dist_eq]
    linarith [dist_triangle_left (A (w j) : EuclideanSpace ℝ (Fin 3)) (G j) (gridPoint h (w j)),
      hA _ (hnearw j), hvert j]
  have hpiece : ∀ (j : ℕ), ∀ t ∈ Icc ((j : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N),
      dist (γ t) (G j : EuclideanSpace ℝ (Fin 3)) ≤ 14 * h := fun j t ht => by
    obtain ⟨u, hu, rfl⟩ : ∃ u ∈ Icc (0 : ℝ) 1, t = ((j : ℤ) + u) / N := by
      have h1 := (div_le_iff₀ hN0).1 ht.1
      have h2 := (le_div_iff₀ hN0).1 ht.2
      push_cast at h2 ⊢
      exact ⟨t * N - j, ⟨by linarith, by linarith⟩, by field_simp; ring⟩
    have hp := hpclose (((j : ℤ) + u) / N)
    rw [polygon_piece hN _ _ hu] at hp
    have hs := (convex_closedBall (gridPoint h (w j)) (2 * h)).segment_subset
      (Metric.mem_closedBall_self (by positivity))
      (by rw [Metric.mem_closedBall, dist_comm]; exact hdstep j)
      (segPath_mem (gridPoint h (w j)) (gridPoint h (w (j + 1))) u)
    rw [Metric.mem_closedBall] at hs
    linarith [dist_triangle4 (γ (((j : ℤ) + u) / N))
      (segPath (gridPoint h (w j)) (gridPoint h (w (j + 1))) u) (gridPoint h (w j))
      (G j : EuclideanSpace ℝ (Fin 3)), dist_comm (γ (((j : ℤ) + u) / N))
      (segPath (gridPoint h (w j)) (gridPoint h (w (j + 1))) u), hvert j]
  have hsum : ∑ j ∈ Finset.range N, τ (w j) (w (j + 1)) =
      c (∑ j ∈ Finset.range N, s (G j) (G (j + 1))) := by
    rw [map_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    let g : ℕ → ZMod m := fun j => c (s (A (w j)) (G j))
    have key : ∀ j : ℕ, τ (w j) (w (j + 1)) - c (s (G j) (G (j + 1))) = g j - g (j + 1) := by
      intro j
      have hAA : dist (A (w j)) (A (w (j + 1 : ℕ))) < η :=
        hA2 _ _ (hnearw _) (hnearw _) (by push_cast; linarith [hdstep j])
      have hGG : dist (G j) (G (j + 1)) < 15 * h := by
        rw [Subtype.dist_eq, dist_comm]
        have := hpiece j (((j + 1 : ℕ) : ℝ) / N) ⟨by gcongr; omega, le_rfl⟩
        exact lt_of_le_of_lt this (by linarith)
      have hAG' : dist (A (w j)) (G (j + 1)) < η := by
        linarith [dist_triangle (A (w j)) (G j) (G (j + 1)), hAG j]
      have h1 := hcoc _ _ _ ((hAG j).trans (by linarith)) hAG' (hGG.trans (by linarith))
      have h2 := hcoc _ _ _ hAA hAG' ((hAG (j + 1)).trans (by linarith))
      have := congrArg c (h1.trans h2.symm)
      rw [map_add, map_add] at this
      simp only [τ, g]
      push_cast at this ⊢
      linear_combination -this
    rw [Finset.sum_congr rfl fun j _ => key j, Finset.sum_range_sub' g N]
    have e1 : G N = G 0 := Subtype.ext (by
      simp only [G, Nat.cast_zero, zero_div, div_self hN0.ne']
      simpa using hγp 0)
    have e2 : w (N : ℤ) = w ((0 : ℕ) : ℤ) := by simpa using hwp 0
    simp only [g, e1, e2, sub_self]
  have hext : ∀ t ∈ Icc (0 : ℝ) 1, (P.extend t : EuclideanSpace ℝ (Fin 3)) = γ t := fun t ht => by
    rw [Path.extend_apply _ ht, hP]
  have hGP : ∀ j ≤ N, P.extend ((j : ℝ) / N) = G j := fun j hj => Subtype.ext
    (hext _ ⟨by positivity, (div_le_one hN0).2 (by exact_mod_cast hj)⟩)
  rw [Int.cast_sum, Finset.sum_congr rfl fun (j : ℕ) _ => hfτ (j : ℤ), hsum]
  refine congrArg c ((Finset.sum_congr rfl fun j hj => ?_).trans (hloop P N hN fun j hj t ht => ?_))
  · have := Finset.mem_range.1 hj
    rw [hGP j (by omega), hGP (j + 1) (by omega)]
  · have ht1 : ((j + 1 : ℕ) : ℝ) / N ≤ 1 := (div_le_one hN0).2 (by exact_mod_cast hj)
    rw [Subtype.dist_eq, hGP j (by omega),
      hext t ⟨le_trans (by positivity) ht.1, ht.2.trans ht1⟩]
    exact (hpiece j t ht).trans_lt (by linarith)

end Canon
