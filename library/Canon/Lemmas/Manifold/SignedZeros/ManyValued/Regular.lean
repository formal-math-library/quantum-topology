/-
The number of zeros of a many-valued map with regular branches.
-/
import Canon.Lemmas.Manifold.SignedZeros.ManyValued.Number

/-!
# Regular zeros of a many-valued map

At an isolated zero through which smooth branches of an `N`-valued map go, each with an invertible
derivative, the number of zeros is the sum of their signs.

## Main result

* `SignedZeros.IsOrientedAtlas.hasManyNumber_of_regular`: the number at a regular zero.
-/

open Filter Metric Set
open scoped Topology

noncomputable section

namespace SignedZeros

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
  {κ : X → OpenPartialHomeomorph X E} {F : X → Fin N → E} {V : Set X} {x₀ : X}

/-- **Regular zeros**: at an isolated zero near which the values are smooth maps with an invertible
derivative the number is the sum of their signs. -/
theorem IsOrientedAtlas.hasManyNumber_of_regular [FiniteDimensional ℝ E] [T2Space X]
    (hκ : IsOrientedAtlas κ) (hV : IsOpen V) (hx₀ : x₀ ∈ V)
    (h0 : ∀ x ∈ V, ∀ k, F x k = 0 → x = x₀) (hF : ∀ x ∈ V, IsManyContinuousAt F x)
    {g : Fin N → X → E} (hg : ∀ k, F x₀ k = 0 →
      (∀ᶠ x in 𝓝 x₀, SmoothAt κ (g k) x) ∧ g k x₀ = 0 ∧ jacobianSign κ (g k) x₀ ≠ 0)
    (hFg : ∀ᶠ x in 𝓝 x₀, ∃ π : Equiv.Perm (Fin N), ∀ k, F x₀ k = 0 → F x (π k) = g k x) :
    HasManyNumber κ V F (∑ᶠ (k) (_ : F x₀ k = 0), jacobianSign κ (g k) x₀) := by
  classical
  obtain ⟨m, hm, hπ⟩ := (hF x₀ hx₀).eventually_exists_branches
    (fun k hk => ⟨hκ.continuousAt (hg k hk).1.self_of_nhds, (hg k hk).2.1⟩) hFg
  have hsm : ∀ᶠ x in 𝓝 x₀, ∀ k, F x₀ k = 0 → SmoothAt κ (g k) x := eventually_all.2 fun k => by
    by_cases hk : F x₀ k = 0
    · exact (hg k hk).1.mono fun x hx _ => hx
    · simp [hk]
  obtain ⟨K, hK, hxK, hKW⟩ := hκ.exists_isCompact_between isCompact_singleton
    (isOpen_interior (s := V ∩ {x | _})) (singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2
      (inter_mem (hV.mem_nhds hx₀) (hπ.and hsm))))
  have hKV : K ⊆ V := fun x hx => (interior_subset (hKW hx)).1
  have hKπ : ∀ x ∈ K, ∃ π : Equiv.Perm (Fin N), ∀ k, (F x₀ k = 0 → F x (π k) = g k x) ∧
      (F x₀ k ≠ 0 → m ≤ ‖F x (π k)‖) := fun x hx => (interior_subset (hKW hx)).2.1
  have hKs : ∀ x ∈ K, ∀ k, F x₀ k = 0 → SmoothAt κ (g k) x :=
    fun x hx => (interior_subset (hKW hx)).2.2
  have hzero : ∀ x ∈ K, ∀ k, F x₀ k = 0 → g k x = 0 → x = x₀ := fun x hx k hk hgk => by
    obtain ⟨π, h⟩ := hKπ x hx
    exact h0 x (hKV hx) (π k) (((h k).1 hk).trans hgk)
  obtain ⟨m', hm', hmF⟩ := exists_pos_le_norm_many (hK.diff isOpen_interior)
    (fun x hx => hF x (hKV hx.1)) fun x hx k hk => hx.2 (h0 x (hKV hx.1) k hk ▸ hxK rfl)
  refine ⟨K, min m m', hK, hKV, fun x hx k hk => h0 x hx k hk ▸ hxK rfl, lt_min hm hm',
    fun f hf hfr hfF => ?_⟩
  -- the branches of the smooth map
  let b (k : Fin N) (x : X) : E := f (g k x) x
  have hb : ∀ x ∈ K, ∀ k l, F x₀ k = 0 → F x l = g k x → f (F x l) =ᶠ[𝓝 x] b k :=
    fun x hx k l hk hl => by
      have h1 : Tendsto (fun y => (g k y, y)) (𝓝 x) (𝓝 (F x l, x)) := by
        rw [hl]
        exact (hκ.continuousAt (hKs x hx k hk)).prodMk_nhds continuousAt_id
      exact (h1.eventually (hf x hx l).2).mono fun y hy => hy.symm
  let A : Finset (Fin N) := {k | F x₀ k = 0}
  have hA {k} : k ∈ A ↔ F x₀ k = 0 := Finset.mem_filter_univ k
  have h1 : ∀ x ∈ K, ∑ k, zeroSign κ (f (F x k)) x = ∑ k ∈ A, zeroSign κ (b k) x :=
    fun x hx => by
      obtain ⟨π, hπ⟩ := hKπ x hx
      rw [← Equiv.sum_comp π, ← Finset.sum_subset (Finset.subset_univ A) fun k _ hk => ?_]
      · exact Finset.sum_congr rfl fun k hk =>
          hκ.zeroSign_congr (hb x hx k _ (hA.1 hk) ((hπ k).1 (hA.1 hk)))
      · refine zeroSign_of_ne fun h2 => ?_
        have h3 := hfF x hx (π k)
        rw [h2, zero_sub, norm_neg] at h3
        exact (h3.trans_le (min_le_left _ _)).not_ge ((hπ k).2 fun h => hk (hA.2 h))
  have hfin := hκ.finite_zeros_many hK (fun x hx => hF x (hKV hx)) hf hfr
  have h2 : ∀ k ∈ A, count κ (b k) K = jacobianSign κ (g k) x₀ := fun k hk => by
    have hk0 := hA.1 hk
    have h3 : K ∩ g k ⁻¹' {0} = {x₀} := subset_antisymm
      (fun x hx => hzero x hx.1 k hk0 hx.2)
      (singleton_subset_iff.2 ⟨interior_subset (hxK rfl), (hg k hk0).2.1⟩)
    rw [hκ.count_eq_of_segment hK (f := b k) (g := g k) (fun x hx => ?_)
      (fun x hx => hKs x hx k hk0) (fun x hx s hs h => ?_) (fun x hx h => ?_) fun x hx h => ?_,
      count, h3, finsum_mem_singleton]
    · obtain ⟨π, hπ⟩ := hKπ x hx
      exact (hκ.smoothAt_congr (hb x hx k _ hk0 ((hπ k).1 hk0))).1 (hf x hx (π k)).1.self_of_nhds
    · obtain ⟨π, hπ⟩ := hKπ x hx
      by_contra hxK'
      have h4 := hfF x hx (π k)
      have h5 := hmF x ⟨hx, hxK'⟩ (π k)
      rw [(hπ k).1 hk0] at h4 h5
      have h6 := (convex_ball (g k x) m').add_smul_sub_mem
        (mem_ball_iff_norm.2 (h4.trans_le (min_le_right _ _))) (mem_ball_self hm') hs
      rw [h, mem_ball_iff_norm, zero_sub, norm_neg] at h6
      exact h6.not_ge h5
    · obtain ⟨π, hπ⟩ := hKπ x hx
      have h4 := hb x hx k _ hk0 ((hπ k).1 hk0)
      rw [← hκ.jacobianSign_congr h4]
      exact hfr x hx _ (h4.eq_of_nhds.trans h)
    · rw [hzero x hx k hk0 h]
      exact (hg k hk0).2.2
  rw [manyCount, finsum_mem_congr rfl h1, finsum_mem_sum_comm,
    finsum_cond_eq_sum_of_cond_iff (t := A) _ fun _ => hA.symm]
  · exact Finset.sum_congr rfl fun k hk => (count_eq_finsum _ _).symm.trans (h2 k hk)
  · refine fun k hk => hfin.subset fun x hx => ⟨hx.1, ?_⟩
    obtain ⟨π, hπ⟩ := hKπ x hx.1
    refine ⟨π k, (hb x hx.1 k _ (hA.1 hk) ((hπ k).1 (hA.1 hk))).eq_of_nhds.trans ?_⟩
    exact by_contra fun h => hx.2 (zeroSign_of_ne h)

end SignedZeros
