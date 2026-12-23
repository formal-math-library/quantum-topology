/-
Two-sided connected closed sets in a retract of a simply connected space.
-/
import Canon.Lemmas.Topology.Grid.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Separation.Lemmas
import Mathlib.Topology.UrysohnsLemma

/-!
# Side functions in retracts of simply connected spaces

Let `B` be a retract of a simply connected space and `ℓ` a connected closed subset of `B` that
near itself in `B` is the zero set of a function `h`.  The map to the circle that turns once where
`h` changes its sign has a real lift on `B`, so some function on `B` vanishes exactly on `ℓ` and
has the sign of `h` near it.  A preconnected set stays so without a set that near each of
its points leaves a preconnected piece.

## Main results

* `IsPreconnected.sdiff_of_forall_exists_nhds`
* `Set.IsRetractOf.exists_sideFunction`
-/

open Set Filter Topology

/-- A preconnected set stays preconnected without a set that near each of its points leaves
a nonempty preconnected part in every small neighbourhood. -/
theorem IsPreconnected.sdiff_of_forall_exists_nhds {X : Type*} [TopologicalSpace X] {A Z : Set X}
    (hA : IsPreconnected A)
    (h : ∀ z ∈ A ∩ Z, ∀ U ∈ 𝓝 z, ∃ W ∈ 𝓝 z, W ⊆ U ∧ IsPreconnected ((W ∩ A) \ Z) ∧
      ((W ∩ A) \ Z).Nonempty) :
    IsPreconnected (A \ Z) := by
  classical
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv huv huv0
  -- near a point of `Z` the rest lies in one of the open sets
  let near : Set X → Set X := fun w => {z | ∀ᶠ y in 𝓝 z, y ∈ A \ Z → y ∈ w}
  have hnear : ∀ w, IsOpen (near w) := fun w => isOpen_setOfPred_eventually_nhds
  have hsub : A ⊆ near u ∪ near v := by
    intro z hz
    by_cases hzZ : z ∈ Z
    · obtain ⟨W, hW, -, hWc, -⟩ := h z ⟨hz, hzZ⟩ univ univ_mem
      refine (isPreconnected_iff_subset_of_disjoint.1 hWc u v hu hv
        (fun y hy => huv ⟨hy.1.2, hy.2⟩)
        (subset_empty_iff.1 fun y hy => huv0.subset ⟨⟨hy.1.1.2, hy.1.2⟩, hy.2⟩)).imp ?_ ?_ <;>
      · intro hW'
        exact Filter.mem_of_superset hW fun y hy hy' => hW' ⟨⟨hy, hy'.1⟩, hy'.2⟩
    · exact (huv ⟨hz, hzZ⟩).imp (fun h' => Filter.mem_of_superset (hu.mem_nhds h') fun y hy _ => hy)
        fun h' => Filter.mem_of_superset (hv.mem_nhds h') fun y hy _ => hy
  refine (isPreconnected_iff_subset_of_disjoint.1 hA (near u) (near v) (hnear u) (hnear v) hsub
    ?_).imp (fun hu' y hy => (hu' hy.1).self_of_nhds hy) fun hv' y hy => (hv' hy.1).self_of_nhds hy
  refine subset_empty_iff.1 fun z ⟨hz, hzu, hzv⟩ => ?_
  by_cases hzZ : z ∈ Z
  · obtain ⟨W, -, hWsub, -, y, ⟨hyW, hyA⟩, hyZ⟩ := h z ⟨hz, hzZ⟩ _ (hzu.and hzv)
    have hy : y ∈ (A \ Z) ∩ (u ∩ v) :=
      ⟨⟨hyA, hyZ⟩, (hWsub hyW).1 ⟨hyA, hyZ⟩, (hWsub hyW).2 ⟨hyA, hyZ⟩⟩
    exact (huv0.subset hy).elim
  · exact huv0.subset ⟨⟨hz, hzZ⟩, hzu.self_of_nhds ⟨hz, hzZ⟩, hzv.self_of_nhds ⟨hz, hzZ⟩⟩

/-- **Side functions.**  In a retract `B` of a simply connected space a connected closed set `ℓ`
that is the zero set of `h` in `B` near itself is the zero set in `B` of a function with the sign
of `h` near it. -/
theorem Set.IsRetractOf.exists_sideFunction {X : Type*} [TopologicalSpace X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [NormalSpace X] {B : Set X}
    (hB : B.IsRetractOf univ) (hBc : IsClosed B) {ℓ O : Set X} (hℓ : IsPreconnected ℓ)
    (hℓne : ℓ.Nonempty) (hℓc : IsClosed ℓ) (hℓB : ℓ ⊆ B) (hO : IsOpen O) (hℓO : ℓ ⊆ O)
    {h : X → ℝ} (hh : Continuous h) (hzero : ∀ x ∈ B ∩ O, h x = 0 ↔ x ∈ ℓ) :
    ∃ s : X → ℝ, ContinuousOn s B ∧ (∀ x ∈ B, s x = 0 ↔ x ∈ ℓ) ∧
      ∀ y ∈ ℓ, ∀ᶠ x in 𝓝[B] y, SignType.sign (s x) = SignType.sign (h x) := by
  classical
  obtain ⟨-, r, hr, hrB, hrfix⟩ := hB
  obtain ⟨O', hO', hℓO', hO'O⟩ := normal_exists_closure_subset hℓc hO hℓO
  obtain ⟨ω, hω0, hω1, hω01⟩ := exists_continuous_zero_one_of_isClosed hO'.isClosed_compl hℓc
    (disjoint_left.2 fun x hx hx' => hx (hℓO' hx'))
  let φ : X → ℝ := fun x => h x / (|h x| + ω x)
  -- the denominator on the piece
  have hden : ∀ x ∈ B ∩ O, 0 < |h x| + ω x := by
    intro x hx
    rcases eq_or_ne (h x) 0 with h0 | h0
    · rw [hω1 ((hzero x hx).1 h0), Pi.one_apply]
      positivity
    · exact add_pos_of_pos_of_nonneg (abs_pos.2 h0) (hω01 x).1
  have hφ : ContinuousOn φ (B ∩ O) :=
    hh.continuousOn.div (hh.abs.add ω.continuous).continuousOn fun x hx => (hden x hx).ne'
  have hφℓ : ∀ y ∈ ℓ, φ y = 0 := fun y hy => by
    simp [φ, (hzero y ⟨hℓB hy, hℓO hy⟩).2 hy]
  let θ : X → Circle := fun x => if x ∈ O' then Circle.exp (Real.pi * φ x) else Circle.exp Real.pi
  have hfar : ∀ x ∈ B ∩ O, x ∉ O' → Circle.exp (Real.pi * φ x) = Circle.exp Real.pi := by
    intro x hx hx'
    have h0 : h x ≠ 0 := fun h0 => hx' (hℓO' ((hzero x hx).1 h0))
    simp only [φ, hω0 hx', Pi.zero_apply, add_zero]
    rcases h0.lt_or_gt with hlt | hgt
    · rw [abs_of_neg hlt, div_neg, div_self h0, mul_neg, mul_one, Circle.exp_eq_exp]
      exact ⟨-1, by push_cast; ring⟩
    · rw [abs_of_pos hgt, div_self h0, mul_one]
  have hθ : ContinuousOn θ B := by
    have hcov : B = B ∩ closure O' ∪ B \ O' := by
      ext x
      refine ⟨fun hx => ?_, fun hx => hx.elim And.left And.left⟩
      by_cases hx' : x ∈ O'
      exacts [.inl ⟨hx, subset_closure hx'⟩, .inr ⟨hx, hx'⟩]
    rw [hcov]
    refine ContinuousOn.union_of_isClosed ?_
      (continuousOn_const.congr fun x hx => if_neg hx.2) (hBc.inter isClosed_closure)
      (hBc.sdiff hO')
    refine ((Circle.exp.continuous.comp_continuousOn ((continuousOn_const (c := Real.pi)).mul hφ)).mono
      fun x hx => ⟨hx.1, hO'O hx.2⟩).congr fun x hx => ?_
    by_cases hx' : x ∈ O'
    · exact if_pos hx'
    · exact (if_neg hx').trans (hfar x ⟨hx.1, hO'O hx.2⟩ hx').symm
  obtain ⟨y₀, hy₀⟩ := hℓne
  have hθℓ : ∀ y ∈ ℓ, θ y = 1 := fun y hy => by
    rw [show θ y = _ from if_pos (hℓO' hy), hφℓ y hy, mul_zero, Circle.exp_zero]
  let F : C(X, Circle) := ⟨θ ∘ r, hθ.comp_continuous (continuousOn_univ.1 hr) fun x => hrB trivial⟩
  obtain ⟨Θ, ⟨hΘ0, hΘ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts F y₀ 0
    (by show Circle.exp 0 = θ (r y₀); rw [hrfix (hℓB hy₀), id, hθℓ y₀ hy₀, Circle.exp_zero])
  have hexp : ∀ x ∈ B, Circle.exp (Θ x) = θ x := fun x hx =>
    (congrFun hΘ x).trans (congrArg θ (hrfix hx))
  -- a continuous function with values in `2πℤ` is constant near and along connected sets
  have hdisc : ∀ {S : Set X} {f : X → ℝ}, IsPreconnected S → ContinuousOn f S →
      (∀ x ∈ S, Circle.exp (f x) = 1) → ∀ a ∈ S, ∀ b ∈ S, f a = f b := by
    intro S f hS hf hf1
    have hmaps : MapsTo f S (range fun m : ℤ => (m : ℝ) * (2 * Real.pi)) := fun x hx =>
      ⟨_, (Circle.exp_eq_one.1 (hf1 x hx)).choose_spec.symm⟩
    intro a ha b hb
    exact Set.Countable.isTotallyDisconnected (X := ℝ) (Set.countable_range _) _
      (image_subset_iff.2 hmaps) (hS.image f hf)
      (mem_image_of_mem f ha) (mem_image_of_mem f hb)
  have hΘℓ : ∀ y ∈ ℓ, Θ y = 0 := fun y hy => by
    rw [← hΘ0]
    exact hdisc hℓ Θ.continuous.continuousOn (fun x hx => (hexp x (hℓB hx)).trans (hθℓ x hx))
      y hy y₀ hy₀
  refine ⟨Θ, Θ.continuous.continuousOn, fun x hx => ⟨fun h0 => ?_, hΘℓ x⟩, fun y hy => ?_⟩
  · have h1 := hexp x hx
    rw [h0, Circle.exp_zero] at h1
    by_cases hx' : x ∈ O'
    · have hxO : x ∈ O := hO'O (subset_closure hx')
      rw [show θ x = _ from if_pos hx', eq_comm, Circle.exp_eq_one] at h1
      obtain ⟨m, hm⟩ := h1
      have hbound : |φ x| ≤ 1 := by
        rw [abs_div, abs_of_pos (hden x ⟨hx, hxO⟩), div_le_one (hden x ⟨hx, hxO⟩)]
        linarith [(hω01 x).1]
      have hφm : φ x = 2 * m := mul_left_cancel₀ Real.pi_ne_zero (by rw [hm]; ring)
      have hm0 : m = 0 := by
        obtain ⟨h1, h2⟩ := abs_le.1 hbound
        rw [hφm] at h1 h2
        have : (-1 : ℤ) ≤ 2 * m ∧ 2 * m ≤ 1 := ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
        omega
      refine (hzero x ⟨hx, hxO⟩).1 ?_
      rw [hm0, Int.cast_zero, mul_zero, div_eq_zero_iff] at hφm
      exact hφm.resolve_right (hden x ⟨hx, hxO⟩).ne'
    · rw [show θ x = _ from if_neg hx'] at h1
      have h2 := congrArg (fun z : Circle => (z : ℂ)) h1
      simp only [Circle.coe_one, Circle.coe_exp, Complex.exp_pi_mul_I] at h2
      norm_num at h2
  · have hcont : ContinuousWithinAt (fun x => Θ x - Real.pi * φ x) (B ∩ O) y :=
      (Θ.continuous.continuousOn.sub ((continuousOn_const (c := Real.pi)).mul hφ)) y ⟨hℓB hy, hℓO hy⟩
    have hsmall : ∀ᶠ x in 𝓝[B ∩ O] y, |Θ x - Real.pi * φ x| < 2 * Real.pi :=
      hcont.abs.eventually_lt_const (by simp [hΘℓ y hy, hφℓ y hy, Real.pi_pos])
    have heq : 𝓝[B ∩ O] y = 𝓝[B] y :=
      nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds (hℓO hy)))
    rw [heq] at hsmall
    filter_upwards [hsmall, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hO'.mem_nhds (hℓO' hy))] with x hx hxB hxO'
    have h1 : Circle.exp (Θ x - Real.pi * φ x) = 1 := by
      rw [Circle.exp_sub, hexp x hxB, show θ x = _ from if_pos hxO', div_self']
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h1
    have hm0 : m = 0 := by
      rw [hm, abs_mul, abs_of_pos Real.two_pi_pos, mul_lt_iff_lt_one_left Real.two_pi_pos] at hx
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast hx)
    have hden' := hden x ⟨hxB, hO'O (subset_closure hxO')⟩
    rw [show Θ x = Real.pi * φ x by rw [hm0] at hm; push_cast at hm; linarith]
    simp only [φ]
    rw [sign_mul, sign_pos Real.pi_pos, one_mul, div_eq_mul_inv, sign_mul,
      sign_pos (inv_pos.2 hden'), mul_one]
