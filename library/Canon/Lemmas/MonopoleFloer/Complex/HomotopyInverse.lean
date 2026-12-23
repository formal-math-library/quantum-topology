/-
Equivalences of graded complexes in low degrees have homotopy inverses.
-/
import Canon.Lemmas.MonopoleFloer.Complex.AllDegrees
import Canon.Lemmas.MonopoleFloer.Complex.Cancel

/-!
# Homotopy inverses in low degrees

A map of graded complexes of free modules, which is an isomorphism of the homologies in low degrees,
has a homotopy inverse there.

## Main results

* `MonopoleFloer.IsEquivalenceBelow.exists_inverse`: **the inverse**.
-/

open Finsupp

namespace MonopoleFloer

variable {R : Type*} [CommRing R] {G G' : Type*} {deg : G → ℤ} {deg' : G' → ℤ} {N : ℤ}
  {δ V : Module.End R (G →₀ R)} {δ' V' : Module.End R (G' →₀ R)} {f : (G →₀ R) →ₗ[R] (G' →₀ R)}

/-- A chain of degree `k` is mapped to one of degree `k + j`. -/
theorem HasDegree.apply_mem_eq {j k l : ℤ} (hf : HasDegree deg deg' j f) (hl : k + j = l)
    {x : G →₀ R} (hx : x ∈ supported R R {x | deg x = k}) :
    f x ∈ supported R R {y | deg' y = l} :=
  hf.apply_mem (fun a (ha : deg a = k) b hb => show deg' b = l by rw [hb, ha, hl]) hx

/-- Homogeneous boundaries are boundaries of homogeneous chains. -/
theorem HasDegree.exists_mem_eq {j k l : ℤ} (hf : HasDegree deg deg' j f) (hl : k + j = l)
    {x : G →₀ R} (hx : f x ∈ supported R R {y | deg' y = l}) :
    ∃ z ∈ supported R R {z | deg z = k}, f z = f x := by
  obtain ⟨z, hz, h⟩ := hf.exists_apply_eq (s := {l}) hx
  exact ⟨z, supported_mono (fun a (ha : deg a + j = l) => show deg a = k by omega) hz, h⟩

/-- A part of a chain. -/
private theorem filter_mem {p : G → Prop} [DecidablePred p] (v : G →₀ R) :
    v.filter p ∈ supported R R {z | p z} :=
  fun _ hz => (Finset.mem_filter.1 (support_filter p v ▸ Finset.mem_coe.1 hz)).2

/-- An equivalence in low degrees has a right inverse there, up to homotopy. -/
theorem IsEquivalenceBelow.exists_rightInverse (h : IsGradedComplex deg δ V)
    (h' : IsGradedComplex deg' δ' V') (hf : IsEquivalenceBelow N deg δ V deg' δ' V' f) :
    ∃ (g : (G' →₀ R) →ₗ[R] (G →₀ R)) (s : Module.End R (G' →₀ R)), HasDegree deg' deg 0 g ∧
      HasDegree deg' deg' 1 s ∧ ∀ y ∈ supported R R {y | deg' y < N},
        δ (g y) = g (δ' y) ∧ f (g y) - y = δ' (s y) + s (δ' y) := by
  classical
  -- there are no generators of low degree
  obtain ⟨n₀, hn₀, hlow⟩ : ∃ n₀ ≤ N, ∀ y, n₀ ≤ deg' y := by
    obtain ⟨b, hb⟩ := ((h'.finite N).image deg').bddBelow
    refine ⟨min b N, min_le_right _ _, fun y => ?_⟩
    obtain h1 | h1 := le_total (deg' y) N
    · exact (min_le_left _ _).trans (hb ⟨y, h1, rfl⟩)
    · exact (min_le_right _ _).trans h1
  suffices H : ∀ n : ℤ, n₀ ≤ n → n ≤ N →
      ∃ (g : (G' →₀ R) →ₗ[R] (G →₀ R)) (s : Module.End R (G' →₀ R)), HasDegree deg' deg 0 g ∧
        HasDegree deg' deg' 1 s ∧ ∀ y ∈ supported R R {y | deg' y < n},
          δ (g y) = g (δ' y) ∧ f (g y) - y = δ' (s y) + s (δ' y) from H N hn₀ le_rfl
  intro n hn
  induction n, hn using Int.leInduction with
  | base =>
    refine fun _ => ⟨0, 0, fun _ => zero_mem _, fun _ => zero_mem _, fun y hy => ?_⟩
    obtain rfl : y = 0 := Finsupp.support_eq_empty.1 <| Finset.eq_empty_of_forall_notMem
      fun z hz => (hlow z).not_gt (hy hz)
    simp
  | succ n hn ih =>
    intro hnN
    obtain ⟨g, s, hg, hs, H⟩ := ih (by omega)
    have key (y : G') (hy : deg' y = n) : ∃ (v : G →₀ R) (w : G' →₀ R),
        v ∈ supported R R {x | deg x = n} ∧ w ∈ supported R R {y | deg' y = n + 1} ∧
          δ v = g (δ' (single y 1)) ∧ f v - single y 1 = δ' w + s (δ' (single y 1)) := by
      set b : G' →₀ R := single y 1
      have hb : b ∈ supported R R {y | deg' y = n} := single_mem_supported R _ hy
      have hb' : δ' b ∈ supported R R {y | deg' y = n - 1} :=
        h'.hasDegree_differential.apply_mem_eq (by omega) hb
      obtain ⟨h1, h2⟩ := H (δ' b) (supported_mono (fun z (hz : deg' z = n - 1) =>
        show deg' z < n by omega) hb')
      simp only [h'.differential_apply_differential, map_zero, add_zero] at h1 h2
      have h3 : g (δ' b) ∈ supported R R {x | deg x = n - 1} := hg.apply_mem_eq (by omega) hb'
      have h4 := hf.mem_range _ (supported_mono (fun z (hz : deg z = n - 1) =>
        show deg z < N by omega) h3) h1 ⟨b + s (δ' b), by rw [map_add, ← h2]; abel⟩
      obtain ⟨x₀, hx₀⟩ := h4
      obtain ⟨x, hx, hx'⟩ := h.hasDegree_differential.exists_mem_eq (k := n) (x := x₀) (by omega)
        (hx₀ ▸ h3)
      rw [hx₀] at hx'
      set v₀ := f x - b - s (δ' b)
      have hv₀ : v₀ ∈ supported R R {y | deg' y = n} :=
        sub_mem (sub_mem (hf.hasDegree.apply_mem_eq (by omega) hx) hb)
          (hs.apply_mem_eq (by omega) hb')
      have h5 : δ' v₀ = 0 := by
        rw [map_sub, map_sub, ← hf.map_differential x (supported_mono (fun z (hz : deg z = n) =>
          show deg z ≤ N by omega) hx), hx', ← h2]
        abel
      obtain ⟨x', -, h6, w, h7⟩ := hf.exists_sub_mem_range v₀ (supported_mono
        (fun z (hz : deg' z = n) => show deg' z < N by omega) hv₀) h5
      have h8 := h.hasDegree_differential.map_filter x' n
      have h9 := hf.hasDegree.map_filter x' n
      have h10 := h'.hasDegree_differential.map_filter w (n + 1)
      refine ⟨x - x'.filter fun z => deg z = n, -w.filter fun z => deg' z = n + 1,
        sub_mem hx (filter_mem x'), neg_mem (filter_mem w), ?_, ?_⟩
      · rw [map_sub, h8, h6, filter_zero, sub_zero, hx']
      · rw [map_sub, h9, map_neg, h10, h7, add_zero, add_neg_cancel_right, filter_sub,
          (filter_eq_self_iff (fun y => deg' y = n) v₀).2 fun z hz => hv₀ (mem_support_iff.2 hz)]
        simp only [v₀]
        abel
    choose! v w hv hw hv' hw' using key
    let g₁ := linearCombination R fun y => if deg' y = n then v y else g (single y 1)
    let s₁ := linearCombination R fun y => if deg' y = n then w y else s (single y 1)
    have hg₁ {y : G' →₀ R} (hy : y ∈ supported R R {y | deg' y < n}) : g₁ y = g y :=
      eqOn_supported (fun z (hz : deg' z < n) => by simp [g₁, hz.ne]) hy
    have hs₁ {y : G' →₀ R} (hy : y ∈ supported R R {y | deg' y < n}) : s₁ y = s y :=
      eqOn_supported (fun z (hz : deg' z < n) => by simp [s₁, hz.ne]) hy
    have hδ {z : G'} (hz : deg' z < n + 1) : δ' (single z 1) ∈ supported R R {y | deg' y < n} :=
      supported_mono (fun a (ha : deg' a = deg' z + -1) => show deg' a < n by omega)
        (h'.hasDegree_differential z)
    have hz {z : G'} (hz : deg' z < n + 1) (hzn : deg' z ≠ n) :
        single z (1 : R) ∈ supported R R {y | deg' y < n} :=
      single_mem_supported R _ (show deg' z < n by omega)
    refine ⟨g₁, s₁, fun y => ?_, fun y => ?_, fun y hy => ⟨?_, ?_⟩⟩
    · by_cases hy : deg' y = n
      · simpa [g₁, hy] using hv y hy
      · simpa [g₁, hy] using hg y
    · by_cases hy : deg' y = n
      · simpa [s₁, hy] using hw y hy
      · simpa [s₁, hy] using hs y
    · refine eqOn_supported (f := δ ∘ₗ g₁) (g := g₁ ∘ₗ δ') (fun z h1 => ?_) hy
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hg₁ (hδ h1)]
      by_cases h2 : deg' z = n
      · simpa [g₁, h2] using hv' z h2
      · rw [hg₁ (hz h1 h2), (H _ (hz h1 h2)).1]
    · refine eqOn_supported (f := f ∘ₗ g₁ - .id) (g := δ' ∘ₗ s₁ + s₁ ∘ₗ δ') (fun z h1 => ?_) hy
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply]
      rw [hs₁ (hδ h1)]
      by_cases h2 : deg' z = n
      · simpa [g₁, s₁, h2] using hw' z h2
      · rw [hg₁ (hz h1 h2), hs₁ (hz h1 h2), (H _ (hz h1 h2)).2]

/-- Chains of low degree are mapped to chains of low degree. -/
private theorem apply_mem {j k l : ℤ} (hf : HasDegree deg deg' j f) (hl : k + j ≤ l) {x : G →₀ R}
    (hx : x ∈ supported R R {x | deg x < k}) : f x ∈ supported R R {y | deg' y < l} :=
  hf.apply_mem (fun a (ha : deg a < k) b hb => show deg' b < l by omega) hx

private theorem mono {k l : ℤ} (hl : k ≤ l) {x : G →₀ R} (hx : x ∈ supported R R {x | deg x < k}) :
    x ∈ supported R R {x | deg x < l} :=
  supported_mono (fun a (ha : deg a < k) => show deg a < l by omega) hx

/-- The right inverse is an equivalence. -/
private theorem isEquivalenceBelow_rightInverse (h : IsGradedComplex deg δ V)
    (h' : IsGradedComplex deg' δ' V') (hf : IsEquivalenceBelow N deg δ V deg' δ' V' f)
    {g : (G' →₀ R) →ₗ[R] (G →₀ R)} {s : Module.End R (G' →₀ R)} (hg : HasDegree deg' deg 0 g)
    (H : ∀ y ∈ supported R R {y | deg' y < N},
      δ (g y) = g (δ' y) ∧ f (g y) - y = δ' (s y) + s (δ' y)) :
    IsEquivalenceBelow (N - 1) deg' δ' V' deg δ V g where
  hasDegree := hg
  map_differential y hy := (H y (supported_mono (fun a (ha : deg' a ≤ N - 1) =>
    show deg' a < N by omega) hy)).1.symm
  mem_range y hy h0 hr := by
    obtain ⟨x, hx⟩ := hr
    have h1 := (H y (mono (by omega) hy)).2
    obtain ⟨x', hx', h2⟩ := h.hasDegree_differential.exists_apply_eq (s := Set.Iio (N - 1)) (x := x)
      (hx ▸ apply_mem hg (by omega) hy)
    refine ⟨f x' - s y, ?_⟩
    rw [map_sub, ← hf.map_differential x' (supported_mono (fun a (ha : deg a + -1 < N - 1) =>
      show deg a ≤ N by omega) hx'), h2, hx, sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', h1, h0,
      map_zero, add_zero]
  exists_sub_mem_range x hx h0 := by
    have h1 : δ' (f x) = 0 := by
      rw [← hf.map_differential x (supported_mono (fun a (ha : deg a < N - 1) =>
        show deg a ≤ N by omega) hx), h0, map_zero]
    have h2 := apply_mem hf.hasDegree (l := N) (by omega) hx
    obtain ⟨h3, h4⟩ := H (f x) h2
    refine ⟨f x, apply_mem hf.hasDegree (by omega) hx, h1, hf.mem_range _
      (sub_mem (apply_mem hg (by omega) h2) (mono (by omega) hx)) ?_ ⟨s (f x), ?_⟩⟩
    · rw [map_sub, h3, h1, map_zero, h0, sub_zero]
    · rw [map_sub, h4, h1, map_zero, add_zero]
  map_action y hy h0 := by
    obtain ⟨h1, h2⟩ := H y (mono (by omega) hy)
    have hVδ (x : G →₀ R) : V (δ x) = δ (V x) := LinearMap.congr_fun h.commute.eq x
    have hVδ' (y : G' →₀ R) : V' (δ' y) = δ' (V' y) := LinearMap.congr_fun h'.commute.eq y
    obtain ⟨h3, h4⟩ := H (V' y) (apply_mem h'.hasDegree_action (by omega) hy)
    rw [← hVδ', h0, map_zero, map_zero] at h3 h4
    rw [h0, map_zero] at h1 h2
    have h5 := apply_mem hg (l := N) (by omega) hy
    obtain ⟨w, hw⟩ := hf.map_action (g y) h5 h1
    refine hf.mem_range _ (sub_mem (apply_mem hg (k := N) (by omega) (apply_mem h'.hasDegree_action
      (by omega) hy)) (apply_mem h.hasDegree_action (by omega) h5)) ?_
      ⟨s (V' y) - V' (s y) - w, ?_⟩
    · rw [map_sub, h3, ← hVδ, h1, map_zero, sub_zero]
    · have h6 := congrArg V' h2
      simp only [map_sub, add_zero, hw, ← hVδ'] at h4 h6 ⊢
      rw [← h4, ← h6]
      abel

/-- **Equivalences in low degrees have homotopy inverses.** -/
theorem IsEquivalenceBelow.exists_inverse (h : IsGradedComplex deg δ V)
    (h' : IsGradedComplex deg' δ' V') (hf : IsEquivalenceBelow N deg δ V deg' δ' V' f) :
    ∃ (g : (G' →₀ R) →ₗ[R] (G →₀ R)) (s : Module.End R (G →₀ R)) (s' : Module.End R (G' →₀ R)),
      IsEquivalenceBelow (N - 1) deg' δ' V' deg δ V g ∧ HasDegree deg deg 1 s ∧
        HasDegree deg' deg' 1 s' ∧
        (∀ x ∈ supported R R {x | deg x < N - 1}, g (f x) - x = δ (s x) + s (δ x)) ∧
        ∀ y ∈ supported R R {y | deg' y < N - 1}, f (g y) - y = δ' (s' y) + s' (δ' y) := by
  obtain ⟨g, s', hg, hs', H⟩ := hf.exists_rightInverse h h'
  have hgf := isEquivalenceBelow_rightInverse h h' hf hg H
  obtain ⟨f₂, k, hf₂, hk, H₂⟩ := hgf.exists_rightInverse h' h
  refine ⟨g, k + g ∘ₗ s' ∘ₗ f₂ - g ∘ₗ f ∘ₗ k, s', hgf, ?_, hs', fun x hx => ?_, fun y hy =>
    (H y (supported_mono (fun a (ha : deg' a < N - 1) => show deg' a < N by omega) hy)).2⟩
  · refine fun x => sub_mem (add_mem (hk x) ?_) ?_
    · exact hg.apply_mem_eq (by omega) (hs'.apply_mem_eq rfl (hf₂ x))
    · exact hg.apply_mem_eq (by omega) (hf.hasDegree.apply_mem_eq rfl (hk x))
  · obtain ⟨h1, h2⟩ := H₂ x hx
    have h3 := apply_mem hf₂ (l := N - 1) (by omega) hx
    obtain ⟨h4, h5⟩ := H (f₂ x) (mono (by omega) h3)
    have h6 := apply_mem hk (l := N) (by omega) hx
    obtain ⟨h7, -⟩ := H (s' (f₂ x)) (apply_mem hs' (by omega) h3)
    obtain ⟨h8, -⟩ := H (f (k x)) (apply_mem hf.hasDegree (by omega) h6)
    have h9 := hf.map_differential (k x) (supported_mono (fun a (ha : deg a < N) => ha.le) h6)
    have h10 := congrArg g h5
    have h11 := congrArg (g ∘ₗ f) h2
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_sub, map_add, h9,
      h1, ← h7, ← h8] at h10 h11 ⊢
    linear_combination (norm := abel) h10 - h11 + h2

end MonopoleFloer
