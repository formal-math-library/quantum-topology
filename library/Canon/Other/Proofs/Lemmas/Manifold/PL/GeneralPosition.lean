import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Putting vertices in general position

Some of finitely many points are moved by arbitrarily little so that no moved point lies in the
affine span of few others. Two simplices on such points with few vertices together then meet only
in the hull of their vertices that have not moved, and a moved triangle crosses an old one.

## Main results

* `Canon.exists_generalPosition`
* `Canon.weight_eq_zero_of_generalPosition`
* `Canon.affineSpan_union_eq_top_of_notMem`
-/

open Set Metric

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : Type*}

/-- If a point lies in the span of some points and one more, then it lies in the span of the
former or the one more lies in the span of the former and the point. -/
theorem mem_affineSpan_insert_exchange {S : Set E} {x y : E}
    (h : y ∈ affineSpan ℝ (insert x S)) :
    y ∈ affineSpan ℝ S ∨ x ∈ affineSpan ℝ (insert y S) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · rw [insert_empty_eq, AffineSubspace.mem_affineSpan_singleton] at h
    exact Or.inr (h ▸ mem_affineSpan ℝ (mem_insert _ _))
  refine or_iff_not_imp_left.2 fun hy => ?_
  have key : ∀ (T : Set E) (z : E), p ∈ T →
      (z ∈ affineSpan ℝ T ↔ z - p ∈ Submodule.span ℝ ((· - p) '' T)) := by
    intro T z hpT
    rw [← AffineSubspace.vsub_right_mem_direction_iff_mem (mem_affineSpan ℝ hpT),
      direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ hpT, vsub_eq_sub]
    rfl
  rw [key _ _ (mem_insert_of_mem _ hp), image_insert_eq] at h
  rw [key _ _ (mem_insert_of_mem _ hp), image_insert_eq]
  exact mem_span_insert_exchange h fun h' => hy ((key _ _ hp).2 h')

/-- An affine span of at most as many points as the dimension is not everything. -/
theorem affineSpan_image_ne_top [FiniteDimensional ℝ E] (f : α → E) (A : Finset α)
    (hA : A.card ≤ Module.finrank ℝ E) (h0 : 0 < Module.finrank ℝ E) :
    affineSpan ℝ (f '' A) ≠ ⊤ := by
  classical
  intro htop
  have hne : (f '' (A : Set α)).Nonempty :=
    (affineSpan_nonempty ℝ).1 (by rw [htop]; exact Set.univ_nonempty)
  have hspan := AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ E E htop
  obtain ⟨a, ha⟩ := hne.of_image
  have hle := finrank_vectorSpan_image_finset_le ℝ f A (n := A.card - 1)
    (by have := Finset.card_pos.2 ⟨a, ha⟩; omega)
  rw [Finset.coe_image, hspan, finrank_top] at hle
  omega

/-- **General position.** Some of finitely many points move by less than any given amount so
that no moved point lies in the affine span of at most as many others as the dimension. -/
theorem exists_generalPosition [FiniteDimensional ℝ E] [DecidableEq α] (g : α → E)
    (P M : Finset α) (hM : M ⊆ P) (h0 : 0 < Module.finrank ℝ E) {ε : ℝ} (hε : 0 < ε) :
    ∃ g' : α → E, (∀ x ∉ M, g' x = g x) ∧ (∀ x, dist (g' x) (g x) < ε) ∧
      ∀ x ∈ M, ∀ A ⊆ P, x ∉ A → A.card ≤ Module.finrank ℝ E →
        g' x ∉ affineSpan ℝ (g' '' A) := by
  induction M using Finset.induction_on with
  | empty => exact ⟨g, fun _ _ => rfl, fun _ => by simpa using hε, by simp⟩
  | @insert a M haM ih =>
    obtain ⟨g₁, hfix, hclose, hgen⟩ := ih (Finset.insert_subset_iff.1 hM).2
    let bad : Finset (Finset α) :=
      ((P.erase a).powerset).filter fun A => A.card ≤ Module.finrank ℝ E
    let Z : Set E := ⋃ A ∈ bad, (affineSpan ℝ (g₁ '' A) : Set E)
    have hZ : interior Z = ∅ := by
      suffices H : ∀ B : Finset (Finset α), B ⊆ bad →
          IsClosed (⋃ A ∈ B, (affineSpan ℝ (g₁ '' A) : Set E)) ∧
            interior (⋃ A ∈ B, (affineSpan ℝ (g₁ '' A) : Set E)) = ∅ from (H bad subset_rfl).2
      intro B
      induction B using Finset.induction_on with
      | empty => simp
      | @insert A B hAB ihB =>
        intro hB
        obtain ⟨hAbad, hB'⟩ := Finset.insert_subset_iff.1 hB
        obtain ⟨hc, hi⟩ := ihB hB'
        have hcA : IsClosed (affineSpan ℝ (g₁ '' A) : Set E) :=
          AffineSubspace.closed_of_finiteDimensional _
        rw [Finset.set_biUnion_insert]
        refine ⟨hcA.union hc, ?_⟩
        rw [interior_union_isClosed_of_interior_empty hcA hi]
        refine Set.not_nonempty_iff_eq_empty.1 fun hne =>
          affineSpan_image_ne_top g₁ A (Finset.mem_filter.1 hAbad).2 h0 ?_
        have := affineSpan_eq_top_of_nonempty_interior
          (hne.mono (interior_mono (subset_convexHull ℝ _)))
        rwa [AffineSubspace.affineSpan_coe] at this
    have hball : (ball (g a) ε \ Z).Nonempty := by
      refine Set.sdiff_nonempty.2 fun hsub => ?_
      have := interior_mono hsub
      rw [isOpen_ball.interior_eq, hZ] at this
      exact this (mem_ball_self hε)
    obtain ⟨p, hp, hpZ⟩ := hball
    let g' := Function.update g₁ a p
    have heq : ∀ A : Finset α, a ∉ A → g' '' (A : Set α) = g₁ '' A := fun A hA =>
      Set.image_congr fun y hy => Function.update_of_ne
        (show y ≠ a from fun h => hA (by simpa [h] using hy)) p g₁
    have hnew : ∀ A ⊆ P, a ∉ A → A.card ≤ Module.finrank ℝ E →
        p ∉ affineSpan ℝ (g₁ '' A) := by
      intro A hA haA hcard hmem
      refine hpZ (Set.mem_iUnion₂.2 ⟨A, Finset.mem_filter.2 ⟨Finset.mem_powerset.2
        fun y hy => Finset.mem_erase.2 ⟨fun h => haA (h ▸ hy), hA hy⟩, hcard⟩, hmem⟩)
    refine ⟨g', fun x hx => ?_, fun x => ?_, fun x hx A hA hxA hcard => ?_⟩
    · rw [Finset.mem_insert, not_or] at hx
      simp only [g', Function.update_of_ne hx.1, hfix x hx.2]
    · rcases eq_or_ne x a with rfl | hxa
      · simpa [g'] using hp
      · simpa [g', Function.update_of_ne hxa] using hclose x
    rcases Finset.mem_insert.1 hx with rfl | hxM
    · rw [show g' x = p from Function.update_self .., heq A hxA]
      exact hnew A hA hxA hcard
    have hxa : x ≠ a := fun h => haM (h ▸ hxM)
    rw [show g' x = g₁ x from Function.update_of_ne hxa _ _]
    by_cases haA : a ∈ A
    · intro hmem
      have himg : g' '' (A : Set α) = insert p (g₁ '' ↑(A.erase a)) := by
        conv_lhs => rw [← Finset.insert_erase haA, Finset.coe_insert, image_insert_eq]
        rw [heq _ (Finset.notMem_erase a A)]
        simp [g']
      rw [himg] at hmem
      rcases mem_affineSpan_insert_exchange hmem with h | h
      · exact hgen x hxM _ ((Finset.erase_subset a A).trans hA)
          (fun h => hxA (Finset.mem_of_mem_erase h))
          ((Finset.card_le_card (Finset.erase_subset a A)).trans hcard) h
      · refine hnew (insert x (A.erase a)) ?_ ?_ ?_ ?_
        · exact Finset.insert_subset_iff.2
            ⟨(Finset.insert_subset_iff.1 hM).2 hxM, (Finset.erase_subset a A).trans hA⟩
        · simpa using hxa.symm
        · rw [Finset.card_insert_of_notMem fun h => hxA (Finset.mem_of_mem_erase h),
            Finset.card_erase_add_one haA]
          exact hcard
        · rwa [Finset.coe_insert, image_insert_eq]
    · rw [heq A haA]
      exact hgen x hxM A hA hxA hcard

/-- Two combinations of few points that agree give no weight to a point in general position. -/
theorem weight_eq_zero_of_generalPosition [DecidableEq α] {f : α → E} {P s t : Finset α} {x : α}
    {n : ℕ} (hgen : ∀ A ⊆ P, x ∉ A → A.card ≤ n → f x ∉ affineSpan ℝ (f '' A))
    (hs : s ⊆ P) (ht : t ⊆ P) (hcard : s.card + t.card ≤ n + 1) (hx : x ∈ s) (hxt : x ∉ t)
    {w v : α → ℝ} (hw : ∑ y ∈ s, w y = 1) (hv : ∑ y ∈ t, v y = 1)
    (h : ∑ y ∈ s, w y • f y = ∑ y ∈ t, v y • f y) : w x = 0 := by
  by_contra hne
  let A := s.erase x ∪ t
  have hAc : A.card ≤ n := by
    have h₁ : A.card ≤ (s.erase x).card + t.card := Finset.card_union_le _ _
    have h₂ := Finset.card_erase_add_one hx
    omega
  refine hgen A (Finset.union_subset ((Finset.erase_subset x s).trans hs) ht)
    (by simp [A, hxt]) hAc ?_
  let c : α → ℝ := fun y =>
    (w x)⁻¹ * ((if y ∈ t then v y else 0) - if y ∈ s.erase x then w y else 0)
  have hsum : ∀ φ : α → E,
      ∑ y ∈ A, c y • φ y = (w x)⁻¹ • (∑ y ∈ t, v y • φ y - ∑ y ∈ s.erase x, w y • φ y) := by
    intro φ
    simp only [c, mul_smul, ← Finset.smul_sum, sub_smul, Finset.sum_sub_distrib, ite_smul,
      zero_smul, Finset.sum_ite_mem, A,
      Finset.inter_eq_right.2 Finset.subset_union_right,
      Finset.inter_eq_right.2 Finset.subset_union_left]
  have hsum' : ∑ y ∈ A, c y = 1 := by
    simp only [c, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_mem, A,
      Finset.inter_eq_right.2 Finset.subset_union_right,
      Finset.inter_eq_right.2 Finset.subset_union_left, hv]
    rw [← Finset.add_sum_erase s w hx] at hw
    rw [← eq_sub_iff_add_eq.2 hw]
    exact inv_mul_cancel₀ hne
  have hval : f x = ∑ y ∈ A, c y • f y := by
    rw [hsum f, ← h, ← Finset.add_sum_erase s _ hx, add_sub_cancel_right, smul_smul,
      inv_mul_cancel₀ hne, one_smul]
  rw [hval, ← A.affineCombination_eq_linear_combination f c hsum']
  exact affineCombination_mem_affineSpan_image hsum' (fun i hi hi' => absurd hi hi') f

/-- In space a point off the plane of a triangle spans everything with it. -/
theorem affineSpan_union_eq_top_of_notMem [FiniteDimensional ℝ E] {p : Fin 3 → E} {x : E}
    (hdim : Module.finrank ℝ E = 3) (hp : AffineIndependent ℝ p)
    (hx : x ∉ affineSpan ℝ (range p)) : affineSpan ℝ (insert x (range p)) = ⊤ := by
  have hle : affineSpan ℝ (range p) ≤ affineSpan ℝ (insert x (range p)) :=
    affineSpan_mono ℝ (subset_insert _ _)
  have hne : (affineSpan ℝ (insert x (range p)) : Set E).Nonempty :=
    ⟨x, mem_affineSpan ℝ (mem_insert _ _)⟩
  by_contra htop
  have hdir : (affineSpan ℝ (insert x (range p))).direction ≠ ⊤ := fun h =>
    htop ((AffineSubspace.direction_eq_top_iff_of_nonempty hne).1 h)
  have hlt := Submodule.finrank_lt hdir
  have h2 : Module.finrank ℝ (affineSpan ℝ (range p)).direction = 2 := by
    rw [direction_affineSpan]
    exact hp.finrank_vectorSpan (by simp)
  refine hx ?_
  rw [AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
    (Submodule.eq_of_le_of_finrank_le (AffineSubspace.direction_le hle) (by omega))
    ((affineSpan_nonempty ℝ).2 (range_nonempty p)) hle]
  exact mem_affineSpan ℝ (mem_insert _ _)

end Canon
