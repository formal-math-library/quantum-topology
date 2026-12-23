/-
Cubic distortion of subgroups of infinite index.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.Piece
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.Polygon

/-!
# Cubic distortion

For an element `g` of `B` the axes of the conjugates of a crossing family by the prefixes of a word
for `g` in `K` give a polygon with the same ends as the segment of `g` in `Y`.  As each side has a
part near `B` that is at most quadratic in the word length, the distance in `Y` of two orbit points
of `B` is at most cubic in their distance in `X`.

## Main results

* `LowDimensionalTopology.Lerf.exists_cubic_chains`: cubic distortion of `B`.
-/

open Set Metric.FourPoint

namespace LowDimensionalTopology.Lerf

variable {Y : Type*} [PseudoMetricSpace Y] {δ : ℝ}

variable {K X : Type*} [Group K] [PseudoMetricSpace X] {D D_X : ℝ}
  (φ : K →* (X ≃ᵢ X)) (o : X) {S : Subgroup K} [S.Normal] (ρ : S →* (Y ≃ᵢ Y)) {p : Y}
  (B : Subgroup S)

/-- **Cubic distortion.**  A subgroup of `S` with the bounds on lines and on short elements has
chains in `X` of length cubic in the orbit distance. -/
theorem exists_cubic_chains
    (hδ : ∀ x y z w : Y, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ) (hδ0 : 0 ≤ δ)
    (hseg : ∀ a b : Y, ∃ g : ℝ → Y, g 0 = a ∧ g (dist a b) = b ∧
      ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist (g s) (g t) = |s - t|)
    (hD : ∀ y : Y, ∃ g : S, dist y (ρ g p) ≤ D)
    (hfin : ∀ r : ℝ, {g : S | dist p (ρ g p) ≤ r}.Finite)
    {R₀ : ℝ} (hqc : ∀ a ∈ B, ∀ b ∈ B, ∀ f : ℝ → Y, f 0 = ρ a p →
      f (dist (ρ a p) (ρ b p)) = ρ b p →
      (∀ s ∈ Icc 0 (dist (ρ a p) (ρ b p)), ∀ t ∈ Icc 0 (dist (ρ a p) (ρ b p)),
        dist (f s) (f t) = |s - t|) →
      ∀ t ∈ Icc 0 (dist (ρ a p) (ρ b p)), ∃ c ∈ B, dist (f t) (ρ c p) ≤ R₀)
    (hax : ∀ s : S, s ≠ 1 → ∃ γ ℓ, IsAxis (ρ s) γ ℓ)
    (hsegX : ∀ a b : X, ∃ g : ℝ → X, g 0 = a ∧ g (dist a b) = b ∧
      ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist (g s) (g t) = |s - t|)
    (hDX : ∀ x : X, ∃ g : K, dist x (φ g o) ≤ D_X)
    (hfinX : ∀ r : ℝ, {g : K | dist o (φ g o) ≤ r}.Finite)
    (hgrow : ∀ β : S, β ≠ 1 →
      ∃ ε : ℝ, 0 < ε ∧ ∀ (m : ℕ) (q : X), ε * m ≤ dist q (φ ((β : K) ^ m) q))
    (harc : ∀ R, R₀ ≤ R → ∃ D' : ℝ, ∀ γ : ℝ → Y, (∀ s t, dist (γ s) (γ t) = |s - t|) →
      (∀ b ∈ B, ¬Crosses γ fun t => ρ b (γ t)) →
      (∃ M : ℝ, ∀ t, (∃ b ∈ B, dist (γ t) (ρ b p) ≤ R) → |t| ≤ M) →
      ∀ t₀ t₁, t₀ ≤ t₁ → (∃ b ∈ B, dist (γ t₀) (ρ b p) ≤ R) →
        (∃ b ∈ B, dist (γ t₁) (ρ b p) ≤ R) →
        ∃ τ₀ τ₁ : ℝ, τ₀ ≤ t₀ ∧ t₁ ≤ τ₁ ∧ ∃ b₀ ∈ B, ∃ b₁ ∈ B, dist (ρ b₀ p) (γ τ₀) ≤ D' ∧
          dist (ρ b₁ p) (γ τ₁) ≤ D' ∧ ∀ f : ℝ → X, f 0 = φ b₀ o →
            f (dist (φ b₀ o) (φ b₁ o)) = φ b₁ o →
            (∀ s ∈ Icc 0 (dist (φ b₀ o) (φ b₁ o)), ∀ t ∈ Icc 0 (dist (φ b₀ o) (φ b₁ o)),
              dist (f s) (f t) = |s - t|) →
            ∀ t ∈ Icc 0 (dist (φ b₀ o) (φ b₁ o)), ∃ b ∈ B, dist (f t) (φ b o) ≤ D')
    (hclosed : ∀ T₀ : ℝ, ∃ L : ℝ, ∀ b ∈ B, ∀ γ ℓ, IsAxis (ρ b) γ ℓ →
      (∀ b' ∈ B, ¬Crosses γ fun t => ρ b' (γ t)) →
      (∃ q, dist q (φ b q) ≤ T₀) → ℓ ≤ L)
    (T : Finset K) (hT : ∀ g : K, dist o (φ g o) ≤ 2 * |D_X| + 1 → g ∈ T)
    {α : S} (hα : α ≠ 1) (r : K → ℕ) (F : K → ℕ → S)
    (hr : ∀ x ∈ T, 0 < r x) (hF0 : ∀ x ∈ T, F x 0 = α)
    (hFr : ∀ x ∈ T, F x (r x) = MulAut.conjNormal x α)
    (hnc : ∀ x ∈ T, ∀ i < r x, ∀ m : ℕ, 0 < m → ¬Commute (F x i ^ m) (F x (i + 1)))
    (hcross : ∀ x ∈ T, ∀ i < r x, ∀ w : List K, (∀ y ∈ w, y ∈ T) → ∀ γ γ' ℓ ℓ',
      IsAxis (ρ (MulAut.conjNormal w.prod (F x i))) γ ℓ →
        IsAxis (ρ (MulAut.conjNormal w.prod (F x (i + 1)))) γ' ℓ' → ∃ u a, γ u = γ' a)
    (huncr : ∀ x ∈ T, ∀ i ≤ r x, ∀ k : K, ∀ γ ℓ,
      IsAxis (ρ (MulAut.conjNormal k (F x i))) γ ℓ → ∀ b ∈ B, ¬Crosses γ fun t => ρ b (γ t)) :
    ∃ A : ℝ, ∀ a ∈ ((↑) '' (B : Set S) : Set K), ∀ b ∈ ((↑) '' (B : Set S) : Set K),
      ∃ (n : ℕ) (c : ℕ → K), c 0 = a ∧ c n = b ∧ (∀ i ≤ n, c i ∈ ((↑) '' (B : Set S) : Set K)) ∧
        (n : ℝ) ≤ A * (dist (φ a o) (φ b o) + 1) ^ 3 ∧
        ∀ i < n, dist (φ (c i) o) (φ (c (i + 1)) o) ≤ A := by
  classical
  obtain ⟨M, hM0, hM⟩ := exists_period_step ρ hδ hδ0 hseg hD hfin (MulEquiv.refl S)
  obtain ⟨γα, ℓα, hγα⟩ := hax α hα
  obtain ⟨es, hes⟩ := hD (γα 0)
  rw [dist_comm] at hes
  have hD0 : 0 ≤ D := dist_nonneg.trans hes
  set E := D + M + dist p (ρ es p) with hE
  have hE0 : 0 ≤ E := by positivity
  have hne : ∀ x ∈ T, ∀ i ≤ r x, F x i ≠ 1 := by
    intro x hx i hi h
    rcases hi.lt_or_eq with hlt | rfl
    · exact hnc x hx i hlt 1 one_pos (by simp [h])
    · exact hα (by simpa [hFr x hx] using h)
  -- the constants of the labels and of the pieces
  have hL : ∀ x ∈ T, ∀ i < r x, ∃ C : ℝ, 0 ≤ C ∧ ∀ w : List K, (∀ y ∈ w, y ∈ T) → ∀ γ γ' ℓ ℓ',
      IsAxis (ρ (MulAut.conjNormal w.prod (F x i))) γ ℓ →
      IsAxis (ρ (MulAut.conjNormal w.prod (F x (i + 1)))) γ' ℓ' → ∀ (s : S) (u a : ℝ),
        dist (ρ s p) (γ u) ≤ E → dist (ρ s p) (γ' a) ≤ E →
          dist (φ s o) (φ w.prod o) ≤ C * (w.length + 1) ^ 2 := fun x hx i hi =>
    exists_meet_label φ o ρ hδ hδ0 hseg hD hfin hax T (F x i) (hnc x hx i hi) (hcross x hx i hi) E
  have hP : ∀ β : S, (∃ x ∈ T, ∃ i ≤ r x, β = F x i) ∨ β = α →
      ∃ A : ℝ, 0 ≤ A ∧ ∀ w : List K, (∀ y ∈ w, y ∈ T) → ∀ γ ℓ,
        IsAxis (ρ (MulAut.conjNormal w.prod β)) γ ℓ → ∀ (e e' : S) (t t' Q : ℝ),
          dist (ρ e p) (γ t) ≤ E → dist (ρ e' p) (γ t') ≤ E →
          dist (φ e o) (φ w.prod o) ≤ Q → dist (φ e' o) (φ w.prod o) ≤ Q →
          ∀ u v, u ∈ uIcc t t' → v ∈ uIcc t t' →
            (∃ b ∈ B, dist (γ u) (ρ b p) ≤ R₀ + 2 * δ) →
            (∃ b ∈ B, dist (γ v) (ρ b p) ≤ R₀ + 2 * δ) → |u - v| ≤ A * (w.length + 1 + Q) := by
    intro β hβ
    obtain ⟨hβ1, hu⟩ : β ≠ 1 ∧ (T.Nonempty → ∀ w : List K, ∀ γ ℓ,
        IsAxis (ρ (MulAut.conjNormal w.prod β)) γ ℓ →
          ∀ b ∈ B, ¬Crosses γ fun t => ρ b (γ t)) := by
      rcases hβ with ⟨x, hx, i, hi, rfl⟩ | rfl
      · exact ⟨hne x hx i hi, fun _ w => huncr x hx i hi _⟩
      · refine ⟨hα, fun ⟨x, hx⟩ w => ?_⟩
        have h := huncr x hx 0 (Nat.zero_le _) w.prod
        rwa [hF0 x hx] at h
    have hTne : T.Nonempty := ⟨1, hT 1 (by simpa using by positivity)⟩
    exact exists_piece_bound φ o ρ B hδ hseg hD hfin hqc hδ0 hax T β hsegX hfinX (hgrow β hβ1) harc
      hclosed (fun w _ => hu hTne w) _ E
  choose! CL hCL0 hCL using hL
  choose! AP hAP0 hAP using hP
  set C₁ := ∑ x ∈ T, ∑ i ∈ Finset.range (r x), CL x i
  set C₂ := AP α + ∑ x ∈ T, ∑ i ∈ Finset.range (r x + 1), AP (F x i)
  set C₃ := C₁ + dist o (φ es o) + ∑ x ∈ T, dist o (φ x o)
  have hC₁ : 0 ≤ C₁ := Finset.sum_nonneg fun x hx => Finset.sum_nonneg fun i hi =>
    hCL0 x hx i (Finset.mem_range.1 hi)
  have hsum3 : 0 ≤ ∑ x ∈ T, dist o (φ x o) := Finset.sum_nonneg fun x _ => dist_nonneg
  have hC₃ : 0 ≤ C₃ := by positivity
  have hAP' : ∀ x ∈ T, ∀ i ≤ r x, 0 ≤ AP (F x i) := fun x hx i hi =>
    hAP0 _ (Or.inl ⟨x, hx, i, hi, rfl⟩)
  have hsum2 : 0 ≤ ∑ x ∈ T, ∑ i ∈ Finset.range (r x + 1), AP (F x i) :=
    Finset.sum_nonneg fun x hx => Finset.sum_nonneg fun i hi =>
      hAP' x hx i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  have hCLle : ∀ x ∈ T, ∀ i < r x, CL x i ≤ C₁ := fun x hx i hi =>
    (Finset.single_le_sum (fun j hj => hCL0 x hx j (Finset.mem_range.1 hj))
      (Finset.mem_range.2 hi)).trans (Finset.single_le_sum (fun y hy => Finset.sum_nonneg
        fun j hj => hCL0 y hy j (Finset.mem_range.1 hj)) hx)
  have hAPle : ∀ β, (∃ x ∈ T, ∃ i ≤ r x, β = F x i) ∨ β = α → AP β ≤ C₂ := by
    rintro β (⟨x, hx, i, hi, rfl⟩ | rfl)
    · have h1 := (Finset.single_le_sum (fun j hj => hAP' x hx j (Nat.lt_succ_iff.1
        (Finset.mem_range.1 hj))) (Finset.mem_range.2 (Nat.lt_succ_iff.2 hi))).trans
        (Finset.single_le_sum (fun y hy => Finset.sum_nonneg fun j hj =>
          hAP' y hy j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) hx)
      linarith [hAP0 α (Or.inr rfl)]
    · linarith
  have hC₂ : 0 ≤ C₂ := add_nonneg (hAP0 α (Or.inr rfl)) hsum2
  have : Nonempty Y := ⟨p⟩
  choose! ax len hax' using hax
  obtain ⟨R, hR⟩ := (T.image r).bddAbove
  -- the polygon of a word with value in `B`
  have hpoly : ∀ (g : S), g ∈ B → ∀ w : List K, (∀ y ∈ w, y ∈ T) → w.prod = g →
      dist p (ρ g p) ≤ (R + 1) * (w.length + 1) * (C₂ * ((C₃ + 1) * (w.length + 1) ^ 2) +
        (24 * E + 14 * δ + 6) * ((R + 1) * (w.length + 1))) := by
    intro g hgB w hw hwg
    set n : ℕ := w.length with hn
    set Q := C₃ * ((n : ℝ) + 1) ^ 2 with hQ
    set Δ := C₂ * ((C₃ + 1) * ((n : ℝ) + 1) ^ 2) with hΔ
    have hΔ0 : 0 ≤ Δ := by positivity
    have hn1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := one_le_pow₀ (by simp)
    let Good : ℕ → (ℕ → S) → Prop := fun N v => v 0 = es ∧ ∀ i < N, ∃ (γ : ℝ → Y) (t t' : ℝ),
      (∀ s s', dist (γ s) (γ s') = |s - s'|) ∧
      dist (ρ (v i) p) (γ t) ≤ E ∧ dist (ρ (v (i + 1)) p) (γ t') ≤ E ∧
        ∀ u ∈ uIcc t t', ∀ u' ∈ uIcc t t',
          (∃ c ∈ (fun b => ρ b p) '' (B : Set S), dist (γ u) c ≤ R₀ + 2 * δ) →
          (∃ c ∈ (fun b => ρ b p) '' (B : Set S), dist (γ u') c ≤ R₀ + 2 * δ) → |u - u'| ≤ Δ
    have hside : ∀ (β : S), (∃ x ∈ T, ∃ i ≤ r x, β = F x i) ∨ β = α → β ≠ 1 → ∀ l : List K,
        (∀ y ∈ l, y ∈ T) → l.length ≤ n → ∀ (e e' : S) (t t' : ℝ),
        dist (ρ e p) (ax (MulAut.conjNormal l.prod β) t) ≤ E →
        dist (ρ e' p) (ax (MulAut.conjNormal l.prod β) t') ≤ E →
        dist (φ e o) (φ l.prod o) ≤ Q → dist (φ e' o) (φ l.prod o) ≤ Q →
        ∃ (γ : ℝ → Y) (t t' : ℝ), (∀ s s', dist (γ s) (γ s') = |s - s'|) ∧
          dist (ρ e p) (γ t) ≤ E ∧ dist (ρ e' p) (γ t') ≤ E ∧
          ∀ u ∈ uIcc t t', ∀ u' ∈ uIcc t t',
            (∃ c ∈ (fun b => ρ b p) '' (B : Set S), dist (γ u) c ≤ R₀ + 2 * δ) →
            (∃ c ∈ (fun b => ρ b p) '' (B : Set S), dist (γ u') c ≤ R₀ + 2 * δ) →
              |u - u'| ≤ Δ := by
      intro β hβ hβ1 l hl hln e e' t t' h1 h2 q1 q2
      have hl1 := hax' (MulAut.conjNormal l.prod β) (by simpa using hβ1)
      refine ⟨_, t, t', hl1.dist_eq, h1, h2, fun u hu u' hu' hc hc' => ?_⟩
      simp only [Set.mem_image, exists_exists_and_eq_and, SetLike.mem_coe] at hc hc'
      refine (hAP β hβ l hl _ _ hl1 e e' t t' Q h1 h2 q1 q2 u u' hu hu' hc hc').trans ?_
      have h3 : (l.length : ℝ) + 1 + Q ≤ (C₃ + 1) * ((n : ℝ) + 1) ^ 2 := by
        have h4 : (l.length : ℝ) ≤ n := Nat.cast_le.2 hln
        have h5 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := le_self_pow₀ (by simp) two_ne_zero
        linarith
      exact mul_le_mul (hAPle β hβ) h3 (by positivity) hC₂
    have hprefix : ∀ k, k ≤ n → ∃ N v, N ≤ R * k ∧ Good N v ∧
        (∃ t, dist (ρ (v N) p) (ax (MulAut.conjNormal (w.take k).prod α) t) ≤ E) ∧
        dist (φ (v N) o) (φ (w.take k).prod o) ≤ Q := by
      intro k
      induction k with
      | zero =>
        intro _
        have h0 := hax' (MulAut.conjNormal (w.take 0).prod α) (by simpa using hα)
        obtain ⟨a', ha'⟩ := hM α γα _ ℓα _ hγα (by simpa using h0) 0
        obtain ⟨t, -, ht⟩ := ha' es 0 ⟨le_rfl, by linarith [hγα.pos]⟩ hes
        refine ⟨0, fun _ => es, by simp, ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩,
          ⟨t, ?_⟩, ?_⟩
        · simpa using ht.trans (by linarith [dist_nonneg (x := p) (y := ρ es p)] : M ≤ E)
        · have : dist o (φ es o) ≤ Q :=
            le_trans (show _ ≤ C₃ by linarith) (le_mul_of_one_le_right hC₃ hn1)
          simpa [dist_comm o] using this
      | succ k ih =>
        intro hk
        obtain ⟨N, v, hN, hgood, hlast, hlab⟩ := ih (by omega)
        set l := w.take k with hl
        set x := w[k]'(by omega) with hx
        have hxT : x ∈ T := hw _ (List.getElem_mem _)
        have hlT : ∀ y ∈ l, y ∈ T := fun y hy => hw y (List.mem_of_mem_take hy)
        have hllen : l.length ≤ n := by rw [hl, List.length_take]; omega
        have hinner : ∀ i, i ≤ r x → ∃ N' v', N' ≤ N + i ∧ Good N' v' ∧
            (∃ t, dist (ρ (v' N') p) (ax (MulAut.conjNormal l.prod (F x i)) t) ≤ E) ∧
            dist (φ (v' N') o) (φ l.prod o) ≤ Q ∧
              (0 < i → dist (φ (v' N') o) (φ l.prod o) ≤ C₁ * ((n : ℝ) + 1) ^ 2) := by
          intro i
          induction i with
          | zero =>
            intro _
            exact ⟨N, v, le_rfl, hgood, by rw [hF0 x hxT]; exact hlast,
              hlab, fun h => absurd h (lt_irrefl 0)⟩
          | succ i ih' =>
            intro hi
            obtain ⟨N', v', hN', ⟨hv0, hgood'⟩, ⟨t, ht⟩, hlab', -⟩ := ih' (by omega)
            have a1 := hax' (MulAut.conjNormal l.prod (F x i))
              (by simpa using hne x hxT i (by omega))
            have a2 := hax' (MulAut.conjNormal l.prod (F x (i + 1)))
              (by simpa using hne x hxT (i + 1) hi)
            obtain ⟨u, a, hua⟩ := hcross x hxT i (by omega) l hlT _ _ _ _ a1 a2
            obtain ⟨e, he⟩ := hD (ax (MulAut.conjNormal l.prod (F x i)) u)
            rw [dist_comm] at he
            have hDE : D ≤ E := by linarith [dist_nonneg (x := p) (y := ρ es p)]
            have he' : dist (ρ e p) (ax (MulAut.conjNormal l.prod (F x (i + 1))) a) ≤ E := by
              rw [← hua]; exact he.trans hDE
            have hel : dist (φ e o) (φ l.prod o) ≤ C₁ * ((n : ℝ) + 1) ^ 2 := by
              refine (hCL x hxT i (by omega) l hlT _ _ _ _ a1 a2 e u a (he.trans hDE) he').trans ?_
              refine mul_le_mul (hCLle x hxT i (by omega)) ?_ (by positivity) hC₁
              gcongr
            have hC13 : C₁ * ((n : ℝ) + 1) ^ 2 ≤ Q := mul_le_mul_of_nonneg_right
              (by linarith [dist_nonneg (x := o) (y := φ es o)]) (by positivity)
            refine ⟨N' + 1, Function.update v' (N' + 1) e, by omega, ⟨?_, fun j hj => ?_⟩,
              ⟨a, by simpa using he'⟩, by simpa using hel.trans hC13,
              fun _ => by simpa using hel⟩
            · rw [Function.update_of_ne (by omega)]; exact hv0
            · rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with h | rfl
              · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                exact hgood' j h
              · rw [Function.update_of_ne (by omega), Function.update_self]
                exact hside _ (Or.inl ⟨x, hxT, i, by omega, rfl⟩) (hne x hxT i (by omega)) l hlT
                  hllen _ _ t u ht (he.trans hDE) hlab' (hel.trans hC13)
        obtain ⟨N', v', hN', hgood', ⟨t, ht⟩, -, hlab'⟩ := hinner (r x) le_rfl
        have hrR : r x ≤ R := hR (Finset.mem_coe.2 (Finset.mem_image_of_mem r hxT))
        have htake : (w.take (k + 1)).prod = l.prod * x := by
          rw [List.take_add_one, List.prod_append, List.getElem?_eq_getElem (by omega)]
          simp [hl, hx]
        have hRk : R * (k + 1) = R * k + R := by ring
        refine ⟨N', v', by omega, hgood', ⟨t, ?_⟩, ?_⟩
        · rwa [htake, map_mul, MulAut.mul_apply, ← hFr x hxT]
        · rw [htake, map_mul, IsometryEquiv.mul_apply]
          have hstep : dist o (φ x o) ≤ C₃ - C₁ := by
            linarith [Finset.single_le_sum (fun y _ => dist_nonneg (x := o) (y := φ y o)) hxT,
              dist_nonneg (x := o) (y := φ es o)]
          have hC31 : C₃ - C₁ ≤ (C₃ - C₁) * ((n : ℝ) + 1) ^ 2 :=
            le_mul_of_one_le_right (by linarith [dist_nonneg (x := o) (y := φ x o)]) hn1
          linarith [dist_triangle (φ (v' N') o) (φ l.prod o) (φ l.prod (φ x o)),
            hlab' (hr x hxT), (φ l.prod).dist_eq o (φ x o)]
    obtain ⟨N, v, hN, ⟨hv0, hgood⟩, ⟨t, ht⟩, hlab⟩ := hprefix n le_rfl
    rw [hn, List.take_length, hwg] at ht hlab
    -- the last side joins the label to the translate of the first
    have hge : IsAxis (ρ (MulAut.conjNormal (g : K) α)) (fun u => ρ g (γα u)) ℓα := by
      refine ⟨fun a b => by rw [IsometryEquiv.dist_eq, hγα.dist_eq], hγα.pos, fun u => ?_⟩
      have : (MulAut.conjNormal (g : K) α : S) = g * α * g⁻¹ := Subtype.ext (by simp)
      rw [this, map_mul, map_mul, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, map_inv,
        IsometryEquiv.inv_apply_self, hγα.apply_eq]
    have hgax := hax' (MulAut.conjNormal (g : K) α) (by simpa using hα)
    obtain ⟨a', ha'⟩ := hM (MulAut.conjNormal (g : K) α) _ _ ℓα _ hge (by simpa using hgax) 0
    obtain ⟨t', -, ht'⟩ := ha' (g * es) 0 ⟨le_rfl, by linarith [hγα.pos]⟩
      (by rw [map_mul, IsometryEquiv.mul_apply, IsometryEquiv.dist_eq]; exact hes)
    simp only [MulEquiv.refl_apply] at ht'
    have hlab' : dist (φ (g * es : S) o) (φ (g : K) o) ≤ Q := by
      rw [Subgroup.coe_mul, map_mul, IsometryEquiv.mul_apply, IsometryEquiv.dist_eq, dist_comm]
      exact le_trans (show _ ≤ C₃ by linarith) (le_mul_of_one_le_right hC₃ hn1)
    have hlast := hside α (Or.inr rfl) hα w hw le_rfl (v N) (g * es) t t'
      (by rwa [hwg]) (by rw [hwg]; exact ht'.trans (by
        linarith [dist_nonneg (x := p) (y := ρ es p)]))
      (by rwa [hwg]) (by rw [hwg]; exact hlab')
    obtain ⟨f, hf0, hf1, hf⟩ := hseg p (ρ g p)
    set v' := Function.update v (N + 1) (g * es) with hv'
    have key := dist_le_of_sides hδ hδ0 (Z := (fun b => ρ b p) '' (B : Set S)) (R₀ := R₀) (E := E)
      hΔ0 hf0 hf1 hf
      (fun s hs => by
        obtain ⟨c, hc, hcd⟩ := hqc 1 B.one_mem g hgB f (by simpa using hf0) (by simpa using hf1)
          (by simpa using hf) s (by simpa using hs)
        exact ⟨_, ⟨c, hc, rfl⟩, hcd⟩)
      (n := N) (v := fun i => ρ (v' i) p)
      (by
        simp only [hv', Function.update_of_ne (show (0 : ℕ) ≠ N + 1 by omega), hv0]
        linarith)
      (by
        simp only [hv', Function.update_self, map_mul, IsometryEquiv.mul_apply,
          IsometryEquiv.dist_eq]
        linarith)
      (fun i hi => by
        rcases hi.lt_or_eq with h | rfl
        · simp only [hv', Function.update_of_ne (show i ≠ N + 1 by omega),
            Function.update_of_ne (show i + 1 ≠ N + 1 by omega)]
          exact hgood i h
        · simp only [hv', Function.update_of_ne (show i ≠ i + 1 by omega), Function.update_self]
          exact hlast)
    refine key.trans ?_
    have hNR : (N : ℝ) + 1 ≤ ((R : ℝ) + 1) * ((n : ℝ) + 1) := by
      have : (N : ℝ) ≤ R * n := by exact_mod_cast hN
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n), (Nat.cast_nonneg R : (0 : ℝ) ≤ R)]
    gcongr
  obtain ⟨CX, hCX0, hCX⟩ := exists_dist_le_of_dist_le φ o ρ hfin (2 * |R₀| + 1)
  set C₄ := ((R : ℝ) + 1) * (C₂ * (C₃ + 1) + (24 * E + 14 * δ + 6) * (R + 1)) with hC₄
  have hC₄0 : 0 ≤ C₄ := by positivity
  refine ⟨27 * C₄ + 2 + CX, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  set d := dist (φ (a : K) o) (φ (b : K) o) with hd
  obtain ⟨c, n, hc0, hcn, hcle, hcs⟩ := Group.exists_steps φ hsegX hDX (a : K) (b : K)
  set w := (List.range n).map fun i => (c i)⁻¹ * c (i + 1)
  have hwT : ∀ y ∈ w, y ∈ T := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    exact hT _ (hcs i (List.mem_range.1 hi))
  have hwprod : ∀ k, ((List.range k).map fun i => (c i)⁻¹ * c (i + 1)).prod = (c 0)⁻¹ * c k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => simp [List.range_succ, ih, mul_assoc]
  have hlen : w.length = n := by simp [w]
  have hY := hpoly (a⁻¹ * b) (B.mul_mem (B.inv_mem ha) hb) w hwT (by simp [w, hwprod, hc0, hcn])
  rw [hlen, ← Group.dist_orbit_eq] at hY
  set L := dist (ρ a p) (ρ b p) with hL
  have hd0 : 0 ≤ d := dist_nonneg
  have hn3 : (n : ℝ) + 1 ≤ 3 * (d + 1) := by linarith
  have hn0 : (1 : ℝ) ≤ (n : ℝ) + 1 := by simp
  have hLd : L ≤ 27 * C₄ * (d + 1) ^ 3 := by
    refine hY.trans ?_
    calc ((R : ℝ) + 1) * ((n : ℝ) + 1) * (C₂ * ((C₃ + 1) * ((n : ℝ) + 1) ^ 2) +
          (24 * E + 14 * δ + 6) * (((R : ℝ) + 1) * ((n : ℝ) + 1)))
        ≤ ((R : ℝ) + 1) * ((n : ℝ) + 1) * (C₂ * ((C₃ + 1) * ((n : ℝ) + 1) ^ 2) +
          (24 * E + 14 * δ + 6) * (((R : ℝ) + 1) * ((n : ℝ) + 1) ^ 2)) := by
          gcongr
          exact le_self_pow₀ hn0 two_ne_zero
      _ = C₄ * ((n : ℝ) + 1) ^ 3 := by simp only [hC₄]; ring
      _ ≤ C₄ * (3 * (d + 1)) ^ 3 := by gcongr
      _ = 27 * C₄ * (d + 1) ^ 3 := by ring
  obtain ⟨f, hf0, hf1, hf⟩ := hseg (ρ a p) (ρ b p)
  set m := ⌈L⌉₊ + 1 with hm
  have hmem : ∀ k : ℕ, min (k : ℝ) L ∈ Icc 0 L := fun k =>
    ⟨le_min k.cast_nonneg dist_nonneg, min_le_right _ _⟩
  choose e heB he using fun k : ℕ => hqc a ha b hb f hf0 hf1 hf _ (hmem k)
  let e' : ℕ → S := fun k => if k = 0 then a else if m ≤ k then b else e k
  have he' : ∀ k : ℕ, e' k ∈ B ∧ dist (f (min (k : ℝ) L)) (ρ (e' k) p) ≤ |R₀| := by
    intro k
    simp only [e']
    split_ifs with h0 h1
    · subst h0
      exact ⟨ha, by simp [hL, hf0]⟩
    · have h2 : L ≤ k := (Nat.le_ceil L).trans (by exact_mod_cast (show ⌈L⌉₊ ≤ k by omega))
      refine ⟨hb, ?_⟩
      rw [min_eq_right h2, show f L = ρ b p from hf1, dist_self]
      exact abs_nonneg R₀
    · exact ⟨heB k, (he k).trans (le_abs_self R₀)⟩
  have hd3 : (1 : ℝ) ≤ (d + 1) ^ 3 := one_le_pow₀ (by linarith)
  refine ⟨m, fun k => (e' k : K), by simp [e'], by simp [e', m],
    fun i _ => ⟨e' i, (he' i).1, rfl⟩, ?_, fun i _ => ?_⟩
  · have : (m : ℝ) ≤ L + 2 := by
      rw [hm, Nat.cast_add, Nat.cast_one]
      linarith [Nat.ceil_lt_add_one (dist_nonneg : 0 ≤ L)]
    linarith [mul_nonneg hCX0 (zero_le_one.trans hd3)]
  · refine (hCX _ _ ?_).trans (by linarith [mul_nonneg (by norm_num : (0:ℝ) ≤ 27) hC₄0])
    have h2 := dist_triangle4 (ρ (e' i) p) (f (min (i : ℝ) L)) (f (min ((i + 1 : ℕ) : ℝ) L))
      (ρ (e' (i + 1)) p)
    rw [hf _ (hmem i) _ (hmem (i + 1))] at h2
    have h3 : |min (i : ℝ) L - min ((i + 1 : ℕ) : ℝ) L| ≤ 1 := by
      refine le_trans (abs_min_sub_min_le_max _ _ _ _) ?_
      simp
    linarith [(he' i).2, (he' (i + 1)).2, dist_comm (ρ (e' i) p) (f (min (i : ℝ) L))]

end LowDimensionalTopology.Lerf
