import Canon.Lemmas.SmallIndexSubfactors.Enumeration.AssociativityLattice
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.LevelEquations
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.Stability.Popa
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.Stability.TailDuality

/-!
# The weed B at every index above four

By principal graph stability an extension of a translate of the weed B is stable and finite above
depth `n + 2`, where `n` is the branch depth. Duality exchanges the two vertices of depth `n + 2`
that continue in the first graph and fixes those of the second. Associativity forbids such tails
to end, so there is no such extension, whatever the index above four. The same holds for B with
the opposite dual data: continuing vertices fixed in the first graph, exchanged in the second.

## Main results

* `SmallIndexSubfactors.false_of_stable_fixed_card_ne`: the criterion for a standard λ-lattice.
* `SmallIndexSubfactors.exists_stable_fixed_card_ne_of_weedB`: the tail of B, with either dual
  data, meets the criterion.
-/

open LambdaLattice Subfactor.Gap SmallIndexSubfactors.Enumeration

namespace SmallIndexSubfactors

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

open Classical in
/-- Past the branch point there is no even stable depth with edges of one pair of weights at which
the numbers of self-dual vertices with an edge up differ in the two graphs. -/
theorem false_of_stable_fixed_card_ne (hst : L.IsStandard) (hd : 2 < L.modulus) {n k : ℕ}
    (hn : 2 ≤ n) (hnk : n ≤ k) (hk : Even k) (hchain : L.wgraph.IsChain n)
    (hnot : ¬ L.wgraph.IsChain (n + 1)) (h : IsStableDepth L.wgraph k)
    (h' : IsStableDepth L.dual.wgraph k) {c e : ℝ}
    (hu : ∀ v w, L.wgraph.depth v = k → L.wgraph.depth w = k + 1 → L.wgraph.adj v w ≠ 0 →
      L.wgraph.wt v = c ∧ L.wgraph.wt w = e)
    (hu' : ∀ v w, L.dual.wgraph.depth v = k → L.dual.wgraph.depth w = k + 1 →
      L.dual.wgraph.adj v w ≠ 0 → L.dual.wgraph.wt v = c ∧ L.dual.wgraph.wt w = e)
    (hne : ((L.wgraph.level k).filter fun x => (depthMatching L hst).leftMap x = x ∧
        ∃ y, L.wgraph.depth y = k + 1 ∧ L.wgraph.adj x y ≠ 0).card ≠
      ((L.dual.wgraph.level k).filter fun x => (depthMatching L hst).rightMap x = x ∧
        ∃ y, L.dual.wgraph.depth y = k + 1 ∧ L.dual.wgraph.adj x y ≠ 0).card) : False := by
  obtain ⟨p, hp, hp1, hroot, hall, -, -⟩ := popa_stability hst hd hn hnk hchain hnot h h'
  have hG := L.isGraded_wgraph hst
  have hG' : L.dual.wgraph.IsGraded L.modulus := by
    have := L.dual.isGraded_wgraph (L.dual_isStandard hst)
    rwa [L.dual_modulus] at this
  obtain ⟨N, hN⟩ := exists_bound_depth hG hp hp1 hroot h (hall k le_rfl).2.1
  exact false_of_fixed_card_ne hG hG' (isTwist_twistedAdj hst) hN hk (fun l hl => (hall l hl).1)
    (fun l hl => (hall l hl).2.2.1) hu hu' hne

open Classical in
/-- **The tail of the weed B, with either dual data.** In two graphs matched with equal weights,
with the rows of edge numbers of W10.5 past a depth `2 i + 1` of one vertex, the depth
`2 i + 4` is stable in both graphs, its edges up have one pair of weights, and the numbers of its
self-dual vertices with an edge up differ if the matching either exchanges the continuing
vertices of the first graph and fixes one of the second, or exchanges the two other vertices of
the first and the two of the second and fixes the continuing ones of the first. -/
theorem exists_stable_fixed_card_ne_of_weedB {V V' : Type*} {G : WGraph V} {G' : WGraph V'}
    {d : ℝ} (hG : G.IsGraded d) (hG' : G'.IsGraded d) (hd : 2 < d) (D : DepthMatching G G')
    (hleft : ∀ n (v : {v // G.depth v = n}), G.wt (D.left n v).1 = G.wt v.1)
    (hacr : ∀ n (hn : Odd n) (v : {v // G.depth v = n}), G'.wt (D.across n hn v).1 = G.wt v.1)
    {i : ℕ} {z P Q A B C₁ C₂ C₃ C₄ E₁ E₂ : V} {A' B' X₁ X₂ Y₁ Y₂ : V'}
    (hbelow : IsLevelList G (2 * i + 1) [z]) (h₀ : IsLevelList G (2 * (i + 1)) [P, Q])
    (h₁ : IsLevelList G (2 * (i + 1) + 1) [A, B])
    (h₂ : IsLevelList G (2 * (i + 1) + 2) [C₁, C₂, C₃, C₄])
    (h₃ : IsLevelList G (2 * (i + 1) + 3) [E₁, E₂])
    (h₁' : IsLevelList G' (2 * (i + 1) + 1) [A', B'])
    (h₂' : IsLevelList G' (2 * (i + 1) + 2) [X₁, X₂])
    (h₃' : IsLevelList G' (2 * (i + 1) + 3) [Y₁, Y₂])
    (r₀ : [P, Q].map (levelRow G [z]) = [[1], [1]])
    (r₁ : [A, B].map (levelRow G [P, Q]) = [[1, 0], [0, 1]])
    (r₂ : [C₁, C₂, C₃, C₄].map (levelRow G [A, B]) = [[0, 1], [1, 0], [1, 0], [0, 1]])
    (r₃ : [E₁, E₂].map (levelRow G [C₁, C₂, C₃, C₄]) = [[0, 0, 0, 1], [0, 0, 1, 0]])
    (r₂' : [X₁, X₂].map (levelRow G' [A', B']) = [[1, 0], [0, 1]])
    (r₃' : [Y₁, Y₂].map (levelRow G' [X₁, X₂]) = [[1, 0], [0, 1]])
    (hσ : D.leftMap C₃ = C₄ ∧ D.rightMap X₁ = X₁ ∨
      D.leftMap C₁ = C₂ ∧ D.leftMap C₃ = C₃ ∧ D.rightMap X₁ = X₂) :
    ∃ c e : ℝ, IsStableDepth G (2 * (i + 1) + 2) ∧ IsStableDepth G' (2 * (i + 1) + 2) ∧
      (∀ v w, G.depth v = 2 * (i + 1) + 2 → G.depth w = 2 * (i + 1) + 2 + 1 → G.adj v w ≠ 0 →
        G.wt v = c ∧ G.wt w = e) ∧
      (∀ v w, G'.depth v = 2 * (i + 1) + 2 → G'.depth w = 2 * (i + 1) + 2 + 1 →
        G'.adj v w ≠ 0 → G'.wt v = c ∧ G'.wt w = e) ∧
      ((G.level (2 * (i + 1) + 2)).filter fun x => D.leftMap x = x ∧
          ∃ y, G.depth y = 2 * (i + 1) + 2 + 1 ∧ G.adj x y ≠ 0).card ≠
        ((G'.level (2 * (i + 1) + 2)).filter fun x => D.rightMap x = x ∧
          ∃ y, G'.depth y = 2 * (i + 1) + 2 + 1 ∧ G'.adj x y ≠ 0).card := by
  classical
  simp only [List.map_cons, List.map_nil, levelRow, List.cons.injEq, and_true]
    at r₀ r₁ r₂ r₃ r₂' r₃'
  have hne : C₁ ≠ C₂ ∧ C₁ ≠ C₃ ∧ C₁ ≠ C₄ ∧ C₂ ≠ C₃ ∧ C₂ ≠ C₄ ∧ C₃ ≠ C₄ := by
    have := h₂.1
    simp at this
    tauto
  obtain ⟨hC₁₂, hC₁₃, hC₁₄, hC₂₃, hC₂₄, hC₃₄⟩ := hne
  have hX : X₁ ≠ X₂ := by simpa using h₂'.1
  have hY : Y₁ ≠ Y₂ := by simpa using h₃'.1
  -- the edges from depth `2 j + 2` up
  have hedge : ∀ v w, G.depth v = 2 * (i + 1) + 2 →
      G.depth w = 2 * (i + 1) + 2 + 1 → G.adj v w ≠ 0 →
      ((v = C₄ ∧ w = E₁) ∨ (v = C₃ ∧ w = E₂)) ∧ G.adj v w = 1 := by
    intro v w hv hw hvw
    have hv' := (h₂.2 v).2 hv
    have hw' := (h₃.2 w).2 hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv' hw'
    rcases hv' with rfl | rfl | rfl | rfl <;> rcases hw' with rfl | rfl <;> simp_all
  have hedge' : ∀ v w, G'.depth v = 2 * (i + 1) + 2 →
      G'.depth w = 2 * (i + 1) + 2 + 1 → G'.adj v w ≠ 0 →
      ((v = X₁ ∧ w = Y₁) ∨ (v = X₂ ∧ w = Y₂)) ∧ G'.adj v w = 1 := by
    intro v w hv hw hvw
    have hv' := (h₂'.2 v).2 hv
    have hw' := (h₃'.2 w).2 hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv' hw'
    rcases hv' with rfl | rfl <;> rcases hw' with rfl | rfl <;> simp_all
  have hstab : IsStableDepth G (2 * (i + 1) + 2) := by
    have hE : E₁ ≠ E₂ := by simpa using h₃.1
    intro v v' w w' hv hv' hw hw' hvw hvw'
    obtain ⟨h1, h2⟩ := hedge v w hv hw hvw
    obtain ⟨h3, -⟩ := hedge v' w' hv' hw' hvw'
    refine ⟨?_, h2⟩
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [hC₃₄, hC₃₄.symm, hE, hE.symm]
  have hstab' : IsStableDepth G' (2 * (i + 1) + 2) := by
    intro v v' w w' hv hv' hw hw' hvw hvw'
    obtain ⟨h1, h2⟩ := hedge' v w hv hw hvw
    obtain ⟨h3, -⟩ := hedge' v' w' hv' hw' hvw'
    refine ⟨?_, h2⟩
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [hX, hX.symm, hY, hY.symm]
  -- the equations of the first graph
  have h₁i : IsLevelList G (2 * i + 1 + 2) [A, B] := by
    rwa [show 2 * i + 1 + 2 = 2 * (i + 1) + 1 by omega]
  have hP := sum_map_add_sum_map_eq hG hbelow h₁i (w := P) ((h₀.2 P).1 (by simp))
  have hQ := sum_map_add_sum_map_eq hG hbelow h₁i (w := Q) ((h₀.2 Q).1 (by simp))
  have hA := sum_map_add_sum_map_eq hG h₀ h₂ (w := A) ((h₁.2 A).1 (by simp))
  have hB := sum_map_add_sum_map_eq hG h₀ h₂ (w := B) ((h₁.2 B).1 (by simp))
  have h₃i : IsLevelList G (2 * (i + 1) + 1 + 2) [E₁, E₂] := by
    rwa [show 2 * (i + 1) + 1 + 2 = 2 * (i + 1) + 3 by omega]
  have hC : ∀ {w}, w ∈ [C₁, C₂, C₃, C₄] → _ := fun {w} hw =>
    sum_map_add_sum_map_eq hG h₁ h₃i (w := w) ((h₂.2 w).1 hw)
  have hC₁ := hC (w := C₁) (by simp)
  have hC₂ := hC (w := C₂) (by simp)
  have hC₃ := hC (w := C₃) (by simp)
  have hC₄ := hC (w := C₄) (by simp)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, r₀, r₁, r₂, r₃,
    Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, zero_add, add_zero]
    at hP hQ hA hB hC₁ hC₂ hC₃ hC₄
  have hd0 : d ≠ 0 := by positivity
  have hσwt : ∀ x y, D.leftMap x = y → G.wt y = G.wt x :=
    fun x y h => h ▸ hleft _ ⟨x, rfl⟩
  have hab : G.wt A = G.wt B := by
    rcases hσ with ⟨h, -⟩ | ⟨h, -⟩
    · have h1 : (G.wt A - G.wt B) * (d * d - 2) = 0 := by
        linear_combination (-d) * hA + d * hB - hP + hQ - hC₂ + hC₁ - d * hσwt _ _ h
      exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right (by nlinarith))
    · linear_combination hC₂ - hC₁ + d * hσwt _ _ h
  have hC₃₄wt : G.wt C₄ = G.wt C₃ := by
    refine mul_left_cancel₀ hd0 ?_
    linear_combination (-d) * hA + d * hB - hP + hQ - hC₂ + hC₁ + (2 - d * d) * hab
  have hE₁₂ : G.wt E₁ = G.wt E₂ := by
    linear_combination hC₄ - hC₃ + d * hC₃₄wt + hab
  -- the dual graph has the same weights
  have hacross : ∀ {m : ℕ} (hm : Odd m) (l : List V), IsLevelList G m l →
      ∀ y, G'.depth y = m → ∃ x ∈ l, G'.wt y = G.wt x := by
    intro m hm l hl y hy
    set x := (D.across m hm).symm ⟨y, hy⟩ with hx
    refine ⟨x.1, (hl.2 _).2 x.2, ?_⟩
    have h1 := hacr m hm x
    rwa [hx, Equiv.apply_symm_apply] at h1
  have hwA : ∀ y, G'.depth y = 2 * (i + 1) + 1 →
      G'.wt y = G.wt A := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := hacross ⟨i + 1, rfl⟩ _ h₁ y hy
    rcases List.mem_pair.1 hx with rfl | rfl
    · exact hxy
    · rw [hxy, hab]
  have hwE : ∀ y, G'.depth y = 2 * (i + 1) + 3 →
      G'.wt y = G.wt E₂ := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := hacross ⟨i + 2, by ring⟩ _ h₃ y hy
    rcases List.mem_pair.1 hx with rfl | rfl
    · rw [hxy, hE₁₂]
    · exact hxy
  have h₃i' : IsLevelList G' (2 * (i + 1) + 1 + 2) [Y₁, Y₂] := by
    rwa [show 2 * (i + 1) + 1 + 2 = 2 * (i + 1) + 3 by omega]
  have hX₁ := sum_map_add_sum_map_eq hG' h₁' h₃i' (w := X₁) ((h₂'.2 X₁).1 (by simp))
  have hX₂ := sum_map_add_sum_map_eq hG' h₁' h₃i' (w := X₂) ((h₂'.2 X₂).1 (by simp))
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, r₂', r₃', Nat.cast_one,
    Nat.cast_zero, one_mul, zero_mul, zero_add, add_zero, hwA A' ((h₁'.2 A').1 (by simp)),
    hwA B' ((h₁'.2 B').1 (by simp)), hwE Y₁ ((h₃'.2 Y₁).1 (by simp)),
    hwE Y₂ ((h₃'.2 Y₂).1 (by simp)), hC₃] at hX₁ hX₂
  refine ⟨G.wt C₃, G.wt E₂, hstab, hstab', fun v w hv hw hvw => ?_, fun v w hv hw hvw => ?_, ?_⟩
  · rcases (hedge v w hv hw hvw).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hC₃₄wt, hE₁₂⟩
    · exact ⟨rfl, rfl⟩
  · rcases (hedge' v w hv hw hvw).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨(mul_left_cancel₀ hd0 hX₁).symm, hwE _ hw⟩
    · exact ⟨(mul_left_cancel₀ hd0 hX₂).symm, hwE _ hw⟩
  have hl := D.leftMap_leftMap
  rcases hσ with ⟨hσ, hσ'⟩ | ⟨-, hσ, hσ'⟩
  · rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun x hx => ?_)]
    · refine (Finset.card_pos.2 ⟨X₁, Finset.mem_filter.2 ⟨hG'.mem_level.2
        ((h₂'.2 X₁).1 (by simp)), hσ', Y₁, (h₃'.2 Y₁).1 (by simp), ?_⟩⟩).ne
      simp [r₃']
    · rintro ⟨hfix, y, hy, hxy⟩
      rcases (hedge x y (hG.mem_level.1 hx) hy hxy).1 with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · have h1 := hl C₃
        rw [hσ, hfix] at h1
        exact hC₃₄ h1.symm
      · exact hC₃₄ (hfix.symm.trans hσ)
  · nth_rewrite 2 [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun x hx => ?_)]
    · refine (Finset.card_pos.2 ⟨C₃, Finset.mem_filter.2 ⟨hG.mem_level.2
        ((h₂.2 C₃).1 (by simp)), hσ, E₂, (h₃.2 E₂).1 (by simp), ?_⟩⟩).ne'
      simp [r₃]
    · rintro ⟨hfix, y, hy, hxy⟩
      rcases (hedge' x y (hG'.mem_level.1 hx) hy hxy).1 with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact hX (hfix.symm.trans hσ')
      · have h1 := D.rightMap_rightMap X₁
        rw [hσ', hfix] at h1
        exact hX h1.symm

end SmallIndexSubfactors
