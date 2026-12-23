import Canon.Other.Proofs.Lemmas.Manifold.GridExterior.Star

/-!
# Edge functions of the Kuhn complex of a set of cells

An edge function mod 2 that is even on every rim and vanishes on the boundary extends by zero to
the whole grid and stays even on every rim there. It is then the coboundary of its totals along
the lines of the first axis. So the complex of any finite set of cells is exact.

## Main results

* `Canon.GridPoint.isBoundaryEdge_of_inCell`: edges on cells inside and outside are on the boundary.
* `Canon.GridPoint.isExact_kuhnComplex`: exactness.
-/

namespace Canon.GridPoint

open Finset Equiv

variable {Q : Finset GridPoint}

/-- An edge of a tetrahedron of the set that also lies on a cell outside it is on the boundary. -/
theorem isBoundaryEdge_of_inCell {a b c x : GridPoint} {σ : Perm (Fin 3)}
    (ha : a ∈ kuhnTet c σ) (hb : b ∈ kuhnTet c σ) (hc : c ∈ Q) (hax : InCell a x)
    (hbx : InCell b x) (hx : x ∉ Q) : (kuhnComplex Q).IsBoundaryEdge {a, b} := by
  -- pass from one cell to the other one axis at a time
  set y : ℕ → GridPoint := fun m =>
    ofCoord fun i => if (i : ℕ) < m then coord x i else coord c i with hy
  have hca := inCell_of_mem_kuhnTet ha
  have hcb := inCell_of_mem_kuhnTet hb
  have hin : ∀ {v}, InCell v c → InCell v x → ∀ m, InCell v (y m) := fun {v} h₁ h₂ m i => by
    by_cases h : (i : ℕ) < m
    · simpa [hy, h] using h₂ i
    · simpa [hy, h] using h₁ i
  have h0 : y 0 = c := GridPoint.ext fun i => by simp [hy]
  have h3 : y 3 = x := GridPoint.ext fun i => by simp [hy]
  obtain ⟨m, hm, hin', hout⟩ : ∃ m < 3, y m ∈ Q ∧ y (m + 1) ∉ Q := by
    by_contra h
    push Not at h
    exact (h3.symm ▸ hx) (h 2 (by omega) (h 1 (by omega) (h 0 (by omega) (h0.symm ▸ hc))))
  obtain ⟨τ, hτa, hτb⟩ : ∃ τ, a ∈ kuhnTet (y m) τ ∧ b ∈ kuhnTet (y m) τ := by
    rcases le_or_ge_of_mem_kuhnTet ha hb with h | h
    · exact exists_kuhnTet_of_inCell (hin hca hax m) (hin hcb hbx m) h
    · obtain ⟨τ, h₁, h₂⟩ := exists_kuhnTet_of_inCell (hin hcb hbx m) (hin hca hax m) h
      exact ⟨τ, h₂, h₁⟩
  have hstep : ∀ l : Fin 3, l ≠ ⟨m, hm⟩ → coord (y (m + 1)) l = coord (y m) l := fun l hl => by
    have hne : (l : ℕ) ≠ m := fun e => hl (Fin.ext e)
    simp only [hy, coord_ofCoord]
    split_ifs <;> first | rfl | omega
  refine isBoundaryEdge_of_neighbour hτa hτb hin' (hin hca hax _) (hin hcb hbx _) hout
    (i := ⟨m, hm⟩) ?_ hstep
  have hne : coord (y (m + 1)) ⟨m, hm⟩ ≠ coord (y m) ⟨m, hm⟩ := fun e =>
    hout (GridPoint.ext (fun l => if hl : l = ⟨m, hm⟩ then hl ▸ e else hstep l hl) ▸ hin')
  rw [abs_eq zero_le_one]
  rcases hin hca hax (m + 1) ⟨m, hm⟩ with h₁ | h₁ <;>
    rcases hin hca hax m ⟨m, hm⟩ with h₂ | h₂ <;> omega

/-- Nested sets of axes after the empty one lead in a common order. -/
private theorem exists_order₀ : ∀ U W : Finset (Fin 3), U ⊆ W →
    ∃ σ : Perm (Fin 3), ∃ j j', leadingAxes σ j = U ∧ leadingAxes σ j' = W ∧
      leadingAxes σ 0 = ∅ := by
  decide +kernel

/-- The complex of a finite set of cells is exact: an edge function mod 2 that is even on every
rim and zero on the boundary is a coboundary. -/
theorem isExact_kuhnComplex (Q : Finset GridPoint) : (kuhnComplex Q).IsExact := by
  classical
  intro n hn hbd
  set K := kuhnComplex Q with hK
  let N : Finset GridPoint → ZMod 2 := fun e => if e ∈ K.edges then n e else 0
  have char : ∀ z : ZMod 2, z + z = 0 := by decide
  -- the extension is even on the triangles of the grid
  have tri : ∀ (a : GridPoint) (U W : Finset (Fin 3)), U.Nonempty → U ⊂ W →
      N {a, corner a U} + N {a, corner a W} + N {corner a U, corner a W} = 0 := by
    intro a U W hU hUW
    obtain ⟨σ, j, j', hj, hj', h0⟩ := exists_order₀ U W hUW.1
    have ne₁ : a ≠ corner a U := fun e =>
      hU.ne_empty (corner_injective a ((corner_empty a).trans e)).symm
    have ne₂ : a ≠ corner a W := fun e =>
      (hU.mono hUW.1).ne_empty (corner_injective a ((corner_empty a).trans e)).symm
    have ne₃ : corner a U ≠ corner a W := fun e => hUW.ne (corner_injective a e)
    set F : Finset GridPoint := {a, corner a U, corner a W} with hF
    have hFs : F ⊆ kuhnTet a σ := by
      simp only [hF, insert_subset_iff, singleton_subset_iff]
      exact ⟨mem_kuhnTet.2 ⟨0, by rw [h0, corner_empty]⟩, mem_kuhnTet.2 ⟨j, by rw [hj]⟩,
        mem_kuhnTet.2 ⟨j', by rw [hj']⟩⟩
    have hF3 : F.card = 3 := card_eq_three.2 ⟨_, _, _, ne₁, ne₂, ne₃, hF⟩
    by_cases hFK : F ∈ K.triangles
    · obtain ⟨s, hs, hFt, -⟩ := K.mem_triangles.1 hFK
      have hrim : F.powersetCard 2 =
          ({{a, corner a U}, {a, corner a W}, {corner a U, corner a W}} :
            Finset (Finset GridPoint)) := by
        ext e
        simp only [mem_powersetCard, hF, mem_insert, mem_singleton]
        constructor
        · rintro ⟨he, he2⟩
          obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.1 he2
          simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton] at he
          rcases he with ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ <;>
            first | exact absurd rfl hpq | simp [pair_comm]
        · rintro (rfl | rfl | rfl) <;> simp [insert_subset_iff, ne₁, ne₂, ne₃]
      have he : ∀ e ∈ F.powersetCard 2, N e = n e := fun e he => if_pos (K.mem_edges.2
        ⟨s, hs, (mem_powersetCard.1 he).1.trans hFt, (mem_powersetCard.1 he).2⟩)
      have h := (sum_congr rfl he).trans (hn F hFK)
      rw [hrim, sum_insert, sum_pair] at h
      · rwa [← add_assoc] at h
      · intro e
        have := e ▸ mem_insert_self a ({corner a W} : Finset GridPoint)
        simp [ne₁, ne₂] at this
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun e => by
          have : corner a U ∈ ({a, corner a W} : Finset GridPoint) := e ▸ by simp
          simp [ne₁.symm, ne₃] at this, fun e => by
          have : a ∈ ({corner a U, corner a W} : Finset GridPoint) := e ▸ by simp
          simp [ne₁, ne₂] at this⟩
    · have hout : a ∉ Q := fun ha => hFK (K.mem_triangles.2
        ⟨_, mem_kuhnComplex.2 ⟨a, ha, σ, rfl⟩, hFs, hF3⟩)
      have zero : ∀ {u v}, u ∈ F → v ∈ F → N {u, v} = 0 := fun {u v} hu hv => by
        simp only [N]
        split_ifs with he
        · obtain ⟨s, hs, hes, -⟩ := K.mem_edges.1 he
          obtain ⟨c, hc, τ, rfl⟩ := mem_kuhnComplex.1 hs
          simp only [insert_subset_iff, singleton_subset_iff] at hes
          exact hbd _ he (isBoundaryEdge_of_inCell hes.1 hes.2 hc
            (inCell_of_mem_kuhnTet (hFs hu)) (inCell_of_mem_kuhnTet (hFs hv)) hout)
        · rfl
      rw [zero (by simp [hF]) (by simp [hF]), zero (by simp [hF]) (by simp [hF]),
        zero (by simp [hF]) (by simp [hF])]
      decide
  -- the vertices of the complex lie above some level
  obtain ⟨lo, hlo⟩ : ∃ lo, ∀ e ∈ K.edges, ∀ v ∈ e, lo ≤ coord v 0 := by
    obtain ⟨lo, hlo⟩ := ((K.edges.biUnion id).image fun v => coord v 0).bddBelow
    exact ⟨lo, fun e he v hv => hlo (mem_coe.2 (mem_image.2 ⟨v, mem_biUnion.2 ⟨e, he, hv⟩, rfl⟩))⟩
  have low : ∀ {u v : GridPoint}, coord u 0 < lo → N {u, v} = 0 := fun {u v} hu =>
    if_neg fun he => hu.not_ge (hlo _ he u (by simp))
  -- totals along the first axis
  let back : ℕ → GridPoint → GridPoint := fun m a =>
    ofCoord (Function.update (coord a) 0 (coord a 0 - m))
  let f : GridPoint → ZMod 2 := fun a =>
    ∑ m ∈ range (coord a 0 - lo + 1).toNat, N {back (m + 1) a, back m a}
  have hback : ∀ m a, coord (back m a) 0 = coord a 0 - m := fun m a => by simp [back]
  have f_low : ∀ {a}, coord a 0 < lo → f a = 0 := fun {a} ha => sum_eq_zero fun m _ =>
    low (by rw [hback]; omega)
  have f_step : ∀ a, f (corner a {0}) = f a + N {a, corner a {0}} := by
    intro a
    have hc : coord (corner a {0}) 0 = coord a 0 + 1 := by simp
    have hshift : ∀ m : ℕ, back (m + 1) (corner a {0}) = back m a := fun m =>
      GridPoint.ext fun i => by
        by_cases h : i = 0
        · subst h; simp [back]
        · simp [back, h]
    rcases lt_or_ge (coord a 0) (lo - 1) with h | h
    · rw [f_low (by omega), f_low (by omega), low (by omega), add_zero]
    · have hb : back 0 (corner a {0}) = corner a {0} ∧ back 0 a = a := by
        constructor <;> exact GridPoint.ext fun i => by by_cases h : i = 0 <;> simp [back, h]
      simp only [f]
      rw [show (coord (corner a {0}) 0 - lo + 1).toNat = (coord a 0 - lo + 1).toNat + 1 by omega,
        sum_range_succ', hshift 0, hb.1, hb.2]
      simp only [hshift]
  -- a step off the first axis
  have off : ∀ T : Finset (Fin 3), 0 ∉ T → T.Nonempty → ∀ a,
      N {a, corner a T} = f a + f (corner a T) := by
    intro T h0 hT
    suffices h : ∀ (k : ℕ) a, coord a 0 < lo + k → N {a, corner a T} = f a + f (corner a T) from
      fun a => h ((coord a 0 - lo).toNat + 1) a (by omega)
    intro k
    induction k with
    | zero =>
      intro a ha
      have ha' : coord a 0 < lo := by simpa using ha
      rw [low ha', f_low ha', f_low (by simpa [h0] using ha')]
      rfl
    | succ k ih =>
      intro a ha
      rcases lt_or_ge (coord a 0) (lo + k) with h | h
      · exact ih a h
      set a' := ofCoord (Function.update (coord a) 0 (coord a 0 - 1)) with ha'
      have e₁ : corner a' {0} = a := GridPoint.ext fun i => by
        by_cases hi : i = 0 <;> simp [ha', hi]
      have e₂ : corner a' (insert 0 T) = corner a T ∧
          corner (corner a' T) {0} = corner a T := by
        constructor <;> refine GridPoint.ext fun i => ?_ <;> by_cases hi : i = 0
        all_goals first
          | (subst hi; simp [ha', h0])
          | (simp [ha', hi])
      have t₁ := tri a' {0} (insert 0 T) (singleton_nonempty 0) (Finset.ssubset_iff_subset_ne.2
        ⟨by simp, fun e => by
          obtain ⟨t, ht⟩ := hT
          exact h0 (mem_singleton.1 ((e.symm ▸ mem_insert_of_mem ht :
            t ∈ ({0} : Finset (Fin 3)))) ▸ ht)⟩)
      have t₂ := tri a' T (insert 0 T) hT (ssubset_insert h0)
      have t₃ := ih a' (by simp [ha']; omega)
      have s₁ := f_step a'
      have s₂ := f_step (corner a' T)
      rw [e₁] at s₁ t₁
      rw [e₂.2] at s₂
      rw [e₂.1] at t₁ t₂
      rw [s₁, s₂]
      revert t₁ t₂ t₃
      generalize N {a', a} = p, N {a', corner a T} = q, N {a, corner a T} = r,
        N {a', corner a' T} = u, N {corner a' T, corner a T} = v, f a' = g, f (corner a' T) = g'
      revert p q r u v g g'
      decide
  refine ⟨f, fun e he => ?_⟩
  obtain ⟨s, hs, hes, he2⟩ := K.mem_edges.1 he
  obtain ⟨c, hc, σ, rfl⟩ := mem_kuhnComplex.1 hs
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 he2
  rw [sum_pair hab, ← show N {a, b} = n {a, b} from if_pos he]
  simp only [insert_subset_iff, singleton_subset_iff] at hes
  have main : ∀ {p q}, p ∈ kuhnTet c σ → q ∈ kuhnTet c σ → p ≠ q →
      (∀ i, coord p i ≤ coord q i) → N {p, q} = f p + f q := by
    intro p q hp hq hne hle
    obtain ⟨T, rfl⟩ : ∃ T, corner p T = q := ⟨univ.filter fun i => coord q i ≠ coord p i,
      GridPoint.ext fun i => by
      have := hle i
      rcases inCell_of_mem_kuhnTet hp i with h₁ | h₁ <;>
        rcases inCell_of_mem_kuhnTet hq i with h₂ | h₂ <;> simp [h₁, h₂] <;> omega⟩
    have hT : T.Nonempty := nonempty_iff_ne_empty.2 fun e => hne (by rw [e, corner_empty])
    by_cases h0 : (0 : Fin 3) ∈ T
    · rcases eq_or_ne T {0} with rfl | hT0
      · rw [f_step, ← add_assoc, char, zero_add]
      · have hne' : (T.erase 0).Nonempty := nonempty_iff_ne_empty.2 fun e => hT0 (by
          rw [← insert_erase h0, e]; rfl)
        have e' : corner (corner p {0}) (T.erase 0) = corner p T := GridPoint.ext fun i => by
          by_cases hi : i = 0
          · subst hi; simp [h0]
          · simp [hi]
        have t₁ := tri p {0} T (singleton_nonempty 0)
          (Finset.ssubset_iff_subset_ne.2 ⟨singleton_subset_iff.2 h0, hT0.symm⟩)
        have t₂ := off _ (by simp) hne' (corner p {0})
        rw [e', f_step] at t₂
        rw [t₂] at t₁
        revert t₁
        generalize N {p, corner p {0}} = u, N {p, corner p T} = v, f p = g, f (corner p T) = g'
        revert u v g g'
        decide
    · exact off T h0 hT p
  rcases le_or_ge_of_mem_kuhnTet hes.1 hes.2 with h | h
  · exact main hes.1 hes.2 hab h
  · rw [pair_comm, add_comm]
    exact main hes.2 hes.1 hab.symm h

end Canon.GridPoint
