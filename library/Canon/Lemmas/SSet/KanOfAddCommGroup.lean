import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-! # A simplicial set with additive structure is a Kan complex

Moore's theorem for simplicial abelian groups, in the form used here: a simplicial set whose sets
of simplices are abelian groups and whose structure maps are additive is a Kan complex. A horn is
filled by correcting a simplex one face at a time with a degenerate simplex, first along the faces
below the missing one, then along the faces above it from the top down. -/

universe u

open CategoryTheory Simplicial Opposite

namespace SSet

namespace KanOfAddCommGroup

variable (G : SSet.{u})

/-- The `j`-th face operator, indexed by a natural number (the zeroth face out of range). -/
def dN (m j : ℕ) (y : G _⦋m + 1⦌) : G _⦋m⦌ :=
  if h : j < m + 2 then G.δ ⟨j, h⟩ y else G.δ 0 y

/-- The `j`-th degeneracy operator, indexed by a natural number (the zeroth out of range). -/
def sN (m j : ℕ) (y : G _⦋m⦌) : G _⦋m + 1⦌ :=
  if h : j < m + 1 then G.σ ⟨j, h⟩ y else G.σ 0 y

variable {G}

/-- In range, `dN` is the face operator. -/
theorem dN_of_lt {m j : ℕ} (h : j < m + 2) (y : G _⦋m + 1⦌) : dN G m j y = G.δ ⟨j, h⟩ y :=
  dif_pos h

/-- In range, `sN` is the degeneracy operator. -/
theorem sN_of_lt {m j : ℕ} (h : j < m + 1) (y : G _⦋m⦌) : sN G m j y = G.σ ⟨j, h⟩ y :=
  dif_pos h

/-- The simplicial identity `d_j d_r = d_(r-1) d_j` for `j < r`. -/
theorem dN_dN {m j r : ℕ} (hjr : j < r) (hr : r < m + 3) (u : G _⦋m + 2⦌) :
    dN G m j (dN G (m + 1) r u) = dN G m (r - 1) (dN G (m + 1) j u) := by
  rw [dN_of_lt (by omega : j < m + 2), dN_of_lt hr, dN_of_lt (by omega : r - 1 < m + 2),
    dN_of_lt (by omega : j < m + 1 + 2)]
  have h := δ_comp_δ_apply (S := G) (i := (⟨j, by omega⟩ : Fin (m + 2)))
    (j := (⟨r - 1, by omega⟩ : Fin (m + 2))) (by simp [Fin.le_iff_val_le_val]; omega) u
  have e1 : (⟨r - 1, by omega⟩ : Fin (m + 2)).succ = ⟨r, hr⟩ := Fin.ext (by simp; omega)
  rw [e1] at h
  exact h

/-- The simplicial identity `d_r s_r = id`. -/
theorem dN_sN_self {m r : ℕ} (hr : r < m + 1) (y : G _⦋m⦌) : dN G m r (sN G m r y) = y := by
  rw [dN_of_lt (by omega : r < m + 2), sN_of_lt hr]
  exact δ_comp_σ_self'_apply (S := G) (j := ⟨r, by omega⟩) (i := ⟨r, hr⟩) rfl y

/-- The simplicial identity `d_(r+1) s_r = id`. -/
theorem dN_succ_sN {m r : ℕ} (hr : r < m + 1) (y : G _⦋m⦌) :
    dN G m (r + 1) (sN G m r y) = y := by
  rw [dN_of_lt (by omega : r + 1 < m + 2), sN_of_lt hr]
  exact δ_comp_σ_succ'_apply (S := G) (j := ⟨r + 1, by omega⟩) (i := ⟨r, hr⟩) rfl y

/-- The simplicial identity `d_j s_r = s_(r-1) d_j` for `j < r`. -/
theorem dN_sN_of_lt {m j r : ℕ} (hjr : j < r) (hr : r < m + 2) (y : G _⦋m + 1⦌) :
    dN G (m + 1) j (sN G (m + 1) r y) = sN G m (r - 1) (dN G m j y) := by
  rw [dN_of_lt (by omega : j < m + 1 + 2), sN_of_lt hr, sN_of_lt (by omega : r - 1 < m + 1),
    dN_of_lt (by omega : j < m + 2)]
  have h := δ_comp_σ_of_le_apply (S := G) (i := (⟨j, by omega⟩ : Fin (m + 2)))
    (j := (⟨r - 1, by omega⟩ : Fin (m + 1))) (by simp [Fin.le_iff_val_le_val]; omega) y
  have e1 : (⟨r - 1, by omega⟩ : Fin (m + 1)).succ = ⟨r, hr⟩ := Fin.ext (by simp; omega)
  rw [e1] at h
  exact h

/-- The simplicial identity `d_j s_r = s_r d_(j-1)` for `j > r + 1`. -/
theorem dN_sN_of_gt {m j r : ℕ} (hjr : r + 1 < j) (hj : j < m + 3) (y : G _⦋m + 1⦌) :
    dN G (m + 1) j (sN G (m + 1) r y) = sN G m r (dN G m (j - 1) y) := by
  rw [dN_of_lt hj, sN_of_lt (by omega : r < m + 1 + 1), sN_of_lt (by omega : r < m + 1),
    dN_of_lt (by omega : j - 1 < m + 2)]
  have h := δ_comp_σ_of_gt_apply (S := G) (i := (⟨j - 1, by omega⟩ : Fin (m + 2)))
    (j := (⟨r, by omega⟩ : Fin (m + 1))) (by simp [Fin.lt_def]; omega) y
  have e1 : (⟨j - 1, by omega⟩ : Fin (m + 2)).succ = ⟨j, hj⟩ := Fin.ext (by simp; omega)
  rw [e1] at h
  exact h

variable [∀ k, AddCommGroup (G.obj k)]
  (hadd : ∀ {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (x y : G.obj k),
    G.map θ (x + y) = G.map θ x + G.map θ y)

include hadd

/-- Face operators are additive. -/
theorem dN_add (m j : ℕ) (a b : G _⦋m + 1⦌) : dN G m j (a + b) = dN G m j a + dN G m j b := by
  unfold dN
  split_ifs
  · exact hadd _ a b
  · exact hadd _ a b

/-- Degeneracy operators are additive. -/
theorem sN_add (m j : ℕ) (a b : G _⦋m⦌) : sN G m j (a + b) = sN G m j a + sN G m j b := by
  unfold sN
  split_ifs
  · exact hadd _ a b
  · exact hadd _ a b

/-- Face operators commute with subtraction. -/
theorem dN_sub (m j : ℕ) (a b : G _⦋m + 1⦌) : dN G m j (a - b) = dN G m j a - dN G m j b :=
  (AddMonoidHom.mk' (dN G m j) (dN_add hadd m j)).map_sub a b

/-- Degeneracy operators send zero to zero. -/
theorem sN_zero (m j : ℕ) : sN G m j (0 : G _⦋m⦌) = 0 :=
  (AddMonoidHom.mk' (sN G m j) (sN_add hadd m j)).map_zero

/-- Moore's filling of a horn of dimension at least two. -/
theorem exists_filler (m i : ℕ) (hi : i < m + 3) (x : ℕ → G _⦋m + 1⦌)
    (compat : ∀ j k, j < k → k < m + 3 → j ≠ i → k ≠ i →
      dN G m (k - 1) (x j) = dN G m j (x k)) :
    ∃ g : G _⦋m + 2⦌, ∀ j, j < m + 3 → j ≠ i → dN G (m + 1) j g = x j := by
  have A : ∀ p, p ≤ i → ∃ u : G _⦋m + 2⦌, ∀ j, j < p → dN G (m + 1) j u = x j := by
    intro p
    induction p with
    | zero => exact fun _ => ⟨0, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ p ih =>
      intro hp
      obtain ⟨u, hu⟩ := ih (by omega)
      refine ⟨u + sN G (m + 1) p (x p - dN G (m + 1) p u), fun j hj => ?_⟩
      rw [dN_add hadd]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · rw [hu j hlt, dN_sN_of_lt hlt (by omega), dN_sub hadd, dN_dN hlt (by omega), hu j hlt,
          ← compat j p hlt (by omega) (by omega) (by omega), sub_self, sN_zero hadd, add_zero]
      · rw [dN_sN_self (by omega), add_sub_cancel]
  have B : ∀ t, t ≤ m + 2 - i → ∃ v : G _⦋m + 2⦌, (∀ j, j < i → dN G (m + 1) j v = x j) ∧
      ∀ j, m + 3 - t ≤ j → j < m + 3 → dN G (m + 1) j v = x j := by
    intro t
    induction t with
    | zero =>
      intro _
      obtain ⟨u, hu⟩ := A i le_rfl
      exact ⟨u, hu, fun j h1 h2 => absurd h2 (by omega)⟩
    | succ t ih =>
      intro ht
      obtain ⟨v, hv1, hv2⟩ := ih (by omega)
      obtain ⟨r, hr⟩ : ∃ r, m + 2 - t = r + 1 := ⟨m + 1 - t, by omega⟩
      refine ⟨v + sN G (m + 1) r (x (r + 1) - dN G (m + 1) (r + 1) v),
        fun j hj => ?_, fun j hj1 hj2 => ?_⟩
      · rw [dN_add hadd, hv1 j hj, dN_sN_of_lt (by omega) (by omega), dN_sub hadd,
          dN_dN (by omega : j < r + 1) (by omega), hv1 j hj,
          ← compat j (r + 1) (by omega) (by omega) (by omega) (by omega), sub_self,
          sN_zero hadd, add_zero]
      · rw [dN_add hadd]
        rcases Nat.eq_or_lt_of_le (show r + 1 ≤ j by omega) with rfl | hlt
        · rw [dN_succ_sN (by omega), add_sub_cancel]
        · have e : dN G m (j - 1) (dN G (m + 1) (r + 1) v) =
              dN G m (r + 1) (dN G (m + 1) j v) := (dN_dN hlt hj2 v).symm
          rw [hv2 j (by omega) hj2, dN_sN_of_gt (by omega) hj2, dN_sub hadd, e,
            hv2 j (by omega) hj2,
            compat (r + 1) j hlt hj2 (by omega) (by omega), sub_self, sN_zero hadd, add_zero]
  obtain ⟨v, hv1, hv2⟩ := B (m + 2 - i) le_rfl
  refine ⟨v, fun j hj hji => ?_⟩
  rcases Nat.lt_or_gt_of_ne hji with h | h
  · exact hv1 j h
  · exact hv2 j (by omega) hj

end KanOfAddCommGroup

open KanOfAddCommGroup in
/-- Moore's theorem: a simplicial set whose sets of simplices are abelian groups and whose
structure maps are additive is a Kan complex. -/
theorem kanComplex_of_addCommGroup (G : SSet.{u}) [∀ k, AddCommGroup (G.obj k)]
    (hadd : ∀ {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (x y : G.obj k),
      G.map θ (x + y) = G.map θ x + G.map θ y) : KanComplex G := by
  rw [KanComplex.iff]
  intro n i f hf
  suffices h : ∃ g : G _⦋n + 1⦌, ∀ (j : Fin (n + 2)) (hj : j ≠ i),
      G.δ j g = yonedaEquiv (f j hj) by
    obtain ⟨g, hg⟩ := h
    refine ⟨yonedaEquiv.symm g, fun j hj => ?_⟩
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, hg j hj, Equiv.symm_apply_apply]
  have key : ∀ {m : ℕ} (a : Fin (m + 2)) (φ : Δ[m + 1] ⟶ G),
      yonedaEquiv (stdSimplex.δ a ≫ φ) = G.δ a (yonedaEquiv φ) := fun a φ => by
    have h := stdSimplex.δ_comp_yonedaEquiv_symm (yonedaEquiv φ) a
    rw [Equiv.symm_apply_apply] at h
    rw [h, Equiv.apply_symm_apply]
  cases n with
  | zero =>
    have h₀ : ∃ j₀ : Fin 2, j₀ ≠ i := ⟨if i = 0 then 1 else 0, by
      split_ifs with h
      · rw [h]; decide
      · exact fun h' => h h'.symm⟩
    obtain ⟨j₀, hj₀⟩ := h₀
    refine ⟨G.σ 0 (yonedaEquiv (f j₀ hj₀)), fun j hj => ?_⟩
    have e : j = j₀ := by
      have h1 := j.isLt
      have h2 := j₀.isLt
      have h3 := i.isLt
      have h4 : (j : ℕ) ≠ i := fun h => hj (Fin.ext h)
      have h5 : (j₀ : ℕ) ≠ i := fun h => hj₀ (Fin.ext h)
      exact Fin.ext (by omega)
    subst e
    have hj' : j = 0 ∨ j = 1 := by
      have h1 := j.isLt
      rcases Nat.lt_or_ge (j : ℕ) 1 with h | h
      · exact Or.inl (Fin.ext (by simp; omega))
      · exact Or.inr (Fin.ext (by simp; omega))
    rcases hj' with h | h
    · exact δ_comp_σ_self'_apply (S := G) (i := 0) h _
    · exact δ_comp_σ_succ'_apply (S := G) (i := 0) h _
  | succ m =>
    let x : ℕ → G _⦋m + 1⦌ := fun j =>
      if h : j < m + 3 then
        (if h' : (⟨j, h⟩ : Fin (m + 3)) ≠ i then yonedaEquiv (f ⟨j, h⟩ h') else 0)
      else 0
    have hx : ∀ (j : Fin (m + 3)) (hj : j ≠ i), x j = yonedaEquiv (f j hj) := fun j hj => by
      change (if h : (j : ℕ) < m + 3 then
        (if h' : (⟨j, h⟩ : Fin (m + 3)) ≠ i then yonedaEquiv (f ⟨j, h⟩ h') else 0) else 0) = _
      rw [dif_pos j.isLt, dif_pos hj]
    have compat : ∀ j k, j < k → k < m + 3 → j ≠ (i : ℕ) → k ≠ (i : ℕ) →
        dN G m (k - 1) (x j) = dN G m j (x k) := by
      intro j k hjk hk hji hki
      have hj' : (⟨j, by omega⟩ : Fin (m + 3)) ≠ i := fun h => hji (congrArg Fin.val h)
      have hk' : (⟨k, hk⟩ : Fin (m + 3)) ≠ i := fun h => hki (congrArg Fin.val h)
      have hc := hf ⟨j, by omega⟩ ⟨k, hk⟩ hj' hk' (by simp [Fin.lt_def]; exact hjk)
      have hc' := congrArg yonedaEquiv hc
      rw [key, key] at hc'
      rw [hx ⟨j, by omega⟩ hj', hx ⟨k, hk⟩ hk', dN_of_lt (by omega : k - 1 < m + 2),
        dN_of_lt (by omega : j < m + 2)]
      exact hc'
    obtain ⟨g, hg⟩ := exists_filler hadd m i i.isLt x compat
    refine ⟨g, fun j hj => ?_⟩
    have h := hg j j.isLt (fun h => hj (Fin.ext h))
    rw [dN_of_lt j.isLt, hx j hj] at h
    exact h

end SSet
