/-
Bordered Seifert groups over bases that are not large.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Fibre
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Realisation

/-!
# Bordered groups of bases that are not large

Over a base that is not large the bordered group is a boundary subgroup or an extension of it by
an element whose square is in it.  So all squares lie in this commutative subgroup of finite
index: a bordered group in which two squares do not commute, or whose boundary subgroups all
have infinite index, has a large base.

## Main results

* `LowDimensionalTopology.SeifertBordered.isLarge_or_sq_mem`, `isLarge_or_commute_sq`,
  `isLarge_of_index_eq_zero`.
-/

open NormalSurfaces.SeifertClass

namespace LowDimensionalTopology.SeifertBordered

/-- A subgroup of index at most two. -/
theorem finiteIndex_of_generators {G : Type*} [Group G] {P : Subgroup G} {S : Set G}
    (hS : Subgroup.closure S = ⊤) (v : G) (hv : v * v ∈ P) (hn : ∀ p ∈ P, v⁻¹ * p * v ∈ P)
    (hgen : ∀ a ∈ S, a ∈ P ∨ v⁻¹ * a ∈ P) : P.FiniteIndex ∧ ∀ x, x * x ∈ P := by
  have hall : ∀ x : G, x ∈ P ∨ v⁻¹ * x ∈ P := fun x => by
    induction hS ▸ Subgroup.mem_top x using Subgroup.closure_induction with
    | mem a ha => exact hgen a ha
    | one => exact .inl P.one_mem
    | mul x y _ _ hx hy =>
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact .inl (mul_mem hx hy)
      · refine .inr ?_
        rw [show v⁻¹ * (x * y) = v⁻¹ * x * v * (v⁻¹ * y) by group]
        exact mul_mem (hn x hx) hy
      · exact .inr (mul_assoc v⁻¹ x y ▸ mul_mem hx hy)
      · refine .inl ?_
        rw [show x * y = v * v * (v⁻¹ * (v⁻¹ * x) * v) * (v⁻¹ * y) by group]
        exact mul_mem (mul_mem hv (hn _ hx)) hy
    | inv x _ hx =>
      refine hx.imp inv_mem fun hx => ?_
      rw [show v⁻¹ * x⁻¹ = v⁻¹ * (v⁻¹ * x)⁻¹ * v * (v * v)⁻¹ by group]
      exact mul_mem (hn _ (inv_mem hx)) (inv_mem hv)
  have : Finite (G ⧸ P) := Finite.of_surjective
    (fun b : Bool => ((bif b then v else 1 : G) : G ⧸ P)) fun q => by
      induction q using QuotientGroup.induction_on with | _ x => ?_
      rcases hall x with h | h
      · exact ⟨false, QuotientGroup.eq.2 (by simpa using h)⟩
      · exact ⟨true, QuotientGroup.eq.2 h⟩
  refine ⟨Subgroup.finiteIndex_of_finite_quotient, fun x => ?_⟩
  rcases hall x with h | h
  · exact mul_mem h h
  · rw [show x * x = v * v * (v⁻¹ * (v⁻¹ * x) * v) * (v⁻¹ * x) by group]
    exact mul_mem (mul_mem hv (hn _ h)) h

variable {ε : Bool} {g r n : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ}

/-- **A base is large or a boundary subgroup has finite index and contains all squares.** -/
theorem isLarge_or_sq_mem (hn : 0 < n) (h₂ : ∀ i, 2 ≤ α i) (hc : ε = false → g ≠ 0) :
    IsLarge ε g n α ∨
      ∃ j : Fin n, (peripheralSubgroup j : Subgroup (BorderedGroup ε g n α β)).FiniteIndex ∧
        ∀ x, x * x ∈ (peripheralSubgroup j : Subgroup (BorderedGroup ε g n α β)) := by
  refine or_iff_not_imp_right.2 fun hex => ?_
  have key : ∀ j : Fin n, ∀ v : BorderedGroup ε g n α β, v * v ∈ peripheralSubgroup j →
      v⁻¹ * periph j * v ∈ peripheralSubgroup j →
      (∀ a : Gen ε g (r + n), PresentedGroup.of (some a) ∈
          (peripheralSubgroup j : Subgroup (BorderedGroup ε g n α β)) ∨
        v⁻¹ * PresentedGroup.of (some a) ∈ peripheralSubgroup j) → False := by
    intro j v hv hp hgen
    have hf : fibre ∈ (peripheralSubgroup j : Subgroup (BorderedGroup ε g n α β)) :=
      Subgroup.subset_closure (by simp)
    refine hex ⟨j, finiteIndex_of_generators (P := peripheralSubgroup j)
      (PresentedGroup.closure_range_of _) v hv (fun p hp' => ?_) ?_⟩
    · induction hp' using Subgroup.closure_induction with
      | mem x hx =>
        rcases hx with rfl | rfl
        · exact hp
        · have := conj_fibre_bordered (α := α) (β := β) v⁻¹
          rw [inv_inv] at this
          exact this ▸ zpow_mem hf _
      | one => simp
      | mul x y _ _ hx hy =>
        rw [show v⁻¹ * (x * y) * v = v⁻¹ * x * v * (v⁻¹ * y * v) by group]
        exact mul_mem hx hy
      | inv x _ hx =>
        rw [show v⁻¹ * x⁻¹ * v = (v⁻¹ * x * v)⁻¹ by group]
        exact inv_mem hx
    · rintro _ ⟨_ | a, rfl⟩
      · exact .inl hf
      · exact hgen a
  have hper : ∀ j : Fin n, periph j ∈
      (peripheralSubgroup j : Subgroup (BorderedGroup ε g n α β)) :=
    fun j => Subgroup.subset_closure (by simp)
  have hbase : FreeGroup.lift (fun a => (PresentedGroup.of (some a) : BorderedGroup ε g n α β))
      (baseWord ε g (r + n)) = 1 := by
    rw [← mk_liftWord_baseWord (ε := ε) (g := g) (n := n) (α := α) (β := β)]
    exact DFunLike.congr_fun (FreeGroup.ext_hom (FreeGroup.lift _)
      ((PresentedGroup.mk _).comp liftWord) fun _ => by simp [liftWord, PresentedGroup.of]) _
  refine ⟨hn, h₂, fun e => Nat.pos_of_ne_zero (hc e), fun he hg => ?_, fun he hg => ?_,
    fun he hg hn1 hr => ?_⟩
  · by_contra hlt
    subst he hg
    obtain rfl : r = 0 := by omega
    obtain rfl : n = 1 := by omega
    set v : BorderedGroup false 1 1 α β := PresentedGroup.of (some (.inr (0, ())))
    have hrel : periph 0 * (v * v) = 1 := by
      simpa [baseWord, surfaceWord, List.finRange, periph, v, sq] using hbase
    have hvv : periph 0 = (v * v)⁻¹ := eq_inv_of_mul_eq_one_left hrel
    have hv2 : v * v ∈ peripheralSubgroup 0 := by
      rw [← inv_inv (v * v), ← hvv]
      exact inv_mem (hper 0)
    refine key 0 v hv2 ?_ ?_
    · rw [hvv, show v⁻¹ * (v * v)⁻¹ * v = (v * v)⁻¹ by group]
      exact inv_mem hv2
    · rintro (i | ⟨k, ⟨⟩⟩)
      · refine .inl (Fin.addCases (fun k => k.elim0) (fun k => ?_) i)
        rw [Subsingleton.elim k 0]
        exact hper 0
      · refine .inr ?_
        rw [Subsingleton.elim k 0]
        simp [v]
  · by_contra hlt
    subst he hg
    refine key ⟨0, hn⟩ 1 (by simp) (by simpa using hper _) fun a => .inl ?_
    rcases a with i | ⟨k, _⟩
    swap
    · exact k.elim0
    rcases (by omega : r = 0 ∧ n = 1 ∨ r = 1 ∧ n = 1 ∨ r = 0 ∧ n = 2) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine Fin.addCases (fun k => k.elim0) (fun k => ?_) i
      rw [Subsingleton.elim k 0]
      exact hper 0
    · have hrel : PresentedGroup.of (some (cone (Fin.castAdd 1 (0 : Fin 1)))) * periph 0 =
          (1 : BorderedGroup true 0 1 α β) := by
        simpa [baseWord, surfaceWord, List.finRange, periph] using hbase
      refine Fin.addCases (fun k => ?_) (fun k => ?_) i
      · rw [Subsingleton.elim k 0]
        exact eq_inv_of_mul_eq_one_left hrel ▸ inv_mem (hper 0)
      · rw [Subsingleton.elim k 0]
        exact hper 0
    · have hrel : periph 0 * periph 1 = (1 : BorderedGroup true 0 2 α β) := by
        simpa [baseWord, surfaceWord, List.finRange, periph] using hbase
      refine Fin.addCases (fun k => k.elim0) (fun k => ?_) i
      match k with
      | 0 => exact hper 0
      | 1 =>
        show periph 1 ∈ _
        exact eq_inv_of_mul_eq_one_right hrel ▸ inv_mem (hper 0)
  · by_contra hall
    subst he hg hn1 hr
    simp only [not_exists, not_le] at hall
    have hα : ∀ i, α i = 2 := fun i => le_antisymm (Nat.lt_succ_iff.1 (hall i)) (h₂ i)
    set x : Fin 2 → BorderedGroup true 0 1 α β := fun i =>
      PresentedGroup.of (some (cone (Fin.castAdd 1 i)))
    have hsq : ∀ i, x i * x i ∈ peripheralSubgroup 0 := fun i => by
      have hpow := cone_pow_eq (ε := true) (g := 0) (n := 1) (α := α) (β := β) i
      rw [hα i, sq] at hpow
      rw [show x i * x i = fibre ^ (-β i) by
        simpa [x, liftWord, coneGen, PresentedGroup.of] using hpow]
      exact zpow_mem (Subgroup.subset_closure (by simp)) _
    have hrel : x 0 * x 1 * periph 0 = 1 := by
      simpa [baseWord, surfaceWord, List.finRange, periph, x, mul_assoc] using hbase
    have hp : periph 0 = (x 1)⁻¹ * (x 0)⁻¹ := by
      rw [← mul_inv_rev]
      exact eq_inv_of_mul_eq_one_right hrel
    refine key 0 (x 0) (hsq 0) ?_ ?_
    · rw [hp, show (x 0)⁻¹ * ((x 1)⁻¹ * (x 0)⁻¹) * x 0 =
        (x 0 * x 0)⁻¹ * (x 0 * x 1) * (x 1 * x 1)⁻¹ by group]
      refine mul_mem (mul_mem (inv_mem (hsq 0)) ?_) (inv_mem (hsq 1))
      rw [eq_inv_of_mul_eq_one_left hrel]
      exact inv_mem (hper 0)
    · rintro (i | ⟨k, _⟩)
      swap
      · exact k.elim0
      refine Fin.addCases (fun k => .inr ?_) (fun k => .inl ?_) i
      · match k with
        | 0 => simp [x]
        | 1 =>
          show (x 0)⁻¹ * x 1 ∈ _
          rw [show (x 0)⁻¹ * x 1 = (x 0 * x 0)⁻¹ * (x 0 * x 1) by group,
            eq_inv_of_mul_eq_one_left hrel]
          exact mul_mem (inv_mem (hsq 0)) (inv_mem (hper 0))
      · rw [Subsingleton.elim k 0]
        exact hper 0

/-- **When all boundary subgroups have infinite index the base is large.** -/
theorem isLarge_of_index_eq_zero (hn : 0 < n) (h₂ : ∀ i, 2 ≤ α i) (hc : ε = false → g ≠ 0)
    (h : ∀ j : Fin n, (peripheralSubgroup j : Subgroup (BorderedGroup ε g n α β)).index = 0) :
    IsLarge ε g n α :=
  (isLarge_or_sq_mem (β := β) hn h₂ hc).resolve_right fun ⟨j, hj, _⟩ => hj.index_ne_zero (h j)

/-- **A base is large or the squares of its bordered group commute.** -/
theorem isLarge_or_commute_sq (hn : 0 < n) (h₂ : ∀ i, 2 ≤ α i) (hc : ε = false → g ≠ 0) :
    IsLarge ε g n α ∨ ∀ a b : BorderedGroup ε g n α β, Commute (a * a) (b * b) := by
  refine (isLarge_or_sq_mem (β := β) hn h₂ hc).imp_right fun ⟨j, _, hsq⟩ a b => ?_
  obtain ⟨p, q, hpq⟩ := mem_peripheralSubgroup.1 (hsq a)
  obtain ⟨p', q', hpq'⟩ := mem_peripheralSubgroup.1 (hsq b)
  have hc' := commute_periph_fibre (ε := ε) (g := g) (α := α) (β := β) j
  rw [← hpq, ← hpq']
  exact (((Commute.refl _).zpow_zpow p p').mul_right (hc'.zpow_zpow p q')).mul_left
    ((hc'.symm.zpow_zpow q p').mul_right ((Commute.refl _).zpow_zpow q q'))

end LowDimensionalTopology.SeifertBordered
