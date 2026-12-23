import Canon.Models.PrincipalSeparation.SpernerDoors
import Mathlib.GroupTheory.Perm.Fin

open Finset Equiv

namespace PrincipalSeparation

/-- A Kuhn simplex of the grid is full when its vertices carry every label. -/
abbrev IsFull {d : ℕ} (lab : (Fin d → ℕ) → Fin (d + 1)) (c : (Fin d → ℕ) × Perm (Fin d)) :
    Prop :=
  univ.image (fun k : Fin (d + 1) ↦ lab (kuhnPt c.1 c.2 k)) = univ

/-- The labelling rule of the cubical Sperner lemma on the grid `{0, …, m}ᵈ`: the label `i < d`
is given only off the face `xᵢ = m`, the last label only off every face `xᵢ = 0`. -/
def SpernerRule {d : ℕ} (m : ℕ) (lab : (Fin d → ℕ) → Fin (d + 1)) : Prop :=
  (∀ v : Fin d → ℕ, (∀ i, v i ≤ m) → ∀ i : Fin d, lab v = i.castSucc → v i < m) ∧
    (∀ v : Fin d → ℕ, (∀ i, v i ≤ m) → lab v = Fin.last d → ∀ i, 0 < v i)

/-- A simplex whose first step is along the coordinate `0`, based on the face `x₀ = a`: its
vertices after the first are those of the simplex one dimension lower, on the face `x₀ = a + 1`.
-/
theorem kuhnPt_cons {n : ℕ} (a : ℕ) (u : Fin n → ℕ) (τ : Perm (Fin n)) (k : ℕ) :
    kuhnPt (Fin.cons a u : Fin (n + 1) → ℕ) (Perm.decomposeFin.symm (0, τ)) (k + 1) =
      (Fin.cons (a + 1) (kuhnPt u τ k) : Fin (n + 1) → ℕ) := by
  funext i
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · have h0 : (Perm.decomposeFin.symm (0, τ)).symm 0 = 0 := by
      rw [Equiv.symm_apply_eq, Perm.decomposeFin_symm_apply_zero]
    simp only [kuhnPt, h0, Fin.cons_zero, Fin.val_zero]
    simp
  · have h1 : (Perm.decomposeFin.symm (0, τ)).symm i.succ = (τ.symm i).succ := by
      rw [Equiv.symm_apply_eq, Perm.decomposeFin_symm_apply_succ, swap_self, Equiv.refl_apply,
        Equiv.apply_symm_apply]
    simp only [kuhnPt, h1, Fin.cons_succ, Fin.val_succ]
    by_cases h : (τ.symm i : ℕ) < k
    · simp only [h, if_true, show (τ.symm i : ℕ) + 1 < k + 1 by omega]
    · simp only [h, if_false, show ¬ (τ.symm i : ℕ) + 1 < k + 1 by omega]

/-- A door on the boundary of the grid is the facet opposite the first vertex of a simplex whose
first step is along the coordinate `0`. -/
theorem isBdry_door {n m : ℕ} {lab : (Fin (n + 1) → ℕ) → Fin (n + 2)} (hlab : SpernerRule m lab)
    {v : Fin (n + 1) → ℕ} {σ : Perm (Fin (n + 1))} {j : Fin (n + 2)}
    (hv : ∀ i, v i < m) (hd : IsDoor lab ((v, σ), j)) (hb : IsBdry m ((v, σ), j)) :
    j = 0 ∧ σ 0 = 0 := by
  have hgrid : ∀ k : ℕ, ∀ i, kuhnPt v σ k i ≤ m := fun k i ↦
    (kuhnPt_mem_cell v σ k i).2.trans (hv i)
  have hl0 : (Fin.last (n + 1)) ≠ 0 := fun h ↦ by
    have := congrArg Fin.val h
    simp at this
  simp only [IsDoor, facetPts, image_image] at hd
  rcases hb with ⟨hj, hvm⟩ | ⟨hj, hv0⟩
  · refine ⟨hj, ?_⟩
    subst hj
    dsimp only at hvm
    by_contra hσ
    have hc : (σ 0).castSucc ∈ univ.erase (0 : Fin (n + 2)) := by
      refine mem_erase.2 ⟨fun h ↦ hσ (Fin.ext ?_), mem_univ _⟩
      simpa using congrArg Fin.val h
    rw [← hd] at hc
    obtain ⟨k, hk, hkl⟩ := mem_image.1 hc
    have hk0 : 0 < (k : ℕ) := Nat.pos_of_ne_zero fun h ↦ (mem_erase.1 hk).1 (Fin.ext h)
    have h1 := hlab.1 _ (hgrid k) (σ 0) hkl
    have h2 : kuhnPt v σ k (σ 0) = v (σ 0) + 1 := by
      simp only [kuhnPt, Equiv.symm_apply_apply, Fin.val_zero]
      rw [if_pos hk0]
    omega
  · subst hj
    dsimp only at hv0
    have hc : Fin.last (n + 1) ∈ univ.erase (0 : Fin (n + 2)) := mem_erase.2 ⟨hl0, mem_univ _⟩
    rw [← hd] at hc
    obtain ⟨k, hk, hkl⟩ := mem_image.1 hc
    have hkn : (k : ℕ) ≤ n := by
      have h3 := Fin.val_lt_last (mem_erase.1 hk).1
      omega
    have h1 := hlab.2 _ (hgrid k) hkl (σ (Fin.last n))
    have h2 : kuhnPt v σ k (σ (Fin.last n)) = 0 := by
      simp only [kuhnPt, Equiv.symm_apply_apply, Fin.val_last]
      rw [if_neg (by omega), hv0]
    omega

/-- The labelling of the face `x₀ = m`, lowered by one. -/
def faceLab {n : ℕ} (m : ℕ) (lab : (Fin (n + 1) → ℕ) → Fin (n + 2)) (w : Fin n → ℕ) :
    Fin (n + 1) :=
  if h : lab (Fin.cons m w) = 0 then 0 else (lab (Fin.cons m w)).pred h

/-- On the face `x₀ = m` no point carries the label `0`, so lowering the labels loses nothing. -/
theorem succ_faceLab {n m : ℕ} {lab : (Fin (n + 1) → ℕ) → Fin (n + 2)} (hlab : SpernerRule m lab)
    {w : Fin n → ℕ} (hw : ∀ i, w i ≤ m) : (faceLab m lab w).succ = lab (Fin.cons m w) := by
  have hgrid : ∀ i, (Fin.cons m w : Fin (n + 1) → ℕ) i ≤ m := fun i ↦ by
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · simp
    · simpa using hw i
  have hne : lab (Fin.cons m w) ≠ 0 := fun h ↦ by
    have := hlab.1 _ hgrid 0 (by rw [h, Fin.castSucc_zero])
    simp at this
  simp only [faceLab, dif_neg hne, Fin.succ_pred]

/-- The lowered labelling of the face obeys the labelling rule one dimension lower. -/
theorem spernerRule_faceLab {n m : ℕ} {lab : (Fin (n + 1) → ℕ) → Fin (n + 2)}
    (hlab : SpernerRule m lab) : SpernerRule m (faceLab m lab) := by
  have hgrid : ∀ w : Fin n → ℕ, (∀ i, w i ≤ m) → ∀ i, (Fin.cons m w : Fin (n + 1) → ℕ) i ≤ m :=
    fun w hw i ↦ by
      refine Fin.cases ?_ (fun i ↦ ?_) i
      · simp
      · simpa using hw i
  refine ⟨fun w hw i hi ↦ ?_, fun w hw hi i ↦ ?_⟩
  · have h1 : lab (Fin.cons m w) = i.succ.castSucc := by
      rw [← succ_faceLab hlab hw, hi, Fin.succ_castSucc]
    simpa using hlab.1 _ (hgrid w hw) i.succ h1
  · have h1 : lab (Fin.cons m w) = Fin.last (n + 1) := by
      rw [← succ_faceLab hlab hw, hi, Fin.succ_last]
    simpa using hlab.2 _ (hgrid w hw) h1 i.succ

/-- A set of labels raised by one is all labels but `0` exactly when it was every label. -/
theorem image_succ_eq_erase_zero_iff {n : ℕ} (T : Finset (Fin (n + 1))) :
    T.image Fin.succ = univ.erase 0 ↔ T = univ := by
  constructor
  · intro h
    refine eq_univ_of_forall fun y ↦ ?_
    have hy : y.succ ∈ T.image Fin.succ := by
      rw [h]
      exact mem_erase.2 ⟨Fin.succ_ne_zero y, mem_univ _⟩
    obtain ⟨x, hx, hxy⟩ := mem_image.1 hy
    rw [← Fin.succ_inj.1 hxy]
    exact hx
  · rintro rfl
    rw [Fin.image_succ_univ, compl_singleton]

/-- The facet opposite the first vertex of a simplex based on the face `x₀ = m - 1` with first
step along `0`: the simplex one dimension lower, put on the face `x₀ = m`. -/
theorem facetPts_cons {n m : ℕ} (hm : 0 < m) (u : Fin n → ℕ) (τ : Perm (Fin n)) :
    facetPts (Fin.cons (m - 1) u : Fin (n + 1) → ℕ) (Perm.decomposeFin.symm (0, τ)) 0 =
      univ.image fun k : Fin (n + 1) ↦ (Fin.cons m (kuhnPt u τ k) : Fin (n + 1) → ℕ) := by
  rw [facetPts, ← compl_singleton, ← Fin.image_succ_univ, image_image]
  refine image_congr fun k _ ↦ ?_
  simp only [Function.comp_apply, Fin.val_succ]
  rw [kuhnPt_cons, Nat.sub_add_cancel hm]

/-- For a simplex based on the face `x₀ = m - 1` with first step along `0`, the facet opposite the
first vertex is a door exactly when the simplex one dimension lower is full for the lowered
labels. -/
theorem isDoor_cons_iff {n m : ℕ} (hm : 0 < m) {lab : (Fin (n + 1) → ℕ) → Fin (n + 2)}
    (hlab : SpernerRule m lab) {u : Fin n → ℕ} (hu : ∀ i, u i < m) (τ : Perm (Fin n)) :
    IsDoor lab (((Fin.cons (m - 1) u : Fin (n + 1) → ℕ), Perm.decomposeFin.symm (0, τ)), 0) ↔
      IsFull (faceLab m lab) (u, τ) := by
  simp only [IsDoor, IsFull]
  rw [facetPts_cons hm, image_image, ← image_succ_eq_erase_zero_iff, image_image]
  have : (lab ∘ fun k : Fin (n + 1) ↦ (Fin.cons m (kuhnPt u τ k) : Fin (n + 1) → ℕ)) =
      Fin.succ ∘ fun k : Fin (n + 1) ↦ faceLab m lab (kuhnPt u τ k) := by
    funext k
    simp only [Function.comp_apply]
    rw [succ_faceLab hlab fun i ↦ (kuhnPt_mem_cell u τ k i).2.trans (hu i)]
  rw [this]

/-- The boundary doors of the grid `{0, …, m}ⁿ⁺¹` are as many as the full simplices of the face
`x₀ = m` for the lowered labels. -/
theorem card_boundary_doors {n m : ℕ} (hm : 0 < m) {lab : (Fin (n + 1) → ℕ) → Fin (n + 2)}
    (hlab : SpernerRule m lab) :
    ((kuhnCells (n + 1) m ×ˢ univ).filter (fun x ↦ IsDoor lab x ∧ IsBdry m x)).card =
      ((kuhnCells n m).filter (IsFull (faceLab m lab))).card := by
  symm
  refine card_bij (fun c _ ↦ (((Fin.cons (m - 1) c.1 : Fin (n + 1) → ℕ),
    Perm.decomposeFin.symm (0, c.2)), 0)) ?_ ?_ ?_
  · rintro ⟨u, τ⟩ hc
    simp only [kuhnCells, mem_filter, mem_product, Fintype.mem_piFinset, mem_range, mem_univ,
      and_true] at hc
    simp only [kuhnCells, mem_filter, mem_product, Fintype.mem_piFinset, mem_range, mem_univ,
      and_true]
    refine ⟨fun i ↦ ?_, (isDoor_cons_iff hm hlab hc.1 τ).2 hc.2, Or.inl ⟨rfl, ?_⟩⟩
    · refine Fin.cases ?_ (fun i ↦ ?_) i
      · simp only [Fin.cons_zero]
        omega
      · simpa using hc.1 i
    · simp only [Perm.decomposeFin_symm_apply_zero, Fin.cons_zero]
      omega
  · rintro ⟨u, τ⟩ _ ⟨u', τ'⟩ _ h
    simp only [Prod.mk.injEq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    have hu : u = u' := by
      funext i
      simpa using congrFun h1 i.succ
    have hτ := Perm.decomposeFin.symm.injective h2
    simp only [Prod.mk.injEq, true_and] at hτ
    rw [hu, hτ]
  · rintro ⟨⟨v, σ⟩, j⟩ hx
    simp only [kuhnCells, mem_filter, mem_product, Fintype.mem_piFinset, mem_range, mem_univ,
      and_true] at hx
    obtain ⟨hv, hd, hb⟩ := hx
    obtain ⟨rfl, hσ0⟩ := isBdry_door hlab hv hd hb
    have hv0 : v 0 = m - 1 := by
      rcases hb with ⟨-, h⟩ | ⟨h, -⟩
      · dsimp only at h
        rw [hσ0] at h
        omega
      · exact absurd h.symm (fun h ↦ by
          have := congrArg Fin.val h
          simp at this)
    have hdec : Perm.decomposeFin σ = (0, (Perm.decomposeFin σ).2) := by
      refine Prod.ext ?_ rfl
      have := Perm.decomposeFin_symm_apply_zero (Perm.decomposeFin σ).1 (Perm.decomposeFin σ).2
      rw [Prod.mk.eta, Equiv.symm_apply_apply] at this
      rw [← this, hσ0]
    have hσ : Perm.decomposeFin.symm (0, (Perm.decomposeFin σ).2) = σ := by
      rw [← hdec, Equiv.symm_apply_apply]
    have hvc : (Fin.cons (m - 1) (Fin.tail v) : Fin (n + 1) → ℕ) = v := by
      rw [← hv0, Fin.cons_self_tail]
    have hu : ∀ i, Fin.tail v i < m := fun i ↦ hv i.succ
    refine ⟨(Fin.tail v, (Perm.decomposeFin σ).2), ?_, ?_⟩
    · simp only [kuhnCells, mem_filter, mem_product, Fintype.mem_piFinset, mem_range, mem_univ,
        and_true]
      refine ⟨hu, (isDoor_cons_iff hm hlab hu _).1 ?_⟩
      rw [hσ, hvc]
      exact hd
    · simp only [hσ, hvc]

end PrincipalSeparation
