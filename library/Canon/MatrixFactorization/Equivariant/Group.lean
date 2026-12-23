import Canon.MatrixFactorization.Equivariant.Morphism
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Inversion and insertion of a copy in `G × B^ℓ × T_sc`

The inversion of the group is regular, and a group with one copy of the Borel subgroup more
contains the smaller one.
-/

noncomputable section

open Matrix

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

theorem coe_inv_borel (b : borelSubgroup n) :
    (((b⁻¹ : borelSubgroup n) : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      ((b : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)⁻¹ := by
  rw [Subgroup.coe_inv, Matrix.coe_units_inv]

theorem borel_diag_mul (b c : borelSubgroup n) (i : Fin n) :
    (((b * c : borelSubgroup n) : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i i =
      ((b : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i i *
        ((c : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i i := by
  show (((b : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
    ((c : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) i i = _
  rw [Matrix.mul_apply, Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)]
  rcases lt_or_gt_of_ne hj with h | h
  · rw [show ((b : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i j = 0 from b.2 h, zero_mul]
  · rw [show ((c : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) j i = 0 from c.2 h, mul_zero]

theorem borel_diag_mul_inv (b : borelSubgroup n) (i : Fin n) :
    ((b : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i i *
      (((b⁻¹ : borelSubgroup n) : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i i = 1 := by
  rw [← borel_diag_mul, mul_inv_cancel]
  simp

/-- The Borel subgroup is an affine variety, with the entries and the inverses of the diagonal
entries as coordinates. -/
theorem isCoordinateRing_borel : IsCoordinateRing (Algebra.adjoin ℂ
    (Set.range (fun (p : Fin n × Fin n) (b : borelSubgroup n) => (b : GL (Fin n) ℂ).val p.1 p.2) ∪
      Set.range fun (i : Fin n) (b : borelSubgroup n) => ((b : GL (Fin n) ℂ).val i i)⁻¹)) := by
  refine isCoordinateRing_adjoin (Subalgebra.fg_def.2 ⟨_, (Set.finite_range _).union
    (Set.finite_range _), rfl⟩) (fun b b' h => Subtype.ext (Units.ext (Matrix.ext fun i j =>
      h _ (Or.inl ⟨(i, j), rfl⟩)))) fun χ => ?_
  let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
    χ ⟨_, Algebra.subset_adjoin (Or.inl ⟨(i, j), rfl⟩)⟩
  have hM : M.BlockTriangular id := fun i j hij =>
    (congrArg χ (Subtype.ext (funext fun b => b.2 hij))).trans (map_zero χ)
  have hi (i : Fin n) : M i i * χ ⟨_, Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)⟩ = 1 :=
    (map_mul χ _ _).symm.trans ((congrArg χ (Subtype.ext (funext fun b => mul_inv_cancel₀
      (left_ne_zero_of_mul_eq_one (borel_diag_mul_inv b i))))).trans (map_one χ))
  have hdet : M.det ≠ 0 := by
    rw [det_of_isUpperTriangular hM]
    exact Finset.prod_ne_zero_iff.2 fun i _ => left_ne_zero_of_mul_eq_one (hi i)
  refine ⟨⟨GeneralLinearGroup.mkOfDetNeZero M hdet, hM⟩, ?_⟩
  rintro _ (⟨p, rfl⟩ | ⟨i, rfl⟩)
  · rfl
  · exact eq_inv_of_mul_eq_one_right (hi i)

/-- Inversion of `G × B^ℓ × T_sc` is regular when that of `G` is. -/
theorem inv_mem_equivGroupRing (hR : ∀ a ∈ R₀, (fun g => a g⁻¹) ∈ R₀)
    {f : EquivGroup G n ℓ → ℂ} (hf : f ∈ equivGroupRing R₀ n ℓ) :
    (fun h => f h⁻¹) ∈ equivGroupRing R₀ n ℓ := by
  have hentry : ∀ k i j, (fun h : EquivGroup G n ℓ =>
      ((h.2.1 k : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i j) ∈ equivGroupRing R₀ n ℓ :=
    fun k i j => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(k, i, j), rfl⟩)))
  have hinv : ∀ k i, (fun h : EquivGroup G n ℓ =>
      (((h.2.1 k : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i i)⁻¹) ∈ equivGroupRing R₀ n ℓ :=
    fun k i => Algebra.subset_adjoin (Or.inl (Or.inr ⟨(k, i), rfl⟩))
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨a, ha, rfl⟩ | ⟨⟨k, i, j⟩, rfl⟩) | ⟨⟨k, i⟩, rfl⟩) | hx
    · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨_, hR a ha, rfl⟩)))
    · let A : Matrix (Fin n) (Fin n) (equivGroupRing R₀ n ℓ) :=
        Matrix.of fun i j => ⟨_, hentry k i j⟩
      let ev : EquivGroup G n ℓ → (equivGroupRing R₀ n ℓ →+* ℂ) := fun h =>
        (Pi.evalRingHom (fun _ : EquivGroup G n ℓ => ℂ) h).comp
          (equivGroupRing R₀ n ℓ).val.toRingHom
      have := Subalgebra.mul_mem _ (Subalgebra.prod_mem _ fun i (_ : i ∈ Finset.univ) => hinv k i)
        (A.adjugate i j).2
      convert this using 1
      funext h
      show (((h.2.1 k)⁻¹ : borelSubgroup n) : GL (Fin n) ℂ).1 i j = _
      rw [coe_inv_borel, Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv,
        Matrix.det_of_isUpperTriangular (h.2.1 k).2, ← Finset.prod_inv_distrib, smul_eq_mul,
        Pi.mul_apply, Finset.prod_apply]
      congr 1
      have he := RingHom.map_adjugate (ev h) A
      exact (congrFun (congrFun he i) j).symm
    · show (fun h : EquivGroup G n ℓ =>
        ((((h.2.1 k)⁻¹ : borelSubgroup n) : GL (Fin n) ℂ).1 i i)⁻¹) ∈ _
      convert hentry k i i using 1
      funext h
      exact inv_eq_of_mul_eq_one_left (borel_diag_mul_inv (h.2.1 k) i)
    · refine Algebra.subset_adjoin (Or.inr ?_)
      rcases hx with rfl | rfl | rfl | rfl <;> simp
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

/-- The inclusion of groups that puts the identity in the copy `k`. -/
def extendHom (G : Type) [Group G] (n : ℕ) (k : Fin (ℓ + 1)) :
    EquivGroup G n ℓ →* EquivGroup G n (ℓ + 1) where
  toFun h := (h.1, k.insertNth 1 h.2.1, h.2.2)
  map_one' := Prod.ext rfl (Prod.ext (funext fun j => by
    cases j using Fin.succAboveCases k <;> simp) rfl)
  map_mul' g h := Prod.ext rfl (Prod.ext (funext fun j => by
    cases j using Fin.succAboveCases k <;> simp) rfl)

/-- The inclusion of strong groups that puts the identity in the copy `k`. -/
def extendStrong (G : Type) [Group G] (n : ℕ) (k : Fin (ℓ + 1)) :
    StrongGroup G n ℓ →* StrongGroup G n (ℓ + 1) where
  toFun s := (s.1, k.insertNth 1 s.2.1, s.2.2)
  map_one' := Prod.ext rfl (Prod.ext (funext fun j => by
    cases j using Fin.succAboveCases k <;> simp) rfl)
  map_mul' g h := Prod.ext rfl (Prod.ext (funext fun j => by
    cases j using Fin.succAboveCases k <;> simp) rfl)

theorem extendHom_strongIncl (k : Fin (ℓ + 1)) (s : StrongGroup G n ℓ) :
    extendHom G n k (strongIncl G n ℓ s) = strongIncl G n (ℓ + 1) (extendStrong G n k s) := by
  refine Prod.ext rfl (Prod.ext (funext fun j => ?_) rfl)
  show k.insertNth (α := fun _ => borelSubgroup n) 1 (fun i => borelDiag (s.2.1 i)) j =
    borelDiag (k.insertNth (α := fun _ => Fin n → ℂˣ) 1 s.2.1 j)
  cases j using Fin.succAboveCases k <;> simp

theorem restrictHom_extendHom (k : Fin (ℓ + 1)) (h : EquivGroup G n ℓ) :
    restrictHom G n (Fin.succAboveOrderEmb k) (extendHom G n k h) = h := by
  refine Prod.ext rfl (Prod.ext (funext fun j => ?_) rfl)
  simp [extendHom]

theorem restrictStrong_extendStrong (k : Fin (ℓ + 1)) (s : StrongGroup G n ℓ) :
    restrictStrong G n (Fin.succAboveOrderEmb k) (extendStrong G n k s) = s := by
  refine Prod.ext rfl (Prod.ext (funext fun j => ?_) rfl)
  simp [extendStrong, restrictStrong]

theorem extendHom_rootSubgroup (k : Fin (ℓ + 1)) (a : Root n ℓ) (t : ℂ) :
    extendHom G n k (rootSubgroup a t) =
      rootSubgroup (Root.mapCopy (Fin.succAboveOrderEmb k) a) t := by
  refine Prod.ext rfl (Prod.ext (funext fun j => ?_) rfl)
  show k.insertNth (α := fun _ => borelSubgroup n) 1 (Function.update (1 : Fin ℓ → borelSubgroup n) a.copy
    (borelTransvection a.row a.col a.row_lt_col t)) j =
    Function.update (1 : Fin (ℓ + 1) → borelSubgroup n) (k.succAbove a.copy)
      (borelTransvection a.row a.col a.row_lt_col t) j
  cases j using Fin.succAboveCases k with
  | x => simp [(Fin.succAbove_ne k a.copy).symm]
  | p j =>
    by_cases h : j = a.copy
    · subst h; simp
    · simp [Function.update_of_ne h, Function.update_of_ne (Fin.succAbove_right_injective.ne h)]

theorem mem_equivGroupRing_comp_extendHom (k : Fin (ℓ + 1)) {f : EquivGroup G n (ℓ + 1) → ℂ}
    (hf : f ∈ equivGroupRing R₀ n (ℓ + 1)) :
    (fun h => f (extendHom G n k h)) ∈ equivGroupRing R₀ n ℓ := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨a, ha, rfl⟩ | ⟨⟨j, p⟩, rfl⟩) | ⟨⟨j, p⟩, rfl⟩) | hx
    · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨a, ha, rfl⟩)))
    · cases j using Fin.succAboveCases k with
      | x =>
        convert Subalgebra.algebraMap_mem (equivGroupRing R₀ n ℓ)
          ((1 : Matrix (Fin n) (Fin n) ℂ) p.1 p.2) using 1
        funext h
        simp [extendHom, Pi.algebraMap_apply]
      | p j =>
        refine Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(j, p), ?_⟩)))
        funext h
        simp [extendHom]
    · cases j using Fin.succAboveCases k with
      | x =>
        convert (equivGroupRing R₀ n ℓ).one_mem using 1
        funext h
        simp [extendHom]
      | p j =>
        refine Algebra.subset_adjoin (Or.inl (Or.inr ⟨(j, p), ?_⟩))
        funext h
        simp [extendHom]
    · refine Algebra.subset_adjoin (Or.inr ?_)
      rcases hx with rfl | rfl | rfl | rfl <;> simp [extendHom]
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

end MatrixFactorization
