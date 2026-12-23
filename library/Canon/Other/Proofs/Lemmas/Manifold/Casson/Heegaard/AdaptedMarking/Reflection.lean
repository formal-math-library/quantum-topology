import Canon.Other.Proofs.CharacterVariety.GoldmanForm

/-!
# Reflecting standard generators in the second curve of the first handle

Standard generators stay standard when the second of the first pair is inverted and the other
pairs are exchanged, taken in the reverse order and conjugated by it. This is the change of
standard generators under a reflection of the first handle.

## Main results

* `Canon.CharacterVariety.IsStandardSurfaceGenerators.reflect`
-/

noncomputable section

open scoped commutatorElement

namespace Canon.CharacterVariety

variable {n : ℕ}

/-- The reflection of the free group of rank `2 (n + 1)`. -/
def reflectHom (n : ℕ) : FreeGroup (Fin (n + 1) × Fin 2) →* FreeGroup (Fin (n + 1) × Fin 2) :=
  FreeGroup.lift fun p =>
    Fin.cases (![FreeGroup.of (0, 0), (FreeGroup.of (0, 1))⁻¹] p.2)
      (fun k => (FreeGroup.of (0, 1))⁻¹ * FreeGroup.of (k.rev.succ, p.2.rev) *
        FreeGroup.of (0, 1)) p.1

theorem reflectHom_of_zero (j : Fin 2) :
    reflectHom n (FreeGroup.of (0, j)) =
      ![FreeGroup.of (0, 0), (FreeGroup.of (0, 1))⁻¹] j := by
  simp [reflectHom]

theorem reflectHom_of_succ (k : Fin n) (j : Fin 2) :
    reflectHom n (FreeGroup.of (k.succ, j)) =
      (FreeGroup.of (0, 1))⁻¹ * FreeGroup.of (k.rev.succ, j.rev) * FreeGroup.of (0, 1) := by
  simp [reflectHom]

theorem reflectHom_involutive (n : ℕ) : Function.Involutive (reflectHom n) := fun w => by
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of p =>
    obtain ⟨i, j⟩ := p
    induction i using Fin.cases with
    | zero => fin_cases j <;> simp [reflectHom_of_zero]
    | succ k =>
      show reflectHom n (reflectHom n (FreeGroup.of (k.succ, j))) = FreeGroup.of (k.succ, j)
      simp [reflectHom_of_succ, reflectHom_of_zero]
      group
  | inv_of p h => rw [map_inv, map_inv, h]
  | mul u v hu hv => rw [map_mul, map_mul, hu, hv]

/-- The product of conjugates of inverses in reverse order is the conjugate of the inverse of the
product. -/
theorem prod_ofFn_conj_inv {G : Type*} [Group G] (c : G) (f : Fin n → G) :
    (List.ofFn fun k => c * (f k.rev)⁻¹ * c⁻¹).prod = c * (List.ofFn f).prod⁻¹ * c⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.ofFn_succ]
    simp only [Fin.rev_last, Fin.rev_castSucc, List.prod_cons, List.prod_nil, mul_one, mul_inv_rev]
    rw [ih fun k => f k.succ]
    group

/-- The reflection carries the relator to a conjugate of its inverse. -/
theorem reflectHom_orientableWord :
    reflectHom n (SurfaceWord.orientableWord (n + 1)) =
      (FreeGroup.of (0, 0) * (FreeGroup.of (0, 1))⁻¹ * (FreeGroup.of (0, 0))⁻¹) *
        (SurfaceWord.orientableWord (n + 1))⁻¹ *
        (FreeGroup.of (0, 0) * (FreeGroup.of (0, 1))⁻¹ * (FreeGroup.of (0, 0))⁻¹)⁻¹ := by
  simp only [SurfaceWord.orientableWord, List.ofFn_succ, List.prod_cons, map_mul,
    map_commutatorElement, map_list_prod, List.map_ofFn, reflectHom_of_zero, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Function.comp_def, reflectHom_of_succ]
  have e : ∀ k : Fin n,
      ⁅(FreeGroup.of ((0 : Fin (n + 1)), (1 : Fin 2)))⁻¹ *
          FreeGroup.of (k.rev.succ, (0 : Fin 2).rev) * FreeGroup.of (0, 1),
        (FreeGroup.of ((0 : Fin (n + 1)), (1 : Fin 2)))⁻¹ *
          FreeGroup.of (k.rev.succ, (1 : Fin 2).rev) * FreeGroup.of (0, 1)⁆ =
      (FreeGroup.of ((0 : Fin (n + 1)), (1 : Fin 2)))⁻¹ *
        ⁅FreeGroup.of (k.rev.succ, (0 : Fin 2)), FreeGroup.of (k.rev.succ, (1 : Fin 2))⁆⁻¹ *
        ((FreeGroup.of ((0 : Fin (n + 1)), (1 : Fin 2)))⁻¹)⁻¹ := fun k => by
    rw [commutatorElement_inv]
    simp only [commutatorElement_def, show (0 : Fin 2).rev = 1 from rfl,
      show (1 : Fin 2).rev = 0 from rfl]
    group
  simp only [e]
  rw [prod_ofFn_conj_inv (FreeGroup.of ((0 : Fin (n + 1)), (1 : Fin 2)))⁻¹ fun k : Fin n =>
    ⁅FreeGroup.of (k.succ, (0 : Fin 2)), FreeGroup.of (k.succ, (1 : Fin 2))⁆]
  simp only [commutatorElement_def]
  group

/-- The reflection keeps the normal closure of the relator. -/
theorem map_reflectHom_normalClosure_le :
    (Subgroup.normalClosure {SurfaceWord.orientableWord (n + 1)}).map (reflectHom n) ≤
      Subgroup.normalClosure {SurfaceWord.orientableWord (n + 1)} := by
  rw [Subgroup.map_normalClosure _ _ (reflectHom_involutive n).surjective, Set.image_singleton]
  refine Subgroup.normalClosure_le_normal ?_
  rw [Set.singleton_subset_iff, SetLike.mem_coe, reflectHom_orientableWord]
  exact Subgroup.normalClosure_normal.conj_mem _
    (inv_mem (Subgroup.subset_normalClosure (Set.mem_singleton _))) _

variable {π : Type*} [Group π] {a b : Fin (n + 1) → π}

/-- The first pair with its second element inverted, followed by the other pairs exchanged, in the
reverse order and conjugated by that element, are standard generators again. -/
theorem IsStandardSurfaceGenerators.reflect (h : IsStandardSurfaceGenerators a b) :
    IsStandardSurfaceGenerators
      (Fin.cases (a 0) fun k => (b 0)⁻¹ * b k.rev.succ * b 0)
      (Fin.cases (b 0)⁻¹ fun k => (b 0)⁻¹ * a k.rev.succ * b 0) := by
  set L := FreeGroup.lift fun p : Fin (n + 1) × Fin 2 => ![a p.1, b p.1] p.2
  set a' : Fin (n + 1) → π := Fin.cases (a 0) fun k => (b 0)⁻¹ * b k.rev.succ * b 0
  set b' : Fin (n + 1) → π := Fin.cases (b 0)⁻¹ fun k => (b 0)⁻¹ * a k.rev.succ * b 0
  have e : (FreeGroup.lift fun p : Fin (n + 1) × Fin 2 => ![a' p.1, b' p.1] p.2) =
      L.comp (reflectHom n) := by
    refine FreeGroup.ext_hom _ _ fun ⟨i, j⟩ => ?_
    induction i using Fin.cases <;> fin_cases j <;>
      simp [L, a', b', reflectHom_of_zero, reflectHom_of_succ]
  refine ⟨?_, ?_⟩
  · rw [e, MonoidHom.coe_comp]
    exact h.surjective.comp (reflectHom_involutive n).surjective
  · rw [e]
    have hN := map_reflectHom_normalClosure_le (n := n)
    ext w
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ← MonoidHom.mem_ker, h.ker_eq]
    refine ⟨fun hw => ?_, fun hw => hN (Subgroup.mem_map_of_mem _ hw)⟩
    have := hN (Subgroup.mem_map_of_mem (reflectHom n) hw)
    rwa [reflectHom_involutive n w] at this

end Canon.CharacterVariety

end
