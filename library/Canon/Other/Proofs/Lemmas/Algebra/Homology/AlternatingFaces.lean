import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy

/-!
# Alternating sums of faces

Double alternating sums of faces vanish, extra degeneracies contract, and in simplicial abelian
groups a family of maps parametrised by the simplices of the interval makes its two ends agree on
cycles up to boundaries.

## Main definitions

* `Canon.faceBoundary`: the alternating sum of the faces of a simplicial abelian group.
* `Canon.IsExactFacesAt`: every cycle in a degree is a boundary.

## Main results

* `Canon.sum_sum_alternating_eq_zero`
* `Canon.sub_mem_range_faceBoundary_of_interval`
-/

open CategoryTheory AlgebraicTopology Simplicial Opposite

namespace Canon

/-- A double alternating sum of terms satisfying the identity of composite faces vanishes. -/
theorem sum_sum_alternating_eq_zero {G : Type*} [AddCommGroup G] :
    ∀ {n : ℕ} (M : Fin n → Fin (n + 1) → G),
      (∀ i j : Fin n, i ≤ j → M i j.succ = M j i.castSucc) →
        ∑ i : Fin n, ∑ j : Fin (n + 1), (-1 : ℤ) ^ (i + j : ℕ) • M i j = 0
  | 0, _, _ => by simp
  | n + 1, M, h => by
    have ih := sum_sum_alternating_eq_zero (fun i j ↦ M i.succ j.succ)
      fun i j hij ↦ by
        rw [h i.succ j.succ (Fin.succ_le_succ_iff.2 hij), Fin.castSucc_succ]
    have h₀ : ∀ j : Fin (n + 1), M 0 j.succ = M j 0 := fun j ↦ by
      rw [h 0 j (Fin.zero_le j), Fin.castSucc_zero]
    simp only [Fin.sum_univ_succ (n := n + 1), Finset.sum_add_distrib]
    rw [Fin.sum_univ_succ (f := fun i : Fin (n + 1) ↦ ∑ j : Fin (n + 1),
      (-1 : ℤ) ^ (i + j.succ : ℕ) • M i j.succ)]
    simp only [Fin.val_zero, Fin.val_succ, pow_add, pow_one, zero_add, add_zero, mul_neg, mul_one,
      neg_smul, neg_mul, neg_neg, Finset.sum_neg_distrib, h₀]
    simp only [pow_add] at ih
    rw [ih, add_zero, add_neg_cancel]

/-- An extra degeneracy contracts the alternating sums of faces. -/
theorem sum_alternating_extraDegeneracy {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] {n : ℕ} (f : Fin (n + 2) → B →+ A) (g : Fin (n + 1) → A →+ C) (s : A → B)
    (s' : C →+ A) (x : A) (h₀ : f 0 (s x) = x) (h : ∀ i, f i.succ (s x) = s' (g i x)) :
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • f i (s x) =
      x - s' (∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • g i x) := by
  simp [Fin.sum_univ_succ (n := n + 1), h₀, h, pow_succ, map_sum, sub_eq_add_neg]

variable (X : SimplicialObject AddCommGrpCat.{0})

/-- The alternating sum of the faces of a simplicial abelian group. -/
noncomputable def faceBoundary (q : ℕ) : X _⦋q + 1⦌ →+ X _⦋q⦌ :=
  ∑ i : Fin (q + 2), (-1 : ℤ) ^ (i : ℕ) • (X.δ i).hom

theorem faceBoundary_apply {q : ℕ} (x : X _⦋q + 1⦌) :
    faceBoundary X q x = ∑ i : Fin (q + 2), (-1 : ℤ) ^ (i : ℕ) • (X.δ i).hom x := by
  simp only [faceBoundary, AddMonoidHom.finsetSum_apply]
  rfl

theorem faceBoundary_faceBoundary {q : ℕ} (x : X _⦋q + 2⦌) :
    faceBoundary X q (faceBoundary X (q + 1) x) = 0 := by
  simp only [faceBoundary_apply, map_sum, map_zsmul, Finset.smul_sum, smul_smul, ← pow_add]
  rw [Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
    (sum_sum_alternating_eq_zero (fun i j ↦ (X.δ i).hom ((X.δ j).hom x))
      fun i j hij ↦ congr($(X.δ_comp_δ hij).hom x))
  rw [add_comm]

/-- The cycles of a simplicial abelian group. -/
noncomputable def faceCycles : ∀ q, AddSubgroup (X _⦋q⦌)
  | 0 => ⊤
  | q + 1 => (faceBoundary X q).ker

/-- Every cycle in a degree is a boundary. -/
def IsExactFacesAt (q : ℕ) : Prop := faceCycles X q ≤ (faceBoundary X q).range

variable {X} {Y : SimplicialObject AddCommGrpCat.{0}}

theorem faceBoundary_app (f : X ⟶ Y) {q : ℕ} (x : X _⦋q + 1⦌) :
    faceBoundary Y q ((f.app _).hom x) = (f.app _).hom (faceBoundary X q x) := by
  simp only [faceBoundary_apply, map_sum, map_zsmul]
  exact Finset.sum_congr rfl fun i _ ↦
    congrArg _ congr($(SimplicialObject.δ_naturality f i).hom x).symm

theorem app_mem_faceCycles (f : X ⟶ Y) {q : ℕ} {x : X _⦋q⦌} (hx : x ∈ faceCycles X q) :
    (f.app _).hom x ∈ faceCycles Y q := by
  cases q with
  | zero => trivial
  | succ q =>
    show faceBoundary Y q _ = 0
    rw [faceBoundary_app, show faceBoundary X q x = 0 from hx, map_zero]

/-- The vertices of the interval as constant simplices. -/
def intervalEnd (a : Fin 2) (n : SimplexCategory) : n ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun _ ↦ a, fun _ _ _ ↦ le_rfl⟩

/-- The simplex of the interval with `i + 1` vertices at the first end. -/
def intervalCut {n : ℕ} (i : Fin (n + 1)) : (⦋n + 1⦌ : SimplexCategory) ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun k ↦ if (k : ℕ) ≤ i then 0 else 1, fun a b h ↦ by
    dsimp only
    have : (a : ℕ) ≤ b := h
    split_ifs <;> first | exact le_rfl | exact Fin.zero_le _ | omega⟩

theorem intervalCut_comp_eq {m n n' : ℕ} (α : (⦋m⦌ : SimplexCategory) ⟶ ⦋n + 1⦌)
    (β : (⦋m⦌ : SimplexCategory) ⟶ ⦋n' + 1⦌) {i : Fin (n + 1)} {j : Fin (n' + 1)}
    (h : ∀ k, (α.toOrderHom k : ℕ) ≤ i ↔ (β.toOrderHom k : ℕ) ≤ j) :
    α ≫ intervalCut i = β ≫ intervalCut j :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ if_congr (h k) rfl rfl))

theorem intervalCut_comp_eq_end {m n : ℕ} (α : (⦋m⦌ : SimplexCategory) ⟶ ⦋n + 1⦌)
    {i : Fin (n + 1)} {a : Fin 2}
    (h : ∀ k, (α.toOrderHom k : ℕ) ≤ i ↔ a = 0) : α ≫ intervalCut i = intervalEnd a ⦋m⦌ :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦
    (if_congr (h k) rfl rfl).trans (by
      show ite _ _ _ = a
      fin_cases a <;> rfl)))

/-- Maps parametrised by the simplices of the interval, natural in the simplex, give a simplicial
homotopy between those at the two ends. -/
noncomputable def intervalHomotopy (f g : X ⟶ Y)
    (Φ : ∀ {n : SimplexCategory}, (n ⟶ ⦋1⦌) → (X.obj (op n) ⟶ Y.obj (op n)))
    (nat : ∀ {m n : SimplexCategory} (α : m ⟶ n) (t : n ⟶ ⦋1⦌),
      X.map α.op ≫ Φ (α ≫ t) = Φ t ≫ Y.map α.op)
    (hf : ∀ n, f.app (op n) = Φ (intervalEnd 0 n))
    (hg : ∀ n, g.app (op n) = Φ (intervalEnd 1 n)) : SimplicialObject.Homotopy f g := by
  refine
    { h := fun {n} i ↦ X.σ i ≫ Φ (intervalCut i)
      h_zero_comp_δ_zero := fun n ↦ ?_
      h_last_comp_δ_last := fun n ↦ ?_
      h_succ_comp_δ_castSucc_of_lt := fun {n} i j hij ↦ ?_
      h_succ_comp_δ_castSucc_succ := fun {n} j ↦ ?_
      h_castSucc_comp_δ_succ_of_lt := fun {n} i j hji ↦ ?_
      h_comp_σ_castSucc_of_le := fun {n} i j hij ↦ ?_
      h_comp_σ_succ_of_lt := fun {n} i j hji ↦ ?_ }
  all_goals simp only [Category.assoc, SimplicialObject.δ, SimplicialObject.σ, ← nat]
  all_goals simp only [← Category.assoc, ← Functor.map_comp, ← op_comp]
  · rw [hg, SimplexCategory.δ_comp_σ_self' Fin.castSucc_zero.symm, op_id,
      X.map_id, Category.id_comp]
    exact congrArg Φ (intervalCut_comp_eq_end _ fun k ↦ by simp [SimplexCategory.δ])
  · rw [hf, SimplexCategory.δ_comp_σ_succ' (Fin.succ_last n).symm, op_id, X.map_id,
      Category.id_comp]
    exact congrArg Φ (intervalCut_comp_eq_end _ fun k ↦ by
      simpa [SimplexCategory.δ] using Nat.le_of_lt_succ k.isLt)
  · rw [SimplexCategory.δ_comp_σ_of_le hij]
    exact congrArg _ (congrArg Φ ((intervalCut_comp_eq _ (𝟙 _) fun k ↦ by
      simp [SimplexCategory.δ, Fin.succAbove, ← Fin.val_fin_lt, apply_ite Fin.val]
      have := Fin.le_def.1 hij
      simp only [Fin.val_castSucc] at this
      split_ifs <;> omega).trans (Category.id_comp _)))
  · rw [SimplexCategory.δ_comp_σ_self' j.castSucc_succ,
      SimplexCategory.δ_comp_σ_succ' rfl]
    exact congrArg _ (congrArg Φ (intervalCut_comp_eq _ _ fun k ↦ by
      simp [SimplexCategory.δ, Fin.succAbove, ← Fin.val_fin_lt, apply_ite Fin.val]
      split_ifs <;> omega))
  · rw [SimplexCategory.δ_comp_σ_of_gt hji]
    exact congrArg _ (congrArg Φ ((intervalCut_comp_eq _ (𝟙 _) fun k ↦ by
      simp [SimplexCategory.δ, Fin.succAbove, ← Fin.val_fin_lt, apply_ite Fin.val]
      have := Fin.lt_def.1 hji
      simp only [Fin.val_castSucc] at this
      split_ifs <;> omega).trans (Category.id_comp _)))
  · rw [SimplexCategory.σ_comp_σ hij]
    exact congrArg _ (congrArg Φ ((intervalCut_comp_eq _ (𝟙 _) fun k ↦ by
      simp [SimplexCategory.σ, Fin.predAbove, ← Fin.val_fin_lt]
      have := Fin.le_def.1 hij
      split_ifs <;> first | omega | simp <;> omega).trans (Category.id_comp _)))
  · rw [← SimplexCategory.σ_comp_σ hji]
    exact congrArg _ (congrArg Φ ((intervalCut_comp_eq _ (𝟙 _) fun k ↦ by
      simp [SimplexCategory.σ, Fin.predAbove, ← Fin.val_fin_lt]
      have := Fin.le_def.1 hji
      split_ifs <;> first | omega | simp <;> omega).trans (Category.id_comp _)))

/-- The ends of maps parametrised by the simplices of the interval agree on cycles up to
boundaries. -/
theorem sub_mem_range_faceBoundary_of_interval (f g : X ⟶ Y)
    (Φ : ∀ {n : SimplexCategory}, (n ⟶ ⦋1⦌) → (X.obj (op n) ⟶ Y.obj (op n)))
    (nat : ∀ {m n : SimplexCategory} (α : m ⟶ n) (t : n ⟶ ⦋1⦌),
      X.map α.op ≫ Φ (α ≫ t) = Φ t ≫ Y.map α.op)
    (hf : ∀ n, f.app (op n) = Φ (intervalEnd 0 n))
    (hg : ∀ n, g.app (op n) = Φ (intervalEnd 1 n)) {q : ℕ} {z : X _⦋q⦌}
    (hz : z ∈ faceCycles X q) :
    (f.app (op ⦋q⦌)).hom z - (g.app (op ⦋q⦌)).hom z ∈ (faceBoundary Y q).range := by
  let H := (intervalHomotopy f g Φ nat hf hg).toChainHomotopy
  have hd : ∀ (Z : SimplicialObject AddCommGrpCat.{0}) n,
      (((alternatingFaceMapComplex _).obj Z).d (n + 1) n).hom = faceBoundary Z n := fun Z n ↦ by
    rw [alternatingFaceMapComplex_obj_d]
    refine (map_sum AddCommGrpCat.homAddEquiv _ _).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    exact map_zsmul AddCommGrpCat.homAddEquiv _ _
  refine ⟨(H.hom q (q + 1)).hom z, ?_⟩
  have h := congr($(H.comm q).hom z)
  rw [← hd]
  cases q with
  | zero =>
    rw [dNext_eq_zero _ _ (by simp), prevD_eq (j' := 1) (w := by simp)] at h
    simp only [zero_add] at h
    exact eq_sub_of_add_eq h.symm
  | succ q =>
    rw [dNext_eq (i' := q) (w := by simp), prevD_eq (j' := q + 2) (w := by simp)] at h
    refine eq_sub_of_add_eq (Eq.trans ?_ h.symm)
    have hz' : (((alternatingFaceMapComplex _).obj X).d (q + 1) q).hom z = 0 := by
      rw [hd]; exact hz
    simp only [AddCommGrpCat.hom_add, AddMonoidHom.add_apply, AddCommGrpCat.hom_comp,
      AddMonoidHom.comp_apply, hz', map_zero, zero_add]
    rfl

end Canon
