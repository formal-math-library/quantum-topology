import Canon.Models.MatVecStateSum.Header


noncomputable section

namespace Canon.Models.MatVecStateSum

open CategoryTheory MonoidalCategory PivotalCategory
open Canon.Models.MatVec
open scoped Canon.Models.MatVec


def idxDecEq : (l : List MV) → DecidableEq (Idx l)
  | [] => inferInstanceAs (DecidableEq PUnit)
  | [X] => inferInstanceAs (DecidableEq X.I)
  | X :: Y :: l =>
      letI := idxDecEq (Y :: l)
      inferInstanceAs (DecidableEq (X.I × Idx (Y :: l)))

instance instDecidableEqIdx (l : List MV) : DecidableEq (Idx l) := idxDecEq l

def idxEquiv : (l : List MV) → (tensorList l).I ≃ Idx l
  | [] => Equiv.refl _
  | [_] => Equiv.refl _
  | X :: Y :: l =>
      (Equiv.prodCongr (Equiv.refl X.I) (idxEquiv (Y :: l)) : X.I × (tensorList (Y :: l)).I ≃ _)

theorem cast_prod_right {A β γ : Type} (h : β = γ) (a : A) (b : β) :
    cast (congrArg (fun T => A × T) h) (a, b) = (a, cast h b) := by
  subst h
  rfl

theorem idxEquiv_eq_cast : (l : List MV) → (j : (tensorList l).I) →
    idxEquiv l j = cast (idxEq l) j
  | [], _ => rfl
  | [_], _ => rfl
  | X :: Y :: l, j => by
      revert j
      change ∀ j : X.I × (tensorList (Y :: l)).I, (j.1, idxEquiv (Y :: l) j.2) =
        cast (congrArg (fun T => X.I × T) (idxEq (Y :: l))) j
      rintro ⟨a, b⟩
      rw [cast_prod_right, idxEquiv_eq_cast (Y :: l) b]

theorem idxEquiv_symm_eq_cast (l : List MV) (i : Idx l) :
    (idxEquiv l).symm i = cast (idxEq l).symm i :=
  (Equiv.symm_apply_eq _).mpr
    ((idxEquiv_eq_cast l _).trans ((cast_cast _ _ i).trans (cast_eq _ i))).symm

theorem entry_eq_mat {l : List MV} (φ : MultiplicitySpace l) (i : Idx l) :
    entry φ i = mat φ PUnit.unit ((idxEquiv l).symm i) := by
  rw [idxEquiv_symm_eq_cast]
  rfl


theorem mat_legsCov : (l : List MV) → (i : Idx l) → (j : (tensorList l).I) → (u : (𝟙_ MV).I) →
    mat (legsCov l i) j u = if idxEquiv l j = i then 1 else 0
  | [], _, _, _ =>
      (mat_id (𝟙_ MV) PUnit.unit PUnit.unit).trans ((if_pos rfl).trans (if_pos rfl).symm)
  | [_], _, _, _ => rfl
  | X :: Y :: l, i, j, u => by
      revert j
      change ∀ j : X.I × (tensorList (Y :: l)).I,
        ∑ y : PUnit × PUnit, (mat (col (X := X) i.1) j.1 y.1 * mat (legsCov (Y :: l) i.2) j.2 y.2) *
          (if y.2 = u then 1 else 0) = if idxEquiv (X :: Y :: l) j = i then 1 else 0
      intro j
      have key : idxEquiv (X :: Y :: l) j = i ↔ j.1 = i.1 ∧ idxEquiv (Y :: l) j.2 = i.2 :=
        Prod.ext_iff
      simp only [Fintype.sum_prod_type, Fintype.univ_punit, Finset.sum_singleton, mat_col,
        mat_legsCov (Y :: l), key, ite_and, eq_iff_true_of_subsingleton, if_true,
        mul_one, ite_mul, one_mul, zero_mul]

theorem scal_comp_legsCov {l : List MV} (φ : MultiplicitySpace l) (i : Idx l) :
    scal (φ ≫ legsCov l i) = entry φ i := by
  rw [entry_eq_mat]
  simp only [scal, mat_comp, mat_legsCov, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single ((idxEquiv l).symm i)]
  · rw [if_pos (Equiv.apply_symm_apply _ _)]
  · intro y _ hy
    rw [if_neg fun h => hy (by rw [← h, Equiv.symm_apply_apply])]
  · intro h
    exact absurd (Finset.mem_univ _) h


theorem tensor_cov_assoc {A B D : MV} (f : A ⟶ 𝟙_ MV) (g : B ⟶ 𝟙_ MV) (h : D ⟶ 𝟙_ MV) :
    (f ⊗ₘ ((g ⊗ₘ h) ≫ (λ_ (𝟙_ MV)).hom)) ≫ (λ_ (𝟙_ MV)).hom =
      (α_ A B D).inv ≫ (((f ⊗ₘ g) ≫ (λ_ (𝟙_ MV)).hom) ⊗ₘ h) ≫ (λ_ (𝟙_ MV)).hom :=
  hom_ext fun i u => by
    simp only [mat_comp, mat_tensorHom, mat_leftUnitor_hom, mat_associator_inv,
      MatVec.sum_tensor, sum_unit, if_true, Prod.ext_iff, ite_and, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, mul_assoc]

theorem legsCov_append : (l l' : List MV) → (i : Idx l) → (j : Idx l') →
    legsCov (l ++ l') (idxAppend l l' i j) =
      (tensorListAppendIso l l').hom ≫ (legsCov l i ⊗ₘ legsCov l' j) ≫ (λ_ (𝟙_ MV)).hom
  | [], l', _, j => by
      change legsCov l' j = (λ_ (tensorList l')).inv ≫ (𝟙 (𝟙_ MV) ⊗ₘ legsCov l' j) ≫
        (λ_ (𝟙_ MV)).hom
      exact hom_ext fun p u => by
        simp only [mat_comp, mat_tensorHom, mat_leftUnitor_hom, mat_leftUnitor_inv, mat_id,
          MatVec.sum_tensor, sum_unit, Prod.ext_iff, ite_and, ite_mul, one_mul,
          zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
          Finset.mem_univ, if_true]
        cases u
        rw [if_pos rfl, mul_one]
  | [a], [], i, _ => by
      change col i = (ρ_ a).inv ≫ (col i ⊗ₘ 𝟙 (𝟙_ MV)) ≫ (λ_ (𝟙_ MV)).hom
      exact hom_ext fun p u => by
        simp only [mat_comp, mat_tensorHom, mat_leftUnitor_hom, mat_rightUnitor_inv, mat_id,
          MatVec.sum_tensor, sum_unit, Prod.ext_iff, ite_and, ite_mul, one_mul,
          zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
          Finset.mem_univ, if_true]
        cases u
        rw [if_pos rfl, mul_one, mul_one]
  | [_], _ :: _, _, _ => (Category.id_comp _).symm
  | a :: b :: l, l', i, j => by
      have ih := legsCov_append (b :: l) l' i.2 j
      change (col (X := a) i.1 ⊗ₘ legsCov ((b :: l) ++ l') (idxAppend (b :: l) l' i.2 j)) ≫
          (λ_ (𝟙_ MV)).hom = ((a ◁ (tensorListAppendIso (b :: l) l').hom) ≫
          (α_ a (tensorList (b :: l)) (tensorList l')).inv) ≫
          (((col (X := a) i.1 ⊗ₘ legsCov (b :: l) i.2) ≫ (λ_ (𝟙_ MV)).hom) ⊗ₘ legsCov l' j) ≫
          (λ_ (𝟙_ MV)).hom
      have e : ∀ {P Q : MV} (t : P ⟶ Q) (k : Q ⟶ 𝟙_ MV),
          col (X := a) i.1 ⊗ₘ (t ≫ k) = (𝟙 a ⊗ₘ t) ≫ (col (X := a) i.1 ⊗ₘ k) := fun t k => by
        rw [tensorHom_comp_tensorHom, Category.id_comp]
      rw [ih, e]
      simp only [Category.assoc]
      rw [← tensor_cov_assoc, id_tensorHom]

theorem tensorListAppendIso_inv_legsCov (l l' : List MV) (i : Idx l) (j : Idx l') :
    (tensorListAppendIso l l').inv ≫ legsCov (l ++ l') (idxAppend l l' i j) =
      (legsCov l i ⊗ₘ legsCov l' j) ≫ (λ_ (𝟙_ MV)).hom := by
  rw [legsCov_append, Iso.inv_hom_id_assoc]

theorem eqToHom_legsCov {l l' : List MV} (h : l = l') (i : Idx l') :
    eqToHom (congrArg tensorList h) ≫ legsCov l' i = legsCov l (cast (congrArg Idx h).symm i) := by
  subst h
  rw [eqToHom_refl, Category.id_comp, cast_eq]

theorem evaluation_eq_sum (X : MV) :
    ε_ (ᘁX : MV) X = ∑ x : X.I, legsCov [X, (ᘁX : MV)] (x, x) := by
  change _ = ∑ x : X.I, (col (X := X) x ⊗ₘ col (X := (ᘁX : MV)) x) ≫ (λ_ (𝟙_ MV)).hom
  exact hom_ext fun p u => by
    rw [mat_sum]
    simp only [mat_evaluation, mat_comp, mat_tensorHom, mat_col, mat_leftUnitor_hom, sum_unit,
      MatVec.sum_tensor, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
    exact if_congr eq_comm rfl rfl

theorem evaluation_pivot_eq_sum (X : MV) :
    (ᘁX : MV) ◁ (pivot X).hom ≫ ε_ (ᘁ(ᘁX : MV) : MV) (ᘁX : MV) =
      ∑ x : X.I, legsCov [(ᘁX : MV), X] (x, x) := by
  change _ = ∑ x : X.I, (col (X := (ᘁX : MV)) x ⊗ₘ col (X := X) x) ≫ (λ_ (𝟙_ MV)).hom
  exact hom_ext fun p u => by
    rw [mat_sum]
    simp only [mat_evaluation, mat_comp, mat_tensorHom, mat_col, mat_leftUnitor_hom, sum_unit,
      mat_whiskerLeft, mat_pivot_hom, MatVec.sum_tensor, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.mem_univ, if_true]

theorem coevaluation_eq_sum (X : MV) :
    η_ (ᘁX : MV) X = ∑ x : X.I, (λ_ (𝟙_ MV)).inv ≫ (row (Y := (ᘁX : MV)) x ⊗ₘ row (Y := X) x) :=
  hom_ext fun u p => by
    rw [mat_sum]
    simp only [mat_coevaluation, mat_comp, mat_tensorHom, mat_row, mat_leftUnitor_inv, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.mem_univ, if_true]

theorem coevaluation_pivot_eq_sum (X : MV) :
    η_ (ᘁ(ᘁX : MV) : MV) (ᘁX : MV) ≫ (pivot X).inv ▷ (ᘁX : MV) =
      ∑ x : X.I, (λ_ (𝟙_ MV)).inv ≫ (row (Y := X) x ⊗ₘ row (Y := (ᘁX : MV)) x) :=
  hom_ext fun u p => by
    rw [mat_sum]
    simp only [mat_coevaluation, mat_comp, mat_tensorHom, mat_row, mat_leftUnitor_inv,
      mat_whiskerRight, mat_pivot_inv, MatVec.sum_tensor, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.mem_univ, if_true]

theorem whiskerLeft_rightUnitor_cov {A P : MV} (c : P ⟶ 𝟙_ MV) (a : A ⟶ 𝟙_ MV) :
    A ◁ c ≫ (ρ_ A).hom ≫ a = (a ⊗ₘ c) ≫ (λ_ (𝟙_ MV)).hom :=
  hom_ext fun i u => by
    simp only [mat_comp, mat_whiskerLeft, mat_rightUnitor_hom, mat_tensorHom, mat_leftUnitor_hom,
      MatVec.sum_tensor, sum_unit, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    cases u
    rw [if_pos rfl, mul_one, mul_comm]

theorem loop_legsCov {ι : Type} [Fintype ι] (V : List MV) (Y Z : MV)
    (c : tensorList [Y, Z] ⟶ 𝟙_ MV) (k : ι → Idx [Y, Z]) (hc : c = ∑ x, legsCov [Y, Z] (k x))
    (v : Idx V) :
    (tensorListAppendIso V [Y, Z]).hom ≫ tensorList V ◁ c ≫ (ρ_ (tensorList V)).hom ≫
      legsCov V v = ∑ x, legsCov (V ++ [Y, Z]) (idxAppend V [Y, Z] v (k x)) := by
  rw [whiskerLeft_rightUnitor_cov, hc, tensor_sum, Preadditive.sum_comp, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun x _ => (legsCov_append V [Y, Z] v (k x)).symm

theorem scal_contract_core {P Q X : MV} (f : 𝟙_ MV ⟶ P ⊗ X) (g : 𝟙_ MV ⟶ (ᘁX : MV) ⊗ Q)
    (a : P ⟶ 𝟙_ MV) (b : Q ⟶ 𝟙_ MV) :
    scal ((λ_ (𝟙_ MV)).inv ≫ (f ⊗ₘ g) ≫ (α_ P X ((ᘁX : MV) ⊗ Q)).hom ≫
      P ◁ (α_ X (ᘁX : MV) Q).inv ≫ P ◁ (ε_ (ᘁX : MV) X ▷ Q) ≫ P ◁ (λ_ Q).hom ≫
      (a ⊗ₘ b) ≫ (λ_ (𝟙_ MV)).hom) =
      ∑ x : X.I, scal (f ≫ (a ⊗ₘ col x) ≫ (λ_ (𝟙_ MV)).hom) *
        scal (g ≫ (col (X := (ᘁX : MV)) x ⊗ₘ b) ≫ (λ_ (𝟙_ MV)).hom) := by
  simp only [scal, mat_comp, mat_tensorHom, mat_leftUnitor_inv, mat_leftUnitor_hom,
    mat_associator_hom, mat_associator_inv, mat_whiskerLeft, mat_whiskerRight, mat_evaluation,
    mat_col, MatVec.sum_tensor, sum_unit, ite_mul, mul_ite, one_mul,
    mul_one, zero_mul, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [Prod.mk.injEq, ite_and, mul_ite, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring

theorem scal_rotate_core {P B : MV} (f : 𝟙_ MV ⟶ P ⊗ B) (a : P ⟶ 𝟙_ MV) (b : B.I) :
    scal ((η_ (ᘁ(ᘁB : MV) : MV) (ᘁB : MV) ≫ (ᘁ(ᘁB : MV) : MV) ◁ ((λ_ (ᘁB : MV)).inv ≫
      f ▷ (ᘁB : MV) ≫ (α_ P B (ᘁB : MV)).hom ≫ P ◁ ε_ (ᘁB : MV) B ≫ (ρ_ P).hom) ≫
      (pivot B).inv ▷ P) ≫ (col b ⊗ₘ a) ≫ (λ_ (𝟙_ MV)).hom) =
      scal (f ≫ (a ⊗ₘ col b) ≫ (λ_ (𝟙_ MV)).hom) := by
  simp only [scal, mat_comp, mat_tensorHom, mat_leftUnitor_inv, mat_leftUnitor_hom,
    mat_associator_hom, mat_rightUnitor_hom, mat_whiskerLeft, mat_whiskerRight, mat_evaluation,
    mat_coevaluation, mat_pivot_inv, mat_col, MatVec.sum_tensor, sum_unit, Prod.ext_iff,
    ite_and, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem scal_contract_core' {M N P Q X : MV} (φ : 𝟙_ MV ⟶ M) (s : M ⟶ P ⊗ X)
    (ψ : 𝟙_ MV ⟶ N) (t : N ⟶ (ᘁX : MV) ⊗ Q) (a : P ⟶ 𝟙_ MV) (b : Q ⟶ 𝟙_ MV) :
    scal ((λ_ (𝟙_ MV)).inv ≫ ((φ ≫ s) ⊗ₘ (ψ ≫ t)) ≫ (α_ P X ((ᘁX : MV) ⊗ Q)).hom ≫
      P ◁ (α_ X (ᘁX : MV) Q).inv ≫ P ◁ (ε_ (ᘁX : MV) X ▷ Q) ≫ P ◁ (λ_ Q).hom ≫
      (a ⊗ₘ b) ≫ (λ_ (𝟙_ MV)).hom) =
      ∑ x : X.I, scal (φ ≫ s ≫ (a ⊗ₘ col x) ≫ (λ_ (𝟙_ MV)).hom) *
        scal (ψ ≫ t ≫ (col (X := (ᘁX : MV)) x ⊗ₘ b) ≫ (λ_ (𝟙_ MV)).hom) := by
  have h := scal_contract_core (φ ≫ s) (ψ ≫ t) a b
  simp only [Category.assoc] at h
  exact h

theorem scal_rotate_core' {M P B : MV} (φ : 𝟙_ MV ⟶ M) (s : M ⟶ P ⊗ B) (a : P ⟶ 𝟙_ MV)
    (b : B.I) :
    scal (η_ (ᘁ(ᘁB : MV) : MV) (ᘁB : MV) ≫ (ᘁ(ᘁB : MV) : MV) ◁ ((λ_ (ᘁB : MV)).inv ≫
      (φ ≫ s) ▷ (ᘁB : MV) ≫ (α_ P B (ᘁB : MV)).hom ≫ P ◁ ε_ (ᘁB : MV) B ≫ (ρ_ P).hom) ≫
      (pivot B).inv ▷ P ≫ (col b ⊗ₘ a) ≫ (λ_ (𝟙_ MV)).hom) =
      scal (φ ≫ s ≫ (a ⊗ₘ col b) ≫ (λ_ (𝟙_ MV)).hom) := by
  have h := scal_rotate_core (φ ≫ s) a b
  simp only [Category.assoc] at h
  exact h


theorem scal_compositionMap (V W : List MV) (X : MV) (φ : MultiplicitySpace (V ++ [X]))
    (ψ : MultiplicitySpace ((ᘁX : MV) :: W)) (v : Idx V) (w : Idx W) :
    scal (compositionMap ℚ V W X φ ψ ≫ legsCov (V ++ W) (idxAppend V W v w)) =
      ∑ x : X.I, scal (φ ≫ legsCov (V ++ [X]) (idxAppend V [X] v x)) *
        scal (ψ ≫ legsCov ([(ᘁX : MV)] ++ W) (idxAppend [(ᘁX : MV)] W x w)) := by
  show scal (((λ_ (𝟙_ MV)).inv ≫ ((φ ≫ (tensorListAppendIso V [X]).hom) ⊗ₘ
      (ψ ≫ (tensorListAppendIso [(ᘁX : MV)] W).hom)) ≫
      (α_ (tensorList V) X ((ᘁX : MV) ⊗ tensorList W)).hom ≫
      tensorList V ◁ (α_ X (ᘁX : MV) (tensorList W)).inv ≫
      tensorList V ◁ (ε_ (ᘁX : MV) X ▷ tensorList W) ≫ tensorList V ◁ (λ_ (tensorList W)).hom ≫
      (tensorListAppendIso V W).inv) ≫ legsCov (V ++ W) (idxAppend V W v w)) = _
  refine (congrArg scal ?_).trans ((scal_contract_core' (P := tensorList V) (Q := tensorList W)
    (X := X) φ (tensorListAppendIso V [X]).hom ψ (tensorListAppendIso [(ᘁX : MV)] W).hom
    (legsCov V v) (legsCov W w)).trans ?_)
  · iterate 6 refine (Category.assoc _ _ _).trans (whisker_eq _ ?_)
    exact tensorListAppendIso_inv_legsCov V W v w
  · exact Finset.sum_congr rfl fun x _ => congrArg₂ (· * ·)
      (congrArg scal (whisker_eq _ (legsCov_append V [X] v x).symm))
      (congrArg scal (whisker_eq _ (legsCov_append [(ᘁX : MV)] W x w).symm))


theorem scal_multiplicityRotation (l : List MV) (B : MV) (φ : MultiplicitySpace (l ++ [B]))
    (b : B.I) (i : Idx l) :
    scal (rotateMultiplicity ℚ l B (pivot B) φ ≫ legsCov ([B] ++ l) (idxAppend [B] l b i)) =
      scal (φ ≫ legsCov (l ++ [B]) (idxAppend l [B] i b)) := by
  show scal ((η_ (ᘁ(ᘁB : MV) : MV) (ᘁB : MV) ≫ (ᘁ(ᘁB : MV) : MV) ◁ ((λ_ (ᘁB : MV)).inv ≫
      (φ ≫ (tensorListAppendIso l [B]).hom) ▷ (ᘁB : MV) ≫ (α_ (tensorList l) B (ᘁB : MV)).hom ≫
      tensorList l ◁ ε_ (ᘁB : MV) B ≫ (ρ_ (tensorList l)).hom) ≫
      (pivot B).inv ▷ tensorList l ≫ (tensorListAppendIso [B] l).inv) ≫
      legsCov ([B] ++ l) (idxAppend [B] l b i)) = _
  refine (congrArg scal ?_).trans ((scal_rotate_core' (P := tensorList l) (B := B) φ
    (tensorListAppendIso l [B]).hom (legsCov l i) b).trans (congrArg scal ?_))
  · iterate 3 refine (Category.assoc _ _ _).trans (whisker_eq _ ?_)
    exact tensorListAppendIso_inv_legsCov [B] l b i
  · exact whisker_eq _ (legsCov_append l [B] i b).symm


def idxSplit : (l l' : List MV) → Idx (l ++ l') → Idx l × Idx l'
  | [], _, j => (PUnit.unit, j)
  | [_], [], i => (i, PUnit.unit)
  | [_], _ :: _, p => (p.1, p.2)
  | _ :: b :: l, l', p => ((p.1, (idxSplit (b :: l) l' p.2).1), (idxSplit (b :: l) l' p.2).2)

theorem idxSplit_idxAppend : (l l' : List MV) → (i : Idx l) → (j : Idx l') →
    idxSplit l l' (idxAppend l l' i j) = (i, j)
  | [], _, _, _ => rfl
  | [_], [], _, _ => rfl
  | [_], _ :: _, _, _ => rfl
  | _ :: b :: l, l', i, j => by
      change ((i.1, (idxSplit (b :: l) l' (idxAppend (b :: l) l' i.2 j)).1),
        (idxSplit (b :: l) l' (idxAppend (b :: l) l' i.2 j)).2) = (i, j)
      rw [idxSplit_idxAppend (b :: l) l' i.2 j]
      rfl

theorem idxAppend_idxSplit : (l l' : List MV) → (p : Idx (l ++ l')) →
    idxAppend l l' (idxSplit l l' p).1 (idxSplit l l' p).2 = p
  | [], _, _ => rfl
  | [_], [], _ => rfl
  | [_], _ :: _, _ => rfl
  | X :: b :: l, l', p => by
      change ((p.1, idxAppend (b :: l) l' (idxSplit (b :: l) l' p.2).1
        (idxSplit (b :: l) l' p.2).2) : X.I × Idx ((b :: l) ++ l')) = p
      rw [idxAppend_idxSplit (b :: l) l' p.2]
      rfl

theorem idxAppendBijective : IdxAppendBijective := fun l l' =>
  Function.bijective_iff_has_inverse.mpr ⟨idxSplit l l',
    fun q => idxSplit_idxAppend l l' q.1 q.2, fun p => idxAppend_idxSplit l l' p⟩

theorem entryEqToHom : EntryEqToHom := by
  intro l l' e φ i
  subst e
  rw [eqToHom_refl, Category.comp_id]
  rfl

theorem scalCompLegsCov : ScalCompLegsCov := fun _ φ i => scal_comp_legsCov φ i

theorem legsCov_eq_col (l : List MV) (i : Idx l) :
    legsCov l i = col (X := tensorList l) (cast (idxEq l).symm i) :=
  hom_ext fun j u => by
    rw [mat_legsCov, mat_col, ← idxEquiv_symm_eq_cast]
    exact if_congr (Equiv.eq_symm_apply _).symm rfl rfl

theorem mat_eq_scal_col {T : MV} (f : 𝟙_ MV ⟶ T) (j : T.I) :
    mat f PUnit.unit j = scal (f ≫ col j) := by
  simp only [scal, mat_comp, mat_col, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

theorem col_pair {A B : MV} (a : A.I) (b : B.I) :
    col (X := A ⊗ B) (a, b) = (col a ⊗ₘ col b) ≫ (λ_ (𝟙_ MV)).hom :=
  hom_ext fun p u => by
    simp only [mat_comp, mat_tensorHom, mat_col, mat_leftUnitor_hom, MatVec.sum_tensor, sum_unit,
      ite_mul, one_mul, zero_mul]
    cases u
    rw [← ite_and]
    exact if_congr Prod.ext_iff rfl rfl

theorem entryAppendIsoHom : EntryAppendIsoHom := by
  intro l l' φ a b
  rw [mat_eq_scal_col, col_pair, ← legsCov_eq_col, ← legsCov_eq_col, Category.assoc,
    ← legsCov_append, scal_comp_legsCov]

theorem scalCompositionMapNil : ScalCompositionMapNil := fun X φ ψ =>
  (congrArg scal (Category.comp_id _).symm).trans
    ((scal_compositionMap [] [] X φ ψ PUnit.unit PUnit.unit).trans
      (Finset.sum_congr rfl fun x _ =>
        congrArg₂ (· * ·) (scal_comp_legsCov (l := [X]) φ x)
          (scal_comp_legsCov (l := [(ᘁX : MV)]) ψ x)))

theorem entryCompositionMap : EntryCompositionMap := fun V W X φ ψ v w =>
  (scal_comp_legsCov _ _).symm.trans ((scal_compositionMap V W X φ ψ v w).trans
    (Finset.sum_congr rfl fun _ _ =>
      congrArg₂ (· * ·) (scal_comp_legsCov _ _) (scal_comp_legsCov _ _)))

theorem entryMultiplicityRotation : EntryMultiplicityRotation := fun l B φ b u =>
  (scal_comp_legsCov _ _).symm.trans ((scal_multiplicityRotation l B φ b u).trans
    (scal_comp_legsCov _ _))

theorem entryCapPivot : EntryCapPivot := by
  intro X i j
  rw [mat_comp, MatVec.sum_tensor]
  simp only [mat_whiskerLeft, mat_pivot_hom, mat_evaluation, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem scalCompCap : ScalCompCap := by
  intro Y Z φ cap
  show ∑ p : (Y ⊗ Z).I, mat φ PUnit.unit p * mat cap p PUnit.unit = _
  rw [MatVec.sum_tensor]
  rfl

theorem scal_col_tensor {A B : MV} (f : 𝟙_ MV ⟶ A ⊗ B) (x : A.I) (c : B ⟶ 𝟙_ MV) :
    scal (f ≫ (col x ⊗ₘ c) ≫ (λ_ (𝟙_ MV)).hom) =
      ∑ b : B.I, mat f PUnit.unit (x, b) * mat c b PUnit.unit := by
  simp only [scal, mat_comp, mat_tensorHom, mat_col, mat_leftUnitor_hom, MatVec.sum_tensor,
    sum_unit, if_true, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq',
    Finset.mem_univ, Finset.sum_ite_irrel, Finset.sum_const_zero]

theorem entryPartialCap : EntryPartialCap := by
  intro V Y Z φ cap v
  have e : (φ ≫ (tensorListAppendIso V [Y, Z]).hom ≫ tensorList V ◁ cap ≫
      (ρ_ (tensorList V)).hom) ≫ legsCov V v =
      (φ ≫ (tensorListAppendIso V [Y, Z]).hom) ≫ (legsCov V v ⊗ₘ cap) ≫ (λ_ (𝟙_ MV)).hom := by
    simp only [Category.assoc]
    exact whisker_eq _ (whisker_eq _ (whiskerLeft_rightUnitor_cov cap (legsCov V v)))
  rw [← scal_comp_legsCov, e, legsCov_eq_col]
  refine (scal_col_tensor (A := tensorList V) (B := Y ⊗ Z)
    (φ ≫ (tensorListAppendIso V [Y, Z]).hom) _ cap).trans ?_
  rw [MatVec.sum_tensor]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ =>
    congrArg (· * _) (entryAppendIsoHom V [Y, Z] φ v (y, z))

theorem m0Props : M0Props :=
  ⟨idxAppendBijective, entryEqToHom, scalCompLegsCov, entryAppendIsoHom, scalCompositionMapNil,
    entryCompositionMap, entryMultiplicityRotation, entryCapPivot, entryPartialCap, scalCompCap⟩

end Canon.Models.MatVecStateSum
