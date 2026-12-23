/-
Temperley–Lieb diagrams as morphisms of tilting modules of quantum `sl₂`.
-/
import Canon.Lemmas.Links3.TemperleyLieb.TensorMatrix
import Canon.Lemmas.QuantumSl2.TiltingFundamental

/-!
# Temperley–Lieb diagrams and the tensor powers of the fundamental module

A crossingless diagram acts on the tensor powers of the fundamental module of quantum `sl₂` through
an invariant form. The matrix of the action is the matrix of a morphism of tilting modules.

* `Published3.QuantumSl2.fundamentalForm`: the invariant form.
* `Published3.QuantumSl2.letters`: the basis vectors of a tensor power as words.
* `Published3.QuantumSl2.isHomMatrix_tensorMatrix`: the action of a diagram is a morphism.
-/

namespace Published3.QuantumSl2

open CategoryTheory MonoidalCategory TemperleyLiebB Published3.TemperleyLieb
open _root_.QuantumSl2 (TiltingCat LusztigModule WeightModuleB)

universe u

variable {k : Type u} [Field k] (q : kˣ)

/-- The invariant form on the fundamental module of quantum `sl₂`, with the basis `v₀`, `v₁`, whose
values are those of the cap `QuantumSl2.TiltingCat.cap`: `-1` at `v₀ ⊗ v₁`, `q⁻¹` at `v₁ ⊗ v₀`, and
`0` at the two other basis vectors. The dual tensor, read off from the inverse matrix, is the cup
`q v₀ ⊗ v₁ - v₁ ⊗ v₀`. -/
def fundamentalForm : GL (Fin 2) k where
  val := !![0, -1; ((q⁻¹ : kˣ) : k), 0]
  inv := !![0, (q : k); -1, 0]
  val_inv := by simp [Matrix.one_fin_two]
  inv_val := by simp [Matrix.one_fin_two]

/-- The basis vectors of the `n`-th tensor power of the fundamental module as words of `n` letters:
the vector `v_x ⊗ v_y ⊗ ⋯` is the word `x y ⋯`. -/
def letters : ∀ n : ℕ,
    (BraidRep.tensorPow (TiltingCat.fundamental q) n).obj.obj.ι ≃ (Fin n → Fin 2)
  | 0 => Equiv.ofUnique Unit (Fin 0 → Fin 2)
  | n + 1 => ((Equiv.refl (Fin 2)).prodCongr (letters n)).trans (Fin.consEquiv fun _ => Fin 2)

/-- The word of a tensor product of a basis vector of `V` with a basis vector of a power. -/
theorem letters_succ (n : ℕ) (x : Fin 2)
    (s : (BraidRep.tensorPow (TiltingCat.fundamental q) n).obj.obj.ι) :
    letters q (n + 1) (x, s) = Fin.cons x (letters q n s) := rfl

/-- A matrix on words is the matrix of a morphism of tensor powers. -/
def IsHomMatrix {m n : ℕ} (M : Matrix (Fin n → Fin 2) (Fin m → Fin 2) k) : Prop :=
  ∃ f : BraidRep.tensorPow (TiltingCat.fundamental q) m ⟶
      BraidRep.tensorPow (TiltingCat.fundamental q) n,
    f.hom.1.1 = M.submatrix (letters q n) (letters q m)

/-- The morphism of tensor powers with a given matrix on words. -/
def IsHomMatrix.hom {m n : ℕ} {M : Matrix (Fin n → Fin 2) (Fin m → Fin 2) k}
    (h : IsHomMatrix q M) : BraidRep.tensorPow (TiltingCat.fundamental q) m ⟶
      BraidRep.tensorPow (TiltingCat.fundamental q) n :=
  ObjectProperty.homMk ⟨⟨M.submatrix (letters q n) (letters q m), by
    obtain ⟨f, hf⟩ := h
    rw [← hf]
    exact f.hom.1.2⟩, by
    obtain ⟨f, hf⟩ := h
    convert f.hom.2
    exact WeightModuleB.hom_ext hf.symm⟩

/-- Morphisms of tensor powers with the same matrix on words are equal. -/
theorem IsHomMatrix.hom_eq {m n : ℕ} {M : Matrix (Fin n → Fin 2) (Fin m → Fin 2) k}
    (h : IsHomMatrix q M) (f : BraidRep.tensorPow (TiltingCat.fundamental q) m ⟶
      BraidRep.tensorPow (TiltingCat.fundamental q) n)
    (hf : f.hom.1.1 = M.submatrix (letters q n) (letters q m)) : h.hom = f :=
  ObjectProperty.hom_ext _ (LusztigModule.hom_ext (WeightModuleB.hom_ext hf.symm))

/-- The identity matrix is the matrix of the identity. -/
theorem isHomMatrix_one (n : ℕ) : IsHomMatrix q (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) k) :=
  ⟨𝟙 _, (Matrix.submatrix_one_equiv (letters q n)).symm⟩

/-- The product of the matrices of two morphisms is the matrix of their composite. -/
theorem IsHomMatrix.mul {l m n : ℕ} {M : Matrix (Fin n → Fin 2) (Fin m → Fin 2) k}
    {N : Matrix (Fin m → Fin 2) (Fin l → Fin 2) k} (hM : IsHomMatrix q M) (hN : IsHomMatrix q N) :
    IsHomMatrix q (M * N) := by
  obtain ⟨f, hf⟩ := hM
  obtain ⟨g, hg⟩ := hN
  refine ⟨g ≫ f, ?_⟩
  rw [← Matrix.submatrix_mul_equiv M N (letters q n) (letters q m) (letters q l), ← hf, ← hg]
  rfl

open scoped Kronecker in
/-- The entries of a morphism to the unit applied to the first two of three factors. -/
theorem cap_first_apply {X Y Z : WeightModuleB q} (f : X ⊗ Y ⟶ 𝟙_ (WeightModuleB q)) (z : Z.ι)
    (x : X.ι) (y : Y.ι) (z' : Z.ι) :
    ((α_ X Y Z).inv ≫ f ▷ Z ≫ (λ_ Z).hom).1 z (x, y, z') =
      f.1 () (x, y) * (1 : Matrix Z.ι Z.ι k) z z' := by
  change ((1 : Matrix Z.ι Z.ι k).submatrix id (Equiv.punitProd Z.ι) *
    (f.1 ⊗ₖ (1 : Matrix Z.ι Z.ι k)) *
      (1 : Matrix ((X.ι × Y.ι) × Z.ι) ((X.ι × Y.ι) × Z.ι) k).submatrix id
        (Equiv.prodAssoc X.ι Y.ι Z.ι).symm) z (x, y, z') = _
  rw [_root_.QuantumSl2.mul_submatrix_one, _root_.QuantumSl2.submatrix_one_mul]
  rfl

/-- The matrix of a cap at the first two letters. -/
theorem tensorMatrix_capAt_zero {E : GL (Fin 2) k} {n : ℕ} (t u : Fin n → Fin 2) (x y : Fin 2) :
    tensorMatrix E (Diagram.capAt 0 n.zero_le) t (Fin.cons x (Fin.cons y u)) =
      E x y * if t = u then 1 else 0 := by
  have h : (Fin.cons x (Fin.cons y u) : Fin (n + 2) → Fin 2) ∘ skipTwo 0 = u := by
    funext i
    have h : skipTwo 0 i = i.succ.succ := Fin.ext rfl
    rw [Function.comp_apply, h, Fin.cons_succ, Fin.cons_succ]
  rw [tensorMatrix_capAt, h, mul_ite, mul_one, mul_zero]
  simp only [eq_comm (a := u)]
  rfl

/-- The matrix of a cap further to the right. -/
theorem tensorMatrix_capAt_succ {E : GL (Fin 2) k} {j n : ℕ} (hj : j ≤ n) (t : Fin n → Fin 2)
    (u : Fin (n + 2) → Fin 2) (x y : Fin 2) :
    tensorMatrix E (Diagram.capAt (j + 1) (Nat.succ_le_succ hj)) (Fin.cons x t) (Fin.cons y u) =
      (if x = y then 1 else 0) * tensorMatrix E (Diagram.capAt j hj) t u := by
  have h : (Fin.cons y u : Fin (n + 3) → Fin 2) ∘ skipTwo (j + 1) = Fin.cons y (u ∘ skipTwo j) := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · have h : skipTwo (j + 1) i.succ = (skipTwo j i).succ := by
        refine Fin.ext ?_
        rw [skipTwo_val, Fin.val_succ, Fin.val_succ, skipTwo_val]
        split_ifs <;> omega
      rw [Function.comp_apply, h, Fin.cons_succ, Fin.cons_succ, Function.comp_apply]
  have h0 : (⟨j + 1, by omega⟩ : Fin (n + 3)) = Fin.succ ⟨j, by omega⟩ := rfl
  have h1 : (⟨j + 1 + 1, by omega⟩ : Fin (n + 3)) = Fin.succ ⟨j + 1, by omega⟩ := rfl
  rw [tensorMatrix_capAt, h, tensorMatrix_capAt, h0, h1, Fin.cons_succ, Fin.cons_succ,
    ite_mul, one_mul, zero_mul, ← ite_and]
  refine if_congr ?_ rfl rfl
  rw [Fin.cons_inj, eq_comm]

/-- A cap on the first two of three factors. -/
def capFirst (X : TiltingCat q) :
    TiltingCat.fundamental q ⊗ TiltingCat.fundamental q ⊗ X ⟶ X :=
  (α_ _ _ _).inv ≫ TiltingCat.cap q ▷ _ ≫ (λ_ _).hom

/-- The entries of a cap on the first two of three factors. -/
theorem capFirst_apply (X : TiltingCat q) (x y : Fin 2) (z z' : X.obj.obj.ι) :
    (capFirst q X).hom.1.1 z (x, y, z') =
      fundamentalForm q x y * (1 : Matrix X.obj.obj.ι X.obj.obj.ι k) z z' := by
  refine (cap_first_apply q (TiltingCat.cap q).hom.1 z x y z').trans (congrArg (· * _) ?_)
  change (-WeightModuleB.evMatrix q) () (x, y) = fundamentalForm q x y
  fin_cases x <;> fin_cases y <;> simp [WeightModuleB.evMatrix, fundamentalForm]

/-- The matrix of a cap at the first two letters. -/
theorem capFirst_val (n : ℕ) :
    (capFirst q (BraidRep.tensorPow (TiltingCat.fundamental q) n)).hom.1.1 =
      (tensorMatrix (fundamentalForm q) (Diagram.capAt 0 n.zero_le)).submatrix (letters q n)
        (letters q (n + 2)) := by
  ext t ⟨x, y, u⟩
  refine (capFirst_apply q _ x y t u).trans
    (Eq.trans ?_ (tensorMatrix_capAt_zero (letters q n t) (letters q n u) x y).symm)
  rw [Matrix.one_apply]
  simp only [(letters q n).apply_eq_iff_eq]

/-- A strand added on the left of a cap. -/
theorem whiskerLeft_capAt {j n : ℕ} (hj : j ≤ n)
    {f : BraidRep.tensorPow (TiltingCat.fundamental q) (n + 2) ⟶
      BraidRep.tensorPow (TiltingCat.fundamental q) n}
    (hf : f.hom.1.1 = (tensorMatrix (fundamentalForm q) (Diagram.capAt j hj)).submatrix
      (letters q n) (letters q (n + 2))) :
    (TiltingCat.fundamental q ◁ f).hom.1.1 =
      (tensorMatrix (fundamentalForm q) (Diagram.capAt (j + 1) (Nat.succ_le_succ hj))).submatrix
        (letters q (n + 1)) (letters q (n + 3)) := by
  ext ⟨x, t⟩ ⟨y, u⟩
  refine Eq.trans ?_ (tensorMatrix_capAt_succ hj (letters q n t) (letters q (n + 2) u) x y).symm
  exact congrArg ((1 : Matrix (Fin 2) (Fin 2) k) x y * ·) (congrFun (congrFun hf t) u)

/-- The matrix of a cap is the matrix of a morphism of tilting modules. -/
theorem isHomMatrix_capAt : ∀ (j n : ℕ) (hj : j ≤ n),
    IsHomMatrix q (tensorMatrix (fundamentalForm q) (Diagram.capAt j hj))
  | 0, n, _ => ⟨_, capFirst_val q n⟩
  | j + 1, 0, hj => absurd hj (by omega)
  | j + 1, n + 1, hj =>
    have ⟨_, hf⟩ := isHomMatrix_capAt j n (Nat.le_of_succ_le_succ hj)
    ⟨_, whiskerLeft_capAt q _ hf⟩

open scoped Kronecker in
/-- The entries of a morphism from the unit that creates the first two of three factors. -/
theorem cup_first_apply {X Y Z : WeightModuleB q} (f : 𝟙_ (WeightModuleB q) ⟶ X ⊗ Y) (z : Z.ι)
    (x : X.ι) (y : Y.ι) (z' : Z.ι) :
    ((λ_ Z).inv ≫ f ▷ Z ≫ (α_ X Y Z).hom).1 (x, y, z') z =
      f.1 (x, y) () * (1 : Matrix Z.ι Z.ι k) z' z := by
  change ((1 : Matrix (X.ι × Y.ι × Z.ι) (X.ι × Y.ι × Z.ι) k).submatrix id
    (Equiv.prodAssoc X.ι Y.ι Z.ι) * (f.1 ⊗ₖ (1 : Matrix Z.ι Z.ι k)) *
      (1 : Matrix (Unit × Z.ι) (Unit × Z.ι) k).submatrix id (Equiv.punitProd Z.ι).symm)
        (x, y, z') z = _
  rw [_root_.QuantumSl2.mul_submatrix_one, _root_.QuantumSl2.submatrix_one_mul]
  rfl

/-- A cup on the first two of three factors. -/
def cupFirst (X : TiltingCat q) :
    X ⟶ TiltingCat.fundamental q ⊗ TiltingCat.fundamental q ⊗ X :=
  (λ_ _).inv ≫ TiltingCat.cup q ▷ _ ≫ (α_ _ _ _).hom

/-- The entries of a cup on the first two of three factors. -/
theorem cupFirst_apply (X : TiltingCat q) (x y : Fin 2) (z z' : X.obj.obj.ι) :
    (cupFirst q X).hom.1.1 (x, y, z') z =
      (fundamentalForm q)⁻¹ x y * (1 : Matrix X.obj.obj.ι X.obj.obj.ι k) z' z := by
  refine (cup_first_apply q (TiltingCat.cup q).hom.1 z x y z').trans (congrArg (· * _) ?_)
  change WeightModuleB.coevMatrix q (x, y) () = (fundamentalForm q).inv x y
  fin_cases x <;> fin_cases y <;> simp [WeightModuleB.coevMatrix, fundamentalForm]

/-- The matrix of a cup at the first two letters. -/
theorem cupFirst_val (n : ℕ) :
    (cupFirst q (BraidRep.tensorPow (TiltingCat.fundamental q) n)).hom.1.1 =
      (tensorMatrix (fundamentalForm q) (Diagram.cupAt 0 n.zero_le)).submatrix (letters q (n + 2))
        (letters q n) := by
  ext ⟨x, y, u⟩ t
  have h1 := congrFun (congrFun (tensorMatrix_flip (E := fundamentalForm q)
    (Diagram.capAt 0 n.zero_le)) (Fin.cons x (Fin.cons y (letters q n u)))) (letters q n t)
  refine (cupFirst_apply q _ x y t u).trans (Eq.trans ?_ (h1.trans
    (tensorMatrix_capAt_zero (letters q n t) (letters q n u) x y)).symm)
  rw [Matrix.one_apply]
  simp only [(letters q n).apply_eq_iff_eq, eq_comm (a := u)]

/-- A strand added on the left of a cup. -/
theorem whiskerLeft_cupAt {j n : ℕ} (hj : j ≤ n)
    {f : BraidRep.tensorPow (TiltingCat.fundamental q) n ⟶
      BraidRep.tensorPow (TiltingCat.fundamental q) (n + 2)}
    (hf : f.hom.1.1 = (tensorMatrix (fundamentalForm q) (Diagram.cupAt j hj)).submatrix
      (letters q (n + 2)) (letters q n)) :
    (TiltingCat.fundamental q ◁ f).hom.1.1 =
      (tensorMatrix (fundamentalForm q) (Diagram.cupAt (j + 1) (Nat.succ_le_succ hj))).submatrix
        (letters q (n + 3)) (letters q (n + 1)) := by
  ext ⟨y, u⟩ ⟨x, t⟩
  have h1 := congrFun (congrFun (tensorMatrix_flip (E := fundamentalForm q)
    (Diagram.capAt (j + 1) (Nat.succ_le_succ hj))) (Fin.cons y (letters q (n + 2) u)))
      (Fin.cons x (letters q n t))
  have h2 := congrFun (congrFun (tensorMatrix_flip (E := fundamentalForm q)
    (Diagram.capAt j hj)) (letters q (n + 2) u)) (letters q n t)
  refine Eq.trans ?_ (h1.trans (tensorMatrix_capAt_succ hj (letters q n t)
    (letters q (n + 2) u) x y)).symm
  refine (congrArg ((1 : Matrix (Fin 2) (Fin 2) k) y x * ·)
    ((congrFun (congrFun hf u) t).trans h2)).trans ?_
  change Fin 2 at x y
  exact congrArg (· * _) (Matrix.one_apply.trans (if_congr eq_comm rfl rfl))

/-- The matrix of a cup is the matrix of a morphism of tilting modules. -/
theorem isHomMatrix_cupAt : ∀ (j n : ℕ) (hj : j ≤ n),
    IsHomMatrix q (tensorMatrix (fundamentalForm q) (Diagram.cupAt j hj))
  | 0, n, _ => ⟨_, cupFirst_val q n⟩
  | j + 1, 0, hj => absurd hj (by omega)
  | j + 1, n + 1, hj =>
    have ⟨_, hf⟩ := isHomMatrix_cupAt j n (Nat.le_of_succ_le_succ hj)
    ⟨_, whiskerLeft_cupAt q _ hf⟩

/-- The matrix of a crossingless diagram is the matrix of a morphism of tilting modules. -/
theorem isHomMatrix_tensorMatrix {m n : ℕ} (d : Diagram m n) :
    IsHomMatrix q (tensorMatrix (fundamentalForm q) d) := by
  induction d using diagram_induction with
  | id n => rw [tensorMatrix_id]; exact isHomMatrix_one q n
  | cap j n p hj b ih => rw [tensorMatrix_capAt_comp]; exact ih.mul q (isHomMatrix_capAt q j n hj)
  | cup j m n hj a ih => rw [tensorMatrix_comp_cupAt]; exact (isHomMatrix_cupAt q j n hj).mul q ih

/-- The value of a circle for the invariant form is `-q - q⁻¹`. -/
theorem loopValue_fundamentalForm :
    loopValue (fundamentalForm q) = -(q : k) - (q : k)⁻¹ := by
  simp [loopValue, fundamentalForm]
  ring

/-- The morphisms of two diagrams compose to the morphism of the stacked diagram times a power of
the value of a circle. -/
theorem hom_tensorMatrix_comp {l m n : ℕ} (a : Diagram l m) (b : Diagram m n) :
    (isHomMatrix_tensorMatrix q a).hom ≫ (isHomMatrix_tensorMatrix q b).hom =
      (-(q : k) - (q : k)⁻¹) ^ a.loops b • (isHomMatrix_tensorMatrix q (a.comp b)).hom := by
  refine ObjectProperty.hom_ext _ (LusztigModule.hom_ext (WeightModuleB.hom_ext ?_))
  rw [← loopValue_fundamentalForm]
  exact (Matrix.submatrix_mul_equiv _ _ (letters q n) (letters q m) (letters q l)).trans
    (congrArg (fun M : Matrix (Fin n → Fin 2) (Fin l → Fin 2) k =>
      M.submatrix (letters q n) (letters q l)) (tensorMatrix_mul a b))

end Published3.QuantumSl2
