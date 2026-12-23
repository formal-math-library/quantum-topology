import Canon.Algebra.Homology.MatrixFactorization.Basic
import Canon.Lemmas.FurtherTheory.EquivariantTensor.PointFactorizations
import Canon.Lemmas.FurtherTheory.EquivariantTensor.RowTransformation
import Canon.Lemmas.MatrixFactorization.EquivariantConstantIso
import Canon.Lemmas.OblomkovRozansky.ExteriorMoves
import Canon.MatrixFactorization.Equivariant.Tensor
import Canon.MatrixFactorization.Equivariant.Category.Sanity
import Canon.MatrixFactorization.Equivariant.Pullback.Sanity
import Canon.OblomkovRozansky.KoszulMatrices

/-!
# Tests of the tensor product of equivariant factorizations

General laws on pure tensors, and the agreement with the tensor product of free matrix
factorizations without a group; on the homotopy categories the trivial line as a unit, naturally in
maps, associativity and the exchange of the factors; products of rows as Koszul matrices, row
transformations and the elimination they give; the square of the rank two factorization of `x y`
of `Category.Sanity`, the units pulled back along `π₁₂` and `π₂₃`, and maps of the homotopy
categories read off from any representative.
-/

noncomputable section

open CategoryTheory FurtherTheory.EquivariantTensor
open scoped TensorProduct

namespace MatrixFactorization.TensorSanity

open EquivariantFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

/-- Property. The group acts diagonally. -/
theorem rep_tmul {S : BorelSpace G R₀ n ℓ} {F F' : S.Point → ℂ} (X : MixedFactorization S F)
    (Y : MixedFactorization S F') (h : EquivGroup G n ℓ) (w : X.carrier) (v : Y.carrier) :
    (tensorObj X Y).rep h (w ⊗ₜ[ℂ] v) = X.rep h w ⊗ₜ[ℂ] Y.rep h v :=
  rfl

/-- Property. The parity of a product is the product of the parities. -/
theorem sign_tmul {S : BorelSpace G R₀ n ℓ} {F F' : S.Point → ℂ} (X : MixedFactorization S F)
    (Y : MixedFactorization S F') (w : X.carrier) (v : Y.carrier) :
    (tensorObj X Y).sign (w ⊗ₜ[ℂ] v) = X.sign w ⊗ₜ[ℂ] Y.sign v :=
  rfl

/-- Property. The differentials are added, the right one with the sign of the left element. -/
theorem diff_empty_tmul {S : BorelSpace G R₀ n ℓ} {F F' : S.Point → ℂ}
    (X : MixedFactorization S F) (Y : MixedFactorization S F') (z : S.Point)
    (w : X.carrier) (v : Y.carrier) :
    (tensorObj X Y).diff ∅ z (w ⊗ₜ[ℂ] v) =
      X.diff ∅ z w ⊗ₜ[ℂ] v + X.sign w ⊗ₜ[ℂ] Y.diff ∅ z v := by
  show X.diff ∅ z w ⊗ₜ[ℂ] v + (X.sign ^ 1) w ⊗ₜ[ℂ] Y.diff ∅ z v = _
  rw [pow_one]

/-- Property. The corrections of one root are added without sign, being even. -/
theorem diff_root_tmul {S : BorelSpace G R₀ n ℓ} {F F' : S.Point → ℂ}
    (X : MixedFactorization S F) (Y : MixedFactorization S F') (a : Root n ℓ)
    (z : S.Point) (w : X.carrier) (v : Y.carrier) :
    (tensorObj X Y).diff {a} z (w ⊗ₜ[ℂ] v) =
      X.diff {a} z w ⊗ₜ[ℂ] v + w ⊗ₜ[ℂ] Y.diff {a} z v := by
  show X.diff {a} z w ⊗ₜ[ℂ] v + (X.sign ^ 2) w ⊗ₜ[ℂ] Y.diff {a} z v = _
  rw [pow_two, Module.End.mul_apply, X.sign_sign]

/-- The part without forms of any differential squares to the potential. -/
theorem diff_diff {S : BorelSpace G R₀ n ℓ} {F : S.Point → ℂ} (X : MixedFactorization S F)
    (z : S.Point) (w : X.carrier) : X.diff ∅ z (X.diff ∅ z w) = F z • w := by
  have h := congrFun (congrFun (X.total_total _ (BorelSpace.const_mem_cochains w)) ∅) z
  simpa [BorelSpace.totalOp, BorelSpace.potentialMul, PullbackSanity.ce_empty,
    PullbackSanity.act_empty_apply, Forms.single_apply_self] using h

/-- Property. The product of factorizations without corrections has none. -/
theorem diff_strict {S : BorelSpace G R₀ n ℓ} {F F' : S.Point → ℂ}
    (X : MixedFactorization S F) (Y : MixedFactorization S F')
    {T : Finset (Root n ℓ)} (hX : X.diff T = 0) (hY : Y.diff T = 0) (z : S.Point)
    (t : X.carrier ⊗[ℂ] Y.carrier) : (tensorObj X Y).diff T z t = 0 := by
  show (X.diff T z).rTensor Y.carrier t + TensorProduct.map _ (Y.diff T z) t = 0
  simp [hX, hY]

/-- Property. Factors of finite rank give a product whose rank is the product of the ranks. -/
theorem finite_tensor {S : BorelSpace G R₀ n ℓ} {F F' : S.Point → ℂ}
    (X : MixedFactorization S F) (Y : MixedFactorization S F')
    [Module.Finite ℂ X.carrier] [Module.Finite ℂ Y.carrier] :
    Module.Finite ℂ (tensorObj X Y).carrier ∧
      Module.finrank ℂ (tensorObj X Y).carrier =
        Module.finrank ℂ X.carrier * Module.finrank ℂ Y.carrier :=
  ⟨inferInstanceAs (Module.Finite ℂ (X.carrier ⊗[ℂ] Y.carrier)), Module.finrank_tensorProduct⟩

/-- Fields of both factors are added at every set of roots, the right one with the sign that its
parity and form degree give. -/
theorem diff_tmul {S : BorelSpace G R₀ n ℓ} {F F' : S.Point → ℂ}
    (X : MixedFactorization S F) (Y : MixedFactorization S F')
    (T : Finset (Root n ℓ)) (z : S.Point) (w : X.carrier) (v : Y.carrier) :
    (tensorObj X Y).diff T z (w ⊗ₜ[ℂ] v) = X.diff T z w ⊗ₜ[ℂ] v +
      (X.sign ^ (1 + T.card : ℤ).natAbs) w ⊗ₜ[ℂ] Y.diff T z v :=
  rfl

/-- Property. The product agrees with that of free matrix factorizations over the ring of functions
on the space: in bases of the factors, the differential without forms has the same matrix. -/
theorem diff_eq_freeFactorization_tensor {S : BorelSpace G R₀ n ℓ} {F F' : S.Point → ℂ}
    (X : MixedFactorization S F) (Y : MixedFactorization S F')
    (M : FreeFactorization (S.Point → ℂ) F) (N : FreeFactorization (S.Point → ℂ) F')
    (b : Module.Basis M.ι ℂ X.carrier) (c : Module.Basis N.ι ℂ Y.carrier)
    (hs : ∀ i, X.sign (b i) = if M.parity i = 0 then b i else -b i)
    (hb : ∀ z i j, b.repr (X.diff ∅ z (b j)) i = M.d i j z)
    (hc : ∀ z i j, c.repr (Y.diff ∅ z (c j)) i = N.d i j z) (z : S.Point) (i j : M.ι × N.ι) :
    (b.tensorProduct c).repr ((tensorObj X Y).diff ∅ z (b.tensorProduct c j)) i =
      (M.tensor N).d i j z := by
  obtain ⟨i, i'⟩ := i
  rw [Module.Basis.tensorProduct_apply', diff_empty_tmul]
  refine (congrFun (congrArg DFunLike.coe (map_add (b.tensorProduct c).repr _ _)) (i, i')).trans ?_
  rw [Finsupp.add_apply, Module.Basis.tensorProduct_repr_tmul_apply,
    Module.Basis.tensorProduct_repr_tmul_apply, hb, hc, hs]
  show _ = (M.d i j.1 * (1 : Matrix N.ι N.ι (S.Point → ℂ)) i' j.2 + M.sign i j.1 * N.d i' j.2) z
  rw [FreeFactorization.sign, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : i = j.1 <;> by_cases h' : i' = j.2 <;> split_ifs <;> simp_all [eq_comm, mul_comm]

/-- Property. The trivial line is a unit on either side: removing it gives back the action, the
parity, the differential and every correction. -/
theorem tensor_unit {S : BorelSpace G R₀ n ℓ} {F : S.Point → ℂ}
    (X : MixedFactorization S F) (h : EquivGroup G n ℓ) (T : Finset (Root n ℓ)) (z : S.Point)
    (w : X.carrier) (c : ℂ) :
    TensorProduct.rid ℂ X.carrier ((tensorObj X (trivialLine S)).rep h (w ⊗ₜ[ℂ] c)) =
        X.rep h (c • w) ∧
      TensorProduct.rid ℂ X.carrier ((tensorObj X (trivialLine S)).sign (w ⊗ₜ[ℂ] c)) =
        X.sign (c • w) ∧
      TensorProduct.rid ℂ X.carrier ((tensorObj X (trivialLine S)).diff T z (w ⊗ₜ[ℂ] c)) =
        X.diff T z (c • w) ∧
      TensorProduct.lid ℂ X.carrier ((tensorObj (trivialLine S) X).diff T z (c ⊗ₜ[ℂ] w)) =
        X.diff T z (c • w) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show TensorProduct.rid ℂ X.carrier (X.rep h w ⊗ₜ[ℂ] c) = _
    simp
  · show TensorProduct.rid ℂ X.carrier (X.sign w ⊗ₜ[ℂ] c) = _
    simp
  · refine (congrArg (TensorProduct.rid ℂ X.carrier) (diff_tmul X (trivialLine S) T z w c)).trans ?_
    rw [diff_trivialLine]
    erw [TensorProduct.tmul_zero, add_zero, TensorProduct.rid_tmul, map_smul]
  · refine (congrArg (TensorProduct.lid ℂ X.carrier) (diff_tmul (trivialLine S) X T z c w)).trans ?_
    rw [diff_trivialLine]
    erw [TensorProduct.zero_tmul, zero_add, TensorProduct.lid_tmul, map_smul]
    exact congrArg (· • _) (Forms.id_pow _ c)

/-- Property. A pure tensor of maps acts on constants factor by factor. -/
theorem tensorHom_empty_tmul {S : BorelSpace G R₀ n ℓ} {F F' : S.Point → ℂ}
    {X X' : MixedFactorization S F} {Y Y' : MixedFactorization S F'}
    (f : X ⟶ X') (g : Y ⟶ Y') (z : S.Point) (w : X.carrier) (v : Y.carrier) :
    (tensorHom f g).field ∅ z (w ⊗ₜ[ℂ] v) = f.field ∅ z w ⊗ₜ[ℂ] g.field ∅ z v := by
  show S.compField (TensorProduct.map X'.sign Y.sign) (TensorProduct.map X'.sign Y'.sign)
    (S.rightField X'.sign 0 g.field) (S.leftField Y.carrier f.field) ∅ z (w ⊗ₜ[ℂ] v) = _
  simp [BorelSpace.compField_apply, BorelSpace.rightField, BorelSpace.leftField]

/-- Property. At one root, the form of the right map passes the left element with its sign. -/
theorem tensorHom_root_tmul {S : BorelSpace G R₀ n ℓ} {F F' : S.Point → ℂ}
    {X X' : MixedFactorization S F} {Y Y' : MixedFactorization S F'}
    (f : X ⟶ X') (g : Y ⟶ Y') (a : Root n ℓ) (z : S.Point) (w : X.carrier) (v : Y.carrier) :
    (tensorHom f g).field {a} z (w ⊗ₜ[ℂ] v) =
      f.field {a} z w ⊗ₜ[ℂ] g.field ∅ z v + X'.sign (f.field ∅ z w) ⊗ₜ[ℂ] g.field {a} z v := by
  show S.compField (TensorProduct.map X'.sign Y.sign) (TensorProduct.map X'.sign Y'.sign)
    (S.rightField X'.sign 0 g.field) (S.leftField Y.carrier f.field) {a} z (w ⊗ₜ[ℂ] v) = _
  have hp : ({a} : Finset (Root n ℓ)).powerset = {∅, {a}} := by
    ext T
    simp [Finset.subset_singleton_iff]
  rw [BorelSpace.compField_apply, hp, Finset.sum_pair (Finset.singleton_ne_empty a).symm]
  simp [BorelSpace.rightField, BorelSpace.leftField, g.homogeneous.parity, X'.sign_sign,
    Y.sign_sign]

/-- Property. On the homotopy categories the functor keeps the parity of the product. -/
theorem sign_tensor {S : BorelSpace G R₀ n ℓ} {F F' : S.Point → ℂ}
    (X : MixedFactorization S F) (Y : MixedFactorization S F') (w : X.carrier)
    (v : Y.carrier) :
    ((EquivariantHomotopyCategory.tensor S F F').obj
        ((CategoryTheory.Quotient.functor _).obj X,
          (CategoryTheory.Quotient.functor _).obj Y)).as.sign (w ⊗ₜ[ℂ] v) =
      X.sign w ⊗ₜ[ℂ] Y.sign v :=
  rfl

/-- Property. On the homotopy categories, tensoring with a factor of zero without differential,
as the trivial line, gives back the differential and the corrections of the other factor. -/
theorem tensor_obj_unit {S : BorelSpace G R₀ n ℓ} {F : S.Point → ℂ}
    (X : MixedFactorization S F) (Y : MixedFactorization S 0) (hY : Y.diff = 0)
    (T : Finset (Root n ℓ)) (z : S.Point) (w : X.carrier) (v : Y.carrier) :
    ((EquivariantHomotopyCategory.tensor S F 0).obj
        ((CategoryTheory.Quotient.functor _).obj X,
          (CategoryTheory.Quotient.functor _).obj Y)).as.diff T z (w ⊗ₜ[ℂ] v) =
      X.diff T z w ⊗ₜ[ℂ] v := by
  refine (diff_tmul X Y T z w v).trans ?_
  rw [hY]
  erw [TensorProduct.tmul_zero]
  exact add_zero _

/-- Property. A pair of classes goes to the class of the tensor product of the maps. -/
theorem map_tensor {S : BorelSpace G R₀ n ℓ} {F F' : S.Point → ℂ}
    {X X' : MixedFactorization S F} {Y Y' : MixedFactorization S F'}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    (EquivariantHomotopyCategory.tensor S F F').map
        (X := ((CategoryTheory.Quotient.functor _).obj X,
          (CategoryTheory.Quotient.functor _).obj Y))
        (Y := ((CategoryTheory.Quotient.functor _).obj X',
          (CategoryTheory.Quotient.functor _).obj Y'))
        ((CategoryTheory.Quotient.functor _).map f, (CategoryTheory.Quotient.functor _).map g) =
      (CategoryTheory.Quotient.functor _).map (tensorHom f g) :=
  rfl

/-! ### Unit, associativity and exchange on the homotopy categories -/

/-- The trivial line is removed by an isomorphism with constant coefficients. -/
def unitIso {S : BorelSpace G R₀ n ℓ} {F : S.Point → ℂ} (X : MixedFactorization S F) :
    ConstantIso (tensorObj X (trivialLine S))
      (ofPotentialEqObj (F' := F + 0) (fun z => (add_zero (F z)).symm) X) :=
  ConstantIso.ofStrict (TensorProduct.rid ℂ X.carrier)
    (fun h => LinearMap.congr_fun (f := (TensorProduct.rid ℂ X.carrier).toLinearMap ∘ₗ
        X.rep.tprod (trivialLine S).rep h)
      (g := X.rep h ∘ₗ (TensorProduct.rid ℂ X.carrier).toLinearMap)
      (TensorProduct.ext' fun w (c : ℂ) => by
        show c • X.rep h w = X.rep h (c • w)
        rw [map_smul]))
    (LinearMap.congr_fun (f := (TensorProduct.rid ℂ X.carrier).toLinearMap ∘ₗ
        TensorProduct.map X.sign (trivialLine S).sign)
      (g := X.sign ∘ₗ (TensorProduct.rid ℂ X.carrier).toLinearMap)
      (TensorProduct.ext' fun w (c : ℂ) => by
        show c • X.sign w = X.sign (c • w)
        rw [map_smul]))
    fun T z => LinearMap.congr_fun (f := (TensorProduct.rid ℂ X.carrier).toLinearMap ∘ₗ
        tensorDiff X (trivialLine S) T z)
      (g := X.diff T z ∘ₗ (TensorProduct.rid ℂ X.carrier).toLinearMap)
      (TensorProduct.ext' fun w (c : ℂ) => by
        refine Eq.trans ?_ (show X.diff T z (c • w) = X.diff T z
          ((TensorProduct.rid ℂ X.carrier).toLinearMap (w ⊗ₜ[ℂ] c)) from rfl)
        exact (tensor_unit X 1 T z w c).2.2.1)

/-- A commuting square gives one of homotopy classes. -/
theorem map_square {S : BorelSpace G R₀ n ℓ} {F : S.Point → ℂ}
    {A B C D : MixedFactorization S F} {p : A ⟶ B} {q : B ⟶ D} {r : A ⟶ C} {s : C ⟶ D}
    (h : r ≫ s = p ≫ q) :
    (Quotient.functor (homotopic (S := S) (F := F))).map p ≫ (Quotient.functor _).map q =
      (Quotient.functor _).map r ≫ (Quotient.functor _).map s := by
  rw [← Functor.map_comp, ← Functor.map_comp, h]

/-- Property. The trivial line is a unit on the homotopy categories, naturally in maps. -/
theorem tensor_right_unit {S : BorelSpace G R₀ n ℓ} {F : S.Point → ℂ}
    (X X' : MixedFactorization S F) (f : X ⟶ X') :
    ∃ (r : (EquivariantHomotopyCategory.tensor S F 0).obj ((Quotient.functor _).obj X,
          (Quotient.functor _).obj (trivialLine S)) ≅
        (Quotient.functor _).obj
          (ofPotentialEqObj (F' := F + 0) (fun z => (add_zero (F z)).symm) X))
      (r' : (EquivariantHomotopyCategory.tensor S F 0).obj ((Quotient.functor _).obj X',
          (Quotient.functor _).obj (trivialLine S)) ≅
        (Quotient.functor _).obj
          (ofPotentialEqObj (F' := F + 0) (fun z => (add_zero (F z)).symm) X')),
      (EquivariantHomotopyCategory.tensor S F 0).map
          (X := ((Quotient.functor _).obj X, (Quotient.functor _).obj (trivialLine S)))
          (Y := ((Quotient.functor _).obj X', (Quotient.functor _).obj (trivialLine S)))
          ((Quotient.functor _).map f, (Quotient.functor _).map (𝟙 _)) ≫ r'.hom =
        r.hom ≫ (Quotient.functor _).map
          ((EquivariantFactorization.ofPotentialEq (F' := F + 0)
            fun z => (add_zero (F z)).symm).map f) := by
  refine ⟨(Quotient.functor _).mapIso (unitIso X).iso, (Quotient.functor _).mapIso (unitIso X').iso,
    ?_⟩
  refine map_square (ConstantIso.Natural.iso_comm (BorelSpace.Intertwines.of_tmul
    fun T z (w : X.carrier) (c : ℂ) => ?_))
  refine (congrArg (TensorProduct.rid ℂ X'.carrier)
    (congrFun (congrFun (tensorHom_field_tmul f (𝟙 (trivialLine S)) w c) T) z)).trans ?_
  have hc : (fun U y => Hom.field (𝟙 (trivialLine S)) U y c) =
      Forms.single (∅ : Finset (Root n ℓ)) fun _ : S.Point => (c : ℂ) := by
    funext U y
    show S.idField ℂ U y c = _
    by_cases hU : U = ∅ <;> simp [BorelSpace.idField, Forms.single, hU]
  erw [hc, Forms.tensor, Forms.mul_single_empty]
  show c • f.field T z w = f.field T z (c • w)
  rw [map_smul]

/-- Property. The product is associative on the homotopy categories, naturally in maps. -/
theorem tensor_assoc {S : BorelSpace G R₀ n ℓ} {F F' F'' : S.Point → ℂ}
    {X X' : MixedFactorization S F} {Y Y' : MixedFactorization S F'}
    {Z Z' : MixedFactorization S F''} (f : X ⟶ X') (g : Y ⟶ Y') (k : Z ⟶ Z') :
    ∃ (a : (Quotient.functor _).obj (tensorObj (tensorObj X Y) Z) ≅
        ((Quotient.functor _).obj (ofPotentialEqObj (fun z => (add_assoc (F z) (F' z) (F'' z)).symm)
          (tensorObj X (tensorObj Y Z))) : LargeHomotopyCategory S (F + F' + F'') (split := false)))
      (a' : (Quotient.functor _).obj (tensorObj (tensorObj X' Y') Z') ≅
        ((Quotient.functor _).obj (ofPotentialEqObj (fun z => (add_assoc (F z) (F' z) (F'' z)).symm)
          (tensorObj X' (tensorObj Y' Z'))) :
            LargeHomotopyCategory S (F + F' + F'') (split := false))),
      (EquivariantHomotopyCategory.tensor S (F + F') F'').map
          (X := ((EquivariantHomotopyCategory.tensor S F F').obj
            ((Quotient.functor _).obj X, (Quotient.functor _).obj Y), (Quotient.functor _).obj Z))
          (Y := ((EquivariantHomotopyCategory.tensor S F F').obj
            ((Quotient.functor _).obj X', (Quotient.functor _).obj Y'), (Quotient.functor _).obj Z'))
          ((EquivariantHomotopyCategory.tensor S F F').map
              (X := ((Quotient.functor _).obj X, (Quotient.functor _).obj Y))
              (Y := ((Quotient.functor _).obj X', (Quotient.functor _).obj Y'))
              ((Quotient.functor _).map f, (Quotient.functor _).map g),
            (Quotient.functor _).map k) ≫ a'.hom =
        a.hom ≫ (Quotient.functor _).map ((EquivariantFactorization.ofPotentialEq
          fun z => (add_assoc (F z) (F' z) (F'' z)).symm).map (tensorHom f (tensorHom g k))) := by
  refine ⟨(Quotient.functor _).mapIso
      ((ConstantIso.assoc X Y Z).trans (ConstantIso.ofPotentialEq _ _).symm).iso,
    (Quotient.functor _).mapIso
      ((ConstantIso.assoc X' Y' Z').trans (ConstantIso.ofPotentialEq _ _).symm).iso, ?_⟩
  exact map_square (ConstantIso.Natural.iso_comm ((ConstantIso.natural_assoc f g k).trans
    (ConstantIso.natural_ofPotentialEq _ _).symm))

/-- Property. The two factors can be exchanged. -/
theorem tensor_symm {S : BorelSpace G R₀ n ℓ} {F F' : S.Point → ℂ}
    (X : MixedFactorization S F) (Y : MixedFactorization S F') :
    Nonempty ((EquivariantHomotopyCategory.tensor S F F').obj
        ((Quotient.functor _).obj X, (Quotient.functor _).obj Y) ≅
      (Quotient.functor _).obj
        (ofPotentialEqObj (fun z => add_comm (F' z) (F z)) (tensorObj Y X))) :=
  ⟨(Quotient.functor _).mapIso
    ((paritySwapIso X Y).trans (ConstantIso.ofPotentialEq _ _).symm).iso⟩

/-! ### The square of the factorization of `x y` -/

open CategorySanity PullbackSanity

/-- The unit of the even summand. -/
abbrev evenUnit : ℂ × ℂ := ((1 : ℂ), (0 : ℂ))

/-- The unit of the odd summand. -/
abbrev oddUnit : ℂ × ℂ := ((0 : ℂ), (1 : ℂ))

/-- Example. The factorization of `x y` exists, and tensored with itself it is a factorization
of `2 x y`: even ⊗ even goes to odd ⊗ even + even ⊗ odd, odd ⊗ even picks up the Koszul sign, and
applying the differential twice gives `2 x y`. -/
theorem diff_koszul_square :
    ∃ (X : MixedFactorization space fun z => z.1 * z.2.1) (e : X.carrier ≃ₗ[ℂ] ℂ × ℂ),
      (∀ (z : space.Point) u, e (X.diff ∅ z u) = (z.2.1 * (e u).2, z.1 * (e u).1)) ∧
      ∀ z : space.Point,
        (tensorObj X X).diff ∅ z (e.symm evenUnit ⊗ₜ[ℂ] e.symm evenUnit) =
            z.1 • (e.symm oddUnit ⊗ₜ[ℂ] e.symm evenUnit + e.symm evenUnit ⊗ₜ[ℂ] e.symm oddUnit) ∧
          (tensorObj X X).diff ∅ z (e.symm oddUnit ⊗ₜ[ℂ] e.symm evenUnit) =
            z.2.1 • (e.symm evenUnit ⊗ₜ[ℂ] e.symm evenUnit) -
              z.1 • (e.symm oddUnit ⊗ₜ[ℂ] e.symm oddUnit) ∧
          (tensorObj X X).diff ∅ z
              ((tensorObj X X).diff ∅ z (e.symm evenUnit ⊗ₜ[ℂ] e.symm evenUnit)) =
            (2 * z.1 * z.2.1) • (e.symm evenUnit ⊗ₜ[ℂ] e.symm evenUnit) := by
  obtain ⟨X, e, hs, hd⟩ : ∃ (X : MixedFactorization space fun z => z.1 * z.2.1)
      (e : X.carrier ≃ₗ[ℂ] ℂ × ℂ), (∀ w, e (X.sign w) = evenOdd (e w)) ∧ ∀ T z w,
        e (X.diff T z w) = Forms.single ∅ (swapField (fun z => z.1) fun z => z.2.1) T z (e w) := by
    obtain ⟨X, e, -, hs, hd⟩ := koszul_is_object
    exact ⟨(FurtherNotions.EquivariantSplit.unsplit space _ true).obj X, e, hs, hd⟩
  have hdiff : ∀ z (u : ℂ × ℂ),
      X.diff ∅ z (e.symm u) = e.symm (z.2.1 * u.2, z.1 * u.1) := fun z u =>
    e.injective <| by rw [hd, e.apply_symm_apply, e.apply_symm_apply, Forms.single_apply_self]; rfl
  have hsign : ∀ u : ℂ × ℂ, X.sign (e.symm u) = e.symm (u.1, -u.2) := fun u =>
    e.injective <| by rw [hs, e.apply_symm_apply, e.apply_symm_apply]; rfl
  have hodd : ∀ c : ℂ, e.symm ((0 : ℂ), c) = c • e.symm oddUnit := fun c => by
    rw [← e.symm.map_smul]; simp
  have heven : ∀ c : ℂ, e.symm (c, (0 : ℂ)) = c • e.symm evenUnit := fun c => by
    rw [← e.symm.map_smul]; simp
  refine ⟨X, e, fun z u => ?_, fun z => ⟨?_, ?_, ?_⟩⟩
  · rw [hd, Forms.single_apply_self]; rfl
  · rw [diff_empty_tmul, hdiff, hsign]
    simp [hodd z.1, evenUnit, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    rfl
  · rw [diff_empty_tmul, hdiff, hdiff, hsign]
    simp [hodd z.1, hodd (-1 : ℂ), heven z.2.1, TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, TensorProduct.neg_tmul, sub_eq_add_neg]
    rfl
  · refine (diff_diff (tensorObj X X) z _).trans ?_
    rw [Pi.add_apply, mul_assoc, two_mul]
    rfl

/-- Example. The product with a contractible factorization is contractible. -/
theorem tensor_contractible :
    (EquivariantHomotopyCategory.tensor space 0 0).map
        (X := ((Quotient.functor _).obj contractibleMixed, (Quotient.functor _).obj plainMixed))
        (Y := ((Quotient.functor _).obj contractibleMixed, (Quotient.functor _).obj plainMixed))
        ((Quotient.functor _).map (nullMap _ _), (Quotient.functor _).map (𝟙 plainMixed)) =
      (Quotient.functor _).map (𝟙 (tensorObj contractibleMixed plainMixed)) := by
  have h : (Quotient.functor _).map (𝟙 contractibleMixed) =
      (Quotient.functor _).map (nullMap contractibleMixed contractibleMixed) :=
    (FurtherNotions.EquivariantSplit.unsplitHomotopy space 0 true).congr_map homotopyCategory_eq_iff.1
  rw [← h, map_tensor, tensorHom_id]

/-- A product with a zero map is the zero map. -/
theorem tensorHom_zero_left {F F' : space.Point → ℂ} (X : MixedFactorization space F)
    (Y : MixedFactorization space F') :
    (tensorHom (nullMap X X) (𝟙 Y)).field = 0 := by
  refine tensorField_ext (X := X) (Y := Y) (tensorSign X Y) fun w y => ?_
  show space.act _ _ (tensorField X Y Y 0 0 _) _ = _
  rw [act_tensorField _ (𝟙 Y : Y ⟶ Y).homogeneous.parity, BorelSpace.zero_act, Forms.passing_zero]
  exact (Forms.zero_mul _ _ _).trans (BorelSpace.zero_act _).symm

/-- Example. The product of two factorizations of zero without differential is not contractible. -/
theorem tensor_plain_ne_zero :
    (Quotient.functor _).map (𝟙 (tensorObj plainMixed plainMixed)) ≠
      (EquivariantHomotopyCategory.tensor space 0 0).map
        (X := ((Quotient.functor _).obj plainMixed, (Quotient.functor _).obj plainMixed))
        (Y := ((Quotient.functor _).obj plainMixed, (Quotient.functor _).obj plainMixed))
        ((Quotient.functor _).map (nullMap _ _), (Quotient.functor _).map (𝟙 plainMixed)) := by
  rw [map_tensor]
  intro e
  let p : space.Point := ((0 : ℂ), (0 : ℂ), fun _ => (0 : ℂ))
  refine PullbackSanity.id_not_homotopic_zero_of_diff
    (X := tensorObj plainMixed plainMixed) (f := tensorHom (nullMap _ _) (𝟙 plainMixed))
    (tensorHom_zero_left _ _) p ?_
    (v := (evenUnit : plainMixed.carrier) ⊗ₜ[ℂ] (evenUnit : plainMixed.carrier)) ?_
    ((Quotient.functor_map_eq_iff _ _ _).1 e)
  · refine TensorProduct.ext' fun w v => ?_
    show (tensorObj plainMixed plainMixed).diff ∅ p (w ⊗ₜ[ℂ] v) = 0
    have h : ∀ u, plainMixed.diff ∅ p u = 0 := fun u => by
      rw [diff_constantMixed]; rfl
    rw [diff_empty_tmul, h, h, TensorProduct.zero_tmul, TensorProduct.tmul_zero]
    exact add_zero _
  · intro h
    let g : plainMixed.carrier →ₗ[ℂ] ℂ := LinearMap.fst ℂ ℂ ℂ
    let L := (TensorProduct.lid ℂ ℂ).toLinearMap ∘ₗ TensorProduct.map g g
    have h1 : L ((evenUnit : plainMixed.carrier) ⊗ₜ[ℂ] (evenUnit : plainMixed.carrier)) = 1 :=
      show (1 : ℂ) • (1 : ℂ) = 1 from mul_one _
    exact one_ne_zero (h1.symm.trans ((congrArg L h).trans L.map_zero))

/-- Example. With nonzero potentials the functor does not collapse either: on the square of the
factorization of `x y` the class of the identity is not that of zero ⊗ identity. -/
theorem tensor_koszul_ne_zero : ∃ X : MixedFactorization space fun z => z.1 * z.2.1,
    (Quotient.functor _).map (𝟙 (tensorObj X X)) ≠
      (EquivariantHomotopyCategory.tensor space _ _).map
        (X := ((Quotient.functor _).obj X, (Quotient.functor _).obj X))
        (Y := ((Quotient.functor _).obj X, (Quotient.functor _).obj X))
        ((Quotient.functor _).map (nullMap _ _), (Quotient.functor _).map (𝟙 X)) := by
  obtain ⟨X, e, hd, -⟩ := diff_koszul_square
  refine ⟨X, fun h => ?_⟩
  rw [map_tensor] at h
  let p : space.Point := ((0 : ℂ), (0 : ℂ), fun _ => (0 : ℂ))
  have h0 : ∀ u, X.diff ∅ p u = 0 := fun u => e.injective <| by
    rw [hd, map_zero]
    exact Prod.ext (zero_mul _) (zero_mul _)
  refine PullbackSanity.id_not_homotopic_zero_of_diff (X := tensorObj X X)
    (tensorHom_zero_left X X) p (TensorProduct.ext' fun w v => ?_)
    (v := e.symm evenUnit ⊗ₜ[ℂ] e.symm evenUnit) ?_ ((Quotient.functor_map_eq_iff _ _ _).1 h)
  · show (tensorObj X X).diff ∅ p (w ⊗ₜ[ℂ] v) = 0
    rw [diff_empty_tmul, h0, h0, TensorProduct.zero_tmul, TensorProduct.tmul_zero]
    exact add_zero _
  · intro h1
    let L := (TensorProduct.lid ℂ ℂ).toLinearMap ∘ₗ TensorProduct.map
      (LinearMap.fst ℂ ℂ ℂ ∘ₗ e.toLinearMap) (LinearMap.fst ℂ ℂ ℂ ∘ₗ e.toLinearMap)
    have h2 : L (e.symm evenUnit ⊗ₜ[ℂ] e.symm evenUnit) = 1 := by simp [L, evenUnit]
    exact one_ne_zero (h2.symm.trans ((congrArg L h1).trans L.map_zero))

/-- Where there is no differential and the root subgroup fixes the vectors, homotopic maps have
the same correction at the origin. -/
theorem field_root_of_homotopic {F : space.Point → ℂ} {X Y : MixedFactorization space F}
    (hX : X.diff = 0)
    (hY : Y.diff = 0) (hXr : ∀ a t (w : X.carrier), X.rep (rootSubgroup a t) w = w)
    (hYr : ∀ a t (w : Y.carrier), Y.rep (rootSubgroup a t) w = w) {f g : X ⟶ Y}
    (h : homotopic f g) (v : X.carrier) :
    let p : space.Point := ((0 : ℂ), (0 : ℂ), fun _ => (0 : ℂ))
    f.field {root} p v = g.field {root} p v := by
  intro p
  obtain ⟨k, hk, e⟩ := h
  let c : Finset (Root 2 1) → space.Point → X.carrier := Forms.single ∅ fun _ => v
  have h1 := congrFun (congrFun (e c (BorelSpace.const_mem_cochains v)) {root}) p
  have hc : X.total c = 0 :=
    PullbackSanity.totalOp_invariant X.rep X.sign hX hXr fun _ _ _ => rfl
  have hY0 : Y.total (space.act X.sign Y.sign k c) {root} p = 0 := by
    have hm := BorelSpace.act_mem_cochains (σ := X.sign) (σ' := Y.sign) hk.regular
      (BorelSpace.const_mem_cochains (S := space) v) ∅
    show space.ce Y.rep _ {root} p + space.act Y.sign Y.sign Y.diff _ {root} p = 0
    rw [hY, BorelSpace.zero_act, (ce_apply _ _ p).2, BorelSpace.lie]
    refine (add_zero _).trans ((curveDeriv_linearMap (LinearMap.proj p)
      (BorelSpace.curve_mem Y.rational root hm)).symm.trans ?_)
    refine (congrArg curveDeriv (funext fun t => ?_)).trans
      (curveDeriv_const (space.act X.sign Y.sign k c ∅ p))
    show Y.rep _ (space.act X.sign Y.sign k c ∅ ((rootSubgroup root t)⁻¹ • p)) = _
    rw [hYr]
    refine congrArg _ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · rw [smul_fst]; exact mul_zero _
    · rw [smul_snd]; exact mul_zero _
    · rw [smul_vec]; exact Matrix.mulVec_zero _
  rw [Pi.add_apply, Pi.add_apply, hY0, hc, BorelSpace.act_zero, act_root] at h1
  simpa [c, Forms.single_apply_self, Forms.single_apply_ne (Finset.singleton_ne_empty root),
    sub_eq_zero] using h1

/-- Example. The map of `Category.Sanity` that has only a correction, tensored with an identity,
keeps its correction with the same sign, whatever map represents the class. -/
theorem tensor_correction :
    ∃ (χ : H →* ℂˣ) (hχ : IsRegularChar χ) (hu : ∀ t, χ (rootSubgroup (G := Unit) root t) = 1)
      (φ : constantMixed χ hχ hu ⟶ plainMixed),
      (∀ z, (φ.field {root} z ((1 : ℂ), (0 : ℂ)) : ℂ × ℂ) = (0, 1) ∧ φ.field ∅ z = 0) ∧
      ∀ h : ((EquivariantHomotopyCategory.tensor space 0 0).obj
            ((Quotient.functor _).obj (constantMixed χ hχ hu),
              (Quotient.functor _).obj plainMixed)).as ⟶
          ((EquivariantHomotopyCategory.tensor space 0 0).obj
            ((Quotient.functor _).obj plainMixed, (Quotient.functor _).obj plainMixed)).as,
        (EquivariantHomotopyCategory.tensor space 0 0).map
            (X := ((Quotient.functor _).obj (constantMixed χ hχ hu),
              (Quotient.functor _).obj plainMixed))
            (Y := ((Quotient.functor _).obj plainMixed, (Quotient.functor _).obj plainMixed))
            ((Quotient.functor _).map φ, (Quotient.functor _).map (𝟙 plainMixed)) =
          (Quotient.functor _).map h →
        h.field {root} (((0 : ℂ), (0 : ℂ), fun _ => (0 : ℂ)) : space.Point)
            ((((1 : ℂ), (0 : ℂ)) : ℂ × ℂ) ⊗ₜ[ℂ] (((1 : ℂ), (0 : ℂ)) : ℂ × ℂ)) =
          (((0 : ℂ), (1 : ℂ)) : ℂ × ℂ) ⊗ₜ[ℂ] (((1 : ℂ), (0 : ℂ)) : ℂ × ℂ) := by
  obtain ⟨χ, hχ, hu, f, hf⟩ := correction_map_exists
  let φ : constantMixed χ hχ hu ⟶ plainMixed :=
    (FurtherNotions.EquivariantSplit.unsplit space _ true).map f
  have hφ : ∀ z, (φ.field {root} z ((1 : ℂ), (0 : ℂ)) : ℂ × ℂ) = (0, 1) ∧ φ.field ∅ z = 0 := hf
  refine ⟨χ, hχ, hu, φ, hφ, fun h hh => ?_⟩
  let p : space.Point := ((0 : ℂ), (0 : ℂ), fun _ => (0 : ℂ))
  let A := constantMixed χ hχ hu
  have hd : ∀ (ξ : H →* ℂˣ) (hξ : IsRegularChar ξ)
      (hv : ∀ t, ξ (rootSubgroup (G := Unit) root t) = 1),
      (tensorObj (constantMixed ξ hξ hv) plainMixed).diff = 0 := fun ξ hξ hv => by
    funext T z
    refine LinearMap.ext fun t => diff_strict _ _ ?_ ?_ z t <;>
    · rcases forms_cases T with rfl | rfl
      · exact diff_constantMixed _ _ _
      · exact diff_constantMixed_root _ _ _
  have hr : ∀ (ξ : H →* ℂˣ) (hξ : IsRegularChar ξ)
      (hv : ∀ t, ξ (rootSubgroup (G := Unit) root t) = 1) a t
      (w : (tensorObj (constantMixed ξ hξ hv) plainMixed).carrier),
      (tensorObj (constantMixed ξ hξ hv) plainMixed).rep (rootSubgroup a t) w = w := by
    intro ξ hξ hv a t
    refine LinearMap.congr_fun (g := LinearMap.id)
      (TensorProduct.ext' fun (u : ℂ × ℂ) (v : ℂ × ℂ) => ?_)
    show charRep ξ ξ (rootSubgroup a t) u ⊗ₜ[ℂ] charRep 1 1 (rootSubgroup a t) v = u ⊗ₜ[ℂ] v
    rw [root_eq a, charRep_apply, charRep_apply]
    simp [hv t]
  have key := field_root_of_homotopic (X := tensorObj A plainMixed) (hd χ hχ hu) (hd 1 _ _)
    (hr χ hχ hu) (hr 1 _ _) ((Quotient.functor_map_eq_iff _ _ _).1 ((map_tensor φ _).symm.trans hh))
    ((((1 : ℂ), (0 : ℂ)) : A.carrier) ⊗ₜ[ℂ] (((1 : ℂ), (0 : ℂ)) : plainMixed.carrier))
  refine key.symm.trans ((tensorHom_root_tmul φ (𝟙 plainMixed) root p _ _).trans ?_)
  rw [(hφ p).2, id_field, BorelSpace.idField, Forms.single_apply_self,
    Forms.single_apply_ne (Finset.singleton_ne_empty root)]
  erw [(hφ p).1, TensorProduct.tmul_zero]
  exact add_zero _

/-- Example. There is a correction that, in the right factor, passes an odd element of the left
factor with the sign `-1`, whatever map represents the class of the product with an identity. -/
theorem tensor_correction_right :
    ∃ (n ℓ : ℕ) (S : BorelSpace Unit (⊤ : Subalgebra ℂ (Unit → ℂ)) n ℓ) (a : Root n ℓ)
      (z : S.Point) (X Y Y' : MixedFactorization S 0) (g : Y ⟶ Y') (w : X.carrier)
      (v : Y.carrier),
      X.sign w = -w ∧ g.field ∅ z = 0 ∧ w ⊗ₜ[ℂ] g.field {a} z v ≠ 0 ∧
      ∀ h : ((EquivariantHomotopyCategory.tensor S 0 0).obj
            ((Quotient.functor _).obj X, (Quotient.functor _).obj Y)).as ⟶
          ((EquivariantHomotopyCategory.tensor S 0 0).obj
            ((Quotient.functor _).obj X, (Quotient.functor _).obj Y')).as,
        (EquivariantHomotopyCategory.tensor S 0 0).map
            (X := ((Quotient.functor _).obj X, (Quotient.functor _).obj Y))
            (Y := ((Quotient.functor _).obj X, (Quotient.functor _).obj Y'))
            ((Quotient.functor _).map (𝟙 X), (Quotient.functor _).map g) =
          (Quotient.functor _).map h →
        h.field {a} z (w ⊗ₜ[ℂ] v) = -(w ⊗ₜ[ℂ] g.field {a} z v) := by
  obtain ⟨χ, hχ, hu, f, hf⟩ := correction_map_exists
  let φ : constantMixed χ hχ hu ⟶ plainMixed :=
    (FurtherNotions.EquivariantSplit.unsplit space _ true).map f
  have hφ : ∀ z, (φ.field {root} z ((1 : ℂ), (0 : ℂ)) : ℂ × ℂ) = (0, 1) ∧ φ.field ∅ z = 0 := hf
  let p : space.Point := ((0 : ℂ), (0 : ℂ), fun _ => (0 : ℂ))
  let A := constantMixed χ hχ hu
  let w : plainMixed.carrier := (((0 : ℂ), (1 : ℂ)) : ℂ × ℂ)
  let v : A.carrier := (((1 : ℂ), (0 : ℂ)) : ℂ × ℂ)
  refine ⟨2, 1, space, root, p, plainMixed, A, plainMixed, φ, w, v,
    Prod.ext (neg_zero : -(0 : ℂ) = 0).symm (rfl : -(1 : ℂ) = -1), (hφ p).2, fun h0 => ?_,
    fun h hh => ?_⟩
  · have h1 := congrArg ((TensorProduct.lid ℂ ℂ).toLinearMap ∘ₗ
      TensorProduct.map (LinearMap.snd ℂ ℂ ℂ) (LinearMap.snd ℂ ℂ ℂ)) h0
    erw [(hφ p).1, map_zero] at h1
    exact one_ne_zero ((mul_one (1 : ℂ)).symm.trans h1)
  have hd : ∀ (ξ : H →* ℂˣ) (hξ : IsRegularChar ξ)
      (hv : ∀ t, ξ (rootSubgroup (G := Unit) root t) = 1),
      (tensorObj plainMixed (constantMixed ξ hξ hv)).diff = 0 := fun ξ hξ hv => by
    funext T z
    refine LinearMap.ext fun t => diff_strict _ _ ?_ ?_ z t <;>
    · rcases forms_cases T with rfl | rfl
      · exact diff_constantMixed _ _ _
      · exact diff_constantMixed_root _ _ _
  have hr : ∀ (ξ : H →* ℂˣ) (hξ : IsRegularChar ξ)
      (hv : ∀ t, ξ (rootSubgroup (G := Unit) root t) = 1) a t
      (w : (tensorObj plainMixed (constantMixed ξ hξ hv)).carrier),
      (tensorObj plainMixed (constantMixed ξ hξ hv)).rep (rootSubgroup a t) w = w := by
    intro ξ hξ hv a t
    refine LinearMap.congr_fun (g := LinearMap.id)
      (TensorProduct.ext' fun (u : ℂ × ℂ) (v : ℂ × ℂ) => ?_)
    show charRep 1 1 (rootSubgroup a t) u ⊗ₜ[ℂ] charRep ξ ξ (rootSubgroup a t) v = u ⊗ₜ[ℂ] v
    rw [root_eq a, charRep_apply, charRep_apply]
    simp [hv t]
  have key := field_root_of_homotopic (X := tensorObj plainMixed A) (hd χ hχ hu) (hd 1 _ _)
    (hr χ hχ hu) (hr 1 _ _)
    ((Quotient.functor_map_eq_iff _ _ _).1 ((map_tensor (𝟙 plainMixed) φ).symm.trans hh))
    ((((0 : ℂ), (1 : ℂ)) : plainMixed.carrier) ⊗ₜ[ℂ] (((1 : ℂ), (0 : ℂ)) : A.carrier))
  refine key.symm.trans ((tensorHom_root_tmul (𝟙 plainMixed) φ root p _ _).trans ?_)
  rw [(hφ p).2, id_field, BorelSpace.idField, Forms.single_apply_self,
    Forms.single_apply_ne (Finset.singleton_ne_empty root)]
  erw [TensorProduct.zero_tmul]
  refine (zero_add _).trans ?_
  refine (congrArg (fun u : plainMixed.carrier => u ⊗ₜ[ℂ] φ.field {root} p v)
    (show (plainMixed.sign w : plainMixed.carrier) = -w from
      Prod.ext (neg_zero : -(0 : ℂ) = 0).symm (rfl : -(1 : ℂ) = -1))).trans ?_
  exact TensorProduct.neg_tmul _ _

/-! ### On the spaces of Oblomkov and Rozansky -/

section Projections

open OblomkovRozansky PullbackSanity

/-- Example. Factorizations of the potential of `𝒳_2`, pulled back along `π₁₂` and `π₂₃` and
tensored on the homotopy categories, give one whose differential squares to the potential pulled
back along `π₁₃`; it is `3` at a point. -/
theorem tensor_projections (X Y : MixedFactorization (configurationSpace 2 2) (potential 2))
    (z : (configurationSpace 2 3).Point)
    (t : ((proj12 2).pullbackObj X).carrier ⊗[ℂ] ((proj23 2).pullbackObj Y).carrier) :
    (((EquivariantHomotopyCategory.tensor (configurationSpace 2 3) _ _).obj
        ((Quotient.functor _).obj ((proj12 2).pullbackObj X),
          (Quotient.functor _).obj ((proj23 2).pullbackObj Y))).as.diff ∅ z
      ((tensorObj ((proj12 2).pullbackObj X) ((proj23 2).pullbackObj Y)).diff ∅ z t) =
        potential 2 ((proj13 2).toMorphism.toFun z) • t) ∧
      potential 2 ((proj13 2).toMorphism.toFun threeCopies) = 3 := by
  refine ⟨?_, potential_projections.2.2⟩
  refine (diff_diff (tensorObj ((proj12 2).pullbackObj X) ((proj23 2).pullbackObj Y)) z t).trans ?_
  rw [← potential_proj_add 2 z]
  rfl

/-- Example. The two pulled back units exist and their product has finite rank; its differential
contracts a generator of either factor with the entry below the diagonal of `g₁⁻¹ g₂` or of
`g₂⁻¹ g₃`, the latter with the sign of the parity of the left generator. -/
theorem diff_units (n : ℕ) :
    ∃ (X : MixedFactorization (configurationSpace n 2) (potential n))
      (e : Module.Basis (Finset (Root n 2)) ℂ X.carrier),
      Module.finrank ℂ (tensorObj ((proj12 n).pullbackObj X) ((proj23 n).pullbackObj X)).carrier =
        (2 ^ Fintype.card (Root n 2)) ^ 2 ∧
      ∀ (a : Root n 2), a.copy = 1 → ∀ z : (configurationSpace n 3).Point,
        let D := (tensorObj ((proj12 n).pullbackObj X) ((proj23 n).pullbackObj X)).diff ∅ z
        (e.tensorProduct e).repr (D (e {a} ⊗ₜ[ℂ] e ∅)) (∅, ∅) =
            ((z.g 0)⁻¹ * z.g 1).val a.col a.row ∧
          (e.tensorProduct e).repr (D (e ∅ ⊗ₜ[ℂ] e {a})) (∅, ∅) =
            (-1 : ℂ) ^ lowerCount n * ((z.g 1)⁻¹ * z.g 2).val a.col a.row ∧
          (e.tensorProduct e).repr (D (e {a} ⊗ₜ[ℂ] e {a})) ({a}, ∅) =
            -((-1 : ℂ) ^ lowerCount n) * ((z.g 1)⁻¹ * z.g 2).val a.col a.row := by
  obtain ⟨X, hX⟩ := exists_isUnitFactorization n
  obtain ⟨e, -, hs, hd, -⟩ := id hX
  refine ⟨X, e, ?_, fun a ha z => ?_⟩
  · show Module.finrank ℂ (X.carrier ⊗[ℂ] X.carrier) = _
    rw [Module.finrank_eq_card_basis (e.tensorProduct e)]
    simp [pow_two]
  have key : ∀ y : (configurationSpace n 2).Point,
      e.repr (X.diff ∅ y (e {a})) ∅ = transition y a.col a.row := fun y => by
    rw [hd y {a} ∅ (by simp)]
    simp [koszulCoeff, Forms.shuffle, unitRow, ha]
  let u₁ : X.carrier →ₗ[ℂ] X.carrier := ((proj12 n).pullbackObj X).diff ∅ z
  let u₂ : X.carrier →ₗ[ℂ] X.carrier := ((proj23 n).pullbackObj X).diff ∅ z
  have h₁ : e.repr (u₁ (e {a})) ∅ = ((z.g 0)⁻¹ * z.g 1).val a.col a.row :=
    (congrArg (fun w => e.repr w ∅) (PullbackSanity.diff_empty (proj12 n) X z (e {a}))).trans
      (key _)
  have h₂ : e.repr (u₂ (e {a})) ∅ = ((z.g 1)⁻¹ * z.g 2).val a.col a.row :=
    (congrArg (fun w => e.repr w ∅) (PullbackSanity.diff_empty (proj23 n) X z (e {a}))).trans
      (key _)
  have hD : ∀ A B, (tensorObj ((proj12 n).pullbackObj X) ((proj23 n).pullbackObj X)).diff ∅ z
      (e A ⊗ₜ[ℂ] e B) = u₁ (e A) ⊗ₜ[ℂ] e B + X.sign (e A) ⊗ₜ[ℂ] u₂ (e B) := fun A B =>
    diff_empty_tmul _ _ z _ _
  intro D
  refine ⟨?_, ?_, ?_⟩ <;> simp only [D, hD, hs] <;>
    simp [h₁, h₂, pow_succ, mul_comm]

/-- Where the differential vanishes, homotopic maps agree without forms. -/
theorem field_empty_eq_of_homotopic {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
    {S : BorelSpace G R₀ n ℓ} {F : S.Point → ℂ} {X Y : MixedFactorization S F}
    {f g : X ⟶ Y} (h : homotopic f g) (z : S.Point) (hX : X.diff ∅ z = 0) (hY : Y.diff ∅ z = 0)
    (v : X.carrier) : f.field ∅ z v = g.field ∅ z v := by
  obtain ⟨u, -, e⟩ := h
  have h1 := congrFun (congrFun (e _ (BorelSpace.const_mem_cochains v)) ∅) z
  simp only [Pi.add_apply, EquivariantFactorization.total, BorelSpace.totalOp,
    PullbackSanity.ce_empty, act_empty_apply, hX, hY, LinearMap.zero_apply, map_zero, add_zero,
    Forms.single_apply_self, Pi.sub_apply, LinearMap.sub_apply, sub_eq_zero] at h1
  exact h1

theorem diff_lines {n : ℕ} (i j : Fin 2) (z : (configurationSpace n 2).Point) :
    (tensorObj (detLine (n := n) i) (detLine j)).diff ∅ z = 0 :=
  LinearMap.ext fun t =>
    diff_strict _ _ (congrFun (diff_detLine i) _) (congrFun (diff_detLine j) _) z t

/-- Example. Multiplication by `det (g₁⁻¹ g₂)` tensored with itself is, in any representative,
multiplication by its square, and tensored with an identity by the determinant itself. -/
theorem tensor_detHom {n : ℕ}
    (f : tensorObj (detLine (n := n) 1) (detLine 1) ⟶ tensorObj (detLine 0) (detLine 0))
    (g : tensorObj (detLine (n := n) 1) (detLine 1) ⟶ tensorObj (detLine 1) (detLine 0))
    (hf : (EquivariantHomotopyCategory.tensor (configurationSpace n 2) 0 0).map
        (X := ((Quotient.functor _).obj (detLine 1), (Quotient.functor _).obj (detLine 1)))
        (Y := ((Quotient.functor _).obj (detLine 0), (Quotient.functor _).obj (detLine 0)))
        ((Quotient.functor _).map detHom, (Quotient.functor _).map detHom) =
      (Quotient.functor _).map f)
    (hg : (EquivariantHomotopyCategory.tensor (configurationSpace n 2) 0 0).map
        (X := ((Quotient.functor _).obj (detLine 1), (Quotient.functor _).obj (detLine 1)))
        (Y := ((Quotient.functor _).obj (detLine 1), (Quotient.functor _).obj (detLine 0)))
        ((Quotient.functor _).map (𝟙 _), (Quotient.functor _).map detHom) =
      (Quotient.functor _).map g)
    (z : (configurationSpace n 2).Point) :
    TensorProduct.lid ℂ ℂ (f.field ∅ z ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))) = (transition z).det ^ 2 ∧
      TensorProduct.lid ℂ ℂ (g.field ∅ z ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))) = (transition z).det := by
  rw [map_tensor] at hf hg
  constructor
  · refine (congrArg (TensorProduct.lid ℂ ℂ)
      ((field_empty_eq_of_homotopic ((Quotient.functor_map_eq_iff _ _ _).1 hf) z (diff_lines _ _ z)
        (diff_lines _ _ z) _).symm.trans
        (tensorHom_empty_tmul detHom detHom z (1 : ℂ) (1 : ℂ)))).trans ?_
    rw [detHom_field, pow_two]
    show TensorProduct.lid ℂ ℂ
      (((transition z).det * (1 : ℂ)) ⊗ₜ[ℂ] ((transition z).det * (1 : ℂ))) = _
    simp
  · refine (congrArg (TensorProduct.lid ℂ ℂ)
      ((field_empty_eq_of_homotopic ((Quotient.functor_map_eq_iff _ _ _).1 hg) z (diff_lines _ _ z)
        (diff_lines _ _ z) _).symm.trans
        (tensorHom_empty_tmul (𝟙 _) detHom z (1 : ℂ) (1 : ℂ)))).trans ?_
    rw [detHom_field, id_field, BorelSpace.idField, Forms.single_apply_self]
    show TensorProduct.lid ℂ ℂ ((1 : ℂ) ⊗ₜ[ℂ] ((transition z).det * (1 : ℂ))) = _
    simp

end Projections

/-! ### Koszul rows, row transformations and elimination -/

section Rows

open OblomkovRozansky.PairFactorization

variable {S : BorelSpace G R₀ n ℓ} {a₁ b₁ a₂ b₂ a₁' b₂' c : S.Point → ℂ}
  (ha₁ : a₁ ∈ S.ring) (hb₁ : b₁ ∈ S.ring) (ha₂ : a₂ ∈ S.ring) (hb₂ : b₂ ∈ S.ring)
  (ha₁' : a₁' ∈ S.ring) (hb₂' : b₂' ∈ S.ring) (χ₁ χ₂ : EquivGroup G n ℓ →* ℂˣ)
  (hχ₁ : (fun h => (χ₁ h : ℂ)) ∈ equivGroupRing R₀ n ℓ)
  (hχ₂ : (fun h => (χ₂ h : ℂ)) ∈ equivGroupRing R₀ n ℓ)
  (hr₁ : ∀ (r : Root n ℓ) t, χ₁ (rootSubgroup r t) = 1)
  (hr₂ : ∀ (r : Root n ℓ) t, χ₂ (rootSubgroup r t) = 1)
  (hwa₁ : ∀ (h : EquivGroup G n ℓ) z, (χ₁ h : ℂ) * a₁ (h • z) = (h.2.2.2 : ℂ) * a₁ z)
  (hwb₁ : ∀ (h : EquivGroup G n ℓ) z, b₁ (h • z) = (h.2.2.2 : ℂ) * (χ₁ h : ℂ) * b₁ z)
  (hwa₂ : ∀ (h : EquivGroup G n ℓ) z, (χ₂ h : ℂ) * a₂ (h • z) = (h.2.2.2 : ℂ) * a₂ z)
  (hwb₂ : ∀ (h : EquivGroup G n ℓ) z, b₂ (h • z) = (h.2.2.2 : ℂ) * (χ₂ h : ℂ) * b₂ z)
  (hwa₁' : ∀ (h : EquivGroup G n ℓ) z, (χ₁ h : ℂ) * a₁' (h • z) = (h.2.2.2 : ℂ) * a₁' z)
  (hwb₂' : ∀ (h : EquivGroup G n ℓ) z, b₂' (h • z) = (h.2.2.2 : ℂ) * (χ₂ h : ℂ) * b₂' z)

/-- The subsets of two rows, indexed by the parities of the two generators. -/
def rowIndex : Fin 2 × Fin 2 ≃ Finset (Fin 2) where
  toFun p := Finset.univ.filter fun k => ![p.1, p.2] k = 1
  invFun A := (if 0 ∈ A then 1 else 0, if 1 ∈ A then 1 else 0)
  left_inv := by decide
  right_inv := by decide

/-- Property. The product of two factorizations of one row each, by characters of the diagonals, is
the factorization of the Koszul matrix with both rows, signs included. -/
theorem tensor_koszul_rows
    (hd₁ : ∀ h, χ₁ (strongIncl G n ℓ (strongProj G n ℓ h)) = χ₁ h)
    (hd₂ : ∀ h, χ₂ (strongIncl G n ℓ (strongProj G n ℓ h)) = χ₂ h) :
    OblomkovRozansky.IsKoszulMatrixFactorization ![a₁, a₂] ![b₁, b₂]
      (fun k s => (![χ₁, χ₂] k) (strongIncl G n ℓ s)) (fun _ => 1) 0
      (tensorObj (pairObj S ha₁ hb₁ χ₁ hχ₁ hr₁ hwa₁ hwb₁)
        (pairObj S ha₂ hb₂ χ₂ hχ₂ hr₂ hwa₂ hwb₂)) := by
  let e : Module.Basis (Finset (Fin 2)) ℂ ((ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ)) := pairBasis.reindex rowIndex
  have he : ∀ p : Fin 2 × Fin 2, e (rowIndex p) =
      Module.Basis.finTwoProd ℂ p.1 ⊗ₜ[ℂ] Module.Basis.finTwoProd ℂ p.2 := fun p => by
    simp only [e, pairBasis, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
      Module.Basis.tensorProduct_apply']
  have e₀ : e ∅ = (1, 0) ⊗ₜ[ℂ] (1, 0) := by
    rw [show (∅ : Finset (Fin 2)) = rowIndex (0, 0) by decide, he]; simp
  have e₁ : e {0} = (0, 1) ⊗ₜ[ℂ] (1, 0) := by
    rw [show ({0} : Finset (Fin 2)) = rowIndex (1, 0) by decide, he]; simp
  have e₂ : e {1} = (1, 0) ⊗ₜ[ℂ] (0, 1) := by
    rw [show ({1} : Finset (Fin 2)) = rowIndex (0, 1) by decide, he]; simp
  have e₃ : e {0, 1} = (0, 1) ⊗ₜ[ℂ] (0, 1) := by
    rw [show ({0, 1} : Finset (Fin 2)) = rowIndex (1, 1) by decide, he]; simp
  have hA : ∀ A : Finset (Fin 2), A = ∅ ∨ A = {0} ∨ A = {1} ∨ A = {0, 1} := by decide
  have hs : rowIndex.symm ∅ = (0, 0) ∧ rowIndex.symm {0} = (1, 0) ∧
      rowIndex.symm {1} = (0, 1) ∧ rowIndex.symm {0, 1} = (1, 1) := by decide
  have hrep : ∀ h A, (pairRep χ₁).tprod (pairRep χ₂) h (e A) = (((1 : ℂˣ) * ∏ k ∈ A,
      (![χ₁, χ₂] k) (strongIncl G n ℓ (strongProj G n ℓ h)) : ℂˣ) : ℂ) • e A :=
    fun h A => by
    refine pairBasis.ext_elem fun p => ?_
    obtain ⟨i, j⟩ := p
    rcases hA A with rfl | rfl | rfl | rfl <;> fin_cases i <;> fin_cases j <;>
      simp [e₀, e₁, e₂, e₃, pairBasis, Representation.tprod_apply, pairRep_apply, hd₁, hd₂,
        Module.Basis.tensorProduct_repr_tmul_apply, mul_comm]
  have hsign : ∀ A, TensorProduct.map pairSign pairSign (e A) =
      (-1 : ℂ) ^ (0 + A.card) • e A := fun A => by
    refine pairBasis.ext_elem fun p => ?_
    obtain ⟨i, j⟩ := p
    rcases hA A with rfl | rfl | rfl | rfl <;> fin_cases i <;> fin_cases j <;>
      simp [e₀, e₁, e₂, e₃, pairBasis, pairSign, Module.Basis.tensorProduct_repr_tmul_apply]
  have hsh : Forms.shuffle ({0} : Finset (Fin 2)) {1} = 1 ∧
      Forms.shuffle ({1} : Finset (Fin 2)) {0} = -1 := by
    simp [Forms.shuffle, Finset.filter_singleton]
  have her : ({0, 1} : Finset (Fin 2)).erase 0 = {1} ∧
      ({0, 1} : Finset (Fin 2)).erase 1 = {0} := by decide
  have hne : ({0, 1} : Finset (Fin 2)) ≠ {0} ∧ ({0, 1} : Finset (Fin 2)) ≠ {1} := by decide
  have hdiff : ∀ z A A', e.repr (((pairMap (a₁ z) (b₁ z)).rTensor (ℂ × ℂ) +
      TensorProduct.map pairSign (pairMap (a₂ z) (b₂ z))) (e A)) A' =
        OblomkovRozansky.koszulCoeff ![a₁, a₂] z A A' +
          OblomkovRozansky.koszulCoeff ![b₁, b₂] z A' A := fun z A A' => by
    rcases hA A with rfl | rfl | rfl | rfl <;> rcases hA A' with rfl | rfl | rfl | rfl <;>
      simp [e₀, e₁, e₂, e₃] <;>
      simp [e, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, pairBasis, pairSign, pairMap_apply,
        Module.Basis.tensorProduct_repr_tmul_apply, OblomkovRozansky.koszulCoeff,
        hsh.1, hsh.2, her.1, her.2, hne.1, hne.2]
  refine ⟨fun z => by simp [Fin.sum_univ_two], e, hrep, hsign, fun z A A' => ?_,
    fun _ _ _ _ => 0, fun r z A A' _ => ?_, fun T hT z A A' _ => ?_⟩
  · rw [rows_diff, Forms.single_apply_self]
    exact hdiff z A A'
  · rw [rows_diff, Forms.single_apply_ne (Finset.singleton_ne_empty r)]
    show e.repr (0 : (ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ)) A' = _
    simp [OblomkovRozansky.FurtherTheory.derivationCoeff]
  · rw [rows_diff, Forms.single_apply_ne (by rintro rfl; simp at hT)]
    show e.repr (0 : (ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ)) A' = 0
    simp

variable (hcmem : c ∈ S.ring)
  (hwc : ∀ (h : EquivGroup G n ℓ) z, (χ₁ h : ℂ) * c (h • z) = (χ₂ h : ℂ) * c z)

include hcmem hwc in
/-- Property. A row transformation gives the same product: the rows `(a₁ + c a₂, b₁)`,
`(a₂, b₂ - c b₁)` and the rows `(a₁, b₁)`, `(a₂, b₂)`. -/
theorem tensor_row_transformation (hc₁ : ∀ z, a₁' z = a₁ z + c z * a₂ z)
    (hc₂ : ∀ z, b₂' z = b₂ z - c z * b₁ z) :
    Nonempty ((EquivariantHomotopyCategory.tensor S _ _).obj
        ((Quotient.functor _).obj (pairObj S ha₁' hb₁ χ₁ hχ₁ hr₁ hwa₁' hwb₁),
          (Quotient.functor _).obj (pairObj S ha₂ hb₂' χ₂ hχ₂ hr₂ hwa₂ hwb₂')) ≅
      (EquivariantHomotopyCategory.ofPotentialEq fun z => by simp [hc₁, hc₂]; ring).obj
        ((EquivariantHomotopyCategory.tensor S _ _).obj
          ((Quotient.functor _).obj (pairObj S ha₁ hb₁ χ₁ hχ₁ hr₁ hwa₁ hwb₁),
            (Quotient.functor _).obj (pairObj S ha₂ hb₂ χ₂ hχ₂ hr₂ hwa₂ hwb₂)))) :=
  ⟨(Quotient.functor _).mapIso (rowIso ha₁ hb₁ ha₂ hb₂ ha₁' hb₂' χ₁ χ₂ hχ₁ hχ₂ hr₁ hr₂ hwa₁ hwb₁
    hwa₂ hwb₂ hwa₁' hwb₂' hcmem hwc hc₁ hc₂)⟩

include hcmem hwc in
/-- Property. An entry that is a multiple of the entry of the other row is eliminated. -/
theorem tensor_elimination (hdiv : ∀ z, a₁ z + c z * a₂ z = 0) :
    ∃ (h₀ : ∀ (h : EquivGroup G n ℓ) z,
        (χ₁ h : ℂ) * (0 : S.Point → ℂ) (h • z) = (h.2.2.2 : ℂ) * (0 : S.Point → ℂ) z)
      (hm : (fun z => b₂ z - c z * b₁ z) ∈ S.ring)
      (hw : ∀ (h : EquivGroup G n ℓ) z, b₂ (h • z) - c (h • z) * b₁ (h • z) =
        (h.2.2.2 : ℂ) * (χ₂ h : ℂ) * (b₂ z - c z * b₁ z))
      (he : ∀ z, ((fun z => a₁ z * b₁ z) + fun z => a₂ z * b₂ z) z =
        ((fun z => (0 : S.Point → ℂ) z * b₁ z) + fun z => a₂ z * (b₂ z - c z * b₁ z)) z),
      Nonempty ((EquivariantHomotopyCategory.tensor S _ _).obj
          ((Quotient.functor _).obj (pairObj S S.ring.zero_mem hb₁ χ₁ hχ₁ hr₁ h₀ hwb₁),
            (Quotient.functor _).obj (pairObj S ha₂ hm χ₂ hχ₂ hr₂ hwa₂ hw)) ≅
        (EquivariantHomotopyCategory.ofPotentialEq he).obj
          ((EquivariantHomotopyCategory.tensor S _ _).obj
            ((Quotient.functor _).obj (pairObj S ha₁ hb₁ χ₁ hχ₁ hr₁ hwa₁ hwb₁),
              (Quotient.functor _).obj (pairObj S ha₂ hb₂ χ₂ hχ₂ hr₂ hwa₂ hwb₂)))) := by
  refine ⟨fun h z => by simp, S.ring.sub_mem hb₂ (S.ring.mul_mem hcmem hb₁), fun h z => ?_,
    fun z => ?_, tensor_row_transformation ha₁ hb₁ ha₂ hb₂ _ _ χ₁ χ₂ hχ₁ hχ₂ hr₁ hr₂ hwa₁ hwb₁
      hwa₂ hwb₂ _ _ hcmem hwc (fun z => (hdiv z).symm) fun z => rfl⟩
  · rw [hwb₂, hwb₁]
    linear_combination (-(h.2.2.2 : ℂ) * b₁ z) * hwc h z
  · simp only [Pi.add_apply, Pi.zero_apply]
    linear_combination b₁ z * hdiv z

include ha₁' hwa₁' hcmem hwc in
/-- Property. If a row transformation makes an entry invertible, the product is contractible. -/
theorem tensor_invertible_row (hc₁ : ∀ z, a₁' z = a₁ z + c z * a₂ z) {a' : S.Point → ℂ}
    (ha' : a' ∈ S.ring) (hinv : ∀ z, a₁' z * a' z = 1) :
    homotopic (𝟙 (tensorObj (pairObj S ha₁ hb₁ χ₁ hχ₁ hr₁ hwa₁ hwb₁)
        (pairObj S ha₂ hb₂ χ₂ hχ₂ hr₂ hwa₂ hwb₂)))
      (nullHom _ _) := by
  have hm : (fun z => b₂ z - c z * b₁ z) ∈ S.ring :=
    S.ring.sub_mem hb₂ (S.ring.mul_mem hcmem hb₁)
  have hw : ∀ (h : EquivGroup G n ℓ) z, b₂ (h • z) - c (h • z) * b₁ (h • z) =
      (h.2.2.2 : ℂ) * (χ₂ h : ℂ) * (b₂ z - c z * b₁ z) := fun h z => by
    rw [hwb₂, hwb₁]
    linear_combination (-(h.2.2.2 : ℂ) * b₁ z) * hwc h z
  let i := rowIso ha₁ hb₁ ha₂ hb₂ ha₁' hm χ₁ χ₂ hχ₁ hχ₂ hr₁ hr₂ hwa₁ hwb₁ hwa₂ hwb₂ hwa₁' hw
    hcmem hwc hc₁ fun z => rfl
  have h := homotopic_comp_left i.inv (homotopic_comp_right i.hom (homotopic_id_tensorObj
    (homotopic_id_pairObj ha₁' hb₁ χ₁ hχ₁ hr₁ hwa₁' hwb₁ ha' hinv)
    (pairObj S ha₂ hm χ₂ hχ₂ hr₂ hwa₂ hw)))
  rw [Category.id_comp, i.inv_hom_id] at h
  have hz : i.inv ≫ nullHom _ _ ≫ i.hom = nullHom _ _ := Hom.ext <| by
    rw [comp_field, comp_field]
    show S.compField _ _ (S.compField _ _ i.hom.field 0) i.inv.field = 0
    simp [BorelSpace.compField]
  rw [hz] at h
  exact h

end Rows

section Square

open OblomkovRozansky.PairFactorization

/-- The weight of the row `(x, y)`. -/
abbrev rowChar : H →* ℂˣ := lamChar ^ 2 * muChar

theorem rowChar_root (a : Root 2 1) (t : ℂ) : rowChar (rootSubgroup (G := Unit) a t) = 1 := by
  simp [rowChar, lamChar, muChar, rootSubgroup]

theorem rowChar_fst (c : ℂ) (h : H) (z : space.Point) :
    (rowChar h : ℂ) * (fun z : space.Point => c * z.1) (h • z) =
      (h.2.2.2 : ℂ) * (fun z : space.Point => c * z.1) z := by
  simp only [rowChar, lamChar, muChar, smul_fst]
  simp
  field_simp

theorem rowChar_snd (c : ℂ) (h : H) (z : space.Point) :
    (fun z : space.Point => c * z.2.1) (h • z) =
      (h.2.2.2 : ℂ) * (rowChar h : ℂ) * (fun z : space.Point => c * z.2.1) z := by
  simp only [rowChar, lamChar, muChar, smul_snd]
  simp
  ring

/-- The row `(c x, d y)`. -/
abbrev scaledRow (c d : ℂ) :
    MixedFactorization space fun z => c * z.1 * (d * z.2.1) :=
  pairObj space (a := fun z => c * z.1) (b := fun z => d * z.2.1)
    (space.ring.mul_mem (space.ring.algebraMap_mem c) fst_mem)
    (space.ring.mul_mem (space.ring.algebraMap_mem d) snd_mem)
    rowChar isRegularChar_lam_mu rowChar_root (rowChar_fst c) (rowChar_snd d)

/-- Example. The square of the row `(x, y)` is, up to homotopy, the product of `(2 x, y)` and
`(x, 0)`, and also that of `(0, y)` and `(x, 2 y)`, where `x` is eliminated from the left factor. -/
theorem tensor_square_transformed :
    Nonempty ((EquivariantHomotopyCategory.tensor space _ _).obj
        ((Quotient.functor _).obj (scaledRow 2 1), (Quotient.functor _).obj (scaledRow 1 0)) ≅
      (EquivariantHomotopyCategory.ofPotentialEq fun z => by
          simp only [Pi.add_apply]; ring).obj
        ((EquivariantHomotopyCategory.tensor space _ _).obj
          ((Quotient.functor _).obj (scaledRow 1 1), (Quotient.functor _).obj (scaledRow 1 1)))) ∧
    Nonempty ((EquivariantHomotopyCategory.tensor space _ _).obj
        ((Quotient.functor _).obj (scaledRow 0 1), (Quotient.functor _).obj (scaledRow 1 2)) ≅
      (EquivariantHomotopyCategory.ofPotentialEq fun z => by
          simp only [Pi.add_apply]; ring).obj
        ((EquivariantHomotopyCategory.tensor space _ _).obj
          ((Quotient.functor _).obj (scaledRow 1 1), (Quotient.functor _).obj (scaledRow 1 1)))) :=
  ⟨tensor_row_transformation (c := fun _ => (1 : ℂ)) _ _ _ _ _ _ rowChar rowChar _ _ _ _ _ _ _ _
      _ _ space.ring.one_mem (fun _ _ => rfl) (fun z => by ring) (fun z => by ring),
    tensor_row_transformation (c := fun _ => (-1 : ℂ)) _ _ _ _ _ _ rowChar rowChar _ _ _ _ _ _ _ _
      _ _ (space.ring.neg_mem space.ring.one_mem) (fun _ _ => rfl) (fun z => by ring)
      (fun z => by ring)⟩

end Square

end MatrixFactorization.TensorSanity

end
