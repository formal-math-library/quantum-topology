/-
Two versions of the Hecke towers of an object of a linear monoidal category.
-/
import Canon.Lemmas.KazhdanWenzl.BraidElement
import Canon.Lemmas.KazhdanWenzl.HeckePlace
import Canon.Lemmas.KazhdanWenzl.HeckeTowerPieri
import Canon.Lemmas.KazhdanWenzl.WordComoduleTower
import Canon.Lemmas.Links5.Proofs.HeckeMatrixUnit
import Canon.Lemmas.Published5.HeckeTower
import Canon.Lemmas.Published5.RightPowers

/-!
# Two versions of Hecke towers

In `Published5.KazhdanWenzl.HeckeTower` the Hecke algebras act on the tensor powers of an object
`X`, each generator by one operator `op` of `X ⊗ X` on two neighbouring factors. The structure
`KazhdanWenzl.HeckeTower` asks less: the objects are isomorphic to the tensor powers, tensoring with
`X` on the right corresponds to the inclusions of the Hecke algebras, and `X` commutes with the
objects; nothing is said about the operator by which the last generator acts. The surjectivity and
the kernels are the same.

## Main results

* `Links5.Hecke.tower`: a Hecke tower in the first sense is one in the second.
* `Links5.Hecke.exists_heckeTower_iff`: the towers in the first sense are those in the second for
  which the last generator of each Hecke algebra acts by one operator on the last two factors.
* `Links5.Hecke.objIso`: the objects of a Young diagram agree.
-/

universe w v u

namespace Links5.Hecke

open CategoryTheory MonoidalCategory KazhdanWenzl HeckeAlgebraB HeckeAlgebraB.Seminormal BraidRep
  FrobeniusSchur

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {X : C}

/-- An automorphism in two neighbouring factors, with one more factor on the right. -/
theorem atPair_castSucc (op : X ⊗ X ≅ X ⊗ X) (m : ℕ) (i : Fin m) :
    (atPair op (m + 1) i.castSucc).hom =
      (tensorPowShift X (m + 1)).inv ≫ (atPair op m i).hom ▷ X ≫
        (tensorPowShift X (m + 1)).hom := by
  rw [← Published5.toTensorPow_ePlace_hom, ← Published5.toTensorPow_ePlace_hom,
    ← Published5.toTensorPow_whiskerRight, Fin.val_castSucc]
  exact congrArg toTensorPow (ePlace_succ op.hom (by have := i.isLt; omega))

section Tower

variable [MonoidalPreadditive C] [MonoidalLinear k C] {q : k} {hq : IsGeneric q} {n : ℕ}
  (H : Published5.KazhdanWenzl.HeckeTower hq n X)

/-- The inclusion of the Hecke algebra on `m` strands into the next one corresponds to one more
factor on the right. -/
theorem hom_incl (m : ℕ) (x : HeckeAlgebraB k (q - 1) q m) :
    H.hom (m + 1) (incl (q - 1) q (Nat.le_succ m) x) =
      (tensorPowShift X m).inv ≫ (H.hom m x : tensorPow X m ⟶ tensorPow X m) ▷ X ≫
        (tensorPowShift X m).hom := by
  have key : (H.hom (m + 1)).comp (incl (q - 1) q (Nat.le_succ m)) =
      ((endConjAlgEquiv k (tensorPowShift X m)).toAlgHom.comp
        (whiskerRightAlgHom k (tensorPow X m) X)).comp (H.hom m) := by
    refine algHom_ext (q - 1) q fun i => ?_
    cases m with
    | zero => exact i.elim0
    | succ m =>
      rw [AlgHom.comp_apply, incl_T]
      refine (H.hom_T (m + 1) i.castSucc).trans ((atPair_castSucc H.op m i).trans ?_)
      rw [← H.hom_T m i]
      exact (endConjAlgEquiv_apply k (tensorPowShift X (m + 1)) _).symm
  exact (DFunLike.congr_fun key x).trans (endConjAlgEquiv_apply k (tensorPowShift X m) _)

/-- Tensoring with an object on the left is a homomorphism of endomorphism algebras. -/
def whiskerLeftAlgHom (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (X Y : C) :
    End Y →ₐ[k] End (X ⊗ Y) where
  toFun f := X ◁ f
  map_one' := MonoidalCategory.whiskerLeft_id X Y
  map_mul' f g := MonoidalCategory.whiskerLeft_comp X g f
  map_zero' := MonoidalPreadditive.whiskerLeft_zero
  map_add' f g := MonoidalPreadditive.whiskerLeft_add (f : Y ⟶ Y) g
  commutes' r := by
    change X ◁ (r • 𝟙 Y) = r • 𝟙 (X ⊗ Y)
    rw [MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id]

/-- The shift of the Hecke algebra by one strand corresponds to one more factor on the left. -/
theorem hom_shiftOne (m : ℕ) (x : HeckeAlgebraB k (q - 1) q m) :
    H.hom (m + 1) (shiftOne (q - 1) q m x) =
      X ◁ (H.hom m x : tensorPow X m ⟶ tensorPow X m) := by
  have key : (H.hom (m + 1)).comp (shiftOne (q - 1) q m) =
      AlgHom.comp (whiskerLeftAlgHom k X (tensorPow X m)) (H.hom m) := by
    refine algHom_ext (q - 1) q fun i => ?_
    cases m with
    | zero => exact i.elim0
    | succ m =>
      rw [AlgHom.comp_apply, shiftOne_T]
      exact (H.hom_T (m + 1) (Fin.succ i)).trans (congrArg (X ◁ ·) (H.hom_T m i).symm)
  exact DFunLike.congr_fun key x

end Tower

section Compare

/-- A unit of an algebra that acts on an object acts by an isomorphism. -/
def isoOfUnit {A : Type*} [Ring A] [Algebra k A] {Y : C} (φ : A →ₐ[k] End Y) (c : Aˣ) : Y ≅ Y where
  hom := φ c
  inv := φ ↑c⁻¹
  hom_inv_id := by
    rw [← End.mul_def, ← map_mul, Units.inv_mul, map_one]
    rfl
  inv_hom_id := by
    rw [← End.mul_def, ← map_mul, Units.mul_inv, map_one]
    rfl

omit [Preadditive C] [Linear k C] [MonoidalCategory C] in
/-- An isomorphism followed by an automorphism that intertwines two endomorphisms. -/
theorem comp_eq_comp_of_conj {A B : C} {s : A ≅ B} {f : A ⟶ A} {u g : B ⟶ B}
    (h : (s.inv ≫ f ≫ s.hom) ≫ u = u ≫ g) : f ≫ s.hom ≫ u = (s.hom ≫ u) ≫ g := by
  rw [Category.assoc, ← h]
  simp

variable [MonoidalPreadditive C] [MonoidalLinear k C] {t : kˣ} {hq : IsGeneric (t : k)} {n : ℕ}
  (ht : ContentRep.Admissible t) (H : Published5.KazhdanWenzl.HeckeTower hq n X)

/-- **The Hecke tower with free objects** that a Hecke tower on the tensor powers is. The
isomorphisms that move `X` across the tensor powers come from the products of the generators. -/
noncomputable def tower : HeckeTower ht n X where
  obj := tensorPow X
  zeroIso := Iso.refl _
  succIso m := (tensorPowShift X m).symm
  swap m := tensorPowShift X m ≪≫ isoOfUnit (H.hom (m + 1))
    (isUnit_braidElt ((t : k) - 1) (t : k) t.isUnit m).unit⁻¹
  π := H.hom
  π_incl := hom_incl H
  π_swap m h := by
    obtain ⟨c, hc⟩ := isUnit_braidElt ((t : k) - 1) (t : k) t.isUnit m
    have h1 : (isUnit_braidElt ((t : k) - 1) (t : k) t.isUnit m).unit = c := Units.ext hc.symm
    have h2 : ↑c⁻¹ * incl ((t : k) - 1) (t : k) (Nat.le_succ m) h =
        shiftOne ((t : k) - 1) (t : k) m h * ↑c⁻¹ := by
      rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, hc, braidElt_mul_shiftOne, ← hc, mul_assoc,
        Units.mul_inv, mul_one]
    have h3 := congrArg (H.hom (m + 1)) h2
    rw [map_mul, map_mul, End.mul_def, End.mul_def, hom_incl, hom_shiftOne] at h3
    rw [h1]
    exact comp_eq_comp_of_conj h3
  π_surjective := H.surjective
  π_eq_zero_iff m x := (H.hom_eq_zero_iff m x).trans (forall_seminormalRep_eq_zero_iff ht hq n x)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The objects of a Hecke tower are the tensor powers. -/
def powIso {ht : ContentRep.Admissible t} (W : HeckeTower ht n X) : ∀ m, W.obj m ≅ tensorPow X m
  | 0 => W.zeroIso
  | m + 1 => W.succIso m ≪≫ whiskerRightIso (powIso W m) X ≪≫ tensorPowShift X m

/-- For a Hecke tower on the tensor powers the objects are the tensor powers themselves. -/
theorem powIso_tower : ∀ m, powIso (tower ht H) m = Iso.refl (tensorPow X m)
  | 0 => rfl
  | m + 1 => by
    ext
    change (tensorPowShift X m).inv ≫ (powIso (tower ht H) m).hom ▷ X ≫ (tensorPowShift X m).hom =
      𝟙 (tensorPow X (m + 1))
    rw [powIso_tower m]
    exact ((congrArg _ ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _))).trans
      (Iso.inv_hom_id _))

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The action of the Hecke algebras on the tensor powers, from a Hecke tower. -/
noncomputable def powHom {ht : ContentRep.Admissible t} (W : HeckeTower ht n X) (m : ℕ) :
    HeckeAlgebraB k ((t : k) - 1) (t : k) m →ₐ[k] End (tensorPow X m) :=
  (endConjAlgEquiv k (powIso W m)).toAlgHom.comp (W.π m)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
theorem powHom_apply {ht : ContentRep.Admissible t} (W : HeckeTower ht n X) (m : ℕ)
    (x : HeckeAlgebraB k ((t : k) - 1) (t : k) m) :
    powHom W m x = (powIso W m).inv ≫ W.π m x ≫ (powIso W m).hom :=
  endConjAlgEquiv_apply k (powIso W m) _

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Conjugation of an endomorphism tensored with an object on the right. -/
theorem conj_whiskerRight {P Y A B : C} (s : P ≅ Y ⊗ X) (a : Y ≅ A) (b : A ⊗ X ≅ B) (f : Y ⟶ Y) :
    (s ≪≫ whiskerRightIso a X ≪≫ b).inv ≫ (s.hom ≫ f ▷ X ≫ s.inv) ≫
        (s ≪≫ whiskerRightIso a X ≪≫ b).hom = b.inv ≫ (a.inv ≫ f ≫ a.hom) ▷ X ≫ b.hom := by
  simp

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The inclusion of the Hecke algebra on `m` strands into the next one corresponds to one more
factor on the right. -/
theorem powHom_incl {ht : ContentRep.Admissible t} (W : HeckeTower ht n X) (m : ℕ)
    (x : HeckeAlgebraB k ((t : k) - 1) (t : k) m) :
    powHom W (m + 1) (incl ((t : k) - 1) (t : k) (Nat.le_succ m) x) =
      (tensorPowShift X m).inv ≫ (powHom W m x : tensorPow X m ⟶ tensorPow X m) ▷ X ≫
        (tensorPowShift X m).hom := by
  rw [powHom_apply, powHom_apply, W.π_incl]
  exact conj_whiskerRight (W.succIso m) (powIso W m) (tensorPowShift X m) _

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- If the last generator of every Hecke algebra acts by one operator on the last two factors, then
every generator acts by this operator on two neighbouring factors. -/
theorem powHom_T {ht : ContentRep.Admissible t} (W : HeckeTower ht n X) {op : X ⊗ X ≅ X ⊗ X}
    (hop : ∀ m, powHom W (m + 2) (T ((t : k) - 1) (t : k) (n := m + 2) (Fin.last m)) =
      (atPair op (m + 1) (Fin.last m)).hom) :
    ∀ (m : ℕ) (i : Fin m), powHom W (m + 1) (T ((t : k) - 1) (t : k) (n := m + 1) i) =
      (atPair op m i).hom
  | 0, i => i.elim0
  | m + 1, i => by
    induction i using Fin.lastCases with
    | last => exact hop m
    | cast i =>
      have h := powHom_incl W (m + 1) (T ((t : k) - 1) (t : k) (n := m + 1) i)
      rw [incl_T, powHom_T W hop m i, ← atPair_castSucc] at h
      exact h

/-- **The two versions of a Hecke tower.** An object has a Hecke tower on its tensor powers with the
operator `op` if and only if it has a Hecke tower with free objects in which the last generator of
each Hecke algebra acts by `op` on the last two factors. -/
theorem exists_heckeTower_iff (op : X ⊗ X ≅ X ⊗ X) :
    (∃ H : Published5.KazhdanWenzl.HeckeTower hq n X, H.op = op) ↔ ∃ W : HeckeTower ht n X,
      ∀ m, powHom W (m + 2) (T ((t : k) - 1) (t : k) (n := m + 2) (Fin.last m)) =
        (atPair op (m + 1) (Fin.last m)).hom := by
  refine ⟨fun ⟨H, hH⟩ => ⟨tower ht H, fun m => ?_⟩, fun ⟨W, hW⟩ =>
    ⟨.ofHom op (powHom W) (powHom_T W hW) (fun m => ?_) fun m x => ?_,
      Published5.KazhdanWenzl.HeckeTower.op_ofHom _ _ _⟩⟩
  · rw [powHom_apply, powIso_tower, ← hH]
    exact (Category.id_comp _).trans ((Category.comp_id _).trans (H.hom_T (m + 1) (Fin.last m)))
  · exact (endConjAlgEquiv k (powIso W m)).surjective.comp (W.π_surjective m)
  · rw [forall_seminormalRep_eq_zero_iff ht hq n x, ← W.π_eq_zero_iff m x]
    exact map_eq_zero_iff _ (endConjAlgEquiv k (powIso W m)).injective

section Objects

variable [IsIdempotentComplete C]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **The object of a Young diagram does not depend on the tableau.** Every splitting of the
idempotent of a standard tableau of shape `l` is isomorphic to the object of `l`. -/
noncomputable def isoOfSplit {ht : ContentRep.Admissible t} (W : HeckeTower ht n X) {m : ℕ}
    (l : YDn n m) {U : YoungDiagram.Std m} (hU : U.shape = l.1) {Y : C} (s : Retract Y (W.obj m))
    (hs : s.r ≫ s.i = W.π m (ContentRep.matUnit ht U U)) : Y ≅ W.T l where
  hom := s.i ≫ W.mor U (YDn.tab l) ≫ W.p l
  inv := W.ι l ≫ W.mor (YDn.tab l) U ≫ s.r
  hom_inv_id := by
    have h : U.shape = (YDn.tab l).shape := hU.trans (YDn.shape_tab l).symm
    have h1 : W.mor U (YDn.tab l) ≫ W.mor (YDn.tab l) (YDn.tab l) ≫ W.mor (YDn.tab l) U =
        s.r ≫ s.i := by
      rw [W.mor_comp_mor_self rfl h.symm, W.mor_comp_mor_self h h.symm, hs]
      rfl
    simp only [Category.assoc]
    rw [W.p_ι_assoc, reassoc_of% h1, s.retract, Category.comp_id, s.retract]
  inv_hom_id := by
    have h : U.shape = (YDn.tab l).shape := hU.trans (YDn.shape_tab l).symm
    have h1 : W.mor (YDn.tab l) U ≫ W.mor U U ≫ W.mor U (YDn.tab l) =
        W.mor (YDn.tab l) (YDn.tab l) := by
      rw [W.mor_comp_mor_self rfl h, W.mor_comp_mor_self h.symm h]
    have h2 : s.r ≫ s.i = W.mor U U := hs
    simp only [Category.assoc]
    rw [reassoc_of% h2, reassoc_of% h1, W.ι_mor_assoc, W.ι_p]

/-- **The objects of the Young diagrams agree** in the two versions of a Hecke tower. -/
noncomputable def objIso {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) :
    H.obj μ ≅ (tower ht H).T (m := μ.card) ⟨μ, rfl, hμ⟩ :=
  isoOfSplit (tower ht H) ⟨μ, rfl, hμ⟩
    (Published5.Tableau.shape_cellSeq rfl μ.rowReadingTableau) (H.retract μ)
    ((H.retract_r_comp_i μ).trans
      (congrArg (H.hom μ.card) (Published5.matrixUnit_self_eq ht _ rfl _)))

end Objects

end Compare

end Links5.Hecke
