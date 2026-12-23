import Canon.Lemmas.ComplementaryLemmas.SymmetricCoherence.Reassociation
import Canon.Lemmas.RefinedNotions.ConstantModules.ListSigns
import Canon.Lemmas.RefinedNotions.ConstantModules.Pairs

/-!
# Tensor products of elements over a list

The tensor product of a family of complexes over a list contains the tensor products of their
elements.  Regrouping the factors along a map of finite pointed sets regroups the elements, with
the sign of Koszul.

## Main definitions and results

* `RefinedNotions.ConstantModules.pureTensor K x l`: the tensor product of elements.
* `RefinedNotions.ConstantModules.onElements_regroup`: the elements of a regrouped tensor product.
-/

universe u

open CategoryTheory MonoidalCategory DerivedGeometry ComplementaryLemmas.TensorComplexes
  ComplementaryLemmas.SymmetricCoherence

noncomputable section

namespace RefinedNotions.ConstantModules

attribute [local instance] complexSymmetric

variable {A : Type u} [CommRing A] {P : ObjectProperty (CochainComplex (ModuleCat.{u} A) ℤ)}
  [P.IsMonoidal] {ι : Type*}

/-- The tensor product of the members of a family of elements at the positions of a list. -/
def pureTensor (K : ι → P.FullSubcategory) (x : ∀ i, Elements (K i).obj) :
    ∀ l : List ι, Elements (listTensor K l).obj
  | [] => one A
  | i :: l => pair (K i).obj (listTensor K l).obj (x i) (pureTensor K x l)

variable {K K' : ι → P.FullSubcategory} {x y : ∀ i, Elements (K i).obj}

/-- Only the members at the positions of the list count. -/
theorem pureTensor_congr {l : List ι} (h : ∀ i ∈ l, x i = y i) :
    pureTensor K x l = pureTensor K y l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [pureTensor, pureTensor, h i List.mem_cons_self,
      ih fun j hj => h j (List.mem_cons_of_mem i hj)]

/-- The degree of a tensor product of elements is the sum of their degrees. -/
theorem exists_elem_pureTensor {d : ι → ℤ} (l : List ι)
    (hx : ∀ i ∈ l, ∃ y, elem (K i).obj (d i) y = x i) :
    ∃ y, elem (listTensor K l).obj (l.map d).sum y = pureTensor K x l := by
  induction l with
  | nil => exact ⟨_, rfl⟩
  | cons i l ih =>
    obtain ⟨a, ha⟩ := hx i List.mem_cons_self
    obtain ⟨b, hb⟩ := ih fun j hj => hx j (List.mem_cons_of_mem i hj)
    rw [pureTensor, ← ha, ← hb, pair_elem]
    exact ⟨_, rfl⟩

/-- Maps of the second of two complexes. -/
theorem onElements_whiskerLeft (K : CochainComplex (ModuleCat.{u} A) ℤ)
    {L L' : CochainComplex (ModuleCat.{u} A) ℤ} (g : L ⟶ L') (x : Elements K) (y : Elements L) :
    onElements (K ◁ g) (pair K L x y) = pair K L' x (onElements g y) := by
  rw [← id_tensorHom, onElements_pair, onElements_id]

/-- Maps of the first of two complexes. -/
theorem onElements_whiskerRight {K K' : CochainComplex (ModuleCat.{u} A) ℤ} (f : K ⟶ K')
    (L : CochainComplex (ModuleCat.{u} A) ℤ) (x : Elements K) (y : Elements L) :
    onElements (f ▷ L) (pair K L x y) = pair K' L (onElements f x) y := by
  rw [← tensorHom_id, onElements_pair, onElements_id]

/-- Maps of the members of a family act on tensor products of elements factor by factor. -/
theorem onElements_listTensorMap (φ : ∀ i, K i ⟶ K' i) (l : List ι) :
    onElements (listTensorMap φ l).hom (pureTensor K x l) =
      pureTensor K' (fun i => onElements (φ i).hom (x i)) l := by
  induction l with
  | nil => exact onElements_id _
  | cons i l ih =>
    exact (onElements_pair _ _ _ _).trans (congrArg _ ih)

/-- The tensor product of one element is that element. -/
theorem onElements_listTensorSingletonHom {l : List ι} {j : ι} (hl : l = [j]) :
    onElements (listTensorSingletonHom K hl).hom (pureTensor K x l) = x j := by
  subst hl
  rw [show listTensorSingletonHom K (rfl : [j] = [j]) = (ρ_ (K j)).hom from Category.id_comp _]
  exact onElements_rightUnitor _

/-- The tensor product over a concatenation of lists. -/
theorem onElements_appendIso (l m : List ι) :
    onElements (appendIso K l m).hom.hom
        (pair (listTensor K l).obj (listTensor K m).obj (pureTensor K x l) (pureTensor K x m)) =
      pureTensor K x (l ++ m) := by
  induction l with
  | nil => exact onElements_leftUnitor _
  | cons i l ih =>
    refine (onElements_comp (α_ (K i).obj (listTensor K l).obj (listTensor K m).obj).hom
      ((K i).obj ◁ (appendIso K l m).hom.hom) _).trans ?_
    refine (congrArg _ (onElements_associator (x i) (pureTensor K x l) (pureTensor K x m))).trans ?_
    exact (onElements_whiskerLeft _ _ _ _).trans (congrArg _ ih)

/-- A tensor product of tensor products of elements is one tensor product. -/
theorem onElements_listPres {κ : Type*} (F : κ → List ι) (M : List κ) :
    onElements (listPres (fun j => Iso.refl (listTensor K (F j))) M).hom.hom
        (pureTensor (fun j => listTensor K (F j)) (fun j => pureTensor K x (F j)) M) =
      pureTensor K x (M.flatMap F) := by
  induction M with
  | nil => exact onElements_id _
  | cons j M ih =>
    refine (onElements_comp ((𝟙 (listTensor K (F j)).obj ⊗ₘ
      (listPres (fun j => Iso.refl (listTensor K (F j))) M).hom.hom))
      (appendIso K (F j) (M.flatMap F)).hom.hom _).trans ?_
    rw [pureTensor, onElements_pair, ih, onElements_id]
    exact onElements_appendIso _ _

section Signs

variable {n : ℕ} {K : Fin n → P.FullSubcategory} {x : ∀ i, Elements (K i).obj} {d : Fin n → ℤ}

/-- Two neighbours that change places give the sign of Koszul. -/
theorem onElements_swapHead {K L M : P.FullSubcategory} {m n : ℤ} {x : Elements K.obj}
    {y : Elements L.obj} (hx : ∃ a, elem K.obj m a = x) (hy : ∃ b, elem L.obj n b = y)
    (z : Elements M.obj) :
    onElements (swapHead K L M).hom (pair K.obj (L.obj ⊗ M.obj) x (pair L.obj M.obj y z)) =
      ((m * n).negOnePow : ℤ) • pair L.obj (K.obj ⊗ M.obj) y (pair K.obj M.obj x z) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  have h : onElements (α_ K.obj L.obj M.obj).inv (pair K.obj (L.obj ⊗ M.obj) (elem K.obj m a)
      (pair L.obj M.obj (elem L.obj n b) z)) =
        pair (K.obj ⊗ L.obj) M.obj (pair K.obj L.obj (elem K.obj m a) (elem L.obj n b)) z := by
    rw [← onElements_associator, ← onElements_comp, Iso.hom_inv_id, onElements_id]
  refine (onElements_comp (α_ K.obj L.obj M.obj).inv
    ((β_ K.obj L.obj).hom ▷ M.obj ≫ (α_ L.obj K.obj M.obj).hom) _).trans ?_
  rw [h, onElements_comp, onElements_whiskerRight, onElements_braiding, map_zsmul,
    LinearMap.smul_apply, map_zsmul, onElements_associator]

/-- Interchanges of neighbours give the signs of the pairs that change places. -/
theorem onElements_pathHom (hx : ∀ i, ∃ y, elem (K i).obj (d i) y = x i) {l l' : List (Fin n)}
    (p : Path l l') (hl : l.Nodup) :
    onElements (p.hom K).hom (pureTensor K x l) =
      ((Koszul.inversions d l + Koszul.inversions d l').negOnePow : ℤ) • pureTensor K x l' := by
  induction p with
  | refl l =>
    rw [← two_mul, Int.negOnePow_two_mul]
    exact (onElements_id _).trans (one_smul _ _).symm
  | cons i p ih =>
    rw [Koszul.sign_congr (Koszul.inversions_cons_add d p.perm i), pureTensor, pureTensor,
      ← map_zsmul, ← ih (List.nodup_cons.1 hl).2]
    exact onElements_whiskerLeft _ _ _ _
  | swap i j l =>
    rw [Koszul.sign_congr (Koszul.inversions_swap d (by rintro rfl; simp at hl) l)]
    exact onElements_swapHead (hx i) (hx j) _
  | @trans _ l _ p q ih ih' =>
    refine (onElements_comp _ _ _).trans ?_
    rw [ih hl, map_zsmul, ih' (p.perm.nodup_iff.1 hl), Koszul.sign_smul_smul]
    refine congrArg (· • _) (Koszul.sign_congr ?_)
    push_cast
    linear_combination CharTwo.add_self_eq_zero (Koszul.inversions d l : ZMod 2)

end Signs

/-- **Regrouping a tensor product regroups its elements, with the sign of Koszul.** -/
theorem onElements_regroup {n m r : ℕ} (f : FinPointed.of n ⟶ FinPointed.of m)
    (g : FinPointed.of m ⟶ FinPointed.of r) {K : Fin n → P.FullSubcategory}
    {x : ∀ i, Elements (K i).obj} {d : Fin n → ℤ}
    (hx : ∀ i, ∃ y, elem (K i).obj (d i) y = x i) (k : Fin r) :
    onElements (ComplementaryLemmas.regroup f g K k).hom.hom
        (pureTensor K x (FinPointed.fibreList (f ≫ g) k)) =
      ((Koszul.crossing (fun i => f.hom.toFun (some i))
        (Koszul.fibre (fun i => (f ≫ g).hom.toFun (some i)) k) d).negOnePow : ℤ) •
        pureTensor (fibreTensor f K) (fun j => pureTensor K x (FinPointed.fibreList f j))
          (FinPointed.fibreList g k) := by
  obtain ⟨p, hp⟩ := exists_regroup_eq P.FullSubcategory f g k
  rw [hp]
  refine (onElements_comp _ _ _).trans ?_
  rw [Path.iso_hom, onElements_pathHom hx p (ComplementaryLemmas.nodup_fibreList _ _), map_zsmul,
    Koszul.inversions_eq_zero, zero_add, Koszul.inversions_flatMap_fibreList]
  · refine congrArg _ ((congrArg _ (onElements_listPres _ _).symm).trans
      ((onElements_comp _ _ _).symm.trans ?_))
    exact (congrArg (fun u => onElements u.hom _)
      (listPres (fibrePres f K) (FinPointed.fibreList g k)).hom_inv_id).trans (onElements_id _)
  · exact (List.pairwise_lt_finRange n).filter _

end RefinedNotions.ConstantModules
