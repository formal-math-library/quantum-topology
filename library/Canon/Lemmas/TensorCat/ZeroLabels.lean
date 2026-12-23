import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.CompleteObjects
import Canon.Lemmas.HigherCat.ArrowsMonoidal
import Canon.Lemmas.HigherCat.IdentityCompletion
import Canon.Lemmas.TensorCat.AbsorbingCellLabels
import Canon.Lemmas.TensorCat.ProductZero

/-!
# Labels that tell which cells of finite tensor categories are zero

The Deligne tensor product of two finite bimodule categories is zero exactly when one of them is,
and so it is for bimodule functors and for bimodule transformations. So the symmetric monoidal
3-category of absorbing cells of a commutative monoid `M` with `x + x = x` has labels with the
Deligne tensor product as their monoidal product: the zero cells get an element `t` of `M`, all
other cells get `0`. For `t ≠ 0` two labels are equivalent exactly when both cells are zero or none
is.

## Main results

* `TensorCat.AbsorbingLabels.isDeligneMonoidal`: the monoidal product of the labels is the Deligne
  tensor product.
* `TensorCat.AbsorbingLabels.isEquivalentObj_labelOne_iff`,
  `TensorCat.AbsorbingLabels.isEquivalentObj_labelTwo_iff`,
  `TensorCat.AbsorbingLabels.isEquivalentObj_labelThree_iff`: equivalent labels.
-/

universe w

namespace TensorCat.AbsorbingLabels

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open FurtherTheory.AbsorbingCells AdditiveFamily
open TCPresentation (IsDeligneProductThree IsDeligneProductTwo IsDeligneSymmetric arrowsFunctor
  doubleArrowMap homSpaceArrow)

variable {M : Type w} [AddCommMonoid M] (hM : ∀ x : M, x + x = x) (t : M)

section Sum

variable {m : Fin 3 → SimplexCategory}

include hM in
/-- Every cell absorbs itself. -/
theorem absorbing_eq_add_self (G : absorbing M m) : G = G + G :=
  Subtype.ext (funext fun _ => (hM _).symm)

/-- The sum of two cells. -/
theorem cell_eq_add (hm : ∀ i, (m i).len ≤ 1) {a b x y z a₁ b₁ x₁ y₁ z₁ a₂ b₂ x₂ y₂ z₂ : M}
    (ha : a = a₁ + a₂) (hb : b = b₁ + b₂) (hx : x = x₁ + x₂) (hy : y = y₁ + y₂)
    (hz : z = z₁ + z₂) :
    cell hM hm a b x y z = cell hM hm a₁ b₁ x₁ y₁ z₁ + cell hM hm a₂ b₂ x₂ y₂ z₂ := by
  subst ha hb hx hy hz
  refine Subtype.ext (funext fun B => ?_)
  rw [AddSubmonoid.coe_add, Pi.add_apply]
  simp only [cell, cellValue, ends]
  split_ifs <;> abel

end Sum

section Mark

open Classical in
/-- The element `t` for a true proposition, `0` for a false one. -/
noncomputable def mark (p : Prop) : M := if p then t else 0

include hM

/-- The element of a proposition absorbs those of the propositions that imply it. -/
theorem mark_add_mark {p q : Prop} (h : q → p) : mark t p + mark t q = mark t p := by
  unfold mark
  split_ifs with hp hq hq
  exacts [hM t, add_zero t, absurd (h hq) hp, add_zero 0]

/-- The element of a disjunction is the sum. -/
theorem mark_or {p q r : Prop} (h : r ↔ p ∨ q) : mark t r = mark t p + mark t q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [mark, h, hp, hq, hM]

end Mark

section Labels

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, w, w + 1} k} {N N' : FinBimodCat k C D}

/-- The element of a bimodule category: `t` for the zero categories. -/
noncomputable def markOne (N : FinBimodCat k C D) : M :=
  mark t (∀ x : N.carrier, Limits.IsZero x)

/-- The element of a bimodule functor: `t` for the zero functors. -/
noncomputable def markTwo (f : N ⟶ N') : M :=
  mark t (∀ x : N.carrier, 𝟙 (f.toFunctor.obj x) = 0)

/-- The element of a bimodule transformation: `t` for the zero transformations. -/
noncomputable def markThree {f g : N ⟶ N'} (η : f ⟶ g) : M :=
  mark t (∀ x : N.carrier, η.1.app x = 0)

/-- The 1-morphism of a bimodule category. -/
noncomputable def labelOne (N : FinBimodCat k C D) :
    (oneHom ((gamma 3 M).obj (1 : ℕ)) (pt M) (pt M)).Obj :=
  one hM (markOne t N)

/-- The 2-morphism of a bimodule functor. -/
noncomputable def labelTwo (f : N ⟶ N') :
    (twoHom ((gamma 3 M).obj (1 : ℕ)) (labelOne hM t N) (labelOne hM t N')).Obj :=
  two hM _ _ (markTwo t f)

/-- The 3-morphism of a bimodule transformation. -/
noncomputable def labelThree {f g : N ⟶ N'} (η : f ⟶ g) :
    ((twoHom ((gamma 3 M).obj (1 : ℕ)) (labelOne hM t N) (labelOne hM t N')).homSpace
        (labelTwo hM t f) (labelTwo hM t g)).Obj :=
  three hM _ _ _ _ (markThree t η)

variable (N) in
/-- The cell of the label of a bimodule category. -/
theorem arrowEntry_labelOne : arrowEntry (mon 3 M) (labelOne hM t N) =
    cell hM len_indexOne (markOne t N) (markOne t N) 0 0 0 :=
  congrFun (objMap_one hM _) 0

/-- The cell of the label of a bimodule functor, as an object of the space of all 2-morphisms. -/
theorem entry_labelTwo (f : N ⟶ N') :
    entry (arrowDiagram (arrowDiagram (mon 3 M))) (objMap (doubleArrowMap
      ((gamma 3 M).obj (1 : ℕ)) (labelOne hM t N) (labelOne hM t N')) (labelTwo hM t f)) =
      cell hM len_indexTwo (markOne t N) (markOne t N') (markTwo t f) (markTwo t f) 0 :=
  congrFun (objMap_two hM _ _ _) 0

/-- The cell of the label of a bimodule functor, as an arrow. -/
theorem arrowEntry_labelTwo (f : N ⟶ N') :
    arrowEntry (arrowDiagram (mon 3 M)) (objMap (homSpaceMap (homSpaceArrow
      ((gamma 3 M).obj (1 : ℕ)) (pt M) (pt M)) (labelOne hM t N) (labelOne hM t N'))
        (labelTwo hM t f)) =
      cell hM len_indexTwo (markOne t N) (markOne t N') (markTwo t f) (markTwo t f) 0 :=
  (congrFun (objMap_doubleArrowMap _ (pt M) (labelTwo hM t f)) 0).trans (entry_labelTwo hM t f)

/-- The cell of the label of a bimodule transformation. -/
theorem arrowEntry_labelThree {f g : N ⟶ N'} (η : f ⟶ g) :
    arrowEntry (arrowDiagram (arrowDiagram (mon 3 M))) (objMap (homSpaceMap (doubleArrowMap
      ((gamma 3 M).obj (1 : ℕ)) (labelOne hM t N) (labelOne hM t N')) (labelTwo hM t f)
        (labelTwo hM t g)) (labelThree hM t η)) =
      cell hM len_indexThree (markOne t N) (markOne t N') (markTwo t f) (markTwo t g)
        (markThree t η) := by
  have h₁ := homSpaceArrow_homSpaceMap (doubleArrowMap ((gamma 3 M).obj (1 : ℕ))
    (labelOne hM t N) (labelOne hM t N')) (labelThree hM t η)
  have h₂ := objMap_three hM (markOne t N) (markOne t N') (markTwo t f) (markTwo t g)
    (markThree t η)
  have h₃ := h₁.trans h₂
  have h₄ := congrArg (entry (arrowDiagram (arrowDiagram (arrowDiagram (mon 3 M))))) h₃
  refine Eq.trans ?_ h₄
  rfl

section Product

variable [PerfectField k]

omit [PerfectField k] in
/-- The product of the labels of bimodule categories is the Deligne tensor product. -/
theorem isDeligneSymmetric : IsDeligneSymmetric (k := k) (gamma 3 M)
    (fun _ => pt M) (fun N => labelOne hM t N) := by
  refine isSymmetricTensorFamily_gammaMonoid (mon 3 M) (isSymmetricMonoidalComplete_gamma 3 M hM).1
    _ _ _ _ _ _ _ _ _ _ _ (fun _ => (subsingleton_absorbing rfl).elim _ _) (fun s => ?_)
    (fun _ => absorbing_eq_add_self hM _)
  have h := mark_or hM t s.2.2.2.forall_isZero_iff
  have h₀ := (add_zero (0 : M)).symm
  exact (arrowEntry_labelOne hM t _).trans ((cell_eq_add hM len_indexOne h h h₀ h₀ h₀).trans
    (congrArg₂ (· + ·) (arrowEntry_labelOne hM t _) (arrowEntry_labelOne hM t _)).symm)

/-- The product of the labels of bimodule functors is the Deligne tensor product. -/
theorem isDeligneProductTwo : IsDeligneProductTwo (k := k)
    (gammaMonoid.obj (arrowDiagram (mon 3 M)))
    (fun N => objMap (homSpaceArrow ((gamma 3 M).obj (1 : ℕ)) (pt M) (pt M)) (labelOne hM t N))
    (fun f => objMap (homSpaceMap (homSpaceArrow ((gamma 3 M).obj (1 : ℕ)) (pt M) (pt M)) _ _)
      (labelTwo hM t f)) := by
  intro C₁ C₂ C D₁ D₂ D TC TD
  have h₀ := (add_zero (0 : M)).symm
  refine isSymmetricTensorFamily_gammaMonoid (arrowDiagram (mon 3 M))
    (isSymmetricMonoidalComplete_gamma 3 M hM).1.comp_arrowsFunctor
    _ _ _ _ _ _ _ _ _ _ _ (fun τ => ?_) (fun {τ τ'} s => ?_) (fun β => β.elim)
  · have h := mark_or hM t τ.2.2.2.forall_isZero_iff
    exact (arrowEntry_labelOne hM t _).trans ((cell_eq_add hM len_indexOne h h h₀ h₀ h₀).trans
      (congrArg₂ (· + ·) (arrowEntry_labelOne hM t _) (arrowEntry_labelOne hM t _)).symm)
  · obtain ⟨s, i, hi⟩ := s
    have h := mark_or hM t hi.eq_zero_iff
    have h₁ := mark_or hM t τ.2.2.2.forall_isZero_iff
    have h₂ := mark_or hM t τ'.2.2.2.forall_isZero_iff
    exact (arrowEntry_labelTwo hM t _).trans ((cell_eq_add hM len_indexTwo h₁ h₂ h h h₀).trans
      (congrArg₂ (· + ·) (arrowEntry_labelTwo hM t _) (arrowEntry_labelTwo hM t _)).symm)

/-- The product of the labels of bimodule transformations is the Deligne tensor product. -/
theorem isDeligneProductThree : IsDeligneProductThree (k := k)
    (gammaMonoid.obj (arrowDiagram (arrowDiagram (mon 3 M))))
    (fun {_ _} {N N'} f => objMap (doubleArrowMap ((gamma 3 M).obj (1 : ℕ)) (labelOne hM t N)
      (labelOne hM t N')) (labelTwo hM t f))
    (fun {_ _} {N N'} {_ _} η => objMap (homSpaceMap (doubleArrowMap ((gamma 3 M).obj (1 : ℕ))
      (labelOne hM t N) (labelOne hM t N')) _ _) (labelThree hM t η)) := by
  intro C₁ C₂ C D₁ D₂ D N₁ N₁' N₂ N₂' TC TD N N' E E'
  have h₀ := (add_zero (0 : M)).symm
  have h₁ := mark_or hM t E.forall_isZero_iff
  have h₂ := mark_or hM t E'.forall_isZero_iff
  refine isSymmetricTensorFamily_gammaMonoid (arrowDiagram (arrowDiagram (mon 3 M)))
    (isSymmetricMonoidalComplete_gamma 3 M hM).1.comp_arrowsFunctor.comp_arrowsFunctor
    _ _ _ _ _ _ _ _ _ _ _ (fun τ => ?_) (fun {τ τ'} s => ?_) (fun β => β.elim)
  · have h := mark_or hM t τ.2.2.2.2.eq_zero_iff
    exact (entry_labelTwo hM t _).trans ((cell_eq_add hM len_indexTwo h₁ h₂ h h h₀).trans
      (congrArg₂ (· + ·) (entry_labelTwo hM t _) (entry_labelTwo hM t _)).symm)
  · have h := mark_or hM t s.2.eq_zero_iff
    have h₃ := mark_or hM t τ.2.2.2.2.eq_zero_iff
    have h₄ := mark_or hM t τ'.2.2.2.2.eq_zero_iff
    exact (arrowEntry_labelThree hM t _).trans
      ((cell_eq_add hM len_indexThree h₁ h₂ h₃ h₄ h).trans
        (congrArg₂ (· + ·) (arrowEntry_labelThree hM t _) (arrowEntry_labelThree hM t _)).symm)

/-- The monoidal product of the labels is the Deligne tensor product. -/
theorem isDeligneMonoidal : IsDeligneMonoidal (k := k) (gamma 3 M) (fun _ => pt M)
    (fun N => labelOne hM t N) (fun f => labelTwo hM t f) (fun η => labelThree hM t η) := by
  have hA := (isSymmetricMonoidalComplete_gamma 3 M hM).1
  have hpt : ∀ x : ((gamma 3 M).obj (1 : ℕ)).Obj, IsEquivalentObj _ x (pt M) := fun x => by
    rw [(subsingleton_gamma_obj _ rfl).elim x (pt M)]
    exact isEquivalentObj_self _ _
  exact ⟨hA, ⟨hA, Fin.elim0, hpt _⟩, isDeligneSymmetric hM t,
    @isDeligneProductTwo M _ hM t k _ _, @isDeligneProductThree M _ hM t k _ _⟩

end Product

end Labels

section Distinct

/-- In a complete n-fold Segal space, equivalent objects have the same image in a discrete space. -/
theorem eq_of_isEquivalentObj {n : ℕ} {X : NUpleSimplicialSpace.{w} n} (hX : IsCompleteNFoldSegal X)
    {S : Type w} (φ : X.obj (op (zeroIndex n)) ⟶ discrete.obj S) {x y : X.Obj}
    (h : IsEquivalentObj X x y) : φ.app (op ⦋0⦌) x = φ.app (op ⦋0⦌) y :=
  congrArg (π₀DiscreteEquiv S) (congrArg (SSet.mapπ₀ φ)
    ((FurtherTheory.FusionLoops.HigherCat.isEquivalentObj_iff_of_isCompleteNFoldSegal hX _ _).1 h))

/-- The box of all directions. -/
def fullBox (m : Fin 3 → SimplexCategory) : GridBox m :=
  ⟨fun _ => 0, fun _ => Fin.last _, fun _ => Fin.zero_le _⟩

include hM in
/-- The 1-morphisms of absorbing cells form a complete 2-fold Segal space. -/
theorem isCompleteNFoldSegal_oneHom :
    IsCompleteNFoldSegal (oneHom ((gamma 3 M).obj (1 : ℕ)) (pt M) (pt M)) :=
  FurtherTheory.FusionLoops.HigherCat.isCompleteNFoldSegal_homSpace
    ((isSymmetricMonoidalComplete_gamma 3 M hM).2 _) _ _

/-- Equivalent 1-morphisms have the same element. -/
theorem eq_of_isEquivalentObj_one {a b : M} (h : IsEquivalentObj
    (oneHom ((gamma 3 M).obj (1 : ℕ)) (pt M) (pt M)) (one hM a) (one hM b)) : a = b := by
  have e := eq_of_isEquivalentObj (isCompleteNFoldSegal_oneHom hM)
    ((homSpaceArrow ((gamma 3 M).obj (1 : ℕ)) (pt M) (pt M)).app (op (zeroIndex 2))) h
  have e' : cell hM len_indexOne a a 0 0 0 = cell hM len_indexOne b b 0 0 0 :=
    congrFun ((objMap_one hM a).symm.trans (e.trans (objMap_one hM b))) (0 : Fin 1)
  exact congrFun (congrArg Subtype.val e') (fullBox indexOne)

/-- Equivalent 2-morphisms have the same element. -/
theorem eq_of_isEquivalentObj_two {a b x y : M} (h : IsEquivalentObj
    (twoHom ((gamma 3 M).obj (1 : ℕ)) (one hM a) (one hM b)) (two hM a b x) (two hM a b y)) :
    a + b + x = a + b + y := by
  have e := eq_of_isEquivalentObj
    (FurtherTheory.FusionLoops.HigherCat.isCompleteNFoldSegal_homSpace
      (isCompleteNFoldSegal_oneHom hM) (one hM a) (one hM b))
    ((doubleArrowMap ((gamma 3 M).obj (1 : ℕ)) (one hM a) (one hM b)).app (op (zeroIndex 1))) h
  have e' : cell hM len_indexTwo a b x x 0 = cell hM len_indexTwo a b y y 0 :=
    congrFun ((objMap_two hM a b x).symm.trans (e.trans (objMap_two hM a b y))) (0 : Fin 1)
  exact congrFun (congrArg Subtype.val e') (fullBox indexTwo)

/-- Equivalent 3-morphisms have the same element. -/
theorem eq_of_isEquivalentObj_three {a b x y z z' : M} (h : IsEquivalentObj
    ((twoHom ((gamma 3 M).obj (1 : ℕ)) (one hM a) (one hM b)).homSpace (two hM a b x)
      (two hM a b y)) (three hM a b x y z) (three hM a b x y z')) :
    a + b + x + y + z = a + b + x + y + z' := by
  have e := eq_of_isEquivalentObj
    (FurtherTheory.FusionLoops.HigherCat.isCompleteNFoldSegal_homSpace
      (FurtherTheory.FusionLoops.HigherCat.isCompleteNFoldSegal_homSpace
        (isCompleteNFoldSegal_oneHom hM) (one hM a) (one hM b)) (two hM a b x) (two hM a b y))
    ((homSpaceArrow (twoHom ((gamma 3 M).obj (1 : ℕ)) (one hM a) (one hM b)) (two hM a b x)
      (two hM a b y) ≫ (curryMap (doubleArrowMap ((gamma 3 M).obj (1 : ℕ)) (one hM a)
        (one hM b))).app (op ⦋1⦌)).app (op (zeroIndex 0))) h
  have e' : cell hM len_indexThree a b x y z = cell hM len_indexThree a b x y z' :=
    congrFun ((objMap_three hM a b x y z).symm.trans (e.trans (objMap_three hM a b x y z')))
      (0 : Fin 1)
  exact congrFun (congrArg Subtype.val e') (fullBox indexThree)

end Distinct

section Equivalent

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, w, w + 1} k} {N N' : FinBimodCat k C D}

variable {t}

/-- The element tells whether a proposition is true. -/
theorem mark_eq_mark_iff (ht : t ≠ 0) {p q : Prop} : mark t p = mark t q ↔ (p ↔ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [mark, hp, hq, ht, ht.symm]

/-- A bimodule functor from or to a zero category is zero. -/
theorem id_obj_eq_zero (f : N ⟶ N')
    (h : (∀ x : N.carrier, Limits.IsZero x) ∨ ∀ x : N'.carrier, Limits.IsZero x) (x : N.carrier) :
    𝟙 (f.toFunctor.obj x) = 0 := by
  rcases h with h | h
  · have := f.isRightExactLinear.1
    rw [← f.toFunctor.map_id, (h x).eq_of_src (𝟙 x) 0, f.toFunctor.map_zero]
  · exact (h _).eq_of_src _ _

include hM in
/-- The element of a bimodule functor absorbs those of its source and target. -/
theorem add_markTwo (f : N ⟶ N') : markOne t N + markOne t N' + markTwo t f = markTwo t f := by
  rw [add_comm, ← add_assoc, markTwo, markOne, markOne,
    mark_add_mark hM t fun h => id_obj_eq_zero f (Or.inl h),
    mark_add_mark hM t fun h => id_obj_eq_zero f (Or.inr h)]

include hM in
/-- The element of a bimodule transformation absorbs those of its source and target. -/
theorem add_markThree {f g : N ⟶ N'} (η : f ⟶ g) :
    markOne t N + markOne t N' + markTwo t f + markTwo t g + markThree t η = markThree t η := by
  rw [add_markTwo hM f, add_comm, ← add_assoc, markThree, markTwo, markTwo,
    mark_add_mark hM t fun h x => by rw [← Category.id_comp (η.1.app x), h x, Limits.zero_comp],
    mark_add_mark hM t fun h x => by rw [← Category.comp_id (η.1.app x), h x, Limits.comp_zero]]

variable (N N') in
/-- Bimodule categories have equivalent 1-morphisms when both or none is zero. -/
theorem isEquivalentObj_labelOne_iff (ht : t ≠ 0) :
    IsEquivalentObj (oneHom ((gamma 3 M).obj (1 : ℕ)) (pt M) (pt M)) (labelOne hM t N)
      (labelOne hM t N') ↔
        ((∀ x : N.carrier, Limits.IsZero x) ↔ ∀ x : N'.carrier, Limits.IsZero x) := by
  refine Iff.trans ⟨eq_of_isEquivalentObj_one hM, fun h => ?_⟩ (mark_eq_mark_iff ht)
  rw [labelOne, labelOne, h]
  exact isEquivalentObj_self _ _

/-- Bimodule functors have equivalent 2-morphisms when both or none is zero. -/
theorem isEquivalentObj_labelTwo_iff (ht : t ≠ 0) (f g : N ⟶ N') :
    IsEquivalentObj (twoHom ((gamma 3 M).obj (1 : ℕ)) (labelOne hM t N) (labelOne hM t N'))
      (labelTwo hM t f) (labelTwo hM t g) ↔
        ((∀ x : N.carrier, 𝟙 (f.toFunctor.obj x) = 0) ↔
          ∀ x : N.carrier, 𝟙 (g.toFunctor.obj x) = 0) := by
  refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (mark_eq_mark_iff ht)
  · have e := eq_of_isEquivalentObj_two hM h
    rwa [add_markTwo hM, add_markTwo hM] at e
  · rw [labelTwo, labelTwo, markTwo, h]
    exact isEquivalentObj_self _ _

/-- Bimodule transformations have equivalent 3-morphisms when both or none is zero. -/
theorem isEquivalentObj_labelThree_iff (ht : t ≠ 0) {f g : N ⟶ N'} (η θ : f ⟶ g) :
    IsEquivalentObj ((twoHom ((gamma 3 M).obj (1 : ℕ)) (labelOne hM t N)
        (labelOne hM t N')).homSpace (labelTwo hM t f) (labelTwo hM t g)) (labelThree hM t η)
      (labelThree hM t θ) ↔
        ((∀ x : N.carrier, η.1.app x = 0) ↔ ∀ x : N.carrier, θ.1.app x = 0) := by
  refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (mark_eq_mark_iff ht)
  · have e := eq_of_isEquivalentObj_three hM h
    rwa [add_markThree hM, add_markThree hM] at e
  · rw [labelThree, labelThree, markThree, h]
    exact isEquivalentObj_self _ _

end Equivalent

end TensorCat.AbsorbingLabels
