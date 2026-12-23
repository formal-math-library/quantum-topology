import Canon.Other.Proofs.HigherCategory.EnAlgebra.EnMonoidal
import Canon.Other.Proofs.HigherCategory.Quasicategory.Section
import Canon.Other.Proofs.HigherCategory.SimplicialSpace.Smash
import Canon.Other.Proofs.Lemmas.HigherCategory.OrderedMonoid.Quasicategory

/-!
# Tuples indexed by the unit cells

The unit cells of a multi-simplex are the points of `⟨1⟩ ∧ ⟨k₁⟩ ∧ ⋯ ∧ ⟨kₙ⟩` besides the base
point. An arrow acts on tuples in an ordered commutative monoid indexed by cells by summing over
the cells that a cell covers, and a section of these nerves is made of its values at vertices.
-/

open CategoryTheory Limits Opposite Simplicial

namespace Canon

namespace SegalGamma

/-- The functor `[k] ↦ ⟨1⟩ ∧ ⟨k₁⟩ ∧ ⋯ ∧ ⟨kₙ⟩`. -/
noncomputable def cellGamma (n : ℕ) : (MultiSimplex n)ᵒᵖ ⥤ SegalGamma :=
  ofSimplices n ⋙ (Functor.curry.obj smash).obj (mk 1)

end SegalGamma

namespace MultiSimplex

variable {n : ℕ}

/-- The edge covered by the inclusion of a unit cell is that cell. -/
theorem covers_cellMap_iff {k : MultiSimplex n} (c : Cell k) (i : Fin n) (p : Fin (one n i).len)
    (j : Fin (k i).len) : SegalGamma.Covers (cellMap c i) p j ↔ j = c i := by
  obtain ⟨v, hv⟩ := p
  obtain rfl : v = 0 := Nat.lt_one_iff.1 hv
  change (c i).castSucc.val ≤ j.val ∧ j.val < (c i).succ.val ↔ _
  simp only [Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
  omega

/-- The number of unit cells in `⟨1⟩ ∧ ⟨k₁⟩ ∧ ⋯ ∧ ⟨kₙ⟩`. -/
def tupleEquiv (k : MultiSimplex n) : Cell k ≃ Fin (1 * ∏ i, (k i).len) :=
  (finPiFinEquiv.trans (Equiv.uniqueProd _ (Fin 1)).symm).trans finProdFinEquiv

/-- The unit cell is the only point of `⟨1⟩ ∧ ⟨1⟩ ∧ ⋯ ∧ ⟨1⟩`. -/
theorem card_one (n : ℕ) : 1 * ∏ i, (one n i).len = 1 := by
  simp

/-- A map `⟨1⟩ ∧ ⟨k⟩ → ⟨1⟩ ∧ ⟨j⟩` sends a cell to the cell whose image covers it. -/
theorem gridMap_eq_some_iff {j k : MultiSimplex n} (θ : j ⟶ k) (d : Cell k) (e : Cell j) :
    (SegalGamma.smash.map (X := (SegalGamma.mk 1, SegalGamma.mk (∏ i, (k i).len)))
      (Y := (SegalGamma.mk 1, SegalGamma.mk (∏ i, (j i).len)))
      (𝟙 _, (SegalGamma.ofSimplices n).map θ.op)).toFun (tupleEquiv k d) = some (tupleEquiv j e) ↔
      ∀ i, SegalGamma.Covers (θ i) (e i) (d i) := by
  change ((some (finProdFinEquiv.symm (tupleEquiv k d)).1).bind fun a ↦
    ((SegalGamma.ofSimplicesHom θ).toFun (finProdFinEquiv.symm (tupleEquiv k d)).2).map
      fun b ↦ finProdFinEquiv (a, b)) = _ ↔ _
  rw [Option.bind_some, Option.map_eq_some_iff]
  have hd : (finProdFinEquiv.symm (tupleEquiv k d)).2 = finPiFinEquiv d := by
    simp [tupleEquiv]
  rw [hd]
  constructor
  · rintro ⟨b, hb, he⟩
    obtain rfl : b = finPiFinEquiv e := by
      simpa [tupleEquiv] using congrArg (fun x ↦ (finProdFinEquiv.symm x).2) he
    simpa using (SegalGamma.ofSimplicesHom_eq_some_iff θ _ _).1 hb
  · intro h
    refine ⟨finPiFinEquiv e, (SegalGamma.ofSimplicesHom_eq_some_iff θ _ _).2 (by simpa using h), ?_⟩
    exact congrArg finProdFinEquiv (Prod.ext (Subsingleton.elim (α := Fin 1) _ _) rfl)

end MultiSimplex

variable {M : Type} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M] {n : ℕ}

namespace orderedMonoidEn

open MultiSimplex

/-- The tuple with all entries `a` at a multi-simplex. -/
def constTuple (k : (MultiSimplex n)ᵒᵖ) (a : M) :
    OrderedMonoid.Tuples M ((SegalGamma.cellGamma n).obj k).card :=
  fun _ ↦ a

/-- The action of an arrow on tuples: summing over fibres. -/
noncomputable def act {k k' : (MultiSimplex n)ᵒᵖ} (f : k ⟶ k')
    (g : OrderedMonoid.Tuples M ((SegalGamma.cellGamma n).obj k).card) :
    OrderedMonoid.Tuples M ((SegalGamma.cellGamma n).obj k').card :=
  fibreSum ((SegalGamma.cellGamma n).map f) g

/-- The action is monotone. -/
theorem act_mono {k k' : (MultiSimplex n)ᵒᵖ} (f : k ⟶ k') : Monotone (act (M := M) f) :=
  OrderedMonoid.monotone_fibreSum M _

omit [PartialOrder M] [IsOrderedAddMonoid M] in
/-- Identities act trivially. -/
theorem act_id (k : (MultiSimplex n)ᵒᵖ) (g : OrderedMonoid.Tuples M
    ((SegalGamma.cellGamma n).obj k).card) :
    act (𝟙 k) g = g := by
  rw [act, (SegalGamma.cellGamma n).map_id]
  exact fibreSum_id g

omit [PartialOrder M] [IsOrderedAddMonoid M] in
/-- The action is functorial. -/
theorem act_comp {k k' k'' : (MultiSimplex n)ᵒᵖ} (f : k ⟶ k') (f' : k' ⟶ k'')
    (g : OrderedMonoid.Tuples M ((SegalGamma.cellGamma n).obj k).card) :
    act (f ≫ f') g = act f' (act f g) := by
  rw [act, (SegalGamma.cellGamma n).map_comp]
  exact fibreSum_comp _ _ g

omit [PartialOrder M] [IsOrderedAddMonoid M] in
/-- An entry of the action is the sum over the cells covered by the corresponding cell. -/
theorem act_apply {j k : MultiSimplex n} (θ : j ⟶ k)
    (g : OrderedMonoid.Tuples M ((SegalGamma.cellGamma n).obj (op k)).card) (e : Cell j) :
    act θ.op g (tupleEquiv j e) = ∑ d : Cell k,
      if ∀ i, SegalGamma.Covers (θ i) (e i) (d i) then g (tupleEquiv k d) else 0 := by
  refine ((tupleEquiv k).sum_comp _).symm.trans (Finset.sum_congr rfl fun d _ ↦ ?_)
  exact if_congr (gridMap_eq_some_iff θ d e) rfl rfl

/-- The only cell of the unit multi-simplex. -/
abbrev oneCell (n : ℕ) : Cell (one n) :=
  fun _ ↦ (0 : Fin 1)

omit [PartialOrder M] [IsOrderedAddMonoid M] in
/-- The inclusion of a cell picks the entry at that cell. -/
theorem act_cellMap {k : MultiSimplex n} (c : Cell k)
    (g : OrderedMonoid.Tuples M ((SegalGamma.cellGamma n).obj (op k)).card) :
    act (cellMap c).op g (tupleEquiv _ (oneCell n)) = g (tupleEquiv k c) := by
  rw [act_apply]
  refine (Finset.sum_eq_single c (fun d _ hd ↦ if_neg fun h ↦ hd (funext fun i ↦
    (covers_cellMap_iff c i _ _).1 (h i))) (by simp)).trans ?_
  exact if_pos fun i ↦ (covers_cellMap_iff c i _ _).2 rfl

/-- If `0 ≤ a` and `a + a ≤ a` then a sum of copies of `a` is at most `a`. -/
theorem sum_ite_le {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p] {a : M}
    (h₀ : 0 ≤ a) (h₂ : a + a ≤ a) : (∑ i ∈ s, if p i then a else 0) ≤ a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h₀
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine le_trans (add_le_add ?_ ih) h₂
    split_ifs <;> simp [h₀]

omit [PartialOrder M] [IsOrderedAddMonoid M] in
/-- An inert map sends a tuple of copies of `a` to such a tuple. -/
theorem act_constTuple_of_isInert {j k : MultiSimplex n} (θ : j ⟶ k) (h : IsInert θ) (a : M) :
    act θ.op (constTuple (op k) a) = constTuple (op j) a := by
  funext β
  obtain ⟨e, rfl⟩ := (tupleEquiv j).surjective β
  refine (act_apply θ _ e).trans ?_
  have hlt : ∀ i, ((θ i).toOrderHom (e i).castSucc : ℕ) < (k i).len := fun i ↦ by
    have h₁ : ((θ i).toOrderHom (e i).succ : ℕ) < (k i).len + 1 :=
      ((θ i).toOrderHom (e i).succ).isLt
    have h₂ := h i (e i)
    omega
  let d : Cell k := fun i ↦ ⟨_, hlt i⟩
  have hcov : ∀ d' : Cell k, (∀ i, SegalGamma.Covers (θ i) (e i) (d' i)) ↔ d' = d := fun d' ↦ by
    refine ⟨fun hd ↦ funext fun i ↦ Fin.ext ?_, fun hd i ↦ ?_⟩
    · obtain ⟨h₁, h₂⟩ := hd i
      have h₃ := h i (e i)
      change (d' i : ℕ) = ((θ i).toOrderHom (e i).castSucc : ℕ)
      omega
    · subst hd
      refine ⟨le_rfl, ?_⟩
      have h₃ := h i (e i)
      change ((θ i).toOrderHom (e i).castSucc : ℕ) < ((θ i).toOrderHom (e i).succ : ℕ)
      omega
  refine (Finset.sum_eq_single d (fun d' _ hd ↦ if_neg (mt (hcov d').1 hd)) (by simp)).trans ?_
  exact if_pos ((hcov d).2 rfl)

/-- A tuple of copies of a monoid object is pushed forward below such a tuple. -/
theorem act_constTuple_le {k k' : (MultiSimplex n)ᵒᵖ} (f : k ⟶ k') {a : M} (h₀ : 0 ≤ a)
    (h₂ : a + a ≤ a) : act f (constTuple k a) ≤ constTuple k' a :=
  fun j ↦ sum_ite_le Finset.univ
    (fun i ↦ ((SegalGamma.cellGamma n).map f).toFun i = some j) h₀ h₂

/-- The value of a section at a multi-simplex. -/
noncomputable def value (s : NerveSection (nerveMap (𝟭 (MultiSimplex n)ᵒᵖ))
    (SegalGamma.cellGamma n ⋙ OrderedMonoid.orderedDiagram M)) (k : (MultiSimplex n)ᵒᵖ) :
    OrderedMonoid.Tuples M ((SegalGamma.cellGamma n).obj k).card :=
  nerveEquiv (s.app (m := op ⦋0⦌) (ComposableArrows.mk₀ k))

/-- A simplex of a section is made of the values at its vertices, pushed forward. -/
theorem app_obj (s : NerveSection (nerveMap (𝟭 (MultiSimplex n)ᵒᵖ))
    (SegalGamma.cellGamma n ⋙ OrderedMonoid.orderedDiagram M)) {m : SimplexCategoryᵒᵖ} (x :
    (nerve (MultiSimplex n)ᵒᵖ).obj m)
    (i : Fin (m.unop.len + 1)) :
    (show ComposableArrows (OrderedMonoid.Tuples M _) m.unop.len from s.app x).obj i =
      act ((show ComposableArrows _ _ from x).map (homOfLE (Fin.le_last i)))
        (value s ((show ComposableArrows _ _ from x).obj i)) := by
  let g : m ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ m.unop i).op
  have h := congrArg nerveEquiv (s.compat g x)
  refine h.symm.trans ?_
  have key : ∀ (y : (nerve (MultiSimplex n)ᵒᵖ).obj (op ⦋0⦌))
      (hy : y = ComposableArrows.mk₀ ((show ComposableArrows _ _ from x).obj i))
      (f : (NerveSection.chain (nerveMap (𝟭 _)) y).right ⟶
        (NerveSection.chain (nerveMap (𝟭 _)) x).right)
      (_ : f = eqToHom (congrArg ComposableArrows.right hy) ≫
        (show ComposableArrows _ _ from x).map (homOfLE (Fin.le_last i))),
      nerveEquiv (((SegalGamma.cellGamma n ⋙ OrderedMonoid.orderedDiagram M).map
          f).app _ (s.app y)) =
        act ((show ComposableArrows _ _ from x).map (homOfLE (Fin.le_last i)))
          (value s ((show ComposableArrows _ _ from x).obj i)) := by
    rintro y rfl f rfl
    exact congrArg (fun f ↦ act f (value s _)) (Category.id_comp _)
  refine key ((nerve _).map g x) (ComposableArrows.ext₀ rfl) _ ?_
  exact rfl

end orderedMonoidEn

end Canon
