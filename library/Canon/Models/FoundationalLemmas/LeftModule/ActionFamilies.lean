import Canon.InfinityCat.LeftModuleObject
import Canon.Models.FoundationalLemmas.LeftModule.MonoidFamilies
import Mathlib.Algebra.Group.Action.Defs

/-!
# The families of a monoid acting on a type

For a monoid `M` acting on a type `X` from the left, an object `[n]` of the opposite of the
simplex category gives the family `(M, …, M, X)` of `n + 1` types, the marked one last, and a
morphism multiplies the factors over each cell in order, the marked cell receiving the ordered
product of its factors applied to the element of `X`.

## Main definitions and results

* `FoundationalLemmas.MonoidAction.Slot`: the member of the family at a cell.
* `FoundationalLemmas.MonoidAction.actionFam M X`: the families `(M, …, M, X)`.
* `FoundationalLemmas.MonoidAction.forgetX M X`: leaving out the marked member, to `(M, …, M)`.
* `FoundationalLemmas.MonoidAction.bijective_actionFam_map`: on the inclusion of an interval that
  keeps the last vertex the maps of the family are bijections.
-/

open CategoryTheory Opposite InfinityCat

namespace FoundationalLemmas.MonoidAction

variable (M X : Type)

/-- The member at the cell `i` of `[n + 1]`: a factor of `M` before the marked cell and an
element of `X` at the marked, last one. -/
abbrev Slot (n i : ℕ) : Type :=
  (i < n → M) × (i = n → X)

variable {M X}

/-- The factor at a cell before the marked one. -/
def slotEquivFactor {n i : ℕ} (h : i < n) : Slot M X n i ≃ M where
  toFun s := s.1 h
  invFun m := (fun _ => m, fun he => absurd he h.ne)
  left_inv _ := Prod.ext rfl (funext fun he => absurd he h.ne)
  right_inv _ := rfl

/-- The element at the marked cell. -/
def slotEquivElement (n : ℕ) : Slot M X n n ≃ X where
  toFun s := s.2 rfl
  invFun a := (fun h => absurd h (lt_irrefl n), fun _ => a)
  left_inv _ := Prod.ext (funext fun h => absurd h (lt_irrefl n)) rfl
  right_inv _ := rfl

variable (M X) [Monoid M] [MulAction M X]
variable {x y z : (DeltaN.{1} 1)ᵒᵖ}

/-- The morphism with a marked last vertex added. -/
abbrev marked (f : x ⟶ y) := DeltaN.addMarked.{1}.op.map f

/-- The object with a marked last vertex added has one more cell. -/
theorem len_addMarked (x : (DeltaN.{1} 1)ᵒᵖ) : len (DeltaN.addMarked.{1}.op.obj x) = len x + 1 :=
  rfl

/-- The cell of the marked entry. -/
def markedCell (x : (DeltaN.{1} 1)ᵒᵖ) :
    Fin ((DeltaN.cut 1).obj (DeltaN.addMarked.{1}.op.obj x)).card :=
  cell _ (len x) (Nat.lt_succ_self _)

/-- The map of vertices of a morphism with the marked vertex added, at the old vertices. -/
theorem vert_marked (f : x ⟶ y) {j : ℕ} (hj : j ≤ len y) : vert (marked f) j = vert f j := by
  have h1 : vert f j = ((f.unop 0).toOrderHom ⟨j, Nat.lt_succ_of_le hj⟩ : ℕ) :=
    vert_eq f ⟨j, Nat.lt_succ_of_le hj⟩
  have h2 : vert (marked f) j =
      ((SimplexCategory.addTop.map (f.unop 0)).toOrderHom
        (Fin.castSucc ⟨j, Nat.lt_succ_of_le hj⟩) : ℕ) :=
    vert_eq (marked f) (Fin.castSucc ⟨j, Nat.lt_succ_of_le hj⟩)
  rw [h1, h2]
  exact congrArg Fin.val (SimplexCategory.addTop_map_apply_castSucc (f.unop 0) _)

/-- The marked vertex is sent to the marked vertex. -/
theorem vert_marked_last (f : x ⟶ y) : vert (marked f) (len y + 1) = len x + 1 :=
  (vert_eq (marked f) (Fin.last (len y + 1))).trans
    (congrArg Fin.val (SimplexCategory.addTop_map_apply_last (f.unop 0)))

/-- The marked cell goes to the marked cell. -/
theorem cut_marked_markedCell (f : x ⟶ y) :
    (DeltaN.cut 1).map (marked f) (markedCell x) = some (markedCell y) := by
  refine (cut_map_eq_some_iff' _ _ _).2 ?_
  change vert (marked f) (len y) ≤ len x ∧ len x < vert (marked f) (len y + 1)
  rw [vert_marked f le_rfl, vert_marked_last]
  exact ⟨vert_le f _, Nat.lt_succ_self _⟩

variable {M X}

/-- The factor of number `i` in a product over the cells that go to `j`, and one outside and at
the marked cell. -/
noncomputable def slotFactor (f : x ⟶ y)
    (j : Fin ((DeltaN.cut 1).obj (DeltaN.addMarked.{1}.op.obj y)).card)
    (a : ∀ i, (DeltaN.cut 1).map (marked f) i = some j → Slot M X (len x) i) (i : ℕ) : M :=
  if h : ∃ hi : i < len x,
      (DeltaN.cut 1).map (marked f) (cell _ i (Nat.lt_succ_of_lt hi)) = some j then
    (a (cell _ i (Nat.lt_succ_of_lt h.fst)) h.snd).1 h.fst else 1

omit [MulAction M X] in
/-- Inside the fibre, before the marked cell, the factor is the coordinate. -/
theorem slotFactor_eq (f : x ⟶ y)
    (j : Fin ((DeltaN.cut 1).obj (DeltaN.addMarked.{1}.op.obj y)).card)
    (a : ∀ i, (DeltaN.cut 1).map (marked f) i = some j → Slot M X (len x) i)
    (i : Fin ((DeltaN.cut 1).obj (DeltaN.addMarked.{1}.op.obj x)).card) (h : (i : ℕ) < len x)
    (hi : (DeltaN.cut 1).map (marked f) i = some j) : slotFactor f j a i = (a i hi).1 h :=
  dif_pos (c := ∃ h' : (i : ℕ) < len x,
    (DeltaN.cut 1).map (marked f) (cell _ i (Nat.lt_succ_of_lt h')) = some j) ⟨h, hi⟩

variable (M X)

/-- The map of the families at the cell `j`. -/
noncomputable def actionMap (f : x ⟶ y)
    (j : Fin ((DeltaN.cut 1).obj (DeltaN.addMarked.{1}.op.obj y)).card)
    (a : ∀ i, (DeltaN.cut 1).map (marked f) i = some j → Slot M X (len x) i) :
    Slot M X (len y) j :=
  (fun _ => intervalProd (slotFactor f j a) (vert f j) (vert f (j + 1)),
    fun hj => intervalProd (slotFactor f j a) (vert f (len y)) (len x) •
      (a (markedCell x) ((cut_marked_markedCell f).trans
        (congrArg some (Fin.ext (hj.symm : len y = (j : ℕ)))))).2 rfl)

/-- The inner product of a composite of two morphisms, over the cells before the marked one. -/
theorem intervalProd_comp (f : x ⟶ y) (g : y ⟶ z)
    (k : Fin ((DeltaN.cut 1).obj (DeltaN.addMarked.{1}.op.obj z)).card)
    (a : ∀ i, (DeltaN.cut 1).map (marked (f ≫ g)) i = some k → Slot M X (len x) i)
    (hmap : ∀ {i j}, (DeltaN.cut 1).map (marked f) i = some j →
      (DeltaN.cut 1).map (marked g) j = some k → (DeltaN.cut 1).map (marked (f ≫ g)) i = some k)
    {p q : ℕ} (hp : p ≤ q) (hq : q ≤ len y) (hkp : vert (marked g) k ≤ p)
    (hkq : q ≤ vert (marked g) (k + 1)) :
    intervalProd (slotFactor g k fun j hj =>
        actionMap M X f j fun i hi => a i (hmap hi hj)) p q =
      intervalProd (slotFactor (f ≫ g) k a) (vert f p) (vert f q) := by
  rw [← intervalProd_telescope _ (vert f) (monotone_vert f) hp]
  refine intervalProd_congr fun j h1 h2 => ?_
  have hj : j < len y := h2.trans_le hq
  have hjk : (DeltaN.cut 1).map (marked g) (cell _ j (Nat.lt_succ_of_lt hj)) = some k :=
    (cut_map_eq_some_iff' _ _ k).2 ⟨hkp.trans h1, h2.trans_le hkq⟩
  refine (slotFactor_eq g k _ (cell _ j (Nat.lt_succ_of_lt hj)) hj hjk).trans ?_
  refine intervalProd_congr fun i h1' h2' => ?_
  have hi : i < len x := (h2' : i < vert f (j + 1)).trans_le (vert_le f _)
  have hij : (DeltaN.cut 1).map (marked f) (cell _ i (Nat.lt_succ_of_lt hi)) =
      some (cell _ j (Nat.lt_succ_of_lt hj)) := by
    refine (cut_map_eq_some_iff' _ _ _).2 ?_
    change vert (marked f) j ≤ i ∧ i < vert (marked f) (j + 1)
    rw [vert_marked f hj.le, vert_marked f hj]
    exact ⟨h1', h2'⟩
  exact (slotFactor_eq f _ (fun i' hi' => a i' (hmap hi' hjk))
    (cell _ i (Nat.lt_succ_of_lt hi)) hi hij).trans
    (slotFactor_eq (f ≫ g) k a (cell _ i (Nat.lt_succ_of_lt hi)) hi (hmap hij hjk)).symm

/-- The families `(M, …, M, X)` of the action of `M` on `X`, with the marked member last. -/
noncomputable def actionFam : (DeltaN.{1} 1)ᵒᵖ ⥤ TypeProd where
  obj x := ⟨((DeltaN.cut 1).obj (DeltaN.addMarked.{1}.op.obj x)).card,
    fun i => Slot M X (len x) i⟩
  map f := ⟨(DeltaN.cut 1).map (marked f), actionMap M X f⟩
  map_id x := TypeProd.hom_ext ((DeltaN.addMarked.op ⋙ DeltaN.cut 1).map_id x) fun j a => by
    refine Prod.ext (funext fun hj => ?_) (funext fun hj => ?_)
    · change intervalProd (slotFactor (𝟙 x) j a) (vert (𝟙 x) j) (vert (𝟙 x) (j + 1)) = _
      rw [vert_id x (le_of_lt hj), vert_id x hj, intervalProd_succ_self]
      exact slotFactor_eq (𝟙 x) j a j hj _
    · change intervalProd (slotFactor (𝟙 x) j a) (vert (𝟙 x) (len x)) (len x) • _ = _
      rw [vert_id x le_rfl, intervalProd_self, one_smul]
      obtain rfl : j = markedCell x := Fin.ext hj
      rfl
  map_comp {x y z} f g := TypeProd.hom_ext ((DeltaN.addMarked.op ⋙ DeltaN.cut 1).map_comp f g)
    fun k a => by
    have hcomp : marked (f ≫ g) = marked f ≫ marked g := DeltaN.addMarked.{1}.op.map_comp f g
    have hmap : ∀ {i j}, (DeltaN.cut 1).map (marked f) i = some j →
        (DeltaN.cut 1).map (marked g) j = some k →
          (DeltaN.cut 1).map (marked (f ≫ g)) i = some k := fun hi hj => by
      rw [hcomp]
      exact cut_map_comp_eq_some _ _ hi hj
    refine Prod.ext (funext fun hk => ?_) (funext fun hk => ?_)
    · change intervalProd (slotFactor (f ≫ g) k a) (vert (f ≫ g) k) (vert (f ≫ g) (k + 1)) =
        intervalProd (slotFactor g k fun j hj => actionMap M X f j fun i hi => a i _)
          (vert g k) (vert g (k + 1))
      rw [vert_comp, vert_comp]
      exact (intervalProd_comp M X f g k a hmap (monotone_vert g (Nat.le_succ k)) (vert_le g _)
        (vert_marked g (le_of_lt hk)).le (vert_marked g hk).ge).symm
    · change intervalProd (slotFactor (f ≫ g) k a) (vert (f ≫ g) (len z)) (len x) • _ =
        intervalProd (slotFactor g k fun j hj => actionMap M X f j fun i hi => a i _)
            (vert g (len z)) (len y) •
          intervalProd (slotFactor f (markedCell y) fun i hi => a i _)
            (vert f (len y)) (len x) • _
      rw [vert_comp, ← mul_smul, intervalProd_comp M X f g k a hmap (vert_le g _) le_rfl
        (by rw [hk]; exact (vert_marked g le_rfl).le)
        (by rw [hk, vert_marked_last]; exact Nat.le_succ _)]
      refine congrArg (· • _) ?_
      refine (intervalProd_mul _ (monotone_vert f (vert_le g _)) (vert_le f _)).symm.trans
        (congrArg _ (intervalProd_congr fun i h1 h2 => ?_))
      have hi : (DeltaN.cut 1).map (marked f) (cell _ i (Nat.lt_succ_of_lt h2)) =
          some (markedCell y) := by
        refine (cut_map_eq_some_iff' _ _ _).2 ?_
        change vert (marked f) (len y) ≤ i ∧ i < vert (marked f) (len y + 1)
        rw [vert_marked f le_rfl, vert_marked_last]
        exact ⟨h1, Nat.lt_succ_of_lt h2⟩
      have hk' : (DeltaN.cut 1).map (marked g) (markedCell y) = some k :=
        (cut_marked_markedCell g).trans (congrArg some (Fin.ext (hk.symm : len z = (k : ℕ))))
      exact (slotFactor_eq (f ≫ g) k a (cell _ i (Nat.lt_succ_of_lt h2)) h2 (hmap hi hk')).trans
        (slotFactor_eq f (markedCell y) (fun i' hi' => a i' (hmap hi' hk'))
          (cell _ i (Nat.lt_succ_of_lt h2)) h2 hi).symm

/-! ### Leaving out the marked member -/

/-- The map of vertices of the inclusion that leaves out the marked vertex is the identity. -/
theorem vert_skipMarked (x : (DeltaN.{1} 1)ᵒᵖ) {j : ℕ} (hj : j ≤ len x) :
    vert ((NatTrans.op DeltaN.skipMarked.{1} : DeltaN.addMarked.op ⟶ 𝟭 _).app x) j = j := by
  refine (vert_eq ((NatTrans.op DeltaN.skipMarked.{1} : DeltaN.addMarked.op ⟶ 𝟭 _).app x)
    ⟨j, Nat.lt_succ_of_le hj⟩).trans ?_
  change ((Fin.last (len x + 1)).succAbove ⟨j, Nat.lt_succ_of_le hj⟩ : ℕ) = j
  rw [Fin.succAbove_last_apply, Fin.val_castSucc]

/-- Leaving out the marked vertex sends exactly the cell of the same number to a cell. -/
theorem cut_skipMarked_eq_some_iff (x : (DeltaN.{1} 1)ᵒᵖ)
    (i : Fin ((DeltaN.cut 1).obj (DeltaN.addMarked.{1}.op.obj x)).card)
    (j : Fin ((DeltaN.cut 1).obj x).card) :
    (DeltaN.cut 1).map ((NatTrans.op DeltaN.skipMarked.{1} : DeltaN.addMarked.op ⟶ 𝟭 _).app x) i =
      some j ↔ (i : ℕ) = j := by
  refine (cut_map_eq_some_iff' _ i j).trans ?_
  rw [vert_skipMarked x (cell_lt j).le, vert_skipMarked x (cell_lt j)]
  omega

/-- Leaving out the marked member of the families of the action. -/
noncomputable def forgetX : actionFam M X ⟶ monoidFam M where
  app x := ⟨(DeltaN.cut 1).map ((NatTrans.op DeltaN.skipMarked.{1} :
      DeltaN.addMarked.op ⟶ 𝟭 _).app x), fun j a =>
    (a (cell _ j (Nat.lt_succ_of_lt (cell_lt j)))
      ((cut_skipMarked_eq_some_iff x _ j).2 rfl)).1 (cell_lt j)⟩
  naturality {x y} f := TypeProd.hom_ext
    (((DeltaN.cut 1).map_comp _ _).symm.trans
      ((congrArg (DeltaN.cut 1).map ((NatTrans.op DeltaN.skipMarked.{1} :
        DeltaN.addMarked.op ⟶ 𝟭 _).naturality f)).trans ((DeltaN.cut 1).map_comp _ _)))
    fun j a => by
      change intervalProd (slotFactor f (cell _ j (Nat.lt_succ_of_lt (cell_lt j))) fun i _ => a i _)
          (vert f j) (vert f (j + 1)) =
        intervalProd (factor M f j fun i _ =>
          (a (cell _ i (Nat.lt_succ_of_lt (cell_lt i))) _).1 (cell_lt i))
          (vert f j) (vert f (j + 1))
      refine intervalProd_congr fun i h1 h2 => ?_
      have hi : i < len x := h2.trans_le (vert_le f _)
      have hij : (DeltaN.cut 1).map (marked f) (cell _ i (Nat.lt_succ_of_lt hi)) =
          some (cell _ j (Nat.lt_succ_of_lt (cell_lt j))) := by
        refine (cut_map_eq_some_iff' _ _ _).2 ?_
        change vert (marked f) j ≤ i ∧ i < vert (marked f) (j + 1)
        rw [vert_marked f (cell_lt j).le, vert_marked f (cell_lt j)]
        exact ⟨h1, h2⟩
      refine (slotFactor_eq f _ _ (cell _ i (Nat.lt_succ_of_lt hi)) hi hij).trans ?_
      refine Eq.trans ?_ (dif_pos (c := ∃ h : i < len x, (DeltaN.cut 1).map f (cell x i h) = some j)
        ⟨hi, (cut_map_eq_some_iff' f _ j).2 ⟨h1, h2⟩⟩).symm
      rfl

/-- Leaving out the marked member is a bijection at each cell. -/
theorem bijective_forgetX_map (x : (DeltaN.{1} 1)ᵒᵖ) (j : Fin ((DeltaN.cut 1).obj x).card) :
    Function.Bijective (((forgetX M X).app x).map j) :=
  bijective_of_unique (cell _ j (Nat.lt_succ_of_lt (cell_lt j)))
    ((cut_skipMarked_eq_some_iff x _ j).2 rfl)
    (fun i hi => Fin.ext ((cut_skipMarked_eq_some_iff x i j).1 hi))
    (slotEquivFactor (cell_lt j)) (Equiv.bijective _) _ fun _ => rfl

/-! ### The inclusions that keep the last vertex -/

/-- An inclusion of an interval that keeps the last vertex stays one with the marked vertex
added. -/
theorem isInertMap_marked {f : x ⟶ y} (hf : IsInertMap (f.unop 0))
    (hl : (f.unop 0).toOrderHom (Fin.last _) = Fin.last _) {j : ℕ} (hj : j ≤ len y) :
    vert (marked f) (j + 1) = vert (marked f) j + 1 := by
  rcases hj.lt_or_eq with hj | rfl
  · rw [vert_marked f hj.le, vert_marked f hj]
    exact vert_succ_of_isInert f hf hj
  · rw [vert_marked_last, vert_marked f le_rfl]
    exact congrArg (· + 1) ((congrArg Fin.val hl).symm.trans (vert_eq f (Fin.last _)).symm)

/-- On an inclusion of an interval that keeps the last vertex the maps of the families of the
action are bijections. -/
theorem bijective_actionFam_map {f : x ⟶ y} (hf : IsInertMap (f.unop 0))
    (hl : (f.unop 0).toOrderHom (Fin.last _) = Fin.last _)
    (j : Fin ((DeltaN.cut 1).obj (DeltaN.addMarked.{1}.op.obj y)).card) :
    Function.Bijective (((actionFam M X).map f).map j) := by
  have hlast : vert f (len y) = len x := (vert_eq f (Fin.last _)).trans (congrArg Fin.val hl)
  have hle : (j : ℕ) ≤ len y := Nat.le_of_lt_succ (cell_lt j)
  have hs := isInertMap_marked hf hl hle
  have hlt : vert (marked f) j < len x + 1 := by
    have h := vert_le (marked f) (j + 1)
    rw [hs, len_addMarked] at h
    omega
  have hi : (DeltaN.cut 1).map (marked f) (cell _ (vert (marked f) j) hlt) = some j :=
    (cut_map_eq_some_iff' _ _ j).2 ⟨le_rfl, hs ▸ Nat.lt_succ_self _⟩
  have huniq : ∀ i, (DeltaN.cut 1).map (marked f) i = some j →
      i = cell _ (vert (marked f) j) hlt := fun i hi' => by
    have h := (cut_map_eq_some_iff' _ i j).1 hi'
    rw [hs] at h
    exact Fin.ext (le_antisymm (Nat.le_of_lt_succ h.2) h.1)
  rcases hle.lt_or_eq with hj | hj
  · have hv : vert (marked f) j = vert f j := vert_marked f hj.le
    have hlt' : vert (marked f) j < len x := by
      have h1 := vert_le f (j + 1)
      rw [vert_succ_of_isInert f hf hj] at h1
      omega
    refine bijective_of_unique (P := fun i => (DeltaN.cut 1).map (marked f) i = some j) _ hi huniq
      ((slotEquivFactor hlt').trans (slotEquivFactor hj).symm) (Equiv.bijective _) _ fun a => ?_
    refine (slotEquivFactor hj).injective
      (Eq.trans ?_ ((slotEquivFactor hj).apply_symm_apply _).symm)
    change intervalProd (slotFactor f j a) (vert f j) (vert f (j + 1)) = _
    rw [vert_succ_of_isInert f hf hj, intervalProd_succ_self, ← hv]
    exact slotFactor_eq f j a (cell _ (vert (marked f) j) hlt) hlt' hi
  · obtain rfl : j = markedCell y := Fin.ext hj
    have huniq' : ∀ i, (DeltaN.cut 1).map (marked f) i = some (markedCell y) → i = markedCell x :=
      fun i hi' => (huniq i hi').trans (huniq _ (cut_marked_markedCell f)).symm
    refine bijective_of_unique (P := fun i => (DeltaN.cut 1).map (marked f) i = some (markedCell y))
      (markedCell x) (cut_marked_markedCell f) huniq'
      ((slotEquivElement (len x)).trans (slotEquivElement (len y)).symm) (Equiv.bijective _) _
      fun a => ?_
    refine (slotEquivElement (len y)).injective
      (Eq.trans ?_ ((slotEquivElement (len y)).apply_symm_apply _).symm)
    change intervalProd (slotFactor f (markedCell y) a) (vert f (len y)) (len x) •
      slotEquivElement (len x) (a (markedCell x) (cut_marked_markedCell f)) = _
    rw [hlast, intervalProd_self, one_smul]

end FoundationalLemmas.MonoidAction
