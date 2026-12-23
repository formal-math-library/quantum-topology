import Canon.Other.Proofs.FactorizationHomology.Balanced
import Canon.Other.Proofs.Lemmas.Category.Pattern.Slots.ListBlock

/-!
# Lists of discs after splitting, forgetting and renumbering

A list of discs gives one of the discs in which the first is split into two neighbours, or left
out. Their products of the objects in the discs are identified with those of the merged tuple,
respectively of the tuple with the unit first, naturally and compatibly with positive braids.

## Main definitions

* `Canon.DiscTuple.blocksListIso`: discs which consist of blocks of discs;
* `Canon.DiscTuple.mergeListIso`: the split first disc;
* `Canon.DiscTuple.addUnitListIso`: the first disc left out;
* `Canon.DiscTuple.relabelListIso`: the discs renumbered.

## Main results

* `Canon.DiscTuple.positiveBraid_blocksListIso`: crossings of blocks;
* `Canon.DiscTuple.twist_mergeListIso`: a full turn of the split first disc.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.DiscTuple

universe v u

variable (A : Type u) [Category.{v} A] [MonoidalCategory A] {r : ℕ}

/-- The discs of which the discs consist after the first is split. -/
def mergeBlocks (r : ℕ) : Fin (r + 1) → List (Fin (r + 2)) :=
  Fin.cases [0, 1] fun i => [i.succ.succ]

/-- The discs of which the discs consist after the first is left out. -/
def addUnitBlocks (r : ℕ) : Fin (r + 1) → List (Fin r) :=
  Fin.cases [] fun i => [i]

/-- Splitting the first disc keeps a list free of repetition. -/
theorem nodup_flatMap_mergeBlocks {L : List (Fin (r + 1))} (hL : L.Nodup) :
    (L.flatMap (mergeBlocks r)).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun b _ => ?_, hL.imp fun {a b} hab x ha hb => hab ?_⟩
  · induction b using Fin.cases <;> simp [mergeBlocks]
  · induction a using Fin.cases <;> induction b using Fin.cases <;>
      simp only [mergeBlocks, Fin.cases_zero, Fin.cases_succ, List.mem_cons, List.not_mem_nil,
        or_false] at ha hb <;> simp only [Fin.ext_iff, Fin.val_succ, Fin.val_zero, Fin.val_one]
        at ha hb ⊢ <;> omega

/-- The discs of which the discs consist when they are renumbered. -/
def relabelBlocks (τ : Equiv.Perm (Fin r)) : Fin r → List (Fin r) :=
  fun b => [τ b]

variable {A} {r' : ℕ}

/-- A list of blocks of discs is the list for the tuple of the products over the blocks. -/
def blocksListIso {B : Fin r → List (Fin r')} {G : (Fin r' → A) ⥤ (Fin r → A)}
    (e : ∀ b, tensorListFunctor A (B b) ≅ G ⋙ Pi.eval (fun _ => A) b) (L : List (Fin r)) :
    tensorListFunctor A (L.flatMap B) ≅ G ⋙ tensorListFunctor A L :=
  NatIso.ofComponents (fun X => tensorListBlockIso X B (fun b => (e b).app X) L)
    fun {X Y} η => tensorListBlockIso_naturality B (fun b => (e b).app X)
      (fun b => (e b).app Y) η (G.map η) (fun b => (e b).hom.naturality η) L

variable (A)

/-- The products over the discs of which the discs consist after the first is split. -/
def mergeBlockIso : ∀ b,
    tensorListFunctor A (mergeBlocks r b) ≅ merge A r ⋙ Pi.eval (fun _ => A) b :=
  Fin.cases
    (NatIso.ofComponents (fun X => whiskerLeftIso (X 0) (ρ_ (X 1))) fun {X Y} η =>
      show (η 0 ⊗ₘ (η 1 ⊗ₘ 𝟙 (𝟙_ A))) ≫ Y 0 ◁ (ρ_ (Y 1)).hom =
          X 0 ◁ (ρ_ (X 1)).hom ≫ (η 0 ⊗ₘ η 1) by
        rw [tensorHom_comp_whiskerLeft, whiskerLeft_comp_tensorHom, tensorHom_id,
          rightUnitor_naturality])
    fun i => NatIso.ofComponents (fun X => ρ_ (X i.succ.succ)) fun η =>
      show (η i.succ.succ ⊗ₘ 𝟙 (𝟙_ A)) ≫ (ρ_ _).hom = (ρ_ _).hom ≫ η i.succ.succ by
        rw [tensorHom_id, rightUnitor_naturality]

/-- The products over the discs of which the discs consist after the first is left out. -/
def addUnitBlockIso : ∀ b,
    tensorListFunctor A (addUnitBlocks r b) ≅ addUnit A r ⋙ Pi.eval (fun _ => A) b :=
  Fin.cases (NatIso.ofComponents (fun _ => Iso.refl (𝟙_ A)) fun _ => rfl)
    fun i => NatIso.ofComponents (fun X => ρ_ (X i)) fun η =>
      show (η i ⊗ₘ 𝟙 (𝟙_ A)) ≫ (ρ_ _).hom = (ρ_ _).hom ≫ η i by
        rw [tensorHom_id, rightUnitor_naturality]

/-- The products over the discs of which the renumbered discs consist. -/
def relabelBlockIso (τ : Equiv.Perm (Fin r)) (b : Fin r) :
    tensorListFunctor A (relabelBlocks τ b) ≅ relabel A τ ⋙ Pi.eval (fun _ => A) b :=
  NatIso.ofComponents (fun X => ρ_ (X (τ b))) fun η =>
    show (η (τ b) ⊗ₘ 𝟙 (𝟙_ A)) ≫ (ρ_ _).hom = (ρ_ _).hom ≫ η (τ b) by
      rw [tensorHom_id, rightUnitor_naturality]

/-- A list of discs with the first one split is the list for the merged tuple. -/
abbrev mergeListIso (L : List (Fin (r + 1))) :
    tensorListFunctor A (L.flatMap (mergeBlocks r)) ≅ merge A r ⋙ tensorListFunctor A L :=
  blocksListIso (mergeBlockIso A) L

/-- A list of discs with the first one left out is the list for the tuple with the unit first. -/
abbrev addUnitListIso (L : List (Fin (r + 1))) :
    tensorListFunctor A (L.flatMap (addUnitBlocks r)) ≅ addUnit A r ⋙ tensorListFunctor A L :=
  blocksListIso (addUnitBlockIso A) L

/-- A renumbered list of discs is the list for the renumbered tuple. -/
abbrev relabelListIso (τ : Equiv.Perm (Fin r)) (L : List (Fin r)) :
    tensorListFunctor A (L.flatMap (relabelBlocks τ)) ≅ relabel A τ ⋙ tensorListFunctor A L :=
  blocksListIso (relabelBlockIso A τ) L

variable {A}

/-- The split first disc in front. -/
theorem mergeListIso_zero_cons (L : List (Fin (r + 1))) (X : Fin (r + 2) → A) :
    (mergeListIso A (0 :: L)).hom.app X =
      (α_ (X 0) (X 1) (tensorList X (L.flatMap (mergeBlocks r)))).inv ≫
        (X 0 ⊗ X 1) ◁ (mergeListIso A L).hom.app X := by
  have key {R R' x y : A} (i : R ⟶ R') :
      (x ◁ (y ◁ (λ_ R).inv ≫ (α_ y (𝟙_ A) R).inv) ≫ (α_ x (y ⊗ 𝟙_ A) R).inv) ≫
        ((x ◁ (ρ_ y).hom) ⊗ₘ i) = (α_ x y R).inv ≫ (x ⊗ y) ◁ i := by
    rw [tensorHom_def]; monoidal
  exact (tensorListBlockIso_cons X _ _ 0 L).trans (key _)

/-- Another disc in front. -/
theorem mergeListIso_succ_cons (i : Fin r) (L : List (Fin (r + 1))) (X : Fin (r + 2) → A) :
    (mergeListIso A (i.succ :: L)).hom.app X =
      X i.succ.succ ◁ (mergeListIso A L).hom.app X := by
  have key {R R' x : A} (g : R ⟶ R') :
      (x ◁ (λ_ R).inv ≫ (α_ x (𝟙_ A) R).inv) ≫ ((ρ_ x).hom ⊗ₘ g) = x ◁ g := by
    rw [tensorHom_def]; monoidal
  exact (tensorListBlockIso_cons X _ _ i.succ L).trans (key _)

variable [BraidedCategory A]

/-- Lists of blocks commute with positive braids. -/
theorem positiveBraid_blocksListIso {r' : ℕ} {B : Fin r → List (Fin r')}
    {G : (Fin r' → A) ⥤ (Fin r → A)}
    (e : ∀ b, tensorListFunctor A (B b) ≅ G ⋙ Pi.eval (fun _ => A) b) {L M : List (Fin r)}
    (hL : L.Nodup) (hB : (L.flatMap B).Nodup) (h : L.Perm M)
    (h' : (L.flatMap B).Perm (M.flatMap B)) (X : Fin r' → A) :
    (positiveBraid X h').hom ≫ (blocksListIso e M).hom.app X =
      (blocksListIso e L).hom.app X ≫ (positiveBraid (G.obj X) h).hom :=
  positiveBraid_blockIso X B _ hL hB h h'

/-- A full turn of the split first disc: the double braiding of its parts, then their twists. -/
theorem twist_mergeListIso [BalancedBraided A] (L : List (Fin (r + 1))) (X : Fin (r + 2) → A) :
    (mergeListIso A (0 :: L)).hom.app X ≫
        (BalancedBraided.twist (X 0 ⊗ X 1)).hom ▷ tensorList ((merge A r).obj X) L =
      ((braidingFront (X 0) (X 1) (tensorList X (L.flatMap (mergeBlocks r)))).hom ≫
          (braidingFront (X 1) (X 0) (tensorList X (L.flatMap (mergeBlocks r)))).hom) ≫
        ((BalancedBraided.twist (X 0)).hom ⊗ₘ ((BalancedBraided.twist (X 1)).hom ⊗ₘ
          𝟙 (tensorList X (L.flatMap (mergeBlocks r))))) ≫
        (mergeListIso A (0 :: L)).hom.app X := by
  rw [mergeListIso_zero_cons]
  have key {x y R R' : A} (i : R ⟶ R') :
      ((α_ x y R).inv ≫ (x ⊗ y) ◁ i) ≫ (BalancedBraided.twist (x ⊗ y)).hom ▷ R' =
        ((braidingFront x y R).hom ≫ (braidingFront y x R).hom) ≫
          ((BalancedBraided.twist x).hom ⊗ₘ ((BalancedBraided.twist y).hom ⊗ₘ 𝟙 R)) ≫
          (α_ x y R).inv ≫ (x ⊗ y) ◁ i := by
    rw [associator_inv_naturality_assoc, Category.assoc, whisker_exchange,
      BalancedBraided.twist_tensor, comp_whiskerRight, comp_whiskerRight, tensorHom_id]
    simp [braidingFront]
  exact key _

end Canon.DiscTuple

end
