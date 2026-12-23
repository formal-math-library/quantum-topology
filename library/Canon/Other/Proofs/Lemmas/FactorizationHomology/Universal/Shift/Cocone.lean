import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Shift.Motions
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Transformations

/-!
# The shifted cocone

Joining a disc labelled by an object in front makes a cocone, functorially in the label and, family
by family, linearly and preserving colimits in it.

## Main definitions

* `Canon.DiscJoining.shiftCocone`: the shifted cocone.
* `Canon.DiscJoining.shiftFunctor`: the shifted cocones as a functor of the label.
-/

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace Canon

universe w v u vE uE uS uU

namespace DiscTuple

variable {A : Type u} [Category.{v} A] {r : ℕ}

theorem eqToHom_conj {a a' a'' b b' b'' : A} (f : a' ⟶ b') (p : a = a') (q : b' = b)
    (q' : b = b'') (p' : a = a'') (s : a'' = a') (t : b' = b'') :
    eqToHom p ≫ f ≫ eqToHom q ≫ eqToHom q' = eqToHom p' ≫ eqToHom s ≫ f ≫ eqToHom t := by
  subst p q q' p'
  simp

theorem eqToHom_conj_plain {a a' b b' : A} (f : a' ⟶ b') (p : a = a') (q : b' = b) (q' : b = b') :
    eqToHom p ≫ f ≫ eqToHom q ≫ eqToHom q' = eqToHom p ≫ f := by
  subst p q
  simp

theorem update_cons_succ (α : A) (X : Fin r → A) (i : Fin r) (x : A) (j : Fin (r + 1)) :
    (update (Fin.cons α X : Fin (r + 1) → A) i.succ).obj x j =
      ((prepend A r).obj α).obj ((update X i).obj x) j := by
  induction j using Fin.cases with
  | zero => simp [update, prepend, (Fin.succ_ne_zero i).symm]
  | succ j => by_cases h : j = i <;> simp [update, prepend, h]

theorem update_cons_zero (α : A) (X : Fin r → A) (x : A) (j : Fin (r + 1)) :
    (update (Fin.cons α X : Fin (r + 1) → A) 0).obj x j = ((prepend A r).flip.obj X).obj x j := by
  induction j using Fin.cases with
  | zero => simp [update, prepend]
  | succ j => simp [update, prepend, Fin.succ_ne_zero j]

/-- Changing an entry behind the first is changing it in the tuple behind. -/
def updatePrependIso (α : A) (X : Fin r → A) (i : Fin r) :
    update (Fin.cons α X : Fin (r + 1) → A) i.succ ≅ update X i ⋙ (prepend A r).obj α :=
  NatIso.ofComponents (fun x => Pi.isoMk fun j => eqToIso (update_cons_succ α X i x j))
    fun {x y} f => by
      funext j
      induction j using Fin.cases with
      | zero =>
        show _ ≫ eqToHom (update_cons_succ α X i y 0) =
          eqToHom (update_cons_succ α X i x 0) ≫ 𝟙 α
        simp [update, (Fin.succ_ne_zero i).symm]
        exact (eqToHom_trans _ _).trans (Category.comp_id _).symm
      | succ j =>
        show _ ≫ eqToHom (update_cons_succ α X i y j.succ) =
          eqToHom (update_cons_succ α X i x j.succ) ≫ (update X i).map f j
        by_cases h : j = i
        · subst h
          simp [update]
          exact eqToHom_conj f _ _ _ _ _ _
        · simp [update, h]
          exact (eqToHom_trans _ _).trans (eqToHom_trans _ _).symm

/-- Changing the first entry is putting it in front. -/
def updateFlipIso (α : A) (X : Fin r → A) :
    update (Fin.cons α X : Fin (r + 1) → A) 0 ≅ (prepend A r).flip.obj X :=
  NatIso.ofComponents (fun x => Pi.isoMk fun j => eqToIso (update_cons_zero α X x j))
    fun {x y} f => by
      funext j
      induction j using Fin.cases with
      | zero =>
        show _ ≫ eqToHom (update_cons_zero α X y 0) = eqToHom (update_cons_zero α X x 0) ≫ f
        simp [update]
        exact eqToHom_conj_plain f _ _ _
      | succ j =>
        show _ ≫ eqToHom (update_cons_zero α X y j.succ) =
          eqToHom (update_cons_zero α X x j.succ) ≫ 𝟙 (X j)
        simp [update, Fin.succ_ne_zero j]
        exact (eqToHom_trans _ _).trans (Category.comp_id _).symm

end DiscTuple

namespace DiscJoining

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]
  {S : Type uS} [TopologicalSpace S] {o : SurfaceOrientation S}
  {U : Type uU} [TopologicalSpace U] {o' : SurfaceOrientation U}
  (I : DiscJoining o' o) (σ : DiscCocone k A E o)

theorem shift_additive (α : A) {r : ℕ} (e : DiscEmbeddings o' r) (X : Fin r → A) (i : Fin r) :
    (DiscTuple.update X i ⋙ (shiftValue I σ α r).obj ⟨e⟩).Additive :=
  haveI := σ.additive (I.join r e) (Fin.cons α X) i.succ
  Functor.additive_of_iso
    (Functor.isoWhiskerRight (DiscTuple.updatePrependIso α X i)
        ((σ.value (r + 1)).obj ⟨I.join r e⟩))

/-- The cocone with the disc of a joining, labelled by `α`, in front. -/
def shiftCocone (α : A) : DiscCocone k A E o' where
  value := shiftValue I σ α
  relabel := shiftRelabel I σ α
  fuse := shiftFuse I σ α
  unit := shiftUnit I σ α
  preservesColimits e X i :=
    haveI := σ.preservesColimits (I.join _ e) (Fin.cons α X) i.succ
    preservesColimits_of_natIso
      (Functor.isoWhiskerRight (DiscTuple.updatePrependIso α X i) ((σ.value _).obj ⟨I.join _ e⟩))
  additive := shift_additive I σ α
  linear e X i :=
    haveI := σ.additive (I.join _ e) (Fin.cons α X) i.succ
    haveI := σ.linear (I.join _ e) (Fin.cons α X) i.succ
    Functor.linear_of_iso k
      (Functor.isoWhiskerRight (DiscTuple.updatePrependIso α X i) ((σ.value _).obj ⟨I.join _ e⟩))
  relabel_one := shift_relabel_one I σ α
  relabel_mul := shift_relabel_mul I σ α
  fuse_relabel := shift_fuse_relabel I σ α
  unit_relabel := shift_unit_relabel I σ α
  fuse_fuse := shift_fuse_fuse I σ α
  unit_unit := shift_unit_unit I σ α
  fuse_unit := shift_fuse_unit I σ α
  fuse_assoc := shift_fuse_assoc I σ α
  fuse_unit_left := shift_fuse_unit_left I σ α
  fuse_unit_right := shift_fuse_unit_right I σ α
  fuse_braiding := shift_fuse_braiding I σ α
  turn_twist := shift_turn_twist I σ α

/-- A map of labels as a transformation of the shifted cocones. -/
def shiftMap {α β : A} (f : α ⟶ β) : (shiftCocone I σ α).Transformation (shiftCocone I σ β) where
  app r := Functor.whiskerLeft (FundamentalGroupoid.map (I.join r) ⋙ σ.value (r + 1))
    ((Functor.whiskeringLeft _ _ E).map ((DiscTuple.prepend A r).map f))
  relabel_comm {r} τ := by
    ext e X
    exact (σ.move_natural (fixFirst τ) _ _ _ (((DiscTuple.prepend A r).map f).app X)
      (((DiscTuple.prepend A r).map f).app (X ∘ τ))
      (Fin.cases ((Category.comp_id _).trans (Category.id_comp _).symm) fun _ =>
        (Category.comp_id _).trans (Category.id_comp _).symm)).symm
  fuse_comm r := by
    ext e X
    let g : (Fin.cons (X 0) (Fin.cons (X 1) (Fin.cons α fun i => X i.succ.succ)) :
        Fin (r + 3) → A) ⟶ Fin.cons (X 0) (Fin.cons (X 1) (Fin.cons β fun i => X i.succ.succ)) :=
      Fin.cases (𝟙 _) (Fin.cases (𝟙 _) (Fin.cases f fun _ => 𝟙 _))
    show (_ ≫ _ ≫ _) ≫ _ = _ ≫ _ ≫ _ ≫ _
    refine Eq.symm ((comp_square (σ.move_natural (rotateThree r) (I.join_pair e.as) _
      (cons_split β X) g (((DiscTuple.prepend A (r + 2)).map f).app X) ?_) ?_).trans
      (Category.assoc _ _ _).symm)
    · refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => ?_)) <;>
        exact (Category.comp_id _).trans (Category.id_comp _).symm
    refine (comp_square (((σ.fuse (r + 1)).hom.app ⟨_⟩).naturality g)
      (σ.move_natural (swapFirst r) rfl _ (merge_split β X)
        (((DiscTuple.prepend A (r + 1)).map f).app ((DiscTuple.merge A r).obj X)) _ ?_)).trans
      (Category.assoc _ _ _).symm
    refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_)
    · exact (congrArg (· ≫ 𝟙 _) (MonoidalCategory.id_tensorHom_id (X 0) (X 1))).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm)
    all_goals exact (Category.comp_id _).trans (Category.id_comp _).symm
  unit_comm r := by
    ext e X
    let g := ((DiscTuple.prepend A r).map f).app X
    show (_ ≫ _ ≫ _) ≫ _ = _ ≫ _ ≫ _ ≫ _
    refine Eq.symm ((comp_square (σ.value.cast_natural (I.join_drop e.as) g) ?_).trans
      (Category.assoc _ _ _).symm)
    refine (comp_square (((σ.unit (r + 1)).hom.app ⟨_⟩).naturality g)
      (σ.move_natural (swapFirst r) rfl _ (cons_addUnit β X)
        (((DiscTuple.prepend A (r + 1)).map f).app ((DiscTuple.addUnit A r).obj X)) _ ?_)).trans
      (Category.assoc _ _ _).symm
    refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) <;>
      exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The shifted cocones, as a functor of the label of the joined disc. -/
def shiftFunctor : A ⥤ DiscCoconeCat k A E o' where
  obj α := ⟨shiftCocone I σ α⟩
  map f := shiftMap I σ f
  map_id α := DiscCocone.Transformation.ext (funext fun r => by
    show Functor.whiskerLeft _ _ = _
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Functor.whiskerLeft_id']
    rfl)
  map_comp f g := DiscCocone.Transformation.ext (funext fun r => by
    show Functor.whiskerLeft _ _ = _
    rw [Functor.map_comp, Functor.map_comp, Functor.whiskerLeft_comp]
    rfl)

/-- A value is additive in the label of the joined disc. -/
theorem join_additive {r : ℕ} (e : DiscEmbeddings o' r) (X : Fin r → A) :
    ((DiscTuple.prepend A r).flip.obj X ⋙ (σ.value (r + 1)).obj ⟨I.join r e⟩).Additive :=
  haveI := σ.additive (I.join r e) (Fin.cons (𝟙_ A) X) 0
  Functor.additive_of_iso
    (Functor.isoWhiskerRight (DiscTuple.updateFlipIso (𝟙_ A) X) ((σ.value _).obj ⟨I.join r e⟩))

/-- A value is linear in the label of the joined disc. -/
theorem join_linear {r : ℕ} (e : DiscEmbeddings o' r) (X : Fin r → A) :
    haveI := join_additive I σ e X
    ((DiscTuple.prepend A r).flip.obj X ⋙ (σ.value (r + 1)).obj ⟨I.join r e⟩).Linear k :=
  haveI := σ.additive (I.join r e) (Fin.cons (𝟙_ A) X) 0
  haveI := σ.linear (I.join r e) (Fin.cons (𝟙_ A) X) 0
  Functor.linear_of_iso k
    (Functor.isoWhiskerRight (DiscTuple.updateFlipIso (𝟙_ A) X) ((σ.value _).obj ⟨I.join r e⟩))

/-- A value preserves colimits in the label of the joined disc. -/
theorem join_preservesColimits {r : ℕ} (e : DiscEmbeddings o' r) (X : Fin r → A) :
    PreservesColimitsOfSize.{v, v}
      ((DiscTuple.prepend A r).flip.obj X ⋙ (σ.value (r + 1)).obj ⟨I.join r e⟩) :=
  haveI := σ.preservesColimits (I.join r e) (Fin.cons (𝟙_ A) X) 0
  preservesColimits_of_natIso
    (Functor.isoWhiskerRight (DiscTuple.updateFlipIso (𝟙_ A) X) ((σ.value _).obj ⟨I.join r e⟩))

end DiscJoining

end Canon

end
