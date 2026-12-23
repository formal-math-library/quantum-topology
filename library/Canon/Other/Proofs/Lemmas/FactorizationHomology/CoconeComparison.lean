import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.IsotopyNatural

/-!
# Comparisons of the values of two cocones

Maps of the values of two cocones at all families of discs, not yet natural in isotopies.
Operations of the two cocones are comparable when they commute with these maps. The laws of cocones
give comparable operations from comparable ones.

## Main definitions

* `Canon.DiscCocone.Comparable`: operations which commute with the comparisons.
* `Canon.DiscCocone.comparablePaths`: the classes of isotopies which do.

## Main results

* `Canon.DiscCocone.Comparable.map`, `Canon.DiscCocone.Comparable.transfer`: naturality in
  isotopies carries comparability.
* `Canon.DiscCocone.comparable_fullTurn`, `Canon.DiscCocone.comparable_halfTurn`,
  `Canon.DiscCocone.comparable_fuse_of_assoc`: the laws of the twist, the braiding and the
  associator.
-/

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace Canon.DiscCocone

universe w v u uE uM

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{v} E] [Preadditive E] [Linear k E]
  {M : Type uM} [TopologicalSpace M] {o : SurfaceOrientation M} {σ σ' : DiscCocone k A E o}
  (C : ∀ r (x : FundamentalGroupoid (DiscEmbeddings o r)),
    (σ.value r).obj x ⟶ (σ'.value r).obj x)

/-- Operations of the two cocones which commute with the comparisons. -/
def Comparable {r s : ℕ} {e : DiscEmbeddings o r} {e' : DiscEmbeddings o s} {X : Fin r → A}
    {X' : Fin s → A} (α : σ.value.obj e X ≅ σ.value.obj e' X')
    (α' : σ'.value.obj e X ≅ σ'.value.obj e' X') : Prop :=
  α.hom ≫ (C s ⟨e'⟩).app X' = (C r ⟨e⟩).app X ≫ α'.hom

/-- The classes of isotopies whose transports commute with the comparisons. -/
def comparablePaths (r : ℕ) : MorphismProperty (FundamentalGroupoid (DiscEmbeddings o r)) :=
  fun x y p => (σ.value r).map p ≫ C r y = C r x ≫ (σ'.value r).map p

instance (r : ℕ) : (comparablePaths C r).IsMultiplicative where
  id_mem x := by simp [comparablePaths]
  comp_mem p q hp hq := by
    simp only [comparablePaths, Functor.map_comp, Category.assoc] at *
    rw [hq, reassoc_of% hp]

theorem comparablePaths_inv {r : ℕ} {x y : FundamentalGroupoid (DiscEmbeddings o r)} (p : x ⟶ y)
    (h : comparablePaths C r p) : comparablePaths C r (Groupoid.inv p) := by
  simp only [comparablePaths, Groupoid.inv_eq_inv, Functor.map_inv, IsIso.inv_comp_eq] at *
  rw [reassoc_of% h, IsIso.hom_inv_id, Category.comp_id]

variable {C} {q r s t : ℕ}

namespace Comparable

variable {e : DiscEmbeddings o r} {e' : DiscEmbeddings o s} {e'' : DiscEmbeddings o t}
  {X : Fin r → A} {X' : Fin s → A} {X'' : Fin t → A} {α : σ.value.obj e X ≅ σ.value.obj e' X'}
  {α' : σ'.value.obj e X ≅ σ'.value.obj e' X'} {β : σ.value.obj e' X' ≅ σ.value.obj e'' X''}
  {β' : σ'.value.obj e' X' ≅ σ'.value.obj e'' X''}

/-- Composites of comparable operations are comparable. -/
theorem trans (hα : Comparable C α α') (hβ : Comparable C β β') :
    Comparable C (α ≪≫ β) (α' ≪≫ β') := by
  simp only [Comparable, Iso.trans_hom, Category.assoc] at *
  rw [hβ, reassoc_of% hα]

/-- Inverses of comparable operations are comparable. -/
theorem symm (hα : Comparable C α α') : Comparable C α.symm α'.symm := by
  simp only [Comparable, Iso.symm_hom] at *
  rw [Iso.inv_comp_eq, reassoc_of% hα, Iso.hom_inv_id, Category.comp_id]

/-- A factor of a comparable composite is comparable when the other one is. -/
theorem of_trans_left (h : Comparable C (α ≪≫ β) (α' ≪≫ β')) (hα : Comparable C α α') :
    Comparable C β β' := by
  simpa using hα.symm.trans h

/-- A factor of a comparable composite is comparable when the other one is. -/
theorem of_trans_right (h : Comparable C (α ≪≫ β) (α' ≪≫ β')) (hβ : Comparable C β β') :
    Comparable C α α' := by
  simpa using h.trans hβ.symm

/-- Operations equal to comparable ones are comparable. -/
theorem of_eq {α₁ : σ.value.obj e X ≅ σ.value.obj e' X'}
    {α₁' : σ'.value.obj e X ≅ σ'.value.obj e' X'} (h : α₁ = α) (h' : α₁' = α')
    (hα : Comparable C α α') : Comparable C α₁ α₁' := by
  subst h h'
  exact hα

end Comparable

/-- Identifications are comparable. -/
theorem comparable_cast {e e' : DiscEmbeddings o r} {X X' : Fin r → A} (he : e = e')
    (hX : X = X') : Comparable C (σ.value.cast he hX) (σ'.value.cast he hX) := by
  subst he hX
  simp [Comparable, DiscValue.cast]

/-- Isomorphisms of the labels are comparable. -/
theorem comparable_mapIso (e : DiscEmbeddings o r) {X X' : Fin r → A} (f : X ≅ X') :
    Comparable C (σ.value.mapIso e f) (σ'.value.mapIso e f) :=
  (C r ⟨e⟩).naturality f.hom

theorem comparablePaths_iff {e e' : DiscEmbeddings o r} (p : Path e e') :
    comparablePaths C r (show FundamentalGroupoid.mk e ⟶ ⟨e'⟩ from
        Path.Homotopic.Quotient.mk p) ↔
      ∀ X, Comparable C (σ.value.transport p X) (σ'.value.transport p X) :=
  ⟨fun (h : _ = _) X => congr_app h X, fun h => NatTrans.ext (funext fun X => h X)⟩

section Natural

variable {f : C(DiscEmbeddings o r, DiscEmbeddings o s)}
  {g : C(DiscEmbeddings o r, DiscEmbeddings o t)} {X : Fin s → A} {Y : Fin t → A}
  {α : ∀ e, σ.value.obj (f e) X ≅ σ.value.obj (g e) Y}
  {α' : ∀ e, σ'.value.obj (f e) X ≅ σ'.value.obj (g e) Y}
  (hα : DiscValue.IsIsotopyNatural f g α) (hα' : DiscValue.IsIsotopyNatural f g α')
  {e e' : DiscEmbeddings o r} (p : Path e e')

include hα hα'

/-- Where natural operations are comparable at both ends of an isotopy, the two transports are
comparable together. -/
theorem Comparable.map (h : Comparable C (α e) (α' e)) (h' : Comparable C (α e') (α' e'))
    (hg : Comparable C (σ.value.transport (p.map g.continuous) Y)
      (σ'.value.transport (p.map g.continuous) Y)) :
    Comparable C (σ.value.transport (p.map f.continuous) X)
      (σ'.value.transport (p.map f.continuous) X) := by
  refine Comparable.of_trans_right (β := α e') (β' := α' e') ?_ h'
  have h₁ : σ.value.transport (p.map f.continuous) X ≪≫ α e' =
      α e ≪≫ σ.value.transport (p.map g.continuous) Y := Iso.ext (hα p)
  have h₂ : σ'.value.transport (p.map f.continuous) X ≪≫ α' e' =
      α' e ≪≫ σ'.value.transport (p.map g.continuous) Y := Iso.ext (hα' p)
  rw [h₁, h₂]
  exact h.trans hg

/-- Natural operations comparable at the start of an isotopy with comparable transports are
comparable at its end. -/
theorem Comparable.transfer (h : Comparable C (α e) (α' e))
    (hf : Comparable C (σ.value.transport (p.map f.continuous) X)
      (σ'.value.transport (p.map f.continuous) X))
    (hg : Comparable C (σ.value.transport (p.map g.continuous) Y)
      (σ'.value.transport (p.map g.continuous) Y)) :
    Comparable C (α e') (α' e') := by
  refine Comparable.of_trans_left (α := σ.value.transport (p.map f.continuous) X)
    (α' := σ'.value.transport (p.map f.continuous) X) ?_ hf
  have h₁ : σ.value.transport (p.map f.continuous) X ≪≫ α e' =
      α e ≪≫ σ.value.transport (p.map g.continuous) Y := Iso.ext (hα p)
  have h₂ : σ'.value.transport (p.map f.continuous) X ≪≫ α' e' =
      α' e ≪≫ σ'.value.transport (p.map g.continuous) Y := Iso.ext (hα' p)
  rw [h₁, h₂]
  exact h.trans hg

end Natural

variable (C)

/-- Renumbering at a family of discs is comparable. -/
def ComparableRelabel (τ : Equiv.Perm (Fin r)) (e : DiscEmbeddings o r) : Prop :=
  ∀ X, Comparable C (DiscValue.relabelAt (σ.relabel τ) e X)
    (DiscValue.relabelAt (σ'.relabel τ) e X)

/-- Splitting at a family of discs is comparable. -/
def ComparableFuse (e : DiscEmbeddings o (r + 1)) : Prop :=
  ∀ X, Comparable C (DiscValue.fuseAt σ.fuse e X) (DiscValue.fuseAt σ'.fuse e X)

variable {C}

theorem comparableRelabel_one (e : DiscEmbeddings o r) : ComparableRelabel C 1 e := fun X => by
  rw [σ.relabel_one, σ'.relabel_one]
  exact comparable_cast _ _

theorem ComparableRelabel.mul {τ τ' : Equiv.Perm (Fin r)} {e : DiscEmbeddings o r}
    (h : ComparableRelabel C τ e)
    (h' : ComparableRelabel C τ' ((DiscConfiguration.relabel τ).precomp e)) :
    ComparableRelabel C (τ * τ') e := fun X => by
  rw [σ.relabel_mul, σ'.relabel_mul]
  exact (comparable_cast _ _).trans ((h' _).trans (h _))

/-- Splitting after renumberings which fix the first disc. -/
theorem ComparableFuse.relabel {τ : Equiv.Perm (Fin r)} {e : DiscEmbeddings o (r + 1)}
    (h : ComparableFuse C e)
    (h₁ : ComparableRelabel C (fixFirst (fixFirst τ)) ((DiscConfiguration.pair r).precomp e))
    (h₂ : ComparableRelabel C (fixFirst τ) e) :
    ComparableFuse C ((DiscConfiguration.relabel (fixFirst τ)).precomp e) := fun X => by
  obtain ⟨Y, rfl⟩ : ∃ Y : Fin (r + 2) → A, Y ∘ fixFirst (fixFirst τ) = X :=
    ⟨X ∘ (fixFirst (fixFirst τ)).symm, by simp [Function.comp_assoc]⟩
  have key : Comparable C
      (σ.value.cast (DiscConfiguration.pair_relabel τ e) rfl ≪≫
        DiscValue.fuseAt σ.fuse _ _ ≪≫ σ.value.cast rfl (DiscTuple.merge_fixFirst τ Y) ≪≫
        DiscValue.relabelAt (σ.relabel (fixFirst τ)) e _)
      (σ'.value.cast (DiscConfiguration.pair_relabel τ e) rfl ≪≫
        DiscValue.fuseAt σ'.fuse _ _ ≪≫ σ'.value.cast rfl (DiscTuple.merge_fixFirst τ Y) ≪≫
        DiscValue.relabelAt (σ'.relabel (fixFirst τ)) e _) := by
    rw [← σ.fuse_relabel, ← σ'.fuse_relabel]
    exact (h₁ _).trans (h _)
  exact (key.of_trans_left (comparable_cast _ _)).of_trans_right
    ((comparable_cast _ _).trans (h₂ _))

/-- A full turn of the first disc is comparable. -/
theorem comparable_fullTurn (e : DiscEmbeddings o (r + 1)) (X : Fin (r + 1) → A) :
    Comparable C
      (σ.value.transportMotion (DiscMotion.fullTurn r) e (DiscMotion.fullTurn_zero e)
        (DiscMotion.fullTurn_one e) X)
      (σ'.value.transportMotion (DiscMotion.fullTurn r) e (DiscMotion.fullTurn_zero e)
        (DiscMotion.fullTurn_one e) X) := by
  obtain ⟨a, T, rfl⟩ : ∃ a T, Fin.cons a T = X := ⟨_, _, Fin.cons_self_tail X⟩
  rw [σ.turn_twist, σ'.turn_twist]
  exact comparable_mapIso _ _

/-- A half turn of the two halves of the first disc is comparable where splitting is. -/
theorem comparable_halfTurn {e : DiscEmbeddings o (r + 1)} (h : ComparableFuse C e)
    (h' : ComparableRelabel C (swapFirst r) ((DiscConfiguration.pair r).precomp e))
    (X : Fin (r + 2) → A) :
    Comparable C
      (σ.value.transportMotion (DiscMotion.halfTurn r) e (DiscMotion.halfTurn_zero e)
        (DiscMotion.halfTurn_one e) X)
      (σ'.value.transportMotion (DiscMotion.halfTurn r) e (DiscMotion.halfTurn_zero e)
        (DiscMotion.halfTurn_one e) X) := by
  obtain ⟨a, b, T, rfl⟩ : ∃ a b T, Fin.cons a (Fin.cons b T) = X :=
    ⟨X 0, X 1, Fin.tail (Fin.tail X),
      funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))⟩
  have key := (h (Fin.cons a (Fin.cons b T))).trans
    (comparable_mapIso (C := C) e (DiscTuple.consIso (β_ a b) T))
  erw [σ.fuse_braiding, σ'.fuse_braiding] at key
  exact key.of_trans_right ((comparable_cast _ _).trans ((h' _).trans (h _)))

/-- The law of the associator makes splitting comparable at the second disc of a split one. -/
theorem comparable_fuse_of_assoc {e : DiscEmbeddings o (r + 1)} (h : ComparableFuse C e)
    (hp : ComparableFuse C ((DiscConfiguration.pair r).precomp e))
    (hm : ∀ X, Comparable C
      (σ.value.transportMotion (DiscMotion.assoc r) e (DiscMotion.assoc_zero e)
        (DiscMotion.assoc_one e) X)
      (σ'.value.transportMotion (DiscMotion.assoc r) e (DiscMotion.assoc_zero e)
        (DiscMotion.assoc_one e) X))
    (hs : ComparableRelabel C (swapFirst r) ((DiscConfiguration.pair r).precomp e))
    (hr : ComparableRelabel C (rotateThree r) ((DiscConfiguration.pair (r + 1)).precomp
      ((DiscConfiguration.relabel (swapFirst r)).precomp
        ((DiscConfiguration.pair r).precomp e)))) :
    ComparableFuse C
      ((DiscConfiguration.relabel (swapFirst r)).precomp
        ((DiscConfiguration.pair r).precomp e)) := fun X => by
  obtain ⟨b, c, a, T, rfl⟩ : ∃ b c a T, Fin.cons b (Fin.cons c (Fin.cons a T)) = X :=
    ⟨X 0, X 1, X 2, Fin.tail (Fin.tail (Fin.tail X)),
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))⟩
  have key := (hp (Fin.cons a (Fin.cons b (Fin.cons c T)))).trans
    ((h (Fin.cons (a ⊗ b) (Fin.cons c T))).trans
      (comparable_mapIso (C := C) e (DiscTuple.consIso (α_ a b c) T)))
  erw [σ.fuse_assoc, σ'.fuse_assoc] at key
  exact (((key.of_trans_left (hm _)).of_trans_left (comparable_cast _ _)).of_trans_left
    (hr _)).of_trans_right ((comparable_cast _ _).trans ((hs _).trans (h _)))

end Canon.DiscCocone

end
