import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic

noncomputable section

namespace BordismSkeleton

open Finsupp

/-- A weighted cospan `A → S ← B`: a finite apex `S`, the incoming and outgoing maps and a
weight on `S`. -/
structure Cosp (A B : Type) where
  /-- The apex (the set of components). -/
  S : Type
  /-- The apex is finite. -/
  [fin : Finite S]
  /-- The incoming map. -/
  i : A → S
  /-- The outgoing map. -/
  o : B → S
  /-- The weight of each component. -/
  w : S →₀ ℤ

attribute [instance] Cosp.fin

variable {A B C D : Type}

/-- Two cospans are equivalent if a bijection of the apexes respects `i`, `o` and `w`. -/
def Cosp.Rel (c d : Cosp A B) : Prop :=
  ∃ e : c.S ≃ d.S, (∀ a, e (c.i a) = d.i a) ∧ (∀ b, e (c.o b) = d.o b) ∧
    c.w.mapDomain e = d.w

/-- The equivalence given by mutually inverse maps respecting the structure. -/
theorem Cosp.rel_of (c d : Cosp A B) (f : c.S → d.S) (g : d.S → c.S) (hfg : ∀ x, g (f x) = x)
    (hgf : ∀ y, f (g y) = y) (hi : ∀ a, f (c.i a) = d.i a) (ho : ∀ b, f (c.o b) = d.o b)
    (hw : c.w.mapDomain f = d.w) : c.Rel d :=
  ⟨⟨f, g, hfg, hgf⟩, hi, ho, hw⟩

theorem Cosp.rel_refl (c : Cosp A B) : c.Rel c :=
  ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, mapDomain_id⟩

theorem Cosp.rel_symm {c d : Cosp A B} (h : c.Rel d) : d.Rel c := by
  obtain ⟨e, hi, ho, hw⟩ := h
  refine ⟨e.symm, fun a => ?_, fun b => ?_, ?_⟩
  · rw [← hi, e.symm_apply_apply]
  · rw [← ho, e.symm_apply_apply]
  · rw [← hw, ← mapDomain_comp]
    convert mapDomain_id (v := c.w)
    funext x; simp

theorem Cosp.rel_trans {c d f : Cosp A B} (h : c.Rel d) (h' : d.Rel f) : c.Rel f := by
  obtain ⟨e, hi, ho, hw⟩ := h
  obtain ⟨e', hi', ho', hw'⟩ := h'
  refine ⟨e.trans e', fun a => ?_, fun b => ?_, ?_⟩
  · simp [hi, hi']
  · simp [ho, ho']
  · rw [← hw', ← hw, ← mapDomain_comp]; rfl

/-- The setoid of cospans up to bijection of the apex. -/
instance Cosp.setoid (A B : Type) : Setoid (Cosp A B) :=
  ⟨Cosp.Rel, ⟨Cosp.rel_refl, Cosp.rel_symm, Cosp.rel_trans⟩⟩

/-- Weighted cospans up to isomorphism. -/
def WCospan (A B : Type) : Type 1 := Quotient (Cosp.setoid A B)

/-- The gluing relation `o b ~ i' b` on `S ⊕ S'`. -/
inductive Glue (c : Cosp A B) (d : Cosp B C) : c.S ⊕ d.S → c.S ⊕ d.S → Prop
  | mk (b : B) : Glue c d (Sum.inl (c.o b)) (Sum.inr (d.i b))

/-- The pushout composite: apex `S ⊔_B S'`, weights added over each class. -/
def Cosp.comp (c : Cosp A B) (d : Cosp B C) : Cosp A C where
  S := Quot (Glue c d)
  i a := Quot.mk _ (Sum.inl (c.i a))
  o x := Quot.mk _ (Sum.inr (d.o x))
  w := c.w.mapDomain (fun s => Quot.mk _ (Sum.inl s)) +
    d.w.mapDomain (fun t => Quot.mk _ (Sum.inr t))

/-- The identity cospan `A → A ← A` of weight `0`. -/
def Cosp.id (A : Type) [Finite A] : Cosp A A := ⟨A, _root_.id, _root_.id, 0⟩

theorem Cosp.comp_congr {c c' : Cosp A B} {d d' : Cosp B C} (h : c.Rel c') (h' : d.Rel d') :
    (c.comp d).Rel (c'.comp d') := by
  obtain ⟨e, hi, ho, hw⟩ := h
  obtain ⟨e', hi', ho', hw'⟩ := h'
  refine Cosp.rel_of _ _
    (Quot.map (Sum.map e e') ?_) (Quot.map (Sum.map e.symm e'.symm) ?_) ?_ ?_ ?_ ?_ ?_
  · rintro _ _ ⟨b⟩; simp only [Sum.map_inl, Sum.map_inr, ho, hi']; exact Glue.mk b
  · rintro _ _ ⟨b⟩
    simp only [Sum.map_inl, Sum.map_inr]
    rw [← ho, ← hi', e.symm_apply_apply, e'.symm_apply_apply]; exact Glue.mk b
  · rintro ⟨x | x⟩ <;> simp [Quot.map] <;> rfl
  · rintro ⟨x | x⟩ <;> simp [Quot.map] <;> rfl
  · intro a; simp [Cosp.comp, Quot.map, hi]
  · intro a; simp [Cosp.comp, Quot.map, ho']
  · simp only [Cosp.comp, mapDomain_add, ← mapDomain_comp, ← hw, ← hw']; rfl

theorem Cosp.id_comp (c : Cosp A B) [Finite A] : ((Cosp.id A).comp c).Rel c := by
  refine Cosp.rel_of _ _ (Quot.lift (Sum.elim c.i _root_.id) ?_)
    (fun s => Quot.mk _ (Sum.inr s)) ?_ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_
  · rintro _ _ ⟨b⟩; rfl
  · rintro ⟨x | x⟩
    · exact (Quot.sound (Glue.mk x)).symm
    · rfl
  · simp only [Cosp.comp, Cosp.id, mapDomain_zero, zero_add, ← mapDomain_comp]
    exact mapDomain_id

theorem Cosp.comp_id (c : Cosp A B) [Finite B] : (c.comp (Cosp.id B)).Rel c := by
  refine Cosp.rel_of _ _ (Quot.lift (Sum.elim _root_.id c.o) ?_)
    (fun s => Quot.mk _ (Sum.inl s)) ?_ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_
  · rintro _ _ ⟨b⟩; rfl
  · rintro ⟨x | x⟩
    · rfl
    · exact Quot.sound (Glue.mk x)
  · simp only [Cosp.comp, Cosp.id, mapDomain_zero, add_zero, ← mapDomain_comp]
    exact mapDomain_id

theorem Cosp.assoc (c : Cosp A B) (d : Cosp B C) (f : Cosp C D) :
    ((c.comp d).comp f).Rel (c.comp (d.comp f)) := by
  refine Cosp.rel_of _ _
    (Quot.lift (Sum.elim (Quot.lift (Sum.elim (fun s => Quot.mk _ (Sum.inl s))
      (fun t => Quot.mk _ (Sum.inr (Quot.mk _ (Sum.inl t))))) ?_)
      (fun u => Quot.mk _ (Sum.inr (Quot.mk _ (Sum.inr u))))) ?_)
    (Quot.lift (Sum.elim (fun s => Quot.mk _ (Sum.inl (Quot.mk _ (Sum.inl s))))
      (Quot.lift (Sum.elim (fun t => Quot.mk _ (Sum.inl (Quot.mk _ (Sum.inr t))))
      (fun u => Quot.mk _ (Sum.inr u))) ?_)) ?_) ?_ ?_ (fun _ => rfl) (fun _ => rfl) ?_
  · rintro _ _ ⟨b⟩; exact Quot.sound (Glue.mk b)
  · rintro _ _ ⟨b⟩; exact congrArg (fun q => Quot.mk _ (Sum.inr q)) (Quot.sound (Glue.mk b))
  · rintro _ _ ⟨b⟩; exact Quot.sound (Glue.mk b)
  · rintro _ _ ⟨b⟩; exact congrArg (fun q => Quot.mk _ (Sum.inl q)) (Quot.sound (Glue.mk b))
  · rintro ⟨⟨⟨x | x⟩⟩ | x⟩ <;> rfl
  · rintro ⟨x | ⟨⟨x | x⟩⟩⟩ <;> rfl
  · simp only [Cosp.comp, mapDomain_add, ← mapDomain_comp, add_assoc]; rfl

variable {A' B' C' : Type}

/-- The disjoint union of two cospans. -/
def Cosp.tensor (c : Cosp A B) (d : Cosp A' B') : Cosp (A ⊕ A') (B ⊕ B') where
  S := c.S ⊕ d.S
  i := Sum.map c.i d.i
  o := Sum.map c.o d.o
  w := c.w.mapDomain Sum.inl + d.w.mapDomain Sum.inr

/-- The cospan with the same apex and weights, precomposing the legs with `α` and `β`. -/
def Cosp.relabel (c : Cosp A B) (α : A' → A) (β : B' → B) : Cosp A' B' :=
  ⟨c.S, c.i ∘ α, c.o ∘ β, c.w⟩

/-- The graph `A → B ← B` of a map `σ : A → B`, of weight `0`. -/
def Cosp.graph [Finite B] (σ : A → B) : Cosp A B := ⟨B, σ, _root_.id, 0⟩

theorem Cosp.tensor_congr {c c' : Cosp A B} {d d' : Cosp A' B'} (h : c.Rel c')
    (h' : d.Rel d') : (c.tensor d).Rel (c'.tensor d') := by
  obtain ⟨e, hi, ho, hw⟩ := h
  obtain ⟨e', hi', ho', hw'⟩ := h'
  refine ⟨Equiv.sumCongr e e', ?_, ?_, ?_⟩
  · rintro (a | a)
    · exact congrArg Sum.inl (hi a)
    · exact congrArg Sum.inr (hi' a)
  · rintro (a | a)
    · exact congrArg Sum.inl (ho a)
    · exact congrArg Sum.inr (ho' a)
  · simp only [Cosp.tensor, mapDomain_add, ← mapDomain_comp, ← hw, ← hw']; rfl

theorem Cosp.tensor_comp (c : Cosp A B) (d : Cosp B C) (c' : Cosp A' B') (d' : Cosp B' C') :
    ((c.tensor c').comp (d.tensor d')).Rel ((c.comp d).tensor (c'.comp d')) := by
  refine Cosp.rel_of _ _
    (Quot.lift (Sum.elim
      (Sum.elim (fun s => Sum.inl (Quot.mk _ (Sum.inl s)))
        (fun s => Sum.inr (Quot.mk _ (Sum.inl s))))
      (Sum.elim (fun s => Sum.inl (Quot.mk _ (Sum.inr s)))
        (fun s => Sum.inr (Quot.mk _ (Sum.inr s))))) ?_)
    (Sum.elim
      (Quot.lift (Sum.elim (fun s => Quot.mk _ (Sum.inl (Sum.inl s)))
        (fun s => Quot.mk _ (Sum.inr (Sum.inl s)))) ?_)
      (Quot.lift (Sum.elim (fun s => Quot.mk _ (Sum.inl (Sum.inr s)))
        (fun s => Quot.mk _ (Sum.inr (Sum.inr s)))) ?_)) ?_ ?_ ?_ ?_ ?_
  · rintro _ _ ⟨b⟩
    rcases b with b | b
    · exact congrArg Sum.inl (Quot.sound (Glue.mk b))
    · exact congrArg Sum.inr (Quot.sound (Glue.mk b))
  · rintro _ _ ⟨b⟩; exact Quot.sound (Glue.mk (Sum.inl b))
  · rintro _ _ ⟨b⟩; exact Quot.sound (Glue.mk (Sum.inr b))
  · rintro ⟨(x | x) | (x | x)⟩ <;> rfl
  · rintro (⟨⟨x | x⟩⟩ | ⟨⟨x | x⟩⟩) <;> rfl
  · rintro (a | a) <;> rfl
  · rintro (a | a) <;> rfl
  · simp only [Cosp.comp, Cosp.tensor, mapDomain_add, ← mapDomain_comp]
    rw [add_add_add_comm]; rfl

theorem Cosp.relabel_congr {c c' : Cosp A B} (h : c.Rel c') (α : A' → A) (β : B' → B) :
    (c.relabel α β).Rel (c'.relabel α β) := by
  obtain ⟨e, hi, ho, hw⟩ := h
  exact ⟨e, fun a => hi _, fun b => ho _, hw⟩

theorem Cosp.graph_comp [Finite B] (σ : A ≃ B) (c : Cosp B C) :
    ((Cosp.graph σ).comp c).Rel (c.relabel σ _root_.id) := by
  refine Cosp.rel_of _ _ (Quot.lift (Sum.elim c.i _root_.id) ?_)
    (fun s => Quot.mk _ (Sum.inr s)) ?_ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_
  · rintro _ _ ⟨b⟩; rfl
  · rintro ⟨x | x⟩
    · exact (Quot.sound (Glue.mk x)).symm
    · rfl
  · simp only [Cosp.comp, Cosp.graph, mapDomain_zero, zero_add, ← mapDomain_comp]
    exact mapDomain_id

theorem Cosp.comp_graph [Finite C] (c : Cosp A B) (σ : B ≃ C) :
    (c.comp (Cosp.graph σ)).Rel (c.relabel _root_.id σ.symm) := by
  refine Cosp.rel_of _ _ (Quot.lift (Sum.elim _root_.id (fun y => c.o (σ.symm y))) ?_)
    (fun s => Quot.mk _ (Sum.inl s)) ?_ (fun _ => rfl) ?_ (fun _ => rfl) ?_
  · rintro _ _ ⟨b⟩; show c.o b = c.o (σ.symm (σ b)); simp
  · rintro ⟨x | x⟩
    · rfl
    · have h := Quot.sound (Glue.mk (c := c) (d := Cosp.graph σ) (σ.symm x))
      rw [show (Cosp.graph σ).i (σ.symm x) = x from σ.apply_symm_apply x] at h
      exact h
  · intro b; rfl
  · simp only [Cosp.comp, Cosp.graph, mapDomain_zero, add_zero, ← mapDomain_comp]
    exact mapDomain_id

/-- A cospan with equal legs up to a bijection of apexes preserving weights is related. -/
theorem Cosp.rel_of_equiv (c d : Cosp A B) (e : c.S ≃ d.S) (hi : ∀ a, e (c.i a) = d.i a)
    (ho : ∀ b, e (c.o b) = d.o b) (hw : c.w.mapDomain e = d.w) : c.Rel d :=
  ⟨e, hi, ho, hw⟩

/-- A finite boundary: a finite type of points. -/
structure Bdry where
  /-- The points. -/
  carrier : Type
  /-- There are finitely many points. -/
  [fin : Finite carrier]

attribute [instance] Bdry.fin

open CategoryTheory MonoidalCategory

/-- The category of finite boundaries and weighted cospans. -/
instance : Category Bdry where
  Hom X Y := WCospan X.carrier Y.carrier
  id X := Quotient.mk _ (Cosp.id X.carrier)
  comp f g := Quotient.map₂ Cosp.comp (fun _ _ h _ _ h' => Cosp.comp_congr h h') f g
  id_comp f := Quotient.inductionOn f fun c => Quotient.sound (Cosp.id_comp c)
  comp_id f := Quotient.inductionOn f fun c => Quotient.sound (Cosp.comp_id c)
  assoc f g h := Quotient.inductionOn₃ f g h fun c d e => Quotient.sound (Cosp.assoc c d e)

/-- The morphism represented by a cospan. -/
def Bdry.cls {X Y : Bdry} (c : Cosp X.carrier Y.carrier) : X ⟶ Y := Quotient.mk _ c

/-- The graph of a bijection of boundaries. -/
def Bdry.gr {X Y : Bdry} (e : X.carrier ≃ Y.carrier) : X ⟶ Y := Bdry.cls (Cosp.graph e)

theorem Bdry.cls_comp {X Y Z : Bdry} (c : Cosp X.carrier Y.carrier) (d : Cosp Y.carrier Z.carrier) :
    Bdry.cls c ≫ Bdry.cls d = Bdry.cls (c.comp d) := rfl

theorem Bdry.cls_eq {X Y : Bdry} {c d : Cosp X.carrier Y.carrier} (h : c.Rel d) :
    Bdry.cls c = Bdry.cls d := Quotient.sound h

theorem Bdry.gr_comp {X Y Z : Bdry} (e : X.carrier ≃ Y.carrier) (c : Cosp Y.carrier Z.carrier) :
    Bdry.gr e ≫ Bdry.cls c = Bdry.cls (c.relabel e _root_.id) :=
  Bdry.cls_eq (Cosp.graph_comp e c)

theorem Bdry.comp_gr {X Y Z : Bdry} (c : Cosp X.carrier Y.carrier) (e : Y.carrier ≃ Z.carrier) :
    Bdry.cls c ≫ Bdry.gr e = Bdry.cls (c.relabel _root_.id e.symm) :=
  Bdry.cls_eq (Cosp.comp_graph c e)

theorem Bdry.gr_gr {X Y Z : Bdry} (e : X.carrier ≃ Y.carrier) (e' : Y.carrier ≃ Z.carrier) :
    Bdry.gr e ≫ Bdry.gr e' = Bdry.gr (e.trans e') := by
  show Bdry.gr e ≫ Bdry.cls (Cosp.graph e') = _
  rw [Bdry.gr_comp]; rfl

theorem Bdry.gr_refl (X : Bdry) : Bdry.gr (Equiv.refl X.carrier) = 𝟙 X := rfl

/-- The isomorphism given by a bijection of boundaries. -/
def Bdry.grIso {X Y : Bdry} (e : X.carrier ≃ Y.carrier) : X ≅ Y where
  hom := Bdry.gr e
  inv := Bdry.gr e.symm
  hom_inv_id := by rw [Bdry.gr_gr, Equiv.self_trans_symm]; rfl
  inv_hom_id := by rw [Bdry.gr_gr, Equiv.symm_trans_self]; rfl

/-- The monoidal data: disjoint union, the empty boundary and the canonical bijections. -/
instance : MonoidalCategoryStruct Bdry where
  tensorObj X Y := ⟨X.carrier ⊕ Y.carrier⟩
  tensorUnit := ⟨PEmpty⟩
  tensorHom f g := Quotient.map₂ Cosp.tensor (fun _ _ h _ _ h' => Cosp.tensor_congr h h') f g
  whiskerLeft X _ _ f :=
    Quotient.map₂ Cosp.tensor (fun _ _ h _ _ h' => Cosp.tensor_congr h h') (𝟙 X) f
  whiskerRight f X :=
    Quotient.map₂ Cosp.tensor (fun _ _ h _ _ h' => Cosp.tensor_congr h h') f (𝟙 X)
  associator X Y Z := Bdry.grIso (Equiv.sumAssoc X.carrier Y.carrier Z.carrier)
  leftUnitor X := Bdry.grIso (Equiv.emptySum PEmpty X.carrier)
  rightUnitor X := Bdry.grIso (Equiv.sumEmpty X.carrier PEmpty)

theorem Bdry.cls_tensor {X Y X' Y' : Bdry} (c : Cosp X.carrier Y.carrier)
    (d : Cosp X'.carrier Y'.carrier) :
    (Bdry.cls c ⊗ₘ Bdry.cls d) = (Bdry.cls (c.tensor d) : X ⊗ X' ⟶ Y ⊗ Y') := rfl

theorem Bdry.gr_tensor {X Y X' Y' : Bdry} (e : X.carrier ≃ Y.carrier)
    (e' : X'.carrier ≃ Y'.carrier) :
    (Bdry.gr e ⊗ₘ Bdry.gr e') = (Bdry.gr (Equiv.sumCongr e e') : X ⊗ X' ⟶ Y ⊗ Y') := by
  apply Bdry.cls_eq
  exact Cosp.rel_of_equiv _ _ (Equiv.refl _) (fun _ => rfl) (by rintro (b | b) <;> rfl)
    (by simp [Cosp.tensor, Cosp.graph])

theorem Bdry.cls_surj {X Y : Bdry} (f : X ⟶ Y) : ∃ c, f = Bdry.cls c :=
  (Quotient.exists_rep f).imp fun _ h => h.symm

theorem Bdry.id_eq (X : Bdry) : 𝟙 X = Bdry.gr (Equiv.refl X.carrier) := rfl

theorem Bdry.id_eq_cls (X : Bdry) : 𝟙 X = Bdry.cls (Cosp.id X.carrier) := rfl

theorem Bdry.whiskerLeft_cls (X : Bdry) {Y Z : Bdry} (c : Cosp Y.carrier Z.carrier) :
    X ◁ Bdry.cls c = (Bdry.cls ((Cosp.id X.carrier).tensor c) : X ⊗ Y ⟶ X ⊗ Z) := rfl

theorem Bdry.whiskerRight_cls {Y Z : Bdry} (c : Cosp Y.carrier Z.carrier) (X : Bdry) :
    Bdry.cls c ▷ X = (Bdry.cls (c.tensor (Cosp.id X.carrier)) : Y ⊗ X ⟶ Z ⊗ X) := rfl

theorem Bdry.associator_hom (X Y Z : Bdry) :
    (α_ X Y Z).hom = Bdry.gr (Equiv.sumAssoc X.carrier Y.carrier Z.carrier) := rfl

theorem Bdry.leftUnitor_hom (X : Bdry) :
    (λ_ X).hom = Bdry.gr (Equiv.emptySum PEmpty X.carrier) := rfl

theorem Bdry.rightUnitor_hom (X : Bdry) :
    (ρ_ X).hom = Bdry.gr (Equiv.sumEmpty X.carrier PEmpty) := rfl

/-- Finite boundaries and weighted cospans form a monoidal category under disjoint union. -/
instance Bdry.monoidal : MonoidalCategory Bdry := MonoidalCategory.ofTensorHom
  (id_tensorHom_id := fun X Y => by
    rw [Bdry.id_eq, Bdry.id_eq, Bdry.gr_tensor, Equiv.sumCongr_refl]; rfl)
  (id_tensorHom := fun X Y₁ Y₂ f => rfl)
  (tensorHom_id := fun f Y => rfl)
  (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => by
    obtain ⟨c₁, rfl⟩ := Bdry.cls_surj f₁
    obtain ⟨c₂, rfl⟩ := Bdry.cls_surj f₂
    obtain ⟨d₁, rfl⟩ := Bdry.cls_surj g₁
    obtain ⟨d₂, rfl⟩ := Bdry.cls_surj g₂
    exact Bdry.cls_eq (Cosp.tensor_comp c₁ d₁ c₂ d₂))
  (associator_naturality := fun f₁ f₂ f₃ => by
    obtain ⟨c₁, rfl⟩ := Bdry.cls_surj f₁
    obtain ⟨c₂, rfl⟩ := Bdry.cls_surj f₂
    obtain ⟨c₃, rfl⟩ := Bdry.cls_surj f₃
    rw [Bdry.cls_tensor, Bdry.cls_tensor, Bdry.cls_tensor, Bdry.cls_tensor, Bdry.associator_hom,
      Bdry.associator_hom, Bdry.comp_gr, Bdry.gr_comp]
    exact Bdry.cls_eq (Cosp.rel_of_equiv _ _ (Equiv.sumAssoc _ _ _)
      (by rintro ((a | a) | a) <;> rfl) (by rintro (a | a | a) <;> rfl)
      (by simp only [Cosp.tensor, Cosp.relabel, mapDomain_add, ← mapDomain_comp, add_assoc]
          rfl)))
  (leftUnitor_naturality := fun f => by
    obtain ⟨c, rfl⟩ := Bdry.cls_surj f
    rw [Bdry.id_eq_cls, Bdry.cls_tensor, Bdry.leftUnitor_hom, Bdry.leftUnitor_hom]
    rw [Bdry.comp_gr, Bdry.gr_comp]
    exact Bdry.cls_eq (Cosp.rel_of_equiv _ _ (Equiv.emptySum PEmpty _)
      (by rintro (a | a); exacts [a.elim, rfl]) (fun _ => rfl)
      (by simp only [Cosp.tensor, Cosp.relabel, Cosp.id, mapDomain_zero, zero_add,
            ← mapDomain_comp]
          exact mapDomain_id)))
  (rightUnitor_naturality := fun f => by
    obtain ⟨c, rfl⟩ := Bdry.cls_surj f
    rw [Bdry.id_eq_cls, Bdry.cls_tensor, Bdry.rightUnitor_hom, Bdry.rightUnitor_hom]
    rw [Bdry.comp_gr, Bdry.gr_comp]
    exact Bdry.cls_eq (Cosp.rel_of_equiv _ _ (Equiv.sumEmpty _ PEmpty)
      (by rintro (a | a); exacts [rfl, a.elim]) (fun _ => rfl)
      (by simp only [Cosp.tensor, Cosp.relabel, Cosp.id, mapDomain_zero, add_zero,
            ← mapDomain_comp]
          exact mapDomain_id)))
  (pentagon := fun W X Y Z => by
    simp only [Bdry.associator_hom, Bdry.id_eq, Bdry.gr_tensor, Bdry.gr_gr]
    congr 1; ext x; rcases x with (((x | x) | x) | x) <;> rfl)
  (triangle := fun X Y => by
    simp only [Bdry.associator_hom, Bdry.leftUnitor_hom, Bdry.rightUnitor_hom, Bdry.id_eq,
      Bdry.gr_tensor, Bdry.gr_gr]
    congr 1; ext x; rcases x with ((x | x) | x) <;> first | rfl | exact x.elim)

/-- The symmetry `X ⊗ Y ≅ Y ⊗ X`, the graph of `Equiv.sumComm`. -/
def Bdry.braid (X Y : Bdry) : X ⊗ Y ≅ Y ⊗ X := Bdry.grIso (Equiv.sumComm X.carrier Y.carrier)

theorem Bdry.braid_natural {X Y X' Y' : Bdry} (c : Cosp X.carrier Y.carrier)
    (d : Cosp X'.carrier Y'.carrier) :
    Bdry.cls (c.tensor d) ≫ (Bdry.braid Y Y').hom =
      (Bdry.braid X X').hom ≫ (Bdry.cls (d.tensor c) : X' ⊗ X ⟶ Y' ⊗ Y) := by
  rw [Bdry.braid, Bdry.braid, Bdry.grIso, Bdry.grIso]
  dsimp only
  rw [Bdry.comp_gr, Bdry.gr_comp]
  exact Bdry.cls_eq (Cosp.rel_of_equiv _ _ (Equiv.sumComm _ _)
    (by rintro (a | a) <;> rfl) (by rintro (a | a) <;> rfl)
    (by simp only [Cosp.tensor, Cosp.relabel, mapDomain_add, ← mapDomain_comp]
        rw [add_comm]; rfl))

theorem Bdry.braid_hom (X Y : Bdry) :
    (Bdry.braid X Y).hom = Bdry.gr (Equiv.sumComm X.carrier Y.carrier) := rfl

theorem Bdry.associator_inv (X Y Z : Bdry) :
    (α_ X Y Z).inv = Bdry.gr (Equiv.sumAssoc X.carrier Y.carrier Z.carrier).symm := rfl

theorem Bdry.whiskerLeft_gr (X : Bdry) {Y Z : Bdry} (e : Y.carrier ≃ Z.carrier) :
    X ◁ Bdry.gr e = (Bdry.gr (Equiv.sumCongr (Equiv.refl _) e) : X ⊗ Y ⟶ X ⊗ Z) :=
  Bdry.gr_tensor (Equiv.refl _) e

theorem Bdry.whiskerRight_gr {Y Z : Bdry} (e : Y.carrier ≃ Z.carrier) (X : Bdry) :
    Bdry.gr e ▷ X = (Bdry.gr (Equiv.sumCongr e (Equiv.refl _)) : Y ⊗ X ⟶ Z ⊗ X) :=
  Bdry.gr_tensor e (Equiv.refl _)

/-- Disjoint union is symmetric. -/
instance Bdry.symmetric : SymmetricCategory Bdry where
  braiding := Bdry.braid
  braiding_naturality_right X Y Z f := by
    obtain ⟨c, rfl⟩ := Bdry.cls_surj f
    rw [Bdry.whiskerLeft_cls, Bdry.whiskerRight_cls]
    exact Bdry.braid_natural _ _
  braiding_naturality_left f Z := by
    obtain ⟨c, rfl⟩ := Bdry.cls_surj f
    rw [Bdry.whiskerLeft_cls, Bdry.whiskerRight_cls]
    exact Bdry.braid_natural _ _
  hexagon_forward X Y Z := by
    simp only [Bdry.associator_hom, Bdry.braid_hom, Bdry.whiskerLeft_gr,
      Bdry.whiskerRight_gr, Bdry.gr_gr]
    congr 1; ext x; rcases x with ((x | x) | x) <;> rfl
  hexagon_reverse X Y Z := by
    simp only [Bdry.associator_inv, Bdry.braid_hom, Bdry.whiskerLeft_gr,
      Bdry.whiskerRight_gr, Bdry.gr_gr]
    congr 1; ext x; rcases x with (x | (x | x)) <;> rfl
  symmetry X Y := by
    change Bdry.gr _ ≫ Bdry.gr _ = Bdry.gr (Equiv.refl _)
    rw [Bdry.gr_gr]; congr 1; ext x; rcases x with x | x <;> rfl

/-- A connected cospan `Fin m → Unit ← Fin n` of weight `w`. -/
def Cosp.conn (m n : ℕ) (w : ℤ) : Cosp (Fin m) (Fin n) :=
  ⟨Unit, fun _ => (), fun _ => (), Finsupp.single () w⟩

end BordismSkeleton
