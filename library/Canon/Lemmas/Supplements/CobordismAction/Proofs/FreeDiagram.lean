import Canon.Lemmas.HigherCat.CoherentBarTranspose
import Canon.TangleGeneral.Targets.Proofs.Adjunction
import Mathlib.CategoryTheory.Elements

/-!
# Coherent transformations out of free diagrams

A diagram `A` on a category `I` generates a free diagram on `C × I` at every object `c` of `C`: its
values are copies of those of `A`, one for each arrow out of `c`.  Homotopy coherent transformations
out of it are those from `A` to the values of the target at `c`.

## Main definitions

* `Supplements.copies P F`: the copies of a diagram `F` at the elements of `P`.
* `Supplements.freeAt c A`: the free diagram, with `freeAt.unit`, `freeAt.map` and `freeAt.desc`.

## Main results

* `Supplements.copies.isIso_onElements`: transformations out of copies are transformations on the
  category of elements.
* `Supplements.freeAt.isWeakEquivalence_restrict`: transformations out of a free diagram are those
  of its generating part.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite HigherCat

noncomputable section

namespace Supplements

section Elements

variable {D : Type} [SmallCategory D] (P : D ⥤ Type) (F G : D ⥤ SSet.{0})

/-- The copies of a diagram `F` at the elements of `P`. -/
abbrev copies : D ⥤ SSet.{0} := (P ⋙ discrete) ⊗ F

/-- The diagram as the copy at each element. -/
def copies.incl : CategoryOfElements.π P ⋙ F ⟶ CategoryOfElements.π P ⋙ copies P F where
  app e := { app _ := ↾fun a => (e.2, a), naturality _ _ _ := rfl }
  naturality e e' f := by
    ext q a
    exact Prod.ext f.2.symm rfl

/-- Transformations out of the copies, on the category of elements. -/
def copies.onElements : coherentNat (copies P F) G ⟶
    coherentNat (CategoryOfElements.π P ⋙ F) (CategoryOfElements.π P ⋙ G) :=
  coherentNat.reindex (CategoryOfElements.π P) (copies P F) G ≫ coherentNat.precomp (incl P F) _

variable {P}

/-- A chain with an element at its start, as a chain of elements. -/
def elementChain {n : ℕ} (σ : ComposableArrows D n) (u : P.obj σ.left) :
    ComposableArrows P.Elements n where
  obj i := ⟨σ.obj i, P.map (σ.map (homOfLE (Fin.zero_le i))) u⟩
  map {i j} f := ⟨σ.map f, (P.map_comp_apply _ _ u).symm.trans
    (congrArg (fun g => P.map g u) (σ.map_comp _ _).symm)⟩

/-- Chains of elements are equal when the chains and their first elements are. -/
theorem elementChain_eq {n : ℕ} {τ : ComposableArrows P.Elements n} {σ : ComposableArrows D n}
    (u : P.obj σ.left) (h : τ ⋙ CategoryOfElements.π P = σ) (hu : HEq τ.left.2 u) :
    elementChain σ u = τ := by
  subst h
  obtain rfl := eq_of_heq hu
  have ho (i) : (elementChain (τ ⋙ CategoryOfElements.π P) τ.left.2).obj i = τ.obj i :=
    Sigma.ext rfl (heq_of_eq (τ.map (homOfLE (Fin.zero_le i))).2)
  refine Functor.hext ho fun i j f => ?_
  have key : ∀ {e e' d d' : P.Elements} (he : e = e') (hd : d = d') (f : e ⟶ d) (f' : e' ⟶ d'),
      HEq f.1 f'.1 → HEq f f' := by
    rintro e _ d _ rfl rfl f f' h
    exact heq_of_eq (Subtype.ext (eq_of_heq h))
  exact key (ho i) (ho j) _ _ HEq.rfl

variable {F G} {K : SSet.{0}}

/-- A family on the category of elements, at a chain with an element at its start. -/
def atElement (χ : CoherentFamily (CategoryOfElements.π P ⋙ F) (CategoryOfElements.π P ⋙ G) K)
    {n : ℕ} (σ : ComposableArrows D n) (u : P.obj σ.left) :
    F.obj σ.left ⊗ Δ[n] ⊗ K ⟶ G.obj σ.right :=
  χ n (elementChain σ u)

/-- The map of a chain of elements, at the chain under it and its first element. -/
theorem atElement_eq (χ : CoherentFamily (CategoryOfElements.π P ⋙ F)
    (CategoryOfElements.π P ⋙ G) K) {n : ℕ} (τ : ComposableArrows P.Elements n) :
    atElement χ (τ ⋙ CategoryOfElements.π P) τ.left.2 = χ n τ := by
  have key : ∀ τ', τ' = τ → HEq (χ n τ') (χ n τ) := by
    rintro _ rfl
    rfl
  exact eq_of_heq (key _ (elementChain_eq _ rfl HEq.rfl))

/-- A family on the category of elements, as one out of the copies. -/
def copies.desc (χ : CoherentFamily (CategoryOfElements.π P ⋙ F) (CategoryOfElements.π P ⋙ G) K) :
    CoherentFamily (copies P F) G K := fun n σ =>
  { app q := ↾fun x => (atElement χ σ x.1.1).app q (x.1.2, x.2)
    naturality q q' θ := by
      apply ConcreteCategory.hom_ext
      intro x
      exact NatTrans.naturality_apply (atElement χ σ x.1.1) θ
        (⟨x.1.2, x.2⟩ : (F.obj σ.left ⊗ Δ[n] ⊗ K).obj q) }

/-- It is coherent. -/
theorem copies.isCoherent_desc
    {χ : CoherentFamily (CategoryOfElements.π P ⋙ F) (CategoryOfElements.π P ⋙ G) K}
    (h : χ.IsCoherent) : (desc χ).IsCoherent := by
  intro k n θ σ
  ext q ⟨⟨u, a⟩, t, κ⟩
  refine Eq.trans ?_ (h.app_apply θ (elementChain σ u) a t κ)
  refine congrArg (fun x => (G.map _).app q x) ?_
  have e := atElement_eq χ ((nerve _).map θ.op (elementChain σ u))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e q) _

variable (P F G)

/-- Transformations out of the copies are those on the category of elements. -/
instance copies.isIso_onElements : IsIso (onElements P F G) := by
  refine ⟨{ app q := ↾fun φ => ⟨desc φ.1, isCoherent_desc φ.2⟩
            naturality := fun _ _ _ => rfl }, ?_, ?_⟩
  · ext q φ
    refine Subtype.ext (funext fun n => funext fun σ => ?_)
    ext m ⟨⟨u, a⟩, t⟩
    refine congrArg (fun v => (φ.1 n σ).app m (⟨⟨v, a⟩, t⟩ :
      ((copies P F).obj σ.left ⊗ Δ[n] ⊗ SSet.stdSimplex.obj q.unop).obj m)) ?_
    exact (congrArg (fun g => P.map g u) (σ.map_id 0)).trans (P.map_id_apply _ u)
  · ext q φ
    exact Subtype.ext (funext fun n => funext fun τ => atElement_eq φ.1 τ)

end Elements

section Free

variable {C I : Type} [SmallCategory C] [SmallCategory I] (c : C)

/-- The elements of the functor corepresented by `c`, with an index. -/
abbrev pointedIndex : C × I ⥤ Type := CategoryTheory.Prod.fst C I ⋙ coyoneda.obj (op c)

/-- The index at the identity of `c`. -/
def pointedIndex.base : I ⥤ (pointedIndex (I := I) c).Elements where
  obj i := ⟨(c, i), 𝟙 c⟩
  map f := ⟨(𝟙 c, f), Category.comp_id _⟩
  map_comp _ _ := Subtype.ext (Prod.ext (Category.comp_id _).symm rfl)

/-- The identity of `c` is initial among the arrows out of `c`. -/
def pointedIndex.adjunction : base (I := I) c ⊣
    CategoryOfElements.π (pointedIndex c) ⋙ CategoryTheory.Prod.snd C I :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun i e =>
        { toFun := fun f => f.1.2
          invFun := fun f => ⟨(e.2, f), Category.id_comp _⟩
          left_inv := fun f => Subtype.ext (Prod.ext (f.2.symm.trans (Category.id_comp _)) rfl)
          right_inv := fun _ => rfl }
      homEquiv_naturality_left_symm := fun _ _ =>
        Subtype.ext (Prod.ext (Category.id_comp _).symm rfl) }

variable {A B : I ⥤ SSet.{0}} {F G : C × I ⥤ SSet.{0}}

variable (A) in
/-- The free diagram on a diagram `A` at the object `c`. -/
abbrev freeAt : C × I ⥤ SSet.{0} :=
  copies (pointedIndex c) (CategoryTheory.Prod.snd C I ⋙ A)

namespace freeAt

variable (A) in
/-- The generating part of the free diagram. -/
def unit : A ⟶ CategoryTheory.Prod.sectR c I ⋙ freeAt c A where
  app i := { app _ := ↾fun a => (𝟙 c, a), naturality _ _ _ := rfl }
  naturality i j f := by
    ext q a
    exact Prod.ext (Category.comp_id _).symm rfl

/-- The map of free diagrams of a map of diagrams. -/
def map (α : A ⟶ B) : freeAt c A ⟶ freeAt c B :=
  (pointedIndex c ⋙ discrete) ◁ Functor.whiskerLeft (CategoryTheory.Prod.snd C I) α

variable {c}

/-- A map to the values of a diagram at `c` extends to the free diagram. -/
def desc (β : A ⟶ CategoryTheory.Prod.sectR c I ⋙ F) : freeAt c A ⟶ F where
  app d := { app q := ↾fun x => (F.map ((x.1, 𝟙 d.2) : (c, d.2) ⟶ d)).app q ((β.app d.2).app q x.2)
             naturality q r θ := by
               apply ConcreteCategory.hom_ext
               intro x
               exact NatTrans.naturality_apply (β.app d.2 ≫ F.map ((x.1, 𝟙 d.2) : (c, d.2) ⟶ d)) θ
                 x.2 }
  naturality d d' f := by
    ext q ⟨u, a⟩
    have h : ((𝟙 c, f.2) : (c, d.2) ⟶ (c, d'.2)) ≫ ((u ≫ f.1, 𝟙 d'.2) : (c, d'.2) ⟶ d') =
        ((u, 𝟙 d.2) : (c, d.2) ⟶ d) ≫ f :=
      Prod.ext (Category.id_comp _) ((Category.comp_id _).trans (Category.id_comp _).symm)
    refine Eq.trans (congrArg ((F.map ((u ≫ f.1, 𝟙 d'.2) : (c, d'.2) ⟶ d')).app q)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (β.naturality f.2) q) a)) ?_
    have h' := congrArg F.map h
    rw [F.map_comp, F.map_comp] at h'
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h' q) ((β.app d.2).app q a)

/-- The extension restricts to the given map. -/
theorem unit_desc (β : A ⟶ CategoryTheory.Prod.sectR c I ⋙ F) :
    unit c A ≫ Functor.whiskerLeft (CategoryTheory.Prod.sectR c I) (desc β) = β := by
  ext i q a
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id (c, i)) q) _

/-- Maps out of a free diagram agree when they do on the generating part. -/
theorem hom_ext {φ ψ : freeAt c A ⟶ F}
    (h : unit c A ≫ Functor.whiskerLeft (CategoryTheory.Prod.sectR c I) φ =
      unit c A ≫ Functor.whiskerLeft (CategoryTheory.Prod.sectR c I) ψ) : φ = ψ := by
  ext d q ⟨u, a⟩
  have key (φ : freeAt c A ⟶ F) : (φ.app d).app q (⟨u, a⟩ : ((freeAt c A).obj d).obj q) =
      (F.map ((u, 𝟙 d.2) : (c, d.2) ⟶ d)).app q ((φ.app (c, d.2)).app q
        (⟨𝟙 c, a⟩ : ((freeAt c A).obj (c, d.2)).obj q)) := by
    refine Eq.trans (congrArg ((φ.app d).app q) ?_) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (φ.naturality ((u, 𝟙 d.2) : (c, d.2) ⟶ d)) q)
        (⟨𝟙 c, a⟩ : ((freeAt c A).obj (c, d.2)).obj q))
    have ha : (A.map (𝟙 d.2)).app q a = a :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (A.map_id d.2) q) a
    exact Prod.ext (Category.id_comp (X := c) u).symm ha.symm
  refine (key φ).trans (Eq.trans ?_ (key ψ).symm)
  exact congrArg _ (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app h d.2) q) a)

/-- Maps of generating parts and extensions. -/
theorem map_desc (α : A ⟶ B) (β : B ⟶ CategoryTheory.Prod.sectR c I ⋙ F) :
    map c α ≫ desc β = desc (α ≫ β) := rfl

/-- Extensions followed by a map of diagrams. -/
theorem desc_comp (β : A ⟶ CategoryTheory.Prod.sectR c I ⋙ F) (φ : F ⟶ G) :
    desc β ≫ φ = desc (β ≫ Functor.whiskerLeft (CategoryTheory.Prod.sectR c I) φ) :=
  hom_ext ((Category.assoc _ _ _).symm.trans
    ((congrArg (fun t => t ≫ Functor.whiskerLeft (CategoryTheory.Prod.sectR c I) φ)
      (unit_desc β)).trans (unit_desc _).symm))

variable (c A G)

/-- A transformation out of the free diagram, on the generating part. -/
def restrict : coherentNat (freeAt c A) G ⟶
    coherentNat A (CategoryTheory.Prod.sectR c I ⋙ G) :=
  coherentNat.reindex (CategoryTheory.Prod.sectR c I) _ G ≫ coherentNat.precomp (unit c A) _

/-- **Transformations out of a free diagram are those of its generating part.** -/
theorem isWeakEquivalence_restrict : IsWeakEquivalence (restrict c A G) := by
  refine (congrArg IsWeakEquivalence ?_).mp ((isWeakEquivalence_of_isIso
    (copies.onElements (pointedIndex c) (CategoryTheory.Prod.snd C I ⋙ A) G)).comp
      (TangleGeneral.isWeakEquivalence_transpose (pointedIndex.adjunction (I := I) c) A
        (CategoryOfElements.π (pointedIndex c) ⋙ G)))
  ext q φ
  refine Subtype.ext (funext fun n => funext fun σ => ?_)
  ext m ⟨a, t⟩
  refine congrArg (fun b => (φ.1 n (σ ⋙ CategoryTheory.Prod.sectR c I)).app m (⟨⟨𝟙 c, b⟩, t⟩ :
    ((freeAt c A).obj (c, σ.left) ⊗ Δ[n] ⊗ SSet.stdSimplex.obj q.unop).obj m)) ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (A.map_id σ.left) m) a

end freeAt

end Free

end Supplements

end
