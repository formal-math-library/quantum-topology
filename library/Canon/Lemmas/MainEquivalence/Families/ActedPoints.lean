import Canon.Lemmas.MainEquivalence.DegreeParts.SymmetricObjects
import Canon.Lemmas.MainEquivalence.Families.ChainPoints
import Canon.Lemmas.SatakeTheory.Tori.Scalars.CorrespondenceSpan

/-!
# Points with an action of a group

A group acts on a functor to operators by natural maps.  Its elements, with an arrow for each way to
get from one to another, times the source of the functor are then a category over the operators on
which the group acts by translations.  If the group also acts on the points of a prestack and on
chains of objects at them, these chains have images over all operations of this category such that
the images at translated operations are those of moved points.

## Main definitions and results

* `SatakeTheory.MainEquivalence.Deck`: the category of the elements of a group.
* `SatakeTheory.MainEquivalence.Deck.functor`: the functor of an action.
* `SatakeTheory.MainEquivalence.Deck.ActedChains`, `SatakeTheory.MainEquivalence.Deck.BaseImages`:
  chains with an action, and their images.
* `SatakeTheory.MainEquivalence.Deck.start`: the unit of the group, an object with an action.
* `SatakeTheory.MainEquivalence.Deck.BaseImages.translate_acted`: images at translated operations.
* `SatakeTheory.MainEquivalence.Deck.actedPoints`: the points of a space given by the images; those at
  translated operations are moved points, `SatakeTheory.MainEquivalence.Deck.translate_actedPoints`.
-/

universe u w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- The elements of a group as objects, with an arrow for each way to get from one to another. -/
@[ext]
structure Deck (G : Type) : Type w where
  /-- The element. -/
  elem : G

namespace Deck

variable {G : Type} [Group G]

instance : Category.{0} (Deck.{w} G) where
  Hom σ τ := { ρ : G // σ.elem * ρ = τ.elem }
  id σ := ⟨1, mul_one _⟩
  comp f g := ⟨f.1 * g.1, by rw [← mul_assoc, f.2, g.2]⟩
  id_comp f := Subtype.ext (one_mul _)
  comp_id f := Subtype.ext (mul_one _)
  assoc f g h := Subtype.ext (mul_assoc _ _ _)

instance (σ τ : Deck.{w} G) : Subsingleton (σ ⟶ τ) :=
  ⟨fun f g => Subtype.ext (mul_left_cancel (f.2.trans g.2.symm))⟩

/-- The translations. -/
def translate (ρ : G) : Deck.{w} G ⥤ Deck.{w} G where
  obj σ := ⟨ρ * σ.elem⟩
  map f := ⟨f.1, (mul_assoc _ _ _).trans (congrArg (ρ * ·) f.2)⟩

variable {S : Type w} [Category.{0} S] {O : Type w} [Category.{0} O] {F : S ⥤ O}

/-- Translations compose. -/
theorem translate_comp (σ τ : G) : translate.{w} τ ⋙ translate σ = translate (σ * τ) :=
  CategoryTheory.Functor.ext (fun x => Deck.ext (mul_assoc σ τ x.elem).symm)
    fun _ _ _ => Subsingleton.elim _ _

/-- Translations of pairs compose. -/
theorem translate_prod_comp (σ τ : G) : (translate.{w} τ).prod (𝟭 S) ⋙ (translate σ).prod (𝟭 S) =
    (translate (σ * τ)).prod (𝟭 S) :=
  congrArg (Functor.prod · (𝟭 S)) (translate_comp σ τ)

/-- **The unit of the group**, with the arrows to its translates. -/
def start (e : S) :
    ActedObject (fun σ : G => (translate.{w} σ).prod (𝟭 S)) translate_prod_comp where
  obj := (⟨1⟩, e)
  move σ :=
    { hom := (⟨σ, by rw [one_mul]; exact (mul_one σ).symm⟩, 𝟙 e)
      inv := (⟨σ⁻¹, by change σ * 1 * σ⁻¹ = 1; simp⟩, 𝟙 e)
      hom_inv_id := Prod.ext (Subsingleton.elim _ _) (Category.comp_id _)
      inv_hom_id := Prod.ext (Subsingleton.elim _ _) (Category.comp_id _) }
  move_mul σ τ := by
    refine Prod.ext (Subsingleton.elim _ _) ?_
    simp [restrictArrow]

/-- An action of a group on a functor by natural maps. -/
structure Action (G : Type) [Group G] (F : S ⥤ O) where
  /-- The maps. -/
  act : G → (F ⟶ F)
  act_one : act 1 = 𝟙 F
  act_mul (σ τ : G) : act (σ * τ) = act σ ≫ act τ

attribute [simp] Action.act_one

variable (h : Action G F)

/-- The functor of an action. -/
def functor : Deck.{w} G × S ⥤ O where
  obj x := F.obj x.2
  map f := (h.act f.1.1).app _ ≫ F.map f.2
  map_id x := by
    change (h.act 1).app _ ≫ F.map (𝟙 _) = _
    simp
  map_comp f g := by
    change (h.act (f.1.1 * g.1.1)).app _ ≫ F.map (f.2 ≫ g.2) = _
    simp [h.act_mul]

/-- Translations keep it. -/
theorem translate_functor (ρ : G) : (translate ρ).prod (𝟭 S) ⋙ functor h = functor h :=
  rfl

section Cone

variable {π : O ⥤ FinPtd.{w}} {e₀ e₁ : S} (he₀ : IsInitial e₀) (he₁ : IsTerminal e₁)
  {r₁ : Fin (π.obj (F.obj e₁)).card}
  (hr : ∀ (σ : G) (e : S) (r : Fin (π.obj (F.obj e)).card),
    positionMap π ((h.act σ).app e ≫ F.map (he₁.from e)) r = some r₁)

/-- The whole operation. -/
abbrev wholeOperation (F : S ⥤ O) (r₁ : Fin (π.obj (F.obj e₁)).card) : Operation π where
  src := F.obj e₀
  tgt := F.obj e₁
  hom := F.map (he₀.to e₁)
  root := r₁

/-- The group acts on the whole operation. -/
def wholeMap (σ : G) : wholeOperation he₀ F r₁ ⟶ wholeOperation he₀ F r₁ where
  pre := (h.act σ).app e₀
  post := (h.act σ⁻¹).app e₁
  fac := by
    change _ ≫ F.map (he₀.to e₁) ≫ _ = F.map (he₀.to e₁)
    rw [(h.act σ⁻¹).naturality, ← Category.assoc, ← NatTrans.comp_app, ← h.act_mul, mul_inv_cancel,
      h.act_one, NatTrans.id_app, Category.id_comp]
  map_root := by
    have := hr σ⁻¹ e₁ r₁
    rwa [he₁.hom_ext (he₁.from e₁) (𝟙 _), F.map_id, Category.comp_id] at this

/-- Values of arrows after elements of the group compose. -/
theorem Action.act_map_act_map (σ τ : G) {a b c : S} (f : a ⟶ b) (g : b ⟶ c) :
    ((h.act σ).app a ≫ F.map f) ≫ (h.act τ).app b ≫ F.map g =
      (h.act (σ * τ)).app a ≫ F.map (f ≫ g) := by
  rw [Category.assoc, (h.act τ).naturality_assoc, h.act_mul, NatTrans.comp_app, F.map_comp,
    Category.assoc]

theorem Action.act_map_act (σ τ : G) {a b : S} (f : a ⟶ b) :
    ((h.act σ).app a ≫ F.map f) ≫ (h.act τ).app b = (h.act (σ * τ)).app a ≫ F.map f := by
  rw [Category.assoc, (h.act τ).naturality, h.act_mul, NatTrans.comp_app, Category.assoc]

/-- The whole operation maps to all operations of the functor of the action. -/
def wholeCone : (Functor.const _).obj (wholeOperation he₀ F r₁) ⟶
    Operation.along (functor h) π where
  app i :=
    { pre := (h.act i.src.1.elem).app e₀ ≫ F.map (he₀.to i.src.2)
      post := (h.act i.tgt.1.elem⁻¹).app i.tgt.2 ≫ F.map (he₁.from i.tgt.2)
      fac := by
        refine (congrArg (_ ≫ ·) (h.act_map_act_map _ _ _ _)).trans
          ((h.act_map_act_map _ _ _ _).trans ?_)
        rw [← mul_assoc, i.hom.1.2, mul_inv_cancel, h.act_one, he₀.hom_ext (_ ≫ _) (he₀.to e₁)]
        exact Category.id_comp _
      map_root := hr _ _ _ }
  naturality i j f := by
    have e : f.post.1.1 * i.tgt.1.elem⁻¹ = j.tgt.1.elem⁻¹ := eq_inv_of_mul_eq_one_right (by
      rw [← mul_assoc, f.post.1.2, mul_inv_cancel])
    refine Operation.Hom.ext ?_ ?_
    · refine (Category.id_comp _).trans (Eq.trans ?_ (h.act_map_act_map _ _ _ _).symm)
      rw [f.pre.1.2, he₀.hom_ext (_ ≫ _) (he₀.to j.src.2)]
      rfl
    · refine (Category.comp_id _).trans (Eq.trans ?_ (h.act_map_act_map _ _ _ _).symm)
      rw [e, he₁.hom_ext (_ ≫ _) (he₁.from j.tgt.2)]
      rfl

end Cone

section Acted

variable {π : O ⥤ FinPtd.{w}} {e₀ e₁ : S} (he₀ : IsInitial e₀) (he₁ : IsTerminal e₁)
  {r₁ : Fin (π.obj (F.obj e₁)).card}
  (hr : ∀ (σ : G) (e : S) (r : Fin (π.obj (F.obj e)).card),
    positionMap π ((h.act σ).app e ≫ F.map (he₁.from e)) r = some r₁)

variable (π) in
/-- The operations of the functor of an action up to translation. -/
structure BaseOperation (h : Action G F) where
  /-- The source. -/
  src : S
  /-- The target. -/
  tgt : S
  /-- The element of the group. -/
  elem : G
  /-- The arrow. -/
  hom : src ⟶ tgt
  /-- The output. -/
  root : Fin (π.obj (F.obj tgt)).card

variable {h}

/-- The operation up to translation. -/
abbrev toBase (i : Operation (functor h ⋙ π)) : BaseOperation π h :=
  ⟨i.src.2, i.tgt.2, i.hom.1.1, i.hom.2, i.root⟩

/-- Its value. -/
abbrev BaseOperation.value (b : BaseOperation π h) : Operation π :=
  ⟨F.obj b.src, F.obj b.tgt, (h.act b.elem).app b.src ≫ F.map b.hom, b.root⟩

include hr in
/-- The whole operation maps to the value. -/
def BaseOperation.map (b : BaseOperation π h) : wholeOperation he₀ F r₁ ⟶ b.value where
  pre := F.map (he₀.to b.src)
  post := (h.act b.elem⁻¹).app b.tgt ≫ F.map (he₁.from b.tgt)
  fac := by
    refine (congrArg (_ ≫ ·) (h.act_map_act_map _ _ _ _)).trans ?_
    rw [mul_inv_cancel, h.act_one, NatTrans.id_app, Category.id_comp, ← F.map_comp,
      he₀.hom_ext (_ ≫ _) (he₀.to e₁)]
  map_root := hr _ _ _

theorem wholeCone_app (i : Operation (functor h ⋙ π)) :
    (wholeCone h he₀ he₁ hr).app i =
      wholeMap h he₀ he₁ hr i.src.1.elem ≫ (toBase i).map he₀ he₁ hr := by
  refine Operation.Hom.ext rfl ?_
  have e : i.hom.1.1⁻¹ * i.src.1.elem⁻¹ = i.tgt.1.elem⁻¹ := by rw [← mul_inv_rev, i.hom.1.2]
  have h' := h.act_map_act i.hom.1.1⁻¹ i.src.1.elem⁻¹ (he₁.from i.tgt.2)
  rw [e] at h'
  exact h'.symm

variable {A C D : Type*} [Category* A] [Category* C] [Category* D] (p : C ⥤ Operation π × A)
  (q : D ⥤ A)

/-- A family of objects over the whole operation on which the group acts. -/
structure ActedChains where
  /-- The family. -/
  chain : D ⥤ C
  chain_comp : chain ⋙ p = Functor.prod' ((Functor.const _).obj (wholeOperation he₀ F r₁)) q
  /-- The action on its parameters. -/
  point : G → D ⥤ D
  point_comp (σ : G) : point σ ⋙ q = q
  point_mul (σ τ : G) : point σ ⋙ point τ = point (σ * τ)
  /-- The action on the objects. -/
  move (σ : G) : chain ⟶ point σ ⋙ chain
  isHomLift_move (σ : G) (x : D) :
    p.IsHomLift (Prod.mkHom (wholeMap h he₀ he₁ hr σ) (𝟙 (q.obj x))) ((move σ).app x)
  move_mul (σ τ : G) (x : D) : (move (σ * τ)).app x = (move σ).app x ≫
    (move τ).app ((point σ).obj x) ≫
      eqToHom (congrArg chain.obj (CategoryTheory.Functor.congr_obj (point_mul σ τ) x))

variable {he₀ he₁ hr p q} (c : ActedChains he₀ he₁ hr p q)

/-- Images of the objects along the maps to the operations up to translation. -/
structure BaseImages where
  /-- The images. -/
  obj (b : BaseOperation π h) (x : D) : C
  /-- The maps to the images. -/
  hom (b : BaseOperation π h) (x : D) : c.chain.obj x ⟶ obj b x
  isHomLift (b : BaseOperation π h) (x : D) :
    p.IsHomLift (Prod.mkHom (b.map he₀ he₁ hr) (𝟙 (q.obj x))) (hom b x)

/-- They exist if all maps of operations have lifts. -/
theorem nonempty_baseImages (hp : ∀ (a : C) {d : Operation π × A} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ) : Nonempty (BaseImages c) := by
  have key (b : BaseOperation π h) (x : D) : ∃ (y : C) (φ : c.chain.obj x ⟶ y),
      p.IsHomLift (Prod.mkHom (b.map he₀ he₁ hr) (𝟙 (q.obj x))) φ := by
    obtain ⟨y, φ, hφ⟩ := hp (c.chain.obj x) (eqToHom
      (CategoryTheory.Functor.congr_obj c.chain_comp x) ≫
        Prod.mkHom (b.map he₀ he₁ hr) (𝟙 (q.obj x)))
    exact ⟨y, φ, (IsHomLift.lift_eqToHom_comp_iff _ _ _ _).1 hφ⟩
  choose o φ hφ using key
  exact ⟨⟨o, φ, hφ⟩⟩

variable {c} (E : BaseImages c)

/-- The images of the objects along the maps to all operations, moved by the action. -/
def BaseImages.acted : FamilyImages p q c.chain (wholeCone h he₀ he₁ hr) where
  obj i x := E.obj (toBase i) ((c.point i.src.1.elem).obj x)
  hom i x := (c.move i.src.1.elem).app x ≫ E.hom (toBase i) ((c.point i.src.1.elem).obj x)
  isHomLift i x := by
    have h₁ := c.isHomLift_move i.src.1.elem x
    have h₂ : ∀ {a : A} (_ : q.obj ((c.point i.src.1.elem).obj x) = a),
        p.IsHomLift (Prod.mkHom ((toBase i).map he₀ he₁ hr) (𝟙 a))
          (E.hom (toBase i) ((c.point i.src.1.elem).obj x)) := by
      rintro _ rfl
      exact E.isHomLift (toBase i) _
    have h₃ := isHomLift_comp h₁ (h₂ (CategoryTheory.Functor.congr_obj (c.point_comp _) x))
    have e : Prod.mkHom ((wholeCone h he₀ he₁ hr).app i) (𝟙 (q.obj x)) =
        Prod.mkHom (wholeMap h he₀ he₁ hr i.src.1.elem) (𝟙 (q.obj x)) ≫
          Prod.mkHom ((toBase i).map he₀ he₁ hr) (𝟙 (q.obj x)) :=
      Prod.ext (wholeCone_app he₀ he₁ hr i) (Category.comp_id _).symm
    exact e ▸ h₃

/-- Translations of operations. -/
def translateOperation (h : Action G F) (π : O ⥤ FinPtd.{w}) (ρ : G) :
    Operation (functor h ⋙ π) ⥤ Operation (functor h ⋙ π) :=
  Operation.along ((translate ρ).prod (𝟭 S)) (functor h ⋙ π)

variable (hp : ∀ {a b : C} (φ : a ⟶ b), p.IsStronglyCocartesian (p.map φ) φ)

/-- **The images at translated operations are those of moved points.** -/
theorem BaseImages.translate_acted (ρ : G) :
    (translateOperation h π ρ).prod (𝟭 D) ⋙ E.acted.functor hp c.chain_comp =
      (𝟭 _).prod (c.point ρ) ⋙ E.acted.functor hp c.chain_comp := by
  let E' : FamilyImages p q c.chain
      ((Functor.const _).map (wholeMap h he₀ he₁ hr ρ) ≫ wholeCone h he₀ he₁ hr) :=
    { obj i x := E.acted.obj i ((c.point ρ).obj x)
      hom i x := (c.move ρ).app x ≫ E.acted.hom i ((c.point ρ).obj x)
      isHomLift i x := by
        have h₂ : ∀ {a : A} (_ : q.obj ((c.point ρ).obj x) = a), p.IsHomLift
            (Prod.mkHom ((wholeCone h he₀ he₁ hr).app i) (𝟙 a))
              (E.acted.hom i ((c.point ρ).obj x)) := by
          rintro _ rfl
          exact E.acted.isHomLift i _
        have e : Prod.mkHom (((Functor.const _).map (wholeMap h he₀ he₁ hr ρ) ≫
              wholeCone h he₀ he₁ hr).app i) (𝟙 (q.obj x)) =
            Prod.mkHom (wholeMap h he₀ he₁ hr ρ) (𝟙 (q.obj x)) ≫
              Prod.mkHom ((wholeCone h he₀ he₁ hr).app i) (𝟙 (q.obj x)) :=
          Prod.ext rfl (Category.comp_id _).symm
        have h₃ := isHomLift_comp (c.isHomLift_move ρ x)
          (h₂ (CategoryTheory.Functor.congr_obj (c.point_comp ρ) x))
        exact e ▸ h₃ }
  have ho (z : Operation (functor h ⋙ π) × D) : ((translateOperation h π ρ).prod (𝟭 D) ⋙
      E.acted.functor hp c.chain_comp).obj z = E'.obj z.1 z.2 :=
    congrArg (E.obj (toBase z.1))
      (CategoryTheory.Functor.congr_obj (c.point_mul ρ z.1.src.1.elem) z.2).symm
  have key (z : Operation (functor h ⋙ π) × D) : E'.hom z.1 z.2 ≫ eqToHom (ho z).symm =
      E.acted.hom ((translateOperation h π ρ).obj z.1) z.2 := by
    have h₁ : ∀ {b : BaseOperation π h} {y y' : D} (e : y = y'),
        eqToHom (congrArg c.chain.obj e) ≫ E.hom b y' =
          E.hom b y ≫ eqToHom (congrArg (E.obj b) e) := by
      rintro b y _ rfl
      simp
    have h₂ := h₁ (b := toBase z.1)
      (CategoryTheory.Functor.congr_obj (c.point_mul ρ z.1.src.1.elem) z.2)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) h₂.symm))).trans ?_)
    refine Eq.trans ?_ (congrArg (· ≫ _) (c.move_mul ρ z.1.src.1.elem z.2).symm)
    exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm
  refine (E'.functor_eq hp c.chain_comp ?_ ho ?_).trans
    (E'.functor_eq hp c.chain_comp ?_ (fun _ => rfl) ?_).symm
  · exact congrArg ((translateOperation h π ρ).prod (𝟭 D) ⋙ ·)
      (E.acted.functor_comp hp c.chain_comp)
  · intro z z' φ
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (key z)).trans ?_)
    exact (E.acted.hom_functor_map hp c.chain_comp
      (((translateOperation h π ρ).prod (𝟭 D)).map φ)).trans (congrArg (_ ≫ ·) (key z').symm)
  · exact (congrArg ((𝟭 _).prod (c.point ρ) ⋙ ·) (E.acted.functor_comp hp c.chain_comp)).trans
      (congrArg ((Operation.along (functor h) π).prod ·) (c.point_comp ρ))
  · intro z z' φ
    have h₁ := E.acted.hom_functor_map hp c.chain_comp (((𝟭 _).prod (c.point ρ)).map φ)
    have h₂ := (c.move ρ).naturality φ.2
    refine (congrArg (_ ≫ ·) (Category.id_comp _)).trans (Eq.trans ?_
      (congrArg (_ ≫ ·) (Category.comp_id _)).symm)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂.symm).trans
      (Category.assoc _ _ _))

end Acted

section Points

variable {k : Type u} [CommRing k] {S O : Type (u + 1)} [Category.{0} S] [Category.{0} O]
  {F : S ⥤ O} {h : Action G F} {π : O ⥤ FinPtd.{u + 1}} {e₀ e₁ : S} {he₀ : IsInitial e₀}
  {he₁ : IsTerminal e₁} {r₁ : Fin (π.obj (F.obj e₁)).card}
  {hr : ∀ (σ : G) (e : S) (r : Fin (π.obj (F.obj e)).card),
    positionMap π ((h.act σ).app e ≫ F.map (he₁.from e)) r = some r₁}
  {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ Operation π × CommAlgCat.{u} k}
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {q : W ⟶ nerve C}
  (hq : IsPullback q (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hp : ∀ {a b : C} (φ : a ⟶ b), p.IsStronglyCocartesian (p.map φ) φ)
  {P : ClassicalPrestack k} {c : ActedChains he₀ he₁ hr p P.p} (E : BaseImages c)

/-- **The points over all operations** of chains with an action. -/
abbrev actedPoints : nerve (Operation (functor h ⋙ π)) ⊗
      (Prestack.dgPoints P.deRham : SSet.{u + 1}) ⟶ pullback a (toAnimated k) :=
  chainPoints hq (E.acted.functor_comp hp c.chain_comp)

/-- **The points at translated operations are the moved points.** -/
theorem translate_actedPoints {s : P.toBasedCategory ⥤ᵇ P.toBasedCategory} {σ : G}
    (hs : s.toFunctor = c.point σ) : nerveMap (translateOperation h π σ) ▷ _ ≫
        actedPoints hq hp E =
      _ ◁ Prestack.dgPointsMap (ClassicalPrestack.deRhamMap s) ≫ actedPoints hq hp E := by
  have hΦ : ((translateOperation h π σ).prod (𝟭 _) ⋙ E.acted.functor hp c.chain_comp) ⋙ p =
      (Operation.along (functor h) π).prod P.p :=
    congrArg ((translateOperation h π σ).prod (𝟭 _) ⋙ ·) (E.acted.functor_comp hp c.chain_comp)
  have h₁ := map_chainPoints hq (E.acted.functor_comp hp c.chain_comp) (translateOperation h π σ)
    (BasedFunctor.id P.toBasedCategory) hΦ rfl rfl
  have h₂ := map_chainPoints hq (E.acted.functor_comp hp c.chain_comp) (𝟭 _) s hΦ rfl
    (hs ▸ (E.translate_acted hp σ).symm)
  exact h₁.trans h₂.symm

end Points

end Deck

end SatakeTheory.MainEquivalence

end
