import Canon.Lemmas.InfinityCat.CorrespondenceSimplex
import Canon.Lemmas.MainEquivalence.Families.Proofs.ModuleTuples

/-!
# The modules of tuples of sheaves with an action

An operator of Hecke actions with permuted labels is read at the points of a prestack on which the
permutations act.  If its module is read at bundles with points, then the module of an object over
the operator is the inverse image of a tuple of crystals on bundles with points, with the actions.

## Main definitions and results

* `SatakeTheory.MainEquivalence.readPositions_along`: readings at points of another prestack.
* `SatakeTheory.MainEquivalence.PartTuple.atPosition`: a tuple with one of its positions.
* `SatakeTheory.MainEquivalence.Deck.Marks`: the labels of the module of an operator.
* `SatakeTheory.MainEquivalence.Deck.Marks.isEquivariant_component`: the modules.
-/

noncomputable section

universe u w

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory
  SSet InfinityCat ClassicalLanglands LanglandsStatement LanglandsSpectral DerivedGeometry
  LanglandsTheory
open SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre
open CategoryTheory.Functor (BaseChange)
open InfinityCat.SegalFibration (mapHo)
open LanglandsStatement.HeckeActionOperad (positionsMap toFinPtd)
open ModuleOperation (modulePosition)

namespace SatakeTheory.MainEquivalence

/-- Inverse images of tuples of sections along the identity. -/
theorem constantFamily_pullback_id {B E Z : SSet.{w}} (b : Z ⟶ B) (p : E ⟶ B ⊗ NFin.{w}) :
    constantFamily.pullback b p (𝟙 Z) (Category.id_comp b) = 𝟙 _ := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine CorrespondenceSimplex.mk_congr ((congrArg (· ≫ x.2.1) ?_).trans (Category.id_comp _)) _ _
  refine pullback.hom_ext (f := nerveMap (SubOperation.toOperation x.1)) ?_ ?_
  · exact (pullback.lift_fst _ _ _).trans (Category.id_comp _).symm
  · exact (pullback.lift_snd _ _ _).trans ((congrArg (_ ≫ ·)
      (MonoidalCategory.whiskerLeft_id _ _)).trans ((Category.comp_id _).trans
        (Category.id_comp _).symm))

/-- Inverse images of values along the identity. -/
theorem mapHo_pullValues_id {k : Type u} [Field k] [CharZero k] (Y : Prestack k) :
    mapHo (pullValues (𝟙 Y)) = 𝟭 _ := by
  have h (g : (Prestack.dgPoints Y : SSet.{u + 1}) ⟶ Prestack.dgPoints Y) (_ : g = 𝟙 _) (hg) :
      constantFamily.pullback (Prestack.dgPoints.algebra Y) (moduleFamilyProj k) g hg = 𝟙 _ := by
    subst g
    exact constantFamily_pullback_id _ _
  exact (congrArg mapHo (h _ (Prestack.dgPointsMap_id Y) _)).trans (FreeSections.mapHo_id _)

section Along

variable {k : Type u} [Field k] [CharZero k] {O D D' : Type (u + 1)} [Category.{0} O]
  [Category.{0} D] [Category.{0} D'] {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ DGAlgebra k} {𝒳 : SSet.{u + 1}} {q : 𝒳 ⟶ nerve O}
  {j : 𝒳 ⟶ correspondenceFamily ω β (moduleFamilyProj k)}
  (hj : j ≫ correspondenceFamily.proj ω β (moduleFamilyProj k) = q) {Y Y' : Prestack k}
  {κ : D ⥤ O} {Φ : D ⥤ FinPtd.{u + 1}} (ι : PositionEmbedding Φ (κ ⋙ π) (𝟭 FinPtd.{u + 1}))
  {a : nerve (KeptOperation ι) ⊗ (Prestack.dgPoints Y : SSet.{u + 1}) ⟶ W}
  (hω : a ≫ ω = fst _ _ ≫ nerveMap (KeptOperation.toWhole ι ⋙ Operation.along κ π))
  (hβ : a ≫ β = snd _ _ ≫ Prestack.dgPoints.algebra Y) (hq : IsCoCartesianFibration q)
  (T : D' ⥤ D) {t : Y' ⟶ Y}
  {a' : nerve (KeptOperation (ι.along T)) ⊗ (Prestack.dgPoints Y' : SSet.{u + 1}) ⟶ W}
  (hω' : a' ≫ ω =
    fst _ _ ≫ nerveMap (KeptOperation.toWhole (ι.along T) ⋙ Operation.along (T ⋙ κ) π))
  (hβ' : a' ≫ β = snd _ _ ≫ Prestack.dgPoints.algebra Y')

/-- **Readings at points of another prestack** are inverse images of readings. -/
theorem readPositions_along
    (h : a' = (nerveMap (KeptOperation.along ι T) ⊗ₘ Prestack.dgPointsMap t) ≫ a) :
    readPositions hj (ι.along T) hω' hβ' hq = moveBase (κ := κ) (κ' := T ⋙ κ) (indexFunctor q) T
      rfl ⋙ readPositions hj ι hω hβ hq ⋙ mapHo (pullValues t) := by
  subst h
  have hω₁ : (nerveMap (KeptOperation.along ι T) ▷ _ ≫ a) ≫ ω = fst _ _ ≫
      nerveMap (KeptOperation.toWhole (ι.along T) ⋙ Operation.along (T ⋙ κ) π) := by
    rw [Category.assoc, hω, whiskerRight_fst_assoc]
    rfl
  have hβ₁ : (nerveMap (KeptOperation.along ι T) ▷ _ ≫ a) ≫ β =
      snd _ _ ≫ Prestack.dgPoints.algebra Y := by
    rw [Category.assoc, hβ, whiskerRight_snd_assoc]
  have h₁ := moveBase_readPositions hj ι hω hβ hq T hω₁ hβ₁ (t := 𝟙 Y) (by
    rw [Prestack.dgPointsMap_id, MonoidalCategory.whiskerLeft_id, Category.id_comp])
  have h₂ := moveBase_readPositions hj (ι.along T) hω' hβ' hq (𝟭 D') hω₁ hβ₁ (t := t) (by
    rw [MonoidalCategory.tensorHom_def']
    exact (congrArg (· ≫ _) (MonoidalCategory.id_whiskerRight _ _)).trans
      ((Category.id_comp _).trans (Category.assoc _ _ _)))
  rw [mapHo_pullValues_id] at h₁
  exact h₂.trans (congrArg (· ⋙ mapHo (pullValues t)) h₁.symm)

end Along

open Classical in
/-- **A tuple with one of its positions**; the others are forgotten. -/
def PartTuple.atPosition {D : Type w} [Category.{0} D] {F : D ⥤ FinPtd.{w}} (X : D)
    (i : Fin (F.obj X).card) : PartTuple F where
  whole := X
  part := FinPtd.of 1
  select := fun a => if a = i then some (0 : Fin 1) else none
  position _ := i
  strictMono := Subsingleton.strictMono (α := Fin 1) _
  select_eq_some {a j} := by
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    change (if a = i then some (0 : Fin 1) else none) = some (0 : Fin 1) ↔ i = a
    by_cases h : a = i
    · exact iff_of_true (if_pos h) h.symm
    · exact iff_of_false (fun h' => nomatch (if_neg h).symm.trans h') fun h' => h h'.symm

namespace Deck

section Unit

variable {G : Type} [Group G] {S O : Type w} [Category.{0} S] [Category.{0} O] {𝒴 : Type*}
  [Category* 𝒴] {F : S ⥤ O} {h : Action G F} {x : S} {Q : 𝒴 ⥤ O}

/-- The elements of the group over an operator. -/
@[reducible] def atOperator (x : S) : Deck.{w} G ⥤ Deck.{w} G × S :=
  Functor.prod' (𝟭 _) ((Functor.const _).obj x)

variable (G) in
/-- The unit of the group, with the arrows to the other elements. -/
def unit : ActedObject (fun σ : G => translate.{w} σ) translate_comp where
  obj := ⟨1⟩
  move σ :=
    { hom := ⟨σ, by rw [one_mul]; exact (mul_one σ).symm⟩
      inv := ⟨σ⁻¹, by change σ * 1 * σ⁻¹ = 1; simp⟩
      hom_inv_id := Subsingleton.elim _ _
      inv_hom_id := Subsingleton.elim _ _ }
  move_mul _ _ := Subsingleton.elim _ _

variable (X : ActedOver Q fun σ => (h.act σ).app x)

/-- An object with an action over the elements of the group. -/
def ActedOver.atElements : ActedObject (fun σ : G => moveBase (κ := atOperator x ⋙ functor h)
      (κ' := atOperator x ⋙ functor h) Q (translate.{w} σ) rfl) fun σ τ =>
        moveBase_comp Q (translate_comp σ τ) :=
  (unit G).lift Q (κ := atOperator x ⋙ functor h) (fun _ => rfl) X.obj_eq X.move (fun σ => by
    have e : (atOperator x ⋙ functor h).map ((unit G).move σ).hom = (h.act σ).app x :=
      (congrArg (_ ≫ ·) (F.map_id _)).trans (Category.comp_id _)
    exact e ▸ X.isHomLift_move σ) X.move_mul

/-- Objects with an action over a group and an operator. -/
theorem ActedOver.isEquivariant_atOperator :
    (X.lift (h := h)).IsEquivariant (X.atElements.map (moveBase (κ := functor h)
      (κ' := atOperator x ⋙ functor h) Q (atOperator x) rfl) fun _ => rfl) (𝟙 _) := fun σ => by
  let t := moveBase (κ := functor h) (κ' := atOperator x ⋙ functor h) Q (atOperator x) rfl
  have h₁ := (congrArg (t.map (X.atElements.move σ).hom ≫ ·) (eqToHom_refl _ rfl)).trans
    (Category.comp_id _)
  refine Eq.trans ?_ ((Category.id_comp _).trans h₁).symm
  refine BaseChange.Hom.ext (Prod.ext (Subsingleton.elim _ _) ?_) ?_
  · exact Category.comp_id _
  · exact Category.comp_id _

end Unit

variable {S : Type (u + 1)} [Category.{0} S] {F : S ⥤ HeckeActionOperad.{u + 1}} {m : ℕ}
  (h : Action (Equiv.Perm (Fin m)) F)

/-- Names among `m` for the labels of the module of an operator, which permutations permute. -/
structure Marks (x : S) where
  /-- The names. -/
  mark : Fin (F.obj x).size → Fin m
  idle (σ p) : positionsMap ((h.act σ).app x) p = some (modulePosition (F.obj x)) →
    p = modulePosition (F.obj x)
  mark_label (σ : Equiv.Perm (Fin m)) (i) : σ (mark (((h.act σ).app x).label i)) = mark i

namespace Marks

variable {h} {x : S} (e : Marks h x)

/-- The operator with its permutations. -/
@[reducible] def permuted : ModuleSlots.Permuted.{u} m :=
  ModuleSlots.permuted (F.obj x) e.mark (fun σ => (h.act σ).app x)
    (congrArg (fun t => NatTrans.app t x) h.act_one)
    (fun σ τ => congrArg (fun t => NatTrans.app t x) (h.act_mul σ τ)) e.idle e.mark_label

/-- The operator with its permutations. -/
@[simps]
def functor : Deck.{u + 1} (Equiv.Perm (Fin m)) ⥤ ModuleSlots.{u} (Fin m) where
  obj τ := ⟨F.obj x, fun i => τ.elem (e.mark i)⟩
  map {τ τ'} f := ⟨(h.act f.1).app x ≫ F.map (𝟙 x), by
    rw [F.map_id, Category.comp_id]
    exact ⟨e.idle f.1, fun i => (congrArg (fun g : Equiv.Perm (Fin m) => g _) f.2.symm).trans
      (congrArg τ.elem (e.mark_label f.1 i))⟩⟩
  map_id τ := Subtype.ext (by
    change (h.act 1).app x ≫ F.map (𝟙 x) = 𝟙 _
    simp)
  map_comp f g := Subtype.ext (by
    change (h.act (f.1 * g.1)).app x ≫ F.map (𝟙 x) = _ ≫ _
    simp [h.act_mul])

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {𝒳 : SSet.{u + 1}} {α : 𝒳 ⟶ nerve HeckeActionOperad.{u + 1}}
  {j : 𝒳 ⟶ correspondenceFamily (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleFamilyProj k)}
  (hj : j ≫ correspondenceFamily.proj _ _ (moduleFamilyProj k) = α)
  (hα : IsCoCartesianFibration α)

/-- The action on an object with names for its labels. -/
theorem isEquivariant_permuted (X₀ : ActedOver (indexFunctor α) fun σ => (h.act σ).app x) :
    (X₀.atElements.map (moveBase (κ := ModuleSlots.forget (Fin m))
      (κ' := e.functor ⋙ ModuleSlots.forget (Fin m)) (indexFunctor α) e.functor rfl)
        fun _ => rfl).IsEquivariant (e.permuted.lift (indexFunctor α)
          (κ := ModuleSlots.forget (Fin m)) (fun _ => rfl) X₀.obj_eq X₀.move X₀.isHomLift_move
            X₀.move_mul) (𝟙 _) := fun σ => by
  let t := moveBase (κ := ModuleSlots.forget (Fin m)) (κ' := e.functor ⋙ ModuleSlots.forget (Fin m))
    (indexFunctor α) e.functor rfl
  have h₁ := (congrArg (t.map (X₀.atElements.move σ).hom ≫ ·) (eqToHom_refl _ rfl)).trans
    (Category.comp_id _)
  refine (congrArg (· ≫ _) h₁).trans ?_
  refine BaseChange.Hom.ext (Subtype.ext ?_) ?_
  · have h₂ : (h.act σ).app x ≫ F.map (𝟙 x) = (h.act σ).app x :=
      (congrArg (_ ≫ ·) (F.map_id x)).trans (Category.comp_id _)
    exact (Category.comp_id _).trans (h₂.trans (Category.id_comp _).symm)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The operators with some of their positions. -/
@[reducible] def parts (F : S ⥤ HeckeActionOperad.{u + 1}) : PartTuple (F ⋙ toFinPtd) ⥤ S :=
  PartTuple.toWhole (F ⋙ toFinPtd)

variable {Y : Prestack k} {s : Equiv.Perm (Fin m) → (Y ⟶ Y)} {hs : ∀ σ τ, s σ ≫ s τ = s (σ * τ)}
  (R : PointAction (π := toFinPtd) (h.along (parts F)) (partPositions F toFinPtd)
    (globalOperations χ hχ) (globalAlgebras χ hχ) s)
  (t : Y ⟶ (rootedTuples L m).deRham) (ht : ∀ σ, s σ ≫ t = t ≫ ModuleSlots.permutePoints m L σ)
  (X₀ : ActedOver (indexFunctor α) fun σ => (h.act σ).app x)

variable (F x) in
/-- The module of the operator. -/
@[reducible] def modulePart : PartTuple (F ⋙ toFinPtd) :=
  PartTuple.atPosition x (modulePosition (F.obj x))

/-- The points at the module are bundles with points. -/
def IsReadAt : Prop :=
  nerveMap (KeptOperation.along (actedPositions (π := toFinPtd) (h.along (parts F))
      (partPositions F toFinPtd) R.act_positions) (atOperator (modulePart F x))) ▷ _ ≫ R.points =
    (nerveMap (KeptOperation.along (ModuleSlots.position.{u} (Fin m)) e.functor) ⊗ₘ
      Prestack.dgPointsMap t) ≫ (ModuleSlots.labels m).points χ hχ

variable {e R t} (hR : e.IsReadAt R t)

include hR in
/-- The module is read at bundles with points. -/
theorem IsReadAt.read_eq : moveBase (κ' := atOperator (modulePart F x) ⋙
        Deck.functor (h.along (parts F))) (indexFunctor α) (atOperator (modulePart F x)) rfl ⋙
      R.read hj hα =
    moveBase (κ' := e.functor ⋙ ModuleSlots.forget (Fin m)) (indexFunctor α) e.functor rfl ⋙
      ModuleSlots.read m hj hα ⋙ mapHo (pullValues t) := by
  let ι := actedPositions (π := toFinPtd) (h.along (parts F)) (partPositions F toFinPtd)
    R.act_positions
  let T : Deck.{u + 1} (Equiv.Perm (Fin m)) ⥤ _ := atOperator (modulePart F x)
  have hω : (nerveMap (KeptOperation.along ι T) ▷ _ ≫ R.points) ≫ globalOperations χ hχ = fst _ _ ≫
      nerveMap (KeptOperation.toWhole (ι.along T) ⋙
        Operation.along (T ⋙ Deck.functor (h.along (parts F))) toFinPtd) := by
    rw [Category.assoc, R.points_operation, whiskerRight_fst_assoc]
    rfl
  have hβ : (nerveMap (KeptOperation.along ι T) ▷ _ ≫ R.points) ≫ globalAlgebras χ hχ =
      snd _ _ ≫ Prestack.dgPoints.algebra Y := by
    rw [Category.assoc, R.points_base, whiskerRight_snd_assoc]
  have h₁ := moveBase_readPositions hj ι R.points_operation R.points_base hα T hω hβ (t := 𝟙 Y) (by
    rw [Prestack.dgPointsMap_id, MonoidalCategory.whiskerLeft_id, Category.id_comp])
  have h₂ := readPositions_along hj (ModuleSlots.position.{u} (Fin m))
    (a := (ModuleSlots.labels m).points χ hχ) (chainPoints_operation _ _) (chainPoints_algebra _ _)
    hα e.functor hω hβ hR
  rw [mapHo_pullValues_id] at h₁
  exact h₁.trans h₂

include hR in
theorem IsReadAt.obj_component : (R.component (x := modulePart F x) hj hα hs X₀).obj =
    ((ModuleSlots.tuple hj hα e.permuted X₀).pull (hs := hs) ht).obj := by
  have h₁ := Functor.congr_obj (hR.read_eq hj hα) X₀.atElements.obj
  exact h₁

include hR in
/-- **The module of an object with an action** is an inverse image of a tuple of crystals on bundles
with points. -/
theorem IsReadAt.isEquivariant_component :
    (R.component (x := modulePart F x) hj hα hs X₀).IsEquivariant
      ((ModuleSlots.tuple hj hα e.permuted X₀).pull (hs := hs) ht)
        (eqToHom (hR.obj_component hj hα ht X₀)) := by
  let q := ModuleSlots.read m hj hα
  let c := mapHo (pullValues t)
  let T := moveBase (κ := Deck.functor (h.along (parts F))) (κ' := atOperator (modulePart F x) ⋙
    Deck.functor (h.along (parts F))) (indexFunctor α) (atOperator (modulePart F x)) rfl
  let T' := moveBase (κ := ModuleSlots.forget (Fin m))
    (κ' := e.functor ⋙ ModuleSlots.forget (Fin m)) (indexFunctor α) e.functor rfl
  have hp (σ) := (pullValues_comp rfl).trans
    ((congrArg (fun f => mapHo (pullValues f)) (ht σ).symm).trans (pullValues_comp rfl).symm)
  have hr (σ : Equiv.Perm (Fin m)) : moveBase (κ := ModuleSlots.forget (Fin m))
      (κ' := ModuleSlots.forget (Fin m)) (indexFunctor α) (ModuleSlots.relabel σ) rfl ⋙ q ⋙ c =
        (q ⋙ c) ⋙ mapHo (pullValues (s σ)) :=
    (CategoryTheory.Functor.assoc _ _ _).symm.trans
      ((congrArg (· ⋙ c) (ModuleSlots.relabel_read hj hα σ)).trans
        ((CategoryTheory.Functor.assoc _ _ _).trans ((congrArg (q ⋙ ·) (hp σ)).trans
          (CategoryTheory.Functor.assoc _ _ _).symm)))
  have h₁ := (ActedOver.isEquivariant_atOperator (h := h.along (parts F)) (x := modulePart F x)
    X₀).map (R.read hj hα) (R.moveBase_read hj hα) (hQ := fun σ τ => pullValues_comp (hs σ τ))
  have h₂ := X₀.atElements.isEquivariant_eqToHom_square (t := T)
    (hO := fun σ τ => moveBase_comp (indexFunctor α) (translate_prod_comp σ τ)) (fun _ => rfl)
    (R.moveBase_read hj hα) (hQ := fun σ τ => pullValues_comp (hs σ τ)) (t' := T')
    (r' := q ⋙ c) (fun _ => rfl) (hR := fun _ _ => moveBase_comp (indexFunctor α) rfl) hr
      (hR.read_eq hj hα)
  have h₃ := (X₀.atElements.map T' (hQ := fun _ _ => moveBase_comp (indexFunctor α) rfl)
    fun _ => rfl).isEquivariant_eqToHom_map (t := q) (fun σ => ModuleSlots.relabel_read hj hα σ)
      (hO := fun σ τ => pullValues_comp (ModuleSlots.permutePoints_comp L σ τ)) (r := c) hp
      (hQ := fun σ τ => pullValues_comp (hs σ τ)) (p := q ⋙ c) hr rfl
  have h₄ := ((e.isEquivariant_permuted X₀).map q (fun σ => ModuleSlots.relabel_read hj hα σ)
    (hQ := fun σ τ => pullValues_comp (ModuleSlots.permutePoints_comp L σ τ))).map c
      (hQ := fun σ τ => pullValues_comp (hs σ τ)) hp
  refine Eq.mp (congrArg _ ?_) ((h₁.comp h₂).comp (h₃.comp h₄))
  refine (congrArg₂ (· ≫ ·) ((congrArg (· ≫ _) ((R.read hj hα).map_id _)).trans
    (Category.id_comp _)) ((congrArg (_ ≫ ·) ((congrArg c.map (q.map_id _)).trans
      (c.map_id _))).trans (Category.comp_id _))).trans (eqToHom_trans _ _)

end Marks

end Deck

end SatakeTheory.MainEquivalence

end
