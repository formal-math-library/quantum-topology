import Canon.Lemmas.MainEquivalence.Reducible.TupleMaps

/-!
# Functors that agree on tuples of labels agree on labels

A product of labels times a tuple of labels is a tuple again.  We show that maps of products of
labels become maps of tuples in this way, by induction over their construction.  So two functors
that agree on products of tuples agree on all products of labels.

## Main definitions

* `SatakeTheory.MainEquivalence.LabelTuple.mul`: a product of labels times a tuple.
* `SatakeTheory.MainEquivalence.IsTupleAction`: maps that are maps of tuples after multiplication.

## Main results

* `SatakeTheory.MainEquivalence.IsLabelMap.isTupleAction`: maps of products of labels.
* `SatakeTheory.MainEquivalence.AgreeOnTuples.agreeOnLabels`: functors that agree on tuples agree on
  labels.
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

variable {𝒟 𝒲 𝒥 𝒞 𝒰 : Type*} [Category* 𝒟] [MonoidalCategory 𝒟] [Category* 𝒲]
  [MonoidalCategory 𝒲] [Category* 𝒥] [Category* 𝒞] [MonoidalCategory 𝒞] [SymmetricCategory 𝒞]
  [Category* 𝒰]

/-- **A product of labels times a tuple.** -/
def LabelTuple.mul : FreeMonoidalCategory (𝒟 ⊕ 𝒲) → LabelTuple 𝒟 𝒲 → LabelTuple 𝒟 𝒲
  | .of (.inl K), x => x.mulFixed K
  | .of (.inr W), x => x.mulMoving W
  | .unit, x => x
  | .tensor s t, x => mul s (mul t x)

/-- The product of labels times the product of a tuple is the product of a tuple. -/
def LabelTuple.mulIso (Ψ : 𝒟 ⥤ 𝒞) [Ψ.Monoidal] (C : 𝒲 ⥤ 𝒞) :
    ∀ (s : FreeMonoidalCategory (𝒟 ⊕ 𝒲)) (x : LabelTuple 𝒟 𝒲),
      labelProduct Ψ C s ⊗ x.product Ψ C ≅ (mul s x).product Ψ C
  | .of (.inl K), x => (α_ _ _ _).symm ≪≫ whiskerRightIso (Functor.Monoidal.μIso Ψ K x.fixed) _
  | .of (.inr W), x =>
    ⟨swapFirst (C.obj W) (Ψ.obj x.fixed) (tensorTuple fun i => C.obj (x.moving i)),
      swapFirst _ _ _, swapFirst_swapFirst .., swapFirst_swapFirst ..⟩
  | .unit, _ => λ_ _
  | .tensor s t, x => α_ _ _ _ ≪≫ whiskerLeftIso _ (mulIso Ψ C t x) ≪≫ mulIso Ψ C s (mul t x)

section Monoidal

variable {Ψ : 𝒟 ⥤ 𝒞} [Ψ.Monoidal] {C : 𝒲 ⥤ 𝒞} [C.OplaxMonoidal] {e : 𝒥 ⥤ 𝒟} {j : 𝒥 ⥤ 𝒲}
  {ι : e ⋙ Ψ ⟶ j ⋙ C} {r s t s' t' : FreeMonoidalCategory (𝒟 ⊕ 𝒲)}

/-- A product of labels times a map of tuples is a map of tuples. -/
theorem IsTupleMap.exists_mul (s : FreeMonoidalCategory (𝒟 ⊕ 𝒲)) {x y : LabelTuple 𝒟 𝒲}
    {f : x.product Ψ C ⟶ y.product Ψ C} (hf : IsTupleMap ι f) :
    ∃ g : (x.mul s).product Ψ C ⟶ (y.mul s).product Ψ C, IsTupleMap ι g ∧
      labelProduct Ψ C s ◁ f ≫ (y.mulIso Ψ C s).hom = (x.mulIso Ψ C s).hom ≫ g := by
  induction s generalizing x y with
  | of a =>
    cases a with
    | inl K => exact hf.exists_mulFixed K
    | inr W => exact hf.exists_mulMoving W
  | unit => exact ⟨f, hf, leftUnitor_naturality f⟩
  | tensor s t hs ht =>
    obtain ⟨g, hg, h⟩ := ht hf
    obtain ⟨g', hg', h'⟩ := hs hg
    have key {S T A B A₁ B₁ A₂ B₂ : 𝒞} {f : A ⟶ B} {a : T ⊗ A ⟶ A₁} {b : T ⊗ B ⟶ B₁} {g : A₁ ⟶ B₁}
        {a' : S ⊗ A₁ ⟶ A₂} {b' : S ⊗ B₁ ⟶ B₂} {g' : A₂ ⟶ B₂} (h : T ◁ f ≫ b = a ≫ g)
        (h' : S ◁ g ≫ b' = a' ≫ g') :
        (S ⊗ T) ◁ f ≫ (α_ _ _ _).hom ≫ S ◁ b ≫ b' =
          ((α_ _ _ _).hom ≫ S ◁ a ≫ a') ≫ g' := by
      rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, h, whiskerLeft_comp_assoc,
        h', Category.assoc, Category.assoc]
    exact ⟨g', hg', key h h'⟩

variable (ι) in
/-- Maps of products of labels that are **maps of tuples after multiplication** with tuples. -/
def IsTupleAction (f : labelProduct Ψ C s ⟶ labelProduct Ψ C t) : Prop :=
  ∀ x : LabelTuple 𝒟 𝒲, ∃ g : (x.mul s).product Ψ C ⟶ (x.mul t).product Ψ C, IsTupleMap ι g ∧
    f ▷ x.product Ψ C ≫ (x.mulIso Ψ C t).hom = (x.mulIso Ψ C s).hom ≫ g

/-- Identities are maps of tuples. -/
theorem isTupleMap_id (x : LabelTuple 𝒟 𝒲) : IsTupleMap ι (𝟙 (x.product Ψ C)) := by
  have h := isTupleMap_fixed ι (𝟙 x.fixed) x.moving
  rw [CategoryTheory.Functor.map_id, id_whiskerRight] at h
  exact h

/-- Composites of maps that act on tuples. -/
theorem IsTupleAction.comp {f : labelProduct Ψ C r ⟶ labelProduct Ψ C s}
    {g : labelProduct Ψ C s ⟶ labelProduct Ψ C t} (hf : IsTupleAction ι f)
    (hg : IsTupleAction ι g) : IsTupleAction ι (f ≫ g) := fun x => by
  obtain ⟨a, ha, ha'⟩ := hf x
  obtain ⟨b, hb, hb'⟩ := hg x
  exact ⟨a ≫ b, ha.comp hb, by rw [comp_whiskerRight, Category.assoc, hb', reassoc_of% ha']⟩

/-- Products of maps that act on tuples. -/
theorem IsTupleAction.tensor {f : labelProduct Ψ C s ⟶ labelProduct Ψ C t}
    {f' : labelProduct Ψ C s' ⟶ labelProduct Ψ C t'} (hf : IsTupleAction ι f)
    (hf' : IsTupleAction ι f') :
    IsTupleAction ι (s := .tensor s s') (t := .tensor t t') (f ⊗ₘ f') := fun x => by
  obtain ⟨a, ha, ha'⟩ := hf' x
  obtain ⟨b, hb, hb'⟩ := ha.exists_mul s
  obtain ⟨c, hc, hc'⟩ := hf (x.mul t')
  have key {S S' T T' A A₁ A₂ B₁ B₂ D₂ : 𝒞} {f : S ⟶ T} {f' : S' ⟶ T'} {u : S' ⊗ A ⟶ A₁}
      {v : T' ⊗ A ⟶ B₁} {a : A₁ ⟶ B₁} {p : S ⊗ A₁ ⟶ A₂} {q : S ⊗ B₁ ⟶ B₂} {r : T ⊗ B₁ ⟶ D₂}
      {b : A₂ ⟶ B₂} {c : B₂ ⟶ D₂} (h₁ : f' ▷ A ≫ v = u ≫ a) (h₂ : S ◁ a ≫ q = p ≫ b)
      (h₃ : f ▷ B₁ ≫ r = q ≫ c) :
      (f ⊗ₘ f') ▷ A ≫ (α_ _ _ _).hom ≫ T ◁ v ≫ r = ((α_ _ _ _).hom ≫ S ◁ u ≫ p) ≫ b ≫ c := by
    rw [tensorHom_def', comp_whiskerRight, Category.assoc, associator_naturality_left_assoc,
      associator_naturality_middle_assoc, ← whisker_exchange_assoc, h₃, ← whiskerLeft_comp_assoc,
      h₁, whiskerLeft_comp_assoc, reassoc_of% h₂, Category.assoc, Category.assoc]
  exact ⟨b ≫ c, hb.comp hc, key ha' hb' hc'⟩

/-- Identities act on tuples. -/
theorem isTupleAction_id (s : FreeMonoidalCategory (𝒟 ⊕ 𝒲)) :
    IsTupleAction ι (𝟙 (labelProduct Ψ C s)) := fun _ =>
  ⟨𝟙 _, isTupleMap_id _, by rw [id_whiskerRight, Category.id_comp, Category.comp_id]⟩

/-- A product of labels times a map that acts on tuples. -/
theorem IsTupleAction.whiskerLeft {f : labelProduct Ψ C s ⟶ labelProduct Ψ C t}
    (hf : IsTupleAction ι f) (r : FreeMonoidalCategory (𝒟 ⊕ 𝒲)) :
    IsTupleAction ι (s := .tensor r s) (t := .tensor r t) (labelProduct Ψ C r ◁ f) :=
  id_tensorHom (labelProduct Ψ C r) f ▸ (isTupleAction_id r).tensor hf

/-- A map that acts on tuples times a product of labels. -/
theorem IsTupleAction.whiskerRight {f : labelProduct Ψ C s ⟶ labelProduct Ψ C t}
    (hf : IsTupleAction ι f) (r : FreeMonoidalCategory (𝒟 ⊕ 𝒲)) :
    IsTupleAction ι (s := .tensor s r) (t := .tensor t r) (f ▷ labelProduct Ψ C r) :=
  tensorHom_id f (labelProduct Ψ C r) ▸ hf.tensor (isTupleAction_id r)

/-- The associators act on tuples. -/
theorem isTupleAction_associator (r s t : FreeMonoidalCategory (𝒟 ⊕ 𝒲)) :
    IsTupleAction ι (s := .tensor (.tensor r s) t) (t := .tensor r (.tensor s t))
      (α_ (labelProduct Ψ C r) (labelProduct Ψ C s) (labelProduct Ψ C t)).hom := fun _ => by
  have key {R S T A A₁ A₂ A₃ : 𝒞} (a : T ⊗ A ⟶ A₁) (b : S ⊗ A₁ ⟶ A₂) (c : R ⊗ A₂ ⟶ A₃) :
      (α_ R S T).hom ▷ A ≫ (α_ _ _ _).hom ≫ R ◁ ((α_ _ _ _).hom ≫ S ◁ a ≫ b) ≫ c =
        ((α_ _ _ _).hom ≫ (R ⊗ S) ◁ a ≫ (α_ _ _ _).hom ≫ R ◁ b ≫ c) ≫ 𝟙 _ := by
    simp
  exact ⟨𝟙 _, isTupleMap_id _, key ..⟩

/-- The inverse associators act on tuples. -/
theorem isTupleAction_associator_inv (r s t : FreeMonoidalCategory (𝒟 ⊕ 𝒲)) :
    IsTupleAction ι (s := .tensor r (.tensor s t)) (t := .tensor (.tensor r s) t)
      (α_ (labelProduct Ψ C r) (labelProduct Ψ C s) (labelProduct Ψ C t)).inv := fun _ => by
  have key {R S T A A₁ A₂ A₃ : 𝒞} (a : T ⊗ A ⟶ A₁) (b : S ⊗ A₁ ⟶ A₂) (c : R ⊗ A₂ ⟶ A₃) :
      (α_ R S T).inv ▷ A ≫ (α_ _ _ _).hom ≫ (R ⊗ S) ◁ a ≫ (α_ _ _ _).hom ≫ R ◁ b ≫ c =
        ((α_ _ _ _).hom ≫ R ◁ ((α_ _ _ _).hom ≫ S ◁ a ≫ b) ≫ c) ≫ 𝟙 _ := by
    simp
  exact ⟨𝟙 _, isTupleMap_id _, key ..⟩

/-- The left unitors act on tuples. -/
theorem isTupleAction_leftUnitor (s : FreeMonoidalCategory (𝒟 ⊕ 𝒲)) :
    IsTupleAction ι (s := .tensor .unit s) (t := s) (λ_ (labelProduct Ψ C s)).hom := fun _ => by
  have key {S A A₁ : 𝒞} (a : S ⊗ A ⟶ A₁) :
      (λ_ S).hom ▷ A ≫ a = ((α_ _ _ _).hom ≫ 𝟙_ 𝒞 ◁ a ≫ (λ_ _).hom) ≫ 𝟙 _ := by
    simp
  exact ⟨𝟙 _, isTupleMap_id _, key _⟩

/-- The inverse left unitors act on tuples. -/
theorem isTupleAction_leftUnitor_inv (s : FreeMonoidalCategory (𝒟 ⊕ 𝒲)) :
    IsTupleAction ι (s := s) (t := .tensor .unit s) (λ_ (labelProduct Ψ C s)).inv := fun _ => by
  have key {S A A₁ : 𝒞} (a : S ⊗ A ⟶ A₁) :
      (λ_ S).inv ▷ A ≫ (α_ _ _ _).hom ≫ 𝟙_ 𝒞 ◁ a ≫ (λ_ _).hom = a ≫ 𝟙 _ := by
    simp
  exact ⟨𝟙 _, isTupleMap_id _, key _⟩

/-- The right unitors act on tuples. -/
theorem isTupleAction_rightUnitor (s : FreeMonoidalCategory (𝒟 ⊕ 𝒲)) :
    IsTupleAction ι (s := .tensor s .unit) (t := s) (ρ_ (labelProduct Ψ C s)).hom := fun _ => by
  have key {S A A₁ : 𝒞} (a : S ⊗ A ⟶ A₁) :
      (ρ_ S).hom ▷ A ≫ a = ((α_ _ _ _).hom ≫ S ◁ (λ_ _).hom ≫ a) ≫ 𝟙 _ := by
    simp
  exact ⟨𝟙 _, isTupleMap_id _, key _⟩

/-- The inverse right unitors act on tuples. -/
theorem isTupleAction_rightUnitor_inv (s : FreeMonoidalCategory (𝒟 ⊕ 𝒲)) :
    IsTupleAction ι (s := s) (t := .tensor s .unit) (ρ_ (labelProduct Ψ C s)).inv := fun _ => by
  have key {S A A₁ : 𝒞} (a : S ⊗ A ⟶ A₁) :
      (ρ_ S).inv ▷ A ≫ (α_ _ _ _).hom ≫ S ◁ (λ_ _).hom ≫ a = a ≫ 𝟙 _ := by
    simp
  exact ⟨𝟙 _, isTupleMap_id _, key _⟩

/-- Maps of labels at the point act on tuples. -/
theorem isTupleAction_fixed {K K' : 𝒟} (f : K ⟶ K') :
    IsTupleAction ι (s := fixedLabel K) (t := fixedLabel K') (Ψ.map f) := fun x =>
  ⟨_, isTupleMap_fixed ι (f ▷ x.fixed) x.moving, whiskerRight_mulFirst ..⟩

/-- Maps of labels that move act on tuples. -/
theorem isTupleAction_moving {W W' : 𝒲} (f : W ⟶ W') :
    IsTupleAction ι (s := movingLabel W) (t := movingLabel W') (C.map f) := fun x =>
  ⟨_, isTupleMap_moving ι x.fixed f x.moving, whiskerRight_swapFirst ..⟩

/-- Labels that come together act on tuples. -/
theorem isTupleAction_join (W W' : 𝒲) :
    IsTupleAction ι (s := movingLabel (W ⊗ W')) (t := .tensor (movingLabel W) (movingLabel W'))
      (δ C W W') := fun x =>
  ⟨_, .join x.fixed W W' x.moving, cut_comp_swapFirst ..⟩

/-- The unit acts on tuples. -/
theorem isTupleAction_unit : IsTupleAction ι (s := .unit) (t := fixedLabel (𝟙_ 𝒟)) (ε Ψ) :=
  fun x => ⟨_, isTupleMap_fixed ι (λ_ x.fixed).inv x.moving, unit_mulFirst ..⟩

/-- The counit acts on tuples. -/
theorem isTupleAction_counit : IsTupleAction ι (s := fixedLabel (𝟙_ 𝒟)) (t := .unit) (η Ψ) :=
  fun x => by
  have h := unit_mulFirst Ψ x.fixed (tensorTuple fun i => C.obj (x.moving i))
  have key : η Ψ ▷ x.product Ψ C ≫ (λ_ _).hom = mulFirst Ψ (𝟙_ 𝒟) x.fixed _ ≫
      Ψ.map (λ_ x.fixed).hom ▷ _ := by
    rw [← cancel_epi (ε Ψ ▷ x.product Ψ C), reassoc_of% h, ← comp_whiskerRight,
      ← comp_whiskerRight_assoc, ← Functor.map_comp]
    simp
  exact ⟨_, isTupleMap_fixed ι (λ_ x.fixed).hom x.moving, key⟩

/-- Products of labels at the point act on tuples. -/
theorem isTupleAction_mul (K K' : 𝒟) :
    IsTupleAction ι (s := .tensor (fixedLabel K) (fixedLabel K')) (t := fixedLabel (K ⊗ K'))
      (μ Ψ K K') := fun x => by
  have h := mulFirst_mulFirst Ψ K K' x.fixed (tensorTuple fun i => C.obj (x.moving i))
  have key : μ Ψ K K' ▷ x.product Ψ C ≫ mulFirst Ψ (K ⊗ K') x.fixed _ =
      ((α_ _ _ _).hom ≫ Ψ.obj K ◁ mulFirst Ψ K' x.fixed _ ≫ mulFirst Ψ K _ _) ≫
        Ψ.map (α_ _ _ _).inv ▷ _ := by
    rw [h, Category.assoc, Category.assoc, ← comp_whiskerRight, ← Functor.map_comp]
    simp
  exact ⟨_, isTupleMap_fixed ι (α_ _ _ _).inv x.moving, key⟩

/-- Labels at the point that are cut in two act on tuples. -/
theorem isTupleAction_comul (K K' : 𝒟) :
    IsTupleAction ι (s := fixedLabel (K ⊗ K')) (t := .tensor (fixedLabel K) (fixedLabel K'))
      (δ Ψ K K') := fun x => by
  have h := mulFirst_mulFirst Ψ K K' x.fixed (tensorTuple fun i => C.obj (x.moving i))
  have key : δ Ψ K K' ▷ x.product Ψ C ≫
      (α_ _ _ _).hom ≫ Ψ.obj K ◁ mulFirst Ψ K' x.fixed _ ≫ mulFirst Ψ K _ _ =
        mulFirst Ψ (K ⊗ K') x.fixed _ ≫ Ψ.map (α_ _ _ _).hom ▷ _ := by
    rw [h, ← comp_whiskerRight_assoc]
    simp
  exact ⟨_, isTupleMap_fixed ι (α_ _ _ _).hom x.moving, key⟩

end Monoidal

section Braided

variable [BraidedCategory 𝒟] {Ψ : 𝒟 ⥤ 𝒞} [Ψ.Braided] {C : 𝒲 ⥤ 𝒞} [C.OplaxMonoidal] {e : 𝒥 ⥤ 𝒟}
  {j : 𝒥 ⥤ 𝒲} {ι : e ⋙ Ψ ⟶ j ⋙ C}

/-- Labels that begin to move act on tuples. -/
theorem isTupleAction_insert (J : 𝒥) :
    IsTupleAction ι (s := fixedLabel (e.obj J)) (t := movingLabel (j.obj J)) (ι.app J) := fun x =>
  ⟨_, (isTupleMap_fixed ι (β_ (e.obj J) x.fixed).hom x.moving).comp (.insert x.fixed J x.moving),
    whiskerRight_comp_swapFirst Ψ (e.obj J) x.fixed (ι.app J) _⟩

/-- The braidings of two labels act on tuples. -/
theorem isTupleAction_braiding_of (a b : 𝒟 ⊕ 𝒲) :
    IsTupleAction ι (s := .tensor (.of a) (.of b)) (t := .tensor (.of b) (.of a))
      (β_ (labelProduct Ψ C (.of a)) (labelProduct Ψ C (.of b))).hom := by
  cases a with
  | inl K => cases b with
    | inl K' =>
      have h := (isTupleAction_mul (ι := ι) K K').comp
        ((isTupleAction_fixed (β_ K K').hom).comp (isTupleAction_comul K' K))
      have key : μ Ψ K K' ≫ Ψ.map (β_ K K').hom ≫ δ Ψ K' K = (β_ (Ψ.obj K) (Ψ.obj K')).hom := by
        simp
      exact key ▸ h
    | inr W =>
      exact fun _ =>
        ⟨𝟙 _, isTupleMap_id _, (braiding_comp_mulFirst ..).trans (Category.comp_id _).symm⟩
  | inr W => cases b with
    | inl K =>
      refine fun x => ⟨𝟙 _, isTupleMap_id _, ?_⟩
      have h := braiding_comp_mulFirst Ψ K x.fixed (C.obj W)
        (tensorTuple fun i => C.obj (x.moving i))
      have key : (β_ (C.obj W) (Ψ.obj K)).hom ▷ x.product Ψ C ≫ (α_ _ _ _).hom ≫
          Ψ.obj K ◁ swapFirst (C.obj W) (Ψ.obj x.fixed) _ ≫ mulFirst Ψ K x.fixed (C.obj W ⊗ _) =
            ((α_ _ _ _).hom ≫ C.obj W ◁ mulFirst Ψ K x.fixed _ ≫ swapFirst _ _ _) ≫ 𝟙 _ := by
        rw [← h, ← comp_whiskerRight_assoc]
        simp
      exact key
    | inr W' =>
      exact fun x =>
        ⟨_, isTupleMap_swapFirst ι x.fixed W W' x.moving, braiding_comp_swapFirst ..⟩

/-- **Braidings act on tuples.** -/
theorem isTupleAction_braiding (s t : FreeMonoidalCategory (𝒟 ⊕ 𝒲)) :
    IsTupleAction ι (s := .tensor s t) (t := .tensor t s)
      (β_ (labelProduct Ψ C s) (labelProduct Ψ C t)).hom := by
  induction s with
  | unit =>
    have h := (isTupleAction_leftUnitor (ι := ι) t).comp (isTupleAction_rightUnitor_inv t)
    exact (braiding_tensorUnit_left (labelProduct Ψ C t)).symm ▸ h
  | tensor s s' h h' =>
    have h₁ := (isTupleAction_associator (ι := ι) s s' t).comp
      ((h'.whiskerLeft s).comp ((isTupleAction_associator_inv s t s').comp
        ((h.whiskerRight s').comp (isTupleAction_associator t s s'))))
    exact (BraidedCategory.braiding_tensor_left_hom (labelProduct Ψ C s) (labelProduct Ψ C s')
      (labelProduct Ψ C t)).symm ▸ h₁
  | of a =>
    induction t with
    | unit =>
      have h := (isTupleAction_rightUnitor (ι := ι) (.of a)).comp
        (isTupleAction_leftUnitor_inv (.of a))
      exact (braiding_tensorUnit_right (labelProduct Ψ C (.of a))).symm ▸ h
    | tensor t t' h h' =>
      have h₁ := (isTupleAction_associator_inv (ι := ι) (.of a) t t').comp
        ((h.whiskerRight t').comp ((isTupleAction_associator t (.of a) t').comp
          ((h'.whiskerLeft t).comp (isTupleAction_associator_inv t t' (.of a)))))
      exact (BraidedCategory.braiding_tensor_right_hom (labelProduct Ψ C (.of a))
        (labelProduct Ψ C t) (labelProduct Ψ C t')).symm ▸ h₁
    | of b => exact isTupleAction_braiding_of a b

/-- **Maps of products of labels act on tuples.** -/
theorem IsLabelMap.isTupleAction {s t : FreeMonoidalCategory (𝒟 ⊕ 𝒲)}
    {f : labelProduct Ψ C s ⟶ labelProduct Ψ C t} (hf : IsLabelMap ι f) : IsTupleAction ι f := by
  induction hf with
  | id s => exact isTupleAction_id s
  | comp _ _ h h' => exact h.comp h'
  | tensor _ _ h h' => exact h.tensor h'
  | associator r s t => exact isTupleAction_associator r s t
  | associator_inv r s t => exact isTupleAction_associator_inv r s t
  | leftUnitor s => exact isTupleAction_leftUnitor s
  | leftUnitor_inv s => exact isTupleAction_leftUnitor_inv s
  | braiding s t => exact isTupleAction_braiding s t
  | fixed f => exact isTupleAction_fixed f
  | moving f => exact isTupleAction_moving f
  | unit => exact isTupleAction_unit
  | counit => exact isTupleAction_counit
  | mul K K' => exact isTupleAction_mul K K'
  | comul K K' => exact isTupleAction_comul K K'
  | insert J => exact isTupleAction_insert J
  | join W W' => exact isTupleAction_join W W'

/-- **Functors that agree on tuples of labels agree on labels.** -/
theorem AgreeOnTuples.agreeOnLabels {F F' : 𝒞 ⥤ 𝒰} (h : AgreeOnTuples ι F F') :
    AgreeOnLabels ι F F' := by
  obtain ⟨φ, hφ⟩ := h.exists_iso
  let x : LabelTuple 𝒟 𝒲 := ⟨𝟙_ 𝒟, 0, Fin.elim0⟩
  let u : 𝟙_ 𝒞 ≅ x.product Ψ C := Functor.Monoidal.εIso Ψ ≪≫ (ρ_ _).symm
  let n (s : FreeMonoidalCategory (𝒟 ⊕ 𝒲)) : labelProduct Ψ C s ≅ (x.mul s).product Ψ C :=
    (ρ_ _).symm ≪≫ whiskerLeftIso _ u ≪≫ x.mulIso Ψ C s
  refine ⟨fun s => F.mapIso (n s) ≪≫ φ (x.mul s) ≪≫ (F'.mapIso (n s)).symm, fun {s t f} hf => ?_⟩
  obtain ⟨g, hg, h⟩ := hf.isTupleAction x
  have hn : f ≫ (n t).hom = (n s).hom ≫ g := by
    change f ≫ (ρ_ _).inv ≫ _ ◁ u.hom ≫ (x.mulIso Ψ C t).hom =
      ((ρ_ _).inv ≫ _ ◁ u.hom ≫ (x.mulIso Ψ C s).hom) ≫ g
    rw [Category.assoc, Category.assoc, ← h, whisker_exchange_assoc,
      rightUnitor_inv_naturality_assoc]
  have hn' : g ≫ (n t).inv = (n s).inv ≫ f := by
    rw [Iso.comp_inv_eq, Category.assoc, hn, Iso.inv_hom_id_assoc]
  have key := hφ hg
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.mapIso_inv, Category.assoc]
  rw [← Functor.map_comp_assoc, hn, Functor.map_comp_assoc, reassoc_of% key, ← Functor.map_comp,
    hn', Functor.map_comp]

end Braided

end SatakeTheory.MainEquivalence

end
