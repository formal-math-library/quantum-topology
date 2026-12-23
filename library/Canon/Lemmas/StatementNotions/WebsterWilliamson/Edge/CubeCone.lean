import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.Cube

/-!
# The complex of a cube is a cone

The vertices of a cube without the first element and those with it form two cubes, and the edges
that add the first element are a map between them. The complex of the cube is the cone of this map,
up to a shift.

## Main definitions

* `StatementNotions.WebsterWilliamson.Edge.lower`, `StatementNotions.WebsterWilliamson.Edge.upper`: the
  two faces of a cube.
* `StatementNotions.WebsterWilliamson.Edge.cubeComplexIso`: the complex of a cube as a cone.
-/

universe v u

open CategoryTheory Limits

noncomputable section

namespace StatementNotions.WebsterWilliamson.Edge

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasFiniteBiproducts A] {m : ℕ}

/-- The subsets without the first element. -/
def lower : Finset (Fin m) ⥤ Finset (Fin (m + 1)) where
  obj T := T.map (Fin.succEmb m)
  map h := homOfLE (Finset.map_subset_map.2 (leOfHom h))

/-- The subsets with the first element. -/
def upper : Finset (Fin m) ⥤ Finset (Fin (m + 1)) where
  obj T := insert 0 (T.map (Fin.succEmb m))
  map h := homOfLE (Finset.insert_subset_insert _ (Finset.map_subset_map.2 (leOfHom h)))

/-- The edges that add the first element. -/
def lowerToUpper : lower (m := m) ⟶ upper where
  app T := homOfLE (Finset.subset_insert _ _)

theorem zero_notMem_lower (T : Finset (Fin m)) : (0 : Fin (m + 1)) ∉ lower.obj T := by
  simp [lower]

theorem succ_mem_lower {T : Finset (Fin m)} {a : Fin m} : a.succ ∈ lower.obj T ↔ a ∈ T := by
  simp [lower]

theorem succ_mem_upper {T : Finset (Fin m)} {a : Fin m} : a.succ ∈ upper.obj T ↔ a ∈ T := by
  simp [upper]

theorem insert_succ_lower (a : Fin m) (T : Finset (Fin m)) :
    insert a.succ (lower.obj T) = lower.obj (insert a T) := by
  simp [lower]

theorem insert_succ_upper (a : Fin m) (T : Finset (Fin m)) :
    insert a.succ (upper.obj T) = upper.obj (insert a T) := by
  simp [upper, Finset.insert_comm]

theorem card_lower {c : ℤ} {T : Finset (Fin m)} (h : (T.card : ℤ) = c) :
    ((lower.obj T).card : ℤ) = c := by
  rw [lower, Finset.card_map, h]

theorem card_upper {c : ℤ} {T : Finset (Fin m)} (h : (T.card : ℤ) = c) :
    ((upper.obj T).card : ℤ) = c + 1 :=
  card_insert_layer ⟨_, card_lower h⟩ (zero_notMem_lower T)

theorem edgeSign_lower (a : Fin m) (T : Finset (Fin m)) :
    edgeSign a.succ (lower.obj T) = edgeSign a T := by
  simp [edgeSign, lower, Finset.filter_map, Function.comp_def]

theorem edgeSign_zero (T : Finset (Fin (m + 1))) : edgeSign 0 T = 1 := by
  simp [edgeSign]

theorem edgeSign_upper (a : Fin m) (T : Finset (Fin m)) :
    edgeSign a.succ (upper.obj T) = -edgeSign a T :=
  (edgeSign_insert_of_lt (Fin.succ_pos a) (zero_notMem_lower T)).trans
    (congrArg _ (edgeSign_lower a T))

variable (G : Finset (Fin (m + 1)) ⥤ A)

/-- The inclusion of the face without the first element. -/
def fromLower (c : ℤ) :
    (⨁ fun T : Layer m c ↦ (lower ⋙ G).obj T.1) ⟶ ⨁ fun T : Layer (m + 1) c ↦ G.obj T.1 :=
  biproduct.desc fun T ↦ toLayer G (T := lower.obj T.1) le_rfl (card_lower T.2)

/-- The inclusion of the face with the first element. -/
def fromUpper (c : ℤ) : (⨁ fun T : Layer m c ↦ (upper ⋙ G).obj T.1) ⟶
    ⨁ fun T : Layer (m + 1) (c + 1) ↦ G.obj T.1 :=
  biproduct.desc fun T ↦ toLayer G (T := upper.obj T.1) le_rfl (card_upper T.2)

theorem toLayer_fromLower {T S : Finset (Fin m)} (h : T ≤ S) {c : ℤ} (hS : (S.card : ℤ) = c) :
    toLayer (lower ⋙ G) h hS ≫ fromLower G c =
      toLayer G (leOfHom (lower.map (homOfLE h))) (card_lower hS) := by
  rw [toLayer, Category.assoc, fromLower, biproduct.ι_desc]
  exact map_toLayer G _ _ _

theorem toLayer_fromUpper {T S : Finset (Fin m)} (h : T ≤ S) {c : ℤ} (hS : (S.card : ℤ) = c) :
    toLayer (upper ⋙ G) h hS ≫ fromUpper G c =
      toLayer G (leOfHom (upper.map (homOfLE h))) (card_upper hS) := by
  rw [toLayer, Category.assoc, fromUpper, biproduct.ι_desc]
  exact map_toLayer G _ _ _

theorem fromLower_cubeD (c : ℤ) : fromLower G c ≫ cubeD G c (c + 1) =
    cubeD (lower ⋙ G) c (c + 1) ≫ fromLower G (c + 1) +
      biproduct.map (fun T : Layer m c ↦ (Functor.whiskerRight lowerToUpper G).app T.1) ≫
        fromUpper G c := by
  refine biproduct.hom_ext' _ _ fun T ↦ ?_
  rw [← toLayer_le_refl, ← Category.assoc, toLayer_fromLower, toLayer_cubeD _ _ _ rfl,
    Fin.sum_univ_succ, Preadditive.comp_add]
  refine (add_comm _ _).trans (congrArg₂ _ ?_ ?_)
  · rw [← Category.assoc, toLayer_cubeD _ _ _ rfl, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : a ∉ T.1
    · rw [dif_pos ha, dif_pos fun h ↦ ha (succ_mem_lower.1 h), edgeSign_lower,
        Preadditive.zsmul_comp, toLayer_fromLower]
      exact congrArg _ (toLayer_congr G (insert_succ_lower a T.1) _ _ _ _)
    · rw [dif_neg ha, dif_neg fun h ↦ ha fun h' ↦ h (succ_mem_lower.2 h'), zero_comp]
  · rw [dif_pos (zero_notMem_lower T.1), edgeSign_zero, one_smul, ← Category.assoc, toLayer_map,
      Category.assoc, toLayer_fromUpper]
    exact (map_toLayer G _ _ _).symm

theorem fromUpper_cubeD (c : ℤ) : fromUpper G c ≫ cubeD G (c + 1) (c + 1 + 1) =
    -(cubeD (upper ⋙ G) c (c + 1) ≫ fromUpper G (c + 1)) := by
  refine biproduct.hom_ext' _ _ fun T ↦ ?_
  rw [← toLayer_le_refl, ← Category.assoc, toLayer_fromUpper, toLayer_cubeD _ _ _ rfl,
    Fin.sum_univ_succ, Preadditive.comp_neg, ← Category.assoc, toLayer_cubeD _ _ _ rfl,
    Preadditive.sum_comp, ← Finset.sum_neg_distrib, dif_neg, zero_add]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : a ∉ T.1
    · rw [dif_pos ha, dif_pos fun h ↦ ha (succ_mem_upper.1 h), edgeSign_upper,
        Preadditive.zsmul_comp, toLayer_fromUpper, neg_smul]
      exact congrArg _ (congrArg _ (toLayer_congr G (insert_succ_upper a T.1) _ _ _ _))
    · rw [dif_neg ha, dif_neg fun h ↦ ha fun h' ↦ h (succ_mem_upper.2 h'), zero_comp, neg_zero]
  · exact fun h ↦ h (Finset.mem_insert_self _ _)

/-- The projection to the face without the first element. -/
def toLower (c : ℤ) :
    (⨁ fun T : Layer (m + 1) c ↦ G.obj T.1) ⟶ ⨁ fun T : Layer m c ↦ (lower ⋙ G).obj T.1 :=
  biproduct.lift fun T ↦
    biproduct.π (fun T : Layer (m + 1) c ↦ G.obj T.1) ⟨lower.obj T.1, card_lower T.2⟩

/-- The projection to the face with the first element. -/
def toUpper (c : ℤ) : (⨁ fun T : Layer (m + 1) (c + 1) ↦ G.obj T.1) ⟶
    ⨁ fun T : Layer m c ↦ (upper ⋙ G).obj T.1 :=
  biproduct.lift fun T ↦
    biproduct.π (fun T : Layer (m + 1) (c + 1) ↦ G.obj T.1) ⟨upper.obj T.1, card_upper T.2⟩

theorem lower_injective : Function.Injective (lower (m := m)).obj :=
  Finset.map_injective _

theorem upper_injective : Function.Injective (upper (m := m)).obj := fun T T' h ↦ by
  ext a
  rw [← succ_mem_upper, h, succ_mem_upper]

theorem lower_ne_upper (T T' : Finset (Fin m)) : lower.obj T ≠ upper.obj T' := fun h ↦
  zero_notMem_lower T (h ▸ Finset.mem_insert_self _ _)

theorem ι_toLower {c : ℤ} (T : Layer m c) :
    biproduct.ι (fun T : Layer (m + 1) c ↦ G.obj T.1) ⟨lower.obj T.1, card_lower T.2⟩ ≫
      toLower G c = biproduct.ι (fun T : Layer m c ↦ (lower ⋙ G).obj T.1) T := by
  refine biproduct.hom_ext _ _ fun S ↦ ?_
  rw [Category.assoc, toLower, biproduct.lift_π]
  by_cases h : T = S
  · subst h
    rw [biproduct.ι_π_self, biproduct.ι_π_self]
    rfl
  · rw [biproduct.ι_π_ne _ h, biproduct.ι_π_ne]
    exact fun h' ↦ h (Subtype.ext (lower_injective (congrArg Subtype.val h')))

theorem ι_toUpper {c : ℤ} (T : Layer m c) :
    biproduct.ι (fun T : Layer (m + 1) (c + 1) ↦ G.obj T.1) ⟨upper.obj T.1, card_upper T.2⟩ ≫
      toUpper G c = biproduct.ι (fun T : Layer m c ↦ (upper ⋙ G).obj T.1) T := by
  refine biproduct.hom_ext _ _ fun S ↦ ?_
  rw [Category.assoc, toUpper, biproduct.lift_π]
  by_cases h : T = S
  · subst h
    rw [biproduct.ι_π_self, biproduct.ι_π_self]
    rfl
  · rw [biproduct.ι_π_ne _ h, biproduct.ι_π_ne]
    exact fun h' ↦ h (Subtype.ext (upper_injective (congrArg Subtype.val h')))

theorem ι_lower_toUpper {c : ℤ} (T : Layer m (c + 1)) :
    biproduct.ι (fun T : Layer (m + 1) (c + 1) ↦ G.obj T.1) ⟨lower.obj T.1, card_lower T.2⟩ ≫
      toUpper G c = 0 := by
  refine biproduct.hom_ext _ _ fun S ↦ ?_
  rw [Category.assoc, toUpper, biproduct.lift_π, zero_comp, biproduct.ι_π_ne]
  exact fun h ↦ lower_ne_upper _ _ (congrArg Subtype.val h)

theorem ι_upper_toLower {c : ℤ} (T : Layer m c) :
    biproduct.ι (fun T : Layer (m + 1) (c + 1) ↦ G.obj T.1) ⟨upper.obj T.1, card_upper T.2⟩ ≫
      toLower G (c + 1) = 0 := by
  refine biproduct.hom_ext _ _ fun S ↦ ?_
  rw [Category.assoc, toLower, biproduct.lift_π, zero_comp, biproduct.ι_π_ne]
  exact fun h ↦ lower_ne_upper _ _ (congrArg Subtype.val h).symm

theorem exists_lower_or_upper (T : Finset (Fin (m + 1))) :
    (∃ S : Finset (Fin m), lower.obj S = T) ∨ ∃ S : Finset (Fin m), upper.obj S = T := by
  by_cases h : 0 ∈ T
  · refine Or.inr ⟨Finset.univ.filter (Fin.succ · ∈ T), Finset.ext fun a ↦ ?_⟩
    cases a using Fin.cases with
    | zero => exact iff_of_true (Finset.mem_insert_self _ _) h
    | succ a => simp [succ_mem_upper]
  · refine Or.inl ⟨Finset.univ.filter (Fin.succ · ∈ T), Finset.ext fun a ↦ ?_⟩
    cases a using Fin.cases with
    | zero => exact iff_of_false (zero_notMem_lower _) h
    | succ a => simp [succ_mem_lower]

theorem ι_fromLower {c : ℤ} (T : Layer m c) :
    biproduct.ι (fun T : Layer m c ↦ (lower ⋙ G).obj T.1) T ≫ fromLower G c =
      biproduct.ι (fun T : Layer (m + 1) c ↦ G.obj T.1) ⟨lower.obj T.1, card_lower T.2⟩ := by
  rw [fromLower, biproduct.ι_desc]
  exact toLayer_le_refl G ⟨lower.obj T.1, card_lower T.2⟩

theorem ι_fromUpper {c : ℤ} (T : Layer m c) :
    biproduct.ι (fun T : Layer m c ↦ (upper ⋙ G).obj T.1) T ≫ fromUpper G c =
      biproduct.ι (fun T : Layer (m + 1) (c + 1) ↦ G.obj T.1) ⟨upper.obj T.1, card_upper T.2⟩ := by
  rw [fromUpper, biproduct.ι_desc]
  exact toLayer_le_refl G ⟨upper.obj T.1, card_upper T.2⟩

theorem toLower_fromLower_add (c : ℤ) :
    toLower G (c + 1) ≫ fromLower G (c + 1) + toUpper G c ≫ fromUpper G c = 𝟙 _ := by
  refine biproduct.hom_ext' _ _ fun ⟨T, hT⟩ ↦ ?_
  rw [Preadditive.comp_add, Category.comp_id, ← Category.assoc, ← Category.assoc]
  obtain ⟨S, rfl⟩ | ⟨S, rfl⟩ := exists_lower_or_upper T
  · have hS : (S.card : ℤ) = c + 1 := (card_lower rfl).symm.trans hT
    rw [ι_toLower G ⟨S, hS⟩, ι_lower_toUpper G ⟨S, hS⟩, zero_comp, add_zero, ι_fromLower]
  · have hS : (S.card : ℤ) = c := add_left_injective 1 ((card_upper rfl).symm.trans hT)
    rw [ι_toUpper G ⟨S, hS⟩, ι_upper_toLower G ⟨S, hS⟩, zero_comp, zero_add, ι_fromUpper]

theorem fromLower_toLower (c : ℤ) : fromLower G c ≫ toLower G c = 𝟙 _ :=
  biproduct.hom_ext' _ _ fun T ↦ by
    rw [← Category.assoc, ι_fromLower, ι_toLower, Category.comp_id]

theorem fromUpper_toUpper (c : ℤ) : fromUpper G c ≫ toUpper G c = 𝟙 _ :=
  biproduct.hom_ext' _ _ fun T ↦ by
    rw [← Category.assoc, ι_fromUpper, ι_toUpper, Category.comp_id]

theorem fromLower_toUpper (c : ℤ) : fromLower G (c + 1) ≫ toUpper G c = 0 :=
  biproduct.hom_ext' _ _ fun T ↦ by
    rw [← Category.assoc, ι_fromLower, ι_lower_toUpper, comp_zero]

theorem fromUpper_toLower (c : ℤ) : fromUpper G c ≫ toLower G (c + 1) = 0 :=
  biproduct.hom_ext' _ _ fun T ↦ by
    rw [← Category.assoc, ι_fromUpper, ι_upper_toLower, comp_zero]

theorem map_fromLower {G H : Finset (Fin (m + 1)) ⥤ A} (α : G ⟶ H) (c : ℤ) :
    biproduct.map (fun T : Layer m c ↦ (Functor.whiskerLeft lower α).app T.1) ≫ fromLower H c =
      fromLower G c ≫ biproduct.map fun T : Layer (m + 1) c ↦ α.app T.1 := by
  refine biproduct.hom_ext' _ _ fun T ↦ ?_
  rw [← Category.assoc, ← toLayer_le_refl, toLayer_map, Category.assoc, toLayer_fromLower,
    ← Category.assoc, toLayer_fromLower, toLayer_map]
  rfl

theorem map_fromUpper {G H : Finset (Fin (m + 1)) ⥤ A} (α : G ⟶ H) (c : ℤ) :
    biproduct.map (fun T : Layer m c ↦ (Functor.whiskerLeft upper α).app T.1) ≫ fromUpper H c =
      fromUpper G c ≫ biproduct.map fun T : Layer (m + 1) (c + 1) ↦ α.app T.1 := by
  refine biproduct.hom_ext' _ _ fun T ↦ ?_
  rw [← Category.assoc, ← toLayer_le_refl, toLayer_map, Category.assoc, toLayer_fromUpper,
    ← Category.assoc, toLayer_fromUpper, toLayer_map]
  rfl

section Cone

variable {C : Type*} [Category* C] [HasBinaryBiproducts A]

open CochainComplex hiding shiftFunctor
open CochainComplex.HomComplex

set_option backward.isDefEq.respectTransparency false in
/-- If the terms of `F` are sums of terms of `F₀` and `F₁` and its differential is that of the cone
of `φ`, then `F` is the cone up to a shift. -/
def coneFunctorIsoShift {F₀ F₁ F : C ⥤ CochainComplex A ℤ} (φ : F₀ ⟶ F₁)
    (i₀ : ∀ E c, (F₀.obj E).X c ⟶ (F.obj E).X c) (i₁ : ∀ E c, (F₁.obj E).X c ⟶ (F.obj E).X (c + 1))
    (r₀ : ∀ E c, (F.obj E).X c ⟶ (F₀.obj E).X c) (r₁ : ∀ E c, (F.obj E).X (c + 1) ⟶ (F₁.obj E).X c)
    (n₀ : ∀ {E E'} (f : E ⟶ E') c, (F₀.map f).f c ≫ i₀ E' c = i₀ E c ≫ (F.map f).f c)
    (n₁ : ∀ {E E'} (f : E ⟶ E') c, (F₁.map f).f c ≫ i₁ E' c = i₁ E c ≫ (F.map f).f (c + 1))
    (h₀ : ∀ E c, i₀ E c ≫ (F.obj E).d c (c + 1) =
      (F₀.obj E).d c (c + 1) ≫ i₀ E (c + 1) + (φ.app E).f c ≫ i₁ E c)
    (h₁ : ∀ E c, i₁ E c ≫ (F.obj E).d (c + 1) (c + 1 + 1) =
      -((F₁.obj E).d c (c + 1) ≫ i₁ E (c + 1)))
    (h₀₀ : ∀ E c, i₀ E c ≫ r₀ E c = 𝟙 _) (h₁₁ : ∀ E c, i₁ E c ≫ r₁ E c = 𝟙 _)
    (h₀₁ : ∀ E c, i₀ E (c + 1) ≫ r₁ E c = 0) (h₁₀ : ∀ E c, i₁ E c ≫ r₀ E (c + 1) = 0)
    (h : ∀ E c, r₀ E (c + 1) ≫ i₀ E (c + 1) + r₁ E c ≫ i₁ E c = 𝟙 _) :
    _root_.WebsterWilliamson.coneFunctor φ ≅ F ⋙ shiftFunctor _ (1 : ℤ) :=
  NatIso.ofComponents (fun E ↦ HomologicalComplex.Hom.isoOfComponents (fun c ↦
    { hom := (mappingCone.fst (φ.app E)).1.v c (c + 1) rfl ≫ i₀ E (c + 1) -
        (mappingCone.snd (φ.app E)).v c c (add_zero c) ≫ i₁ E c
      inv := r₀ E (c + 1) ≫ (mappingCone.inl (φ.app E)).v (c + 1) c (by lia) -
        r₁ E c ≫ (mappingCone.inr (φ.app E)).f c
      hom_inv_id := by
        refine (mappingCone.ext_from_iff (φ.app E) (c + 1) c rfl _ _).2 ?_
        simp [reassoc_of% h₀₀, reassoc_of% h₁₁, reassoc_of% h₀₁, reassoc_of% h₁₀]
        exact ⟨(Category.comp_id _).symm, (Category.comp_id _).symm⟩
      inv_hom_id := by
        simp [h E c] }) fun c c' hc ↦ by
    obtain rfl : c + 1 = c' := hc
    refine (mappingCone.ext_from_iff (φ.app E) (c + 1) c rfl _ _).2 ?_
    simp [h₀, h₁, _root_.WebsterWilliamson.coneFunctor,
      mappingCone.inl_v_d_assoc (φ.app E) (c + 1) c (c + 1 + 1) (by lia) (by lia)]
    abel) fun {E E'} f ↦ by
      ext c
      refine (mappingCone.ext_from_iff (φ.app E) (c + 1) c rfl _ _).2 ?_
      simp [n₀, n₁, _root_.WebsterWilliamson.coneFunctor, mappingCone.map]

end Cone

variable (A m) in
variable [HasBinaryBiproducts A] in
/-- The complex of a cube is the shifted cone of the edges that add the first element. -/
def cubeComplexIso :
    _root_.WebsterWilliamson.coneFunctor (Functor.whiskerRight
      ((Functor.whiskeringLeft _ _ A).map (lowerToUpper (m := m))) cubeComplex) ≅
        cubeComplex ⋙ shiftFunctor _ (1 : ℤ) :=
  coneFunctorIsoShift (F := cubeComplex) _ fromLower fromUpper toLower toUpper map_fromLower
    map_fromUpper fromLower_cubeD fromUpper_cubeD fromLower_toLower fromUpper_toUpper
    fromLower_toUpper fromUpper_toLower toLower_fromLower_add

end StatementNotions.WebsterWilliamson.Edge
