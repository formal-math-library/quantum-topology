import Canon.Lemmas.StatementNotions.WebsterWilliamson.ConeStep
import Canon.Lemmas.StatementNotions.WebsterWilliamson.ShiftedMaps

/-!
# Classes as operators on the shifts of an object

A morphism of degree `m` from an object to itself gives maps between the shifts of the object whose
degrees differ by `m`.  So two families of commuting endomorphisms of degree two give a family of
objects with operators, and the relations of a projective line bundle between endomorphisms of
degree two of two objects give the relations between the families of their shifts.
-/

open CategoryTheory Limits

noncomputable section

namespace StatementNotions.WebsterWilliamson

variable {D D' : Type*} [Category* D] [Category* D'] [HasShift D ℤ] [HasShift D' ℤ] {n : ℕ}

/-- Two families of commuting endomorphisms of degree two of an object. -/
structure ClassFamily (A : D) (n : ℕ) where
  /-- The endomorphisms of the first family. -/
  xl : Fin n → ShiftedHom A A (2 : ℤ)
  /-- The endomorphisms of the second family. -/
  xr : Fin n → ShiftedHom A A (2 : ℤ)
  xl_xl : ∀ p q, (xl q).comp (xl p) rfl = (xl p).comp (xl q) rfl
  xl_xr : ∀ p q, (xl q).comp (xr p) rfl = (xr p).comp (xl q) rfl

/-- The shifts of an object, starting at the shift by `r`, with the operators given by two families
of commuting endomorphisms of degree two. -/
def ClassFamily.operators {A : D} (C : ClassFamily A n) (r : ℤ) : OperatorFamily D n where
  obj s := A⟦s + r⟧
  xl q _ _ h := between (C.xl q) (by lia)
  xr q _ _ h := between (C.xr q) (by lia)
  xl_xl p q _ _ _ h h' := by
    rw [between_comp _ _ rfl, C.xl_xl, ← between_comp]
  xl_xr p q _ _ _ h h' := by
    rw [between_comp _ _ rfl, C.xl_xr, ← between_comp]

section Over

variable (P : D' ⥤ D) [P.CommShift ℤ] {A : D} {A' : D'} (u : A ⟶ P.obj A')

/-- The class `a'` on `A'` is the inverse image of the class `a` on `A`, for a map `u` from `A` to
the image of `A'`. -/
def IsOver {m : ℤ} (a : ShiftedHom A A m) (a' : ShiftedHom A' A' m) : Prop :=
  u ≫ a'.map P = a ≫ u⟦m⟧'

/-- The shift of a map from `A` to the image of `A'`. -/
def shiftUnit (s : ℤ) : A⟦s⟧ ⟶ P.obj (A'⟦s⟧) := u⟦s⟧' ≫ (P.commShiftIso s).inv.app A'

theorem shiftUnit_map_between {m : ℤ} (a' : ShiftedHom A' A' m) {s s' : ℤ} (hs : s + m = s') :
    shiftUnit P u s ≫ P.map (between a' hs) = (u ≫ a'.map P)⟦s⟧' ≫
      (shiftFunctorAdd' D m s s' (by rw [add_comm, hs])).inv.app (P.obj A') ≫
        (P.commShiftIso s').inv.app A' := by
  have h := (Iso.eq_comp_inv ((P.commShiftIso s').app A')).2 (map_between P a' hs)
  simp only [Iso.app_inv, Category.assoc] at h
  rw [shiftUnit, h, Functor.map_comp]
  simp [between]

variable {P u} in
theorem IsOver.map_between {m : ℤ} {a : ShiftedHom A A m} {a' : ShiftedHom A' A' m}
    (h : IsOver P u a a') {s s' : ℤ} (hs : s + m = s') :
    shiftUnit P u s ≫ P.map (between a' hs) = between a hs ≫ shiftUnit P u s' := by
  have h₁ := (shiftFunctorAdd' D m s s' (by rw [add_comm, hs])).inv.naturality u
  dsimp at h₁
  rw [shiftUnit_map_between, show u ≫ a'.map P = _ from h, Functor.map_comp, Category.assoc,
    shiftUnit, between, Category.assoc, reassoc_of% h₁]

variable {P u} in
theorem IsOver.map_between_comp {l m k : ℤ} {a : ShiftedHom A A l} {b : ShiftedHom A A m}
    {a' : ShiftedHom A' A' l} {b' : ShiftedHom A' A' m} {hk : m + l = k}
    (h : IsOver P u (a.comp b hk) (a'.comp b' hk)) {s s' s'' : ℤ} (hs : s + l = s')
    (hs' : s' + m = s'') :
    shiftUnit P u s ≫ P.map (between a' hs) ≫ P.map (between b' hs') =
      between a hs ≫ between b hs' ≫ shiftUnit P u s'' := by
  rw [← P.map_comp, between_comp _ _ hk, h.map_between, ← Category.assoc, between_comp _ _ hk]

variable [Preadditive D] [∀ r : ℤ, (shiftFunctor D r).Additive]

variable {P u} in
theorem IsOver.map_between_add [Preadditive D'] [∀ r : ℤ, (shiftFunctor D' r).Additive]
    [P.Additive] {m : ℤ} {a b : ShiftedHom A A m} {a' b' : ShiftedHom A' A' m}
    (h : IsOver P u (a + b) (a' + b')) {s s' : ℤ} (hs : s + m = s') :
    shiftUnit P u s ≫ P.map (between a' hs) + shiftUnit P u s ≫ P.map (between b' hs) =
      (between a hs + between b hs) ≫ shiftUnit P u s' := by
  rw [← Preadditive.comp_add, ← P.map_add, ← between_add, h.map_between, between_add]

variable [HasBinaryBiproducts D]

/-- If the unit and its multiple by a class of degree two split an object into two copies, they
split all its shifts. -/
theorem isIso_desc_shiftUnit {a' : ShiftedHom A' A' (2 : ℤ)}
    (h : IsIso (biprod.desc ((shiftFunctor D (2 : ℤ)).map u) (u ≫ a'.map P))) {s s' : ℤ}
    (hs : s + 2 = s') :
    IsIso (biprod.desc (shiftUnit P u s') (shiftUnit P u s ≫ P.map (between a' hs))) := by
  let α := shiftFunctorAdd' D 2 s s' (by rw [add_comm, hs])
  have := preservesBinaryBiproducts_of_preservesBiproducts (shiftFunctor D s)
  let u₂ := (shiftFunctor D (2 : ℤ)).map u
  have h₁ := biprod.mapBiprod_inv_map_desc (shiftFunctor D s) _ _ u₂ (u ≫ a'.map P)
  have h₂ := α.inv.naturality u
  dsimp at h₂
  have h₃ : biprod.desc (shiftUnit P u s') (shiftUnit P u s ≫ P.map (between a' hs)) =
      (biprod.mapIso (α.app A) (Iso.refl _)).hom ≫ (((shiftFunctor D s).mapBiprod _ _).inv ≫
        (shiftFunctor D s).map (biprod.desc u₂ (u ≫ a'.map P))) ≫ α.inv.app (P.obj A') ≫
          (P.commShiftIso s').inv.app A' := by
    rw [h₁]
    refine biprod.hom_ext' _ _ ?_ ?_
    · simp [u₂, shiftUnit, reassoc_of% h₂]
    · rw [biprod.inr_desc, shiftUnit_map_between]
      simp [α]
  rw [h₃]
  infer_instance

end Over

section Step

variable [Preadditive D] [∀ r : ℤ, (shiftFunctor D r).Additive] [HasBinaryBiproducts D]
  [Preadditive D'] {P : D' ⥤ D} [P.CommShift ℤ] {A : D} {A' : D'}

/-- The relations of a projective line bundle between endomorphisms of degree two of two objects:
those with numbers other than `i` and `j` are inverse images, and so are the sum and the product of
those numbered `i` and `j`; the unit and its multiple by the one numbered `i` split the image of
`A'` into two copies of `A`. -/
structure ClassStep (u : A ⟶ P.obj A') (C : ClassFamily A n) (C' : ClassFamily A' n)
    (i j : Fin n) : Prop where
  xl : ∀ q, q ≠ i → q ≠ j → IsOver P u (C.xl q) (C'.xl q)
  add : IsOver P u (C.xl i + C.xl j) (C'.xl i + C'.xl j)
  mul : IsOver P u ((C.xl j).comp (C.xl i) rfl) ((C'.xl j).comp (C'.xl i) rfl)
  xr : ∀ q, IsOver P u (C.xr q) (C'.xr q)
  isIso : IsIso (biprod.desc ((shiftFunctor D (2 : ℤ)).map u) (u ≫ (C'.xl i).map P))

/-- The relations of a projective line bundle between classes give them between the families of the
shifts. -/
def ClassStep.bundleStep [∀ r : ℤ, (shiftFunctor D' r).Additive] [P.Additive] {u : A ⟶ P.obj A'}
    {C : ClassFamily A n} {C' : ClassFamily A' n} {i j : Fin n} (h : ClassStep u C C' i j) (r : ℤ) :
    BundleStep (C.operators r) (C'.operators r) P i j where
  v s := shiftUnit P u (s + r)
  v_xl q _ _ hs hi hj := (h.xl q hi hj).map_between (by lia)
  v_add hs := h.add.map_between_add (by lia)
  v_mul hs hs' := h.mul.map_between_comp (by lia) (by lia)
  v_xr q _ _ hs := (h.xr q).map_between (by lia)
  isIso hs := isIso_desc_shiftUnit P u h.isIso (by lia)

end Step

end StatementNotions.WebsterWilliamson
