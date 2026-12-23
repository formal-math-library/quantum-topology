import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChangeCoherence
import Canon.Lemmas.StatementNotions.WebsterWilliamson.TorusPower

/-!
# Operators on the cohomology of a fibre

A square of spaces induces a map between the direct images of the constant sheaves, by base change.
If a map `φ` of the base fixes a point and lifts to the total space, then the lift acts on the fibre
of the direct image. When it is the square map on a torus, the action multiplies the cohomology
of degree `m` by `2 ^ m`.
-/

universe w u

open CategoryTheory Limits TopCat.Sheaf TopCat.Sheaf.Microlocal

noncomputable section

namespace StatementNotions.WebsterWilliamson

attribute [local instance] sheafLinear

/-- Five commutations of composites give one more. -/
theorem comp_eq_of_five_squares {C : Type*} [Category* C] {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ : C}
    {d : X₀ ⟶ X₁} {i : X₁ ⟶ X₂} {e : X₂ ⟶ X₃} {p : X₃ ⟶ X₄} {j : X₀ ⟶ X₅} {f : X₅ ⟶ X₂}
    {c : X₅ ⟶ X₆} {l : X₆ ⟶ X₃} {c₁ : X₀ ⟶ X₇} {z : X₇ ⟶ X₄} {c₂ : X₆ ⟶ X₇} {j' : X₅ ⟶ X₀}
    (h₁ : d ≫ i = j ≫ f) (h₂ : f ≫ e = c ≫ l) (h₃ : l ≫ p = c₂ ≫ z) (h₄ : c ≫ c₂ = j' ≫ c₁)
    (h₅ : j ≫ j' = 𝟙 _) : d ≫ i ≫ e ≫ p = c₁ ≫ z := by
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃, reassoc_of% h₄, reassoc_of% h₅]

section Adjunction

variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ] {L : C ⥤ D}
  {R : D ⥤ C} (adj : L ⊣ R)

/-- The bijection between morphisms is natural. -/
theorem shiftedHomEquiv_map_comp [L.CommShift ℤ] [R.CommShift ℤ] [adj.CommShift ℤ] {A X : C} {Y : D}
    {n : ℤ} (a : ShiftedHom A X n) (f : L.obj X ⟶ Y) :
    shiftedHomEquiv adj A Y n (a.map L ≫ (shiftFunctor D n).map f) =
      a ≫ (adj.homEquiv _ _ f)⟦n⟧' := by
  have h := shiftedHomEquiv_map adj a
  have h' (g : ShiftedHom (L.obj A) (L.obj X) n) :
      shiftedHomEquiv adj A Y n (g ≫ (shiftFunctor D n).map f) =
        shiftedHomEquiv adj A (L.obj X) n g ≫ (R.map f)⟦n⟧' := by
    simp [shiftedHomEquiv, Adjunction.homEquiv_unit]
  rw [h', h, Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc]

end Adjunction

section Square

variable (k : Type u) [CommRing k] {P X P' X' V W : TopCat.{u}}
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]

/-- The map of direct images of constant sheaves that a square of spaces induces. -/
def pullDirect {q : P ⟶ X} {q' : P' ⟶ X'} {g : X' ⟶ X} {g' : P' ⟶ P} (h : q' ≫ g = g' ≫ q) :
    (inverseImagePlus k g).obj ((directImagePlus k q).obj (constantPlus k P)) ⟶
      (directImagePlus k q').obj (constantPlus k P') :=
  (baseChange k h).app _ ≫ (directImagePlus k q').map (pullConstantIso g').hom

/-- The inverse image of the direct image of the constant sheaf along a map that lifts to the total
space, restricted to the image of the lift. -/
def restrictLift {q : P ⟶ X} {f : W ⟶ P} {r : W ⟶ X} (e : f ≫ q = r) :
    (inverseImagePlus k r).obj ((directImagePlus k q).obj (constantPlus k P)) ⟶ constantPlus k W :=
  (inverseImageTriangleIso k e).inv.app _ ≫
    (inverseImagePlus k f).map ((directImageAdjunction k q).counit.app (constantPlus k P)) ≫
      (pullConstantIso f).hom

variable {k}

/-- Restrictions compose. -/
theorem map_restrictLift {q : P ⟶ X} {f : W ⟶ P} {r : W ⟶ X} (e : f ≫ q = r) {g : V ⟶ W}
    {f' : V ⟶ P} (e₁ : g ≫ f = f') {r' : V ⟶ X} (e₂ : g ≫ r = r') (e₃ : f' ≫ q = r') :
    (inverseImagePlus k g).map (restrictLift k e) ≫ (pullConstantIso g).hom =
      (inverseImageTriangleIso k e₂).hom.app _ ≫ restrictLift k e₃ := by
  subst e₁
  let A := (directImagePlus k q).obj (constantPlus k P)
  let ε := (directImageAdjunction k q).counit.app (constantPlus k P)
  have h₁ := pullConstantIso_comp (k := k) g f
  have h₂ := (inverseImagePlusCompIso g f).hom.naturality ε
  have h₃ := inverseImageTriangleIso_assoc rfl e e₃ e₂ A
  have h₄ : (inverseImagePlus k g).map ((inverseImageTriangleIso k e).inv.app A) ≫
      (inverseImagePlusCompIso g f).hom.app ((inverseImagePlus k q).obj A) =
        (inverseImageTriangleIso k e₂).hom.app A ≫ (inverseImageTriangleIso k e₃).inv.app A := by
    change ((inverseImagePlus k g).mapIso ((inverseImageTriangleIso k e).app A)).inv ≫ _ =
      _ ≫ ((inverseImageTriangleIso k e₃).app A).inv
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact h₃.symm
  dsimp at h₂
  rw [restrictLift, restrictLift, Functor.map_comp, Functor.map_comp, Category.assoc,
    Category.assoc, h₁, reassoc_of% h₂, reassoc_of% h₄]

/-- The map of direct images that a square induces is the adjunct of a restriction. -/
theorem pullDirect_eq_homEquiv {q : P ⟶ X} {q' : P' ⟶ X'} {g : X' ⟶ X} {g' : P' ⟶ P} {r : P' ⟶ X}
    (h : q' ≫ g = g' ≫ q) (e₁ : q' ≫ g = r) (e₂ : g' ≫ q = r) :
    pullDirect k h = (directImageAdjunction k q').homEquiv _ _
      ((inverseImageTriangleIso k e₁).hom.app _ ≫ restrictLift k e₂) := by
  have h₁ := baseChange_eq_homEquiv e₁ e₂ (constantPlus k P)
  rw [pullDirect, h₁]
  refine ((directImageAdjunction k q').homEquiv_naturality_right _ _).symm.trans (congrArg _ ?_)
  simp [restrictLift]

/-- The map of direct images that a square induces, followed by the counit. -/
theorem map_pullDirect_counit {q : P ⟶ X} {q' : P' ⟶ X'} {g : X' ⟶ X} {g' : P' ⟶ P} {r : P' ⟶ X}
    (h : q' ≫ g = g' ≫ q) (e₁ : q' ≫ g = r) (e₂ : g' ≫ q = r) :
    (inverseImagePlus k q').map (pullDirect k h) ≫
        (directImageAdjunction k q').counit.app (constantPlus k P') =
      (inverseImageTriangleIso k e₁).hom.app _ ≫ restrictLift k e₂ := by
  refine ((directImageAdjunction k q').homEquiv_counit _ _ _).symm.trans ?_
  rw [pullDirect_eq_homEquiv h e₁ e₂]
  exact Equiv.symm_apply_apply _ _

/-- Restrictions after the map of direct images that a square induces. -/
theorem map_pullDirect_restrictLift {q : P ⟶ X} {q' : P' ⟶ X'} {g : X' ⟶ X} {g' : P' ⟶ P}
    (h : q' ≫ g = g' ≫ q) {f : W ⟶ P'} {r : W ⟶ X'} (e : f ≫ q' = r) {r' : W ⟶ X}
    (e₁ : r ≫ g = r') {f' : W ⟶ P} (e₂ : f ≫ g' = f') (e₃ : f' ≫ q = r') :
    (inverseImagePlus k r).map (pullDirect k h) ≫ restrictLift k e =
      (inverseImageTriangleIso k e₁).hom.app _ ≫ restrictLift k e₃ := by
  have e₅ : f ≫ g' ≫ q = r' := by rw [← Category.assoc, e₂, e₃]
  have h₂ := map_restrictLift (k := k) (rfl : g' ≫ q = _) e₂ e₅ e₃
  have h₃ := inverseImageTriangleIso_assoc e h e₁ e₅ ((directImagePlus k q).obj (constantPlus k P))
  have h₄ := (inverseImageTriangleIso k e).inv.naturality (pullDirect k h)
  have h₅ := congrArg (inverseImagePlus k f).map (map_pullDirect_counit (k := k) h h rfl)
  rw [Functor.map_comp, Functor.map_comp] at h₅
  exact comp_eq_of_five_squares h₄ h₅ h₂ h₃ (Iso.inv_hom_id_app _ _)

variable (k) in
/-- The isomorphism between the fibre of an object and that of its inverse image under a map that
fixes the point. -/
def fibreIso {φ : X ⟶ X} {x : X} (hx : pointMap x ≫ φ = pointMap x) :
    inverseImagePlus k (pointMap x) ≅ inverseImagePlus k φ ⋙ inverseImagePlus k (pointMap x) :=
  (inverseImageTriangleIso k hx).symm

variable (k) in
/-- The endomorphism of the fibre of a direct image that a map of the total space induces. -/
def fibreMap {q : P ⟶ X} {φ : X ⟶ X} {s : P ⟶ P} (h : q ≫ φ = s ≫ q) {x : X}
    (hx : pointMap x ≫ φ = pointMap x) :
    (inverseImagePlus k (pointMap x)).obj ((directImagePlus k q).obj (constantPlus k P)) ⟶
      (inverseImagePlus k (pointMap x)).obj ((directImagePlus k q).obj (constantPlus k P)) :=
  (fibreIso k hx).hom.app _ ≫ (inverseImagePlus k (pointMap x)).map (pullDirect k h)

variable (k) in
/-- The fibre of the direct image of the constant sheaf, restricted to a space over the point. -/
def restrictFibre {q : P ⟶ X} {x : X} {t : W ⟶ P} (ht : toPoint W ≫ pointMap x = t ≫ q) :
    (inverseImagePlus k (toPoint W)).obj ((inverseImagePlus k (pointMap x)).obj
      ((directImagePlus k q).obj (constantPlus k P))) ⟶ constantPlus k W :=
  (inverseImageTriangleIso k rfl).hom.app _ ≫ restrictLift k ht.symm

/-- Restrictions after the endomorphism of the fibre. -/
theorem map_fibreMap_restrictFibre {q : P ⟶ X} {φ : X ⟶ X} {s : P ⟶ P} (h : q ≫ φ = s ≫ q) {x : X}
    (hx : pointMap x ≫ φ = pointMap x) {t : W ⟶ P} (ht : toPoint W ≫ pointMap x = t ≫ q)
    (hs : toPoint W ≫ pointMap x = (t ≫ s) ≫ q) :
    (inverseImagePlus k (toPoint W)).map (fibreMap k h hx) ≫ restrictFibre k ht =
      restrictFibre k hs := by
  let A := (directImagePlus k q).obj (constantPlus k P)
  have e : (toPoint W ≫ pointMap x) ≫ φ = toPoint W ≫ pointMap x := by rw [Category.assoc, hx]
  have h₁ := map_pullDirect_restrictLift (k := k) h ht.symm e rfl hs.symm
  have h₂ := inverseImageTriangleIso_assoc (rfl : toPoint W ≫ pointMap x = _) hx e rfl A
  have h₃ := (inverseImageTriangleIso k (rfl : toPoint W ≫ pointMap x = _)).hom.naturality
    (pullDirect k h)
  have h₄ : (inverseImagePlus k (toPoint W)).map ((fibreIso k hx).hom.app A) ≫
      (inverseImagePlus k (toPoint W)).map ((inverseImageTriangleIso k hx).hom.app A) = 𝟙 _ := by
    rw [← Functor.map_comp]
    exact (congrArg _ (Iso.inv_hom_id_app _ _)).trans (CategoryTheory.Functor.map_id _ _)
  dsimp at h₃
  rw [fibreMap, Functor.map_comp, restrictFibre, Category.assoc, reassoc_of% h₃, h₁,
    ← reassoc_of% h₂, reassoc_of% h₄]
  rfl

/-- Restrictions of the fibre compose. -/
theorem map_restrictFibre {q : P ⟶ X} {x : X} {t : W ⟶ P} (ht : toPoint W ≫ pointMap x = t ≫ q)
    (g : V ⟶ W) (hg : toPoint V ≫ pointMap x = (g ≫ t) ≫ q) :
    (inverseImagePlus k g).map (restrictFibre k ht) ≫ (pullConstantIso g).hom =
      (inverseImagePlusCompIso g (toPoint W)).hom.app _ ≫ restrictFibre k hg := by
  have h₁ := map_restrictLift (k := k) (r' := toPoint V ≫ pointMap x) ht.symm (rfl : g ≫ t = _) rfl
    hg.symm
  have h₂ := inverseImageTriangleIso_assoc (r := toPoint V) (t := toPoint V ≫ pointMap x)
    (rfl : g ≫ toPoint W = _) (rfl : toPoint W ≫ pointMap x = _) rfl rfl
      ((directImagePlus k q).obj (constantPlus k P))
  rw [restrictFibre, Functor.map_comp, Category.assoc, h₁, reassoc_of% h₂]
  rfl

attribute [local instance] directImagePlusCommShift

variable (k) in
/-- The classes of degree `m` of the fibre at `x` of the direct image of the constant sheaf. -/
abbrev DirectClass (q : P ⟶ X) (x : X) (m : ℤ) : Type _ :=
  ShiftedHom (constantPlus k (TopCat.of PUnit.{u + 1}))
    ((inverseImagePlus k (pointMap x)).obj ((directImagePlus k q).obj (constantPlus k P))) m

/-- A class of the fibre of a direct image, restricted to a space over the point. -/
def fibreClass {q : P ⟶ X} {x : X} {t : W ⟶ P} (ht : toPoint W ≫ pointMap x = t ≫ q) {m : ℤ}
    (ξ : DirectClass k q x m) : CohomologyClass k W m :=
  (pullConstantIso (toPoint W)).inv ≫ ξ.map (inverseImagePlus k (toPoint W)) ≫
    (restrictFibre k ht)⟦m⟧'

/-- The restriction of classes of the fibre is linear. -/
theorem fibreClass_smul {q : P ⟶ X} {x : X} {t : W ⟶ P} (ht : toPoint W ≫ pointMap x = t ≫ q)
    {m : ℤ} (r : k) (ξ : DirectClass k q x m) :
    fibreClass ht (r • ξ) = r • fibreClass ht ξ := by
  simp [fibreClass]

/-- The endomorphism of the fibre and restrictions of classes. -/
theorem fibreClass_comp_fibreMap {q : P ⟶ X} {φ : X ⟶ X} {s : P ⟶ P} (h : q ≫ φ = s ≫ q) {x : X}
    (hx : pointMap x ≫ φ = pointMap x) {t : W ⟶ P} (ht : toPoint W ≫ pointMap x = t ≫ q)
    (hs : toPoint W ≫ pointMap x = (t ≫ s) ≫ q) {m : ℤ}
    (ξ : DirectClass k q x m) :
    fibreClass ht (ξ ≫ (shiftFunctor _ m).map (fibreMap k h hx)) = fibreClass hs ξ := by
  rw [fibreClass, fibreClass, ← map_fibreMap_restrictFibre h hx ht hs, Functor.map_comp]
  simp [ShiftedHom.map]

/-- The inverse image of the restriction of a class of the fibre. -/
theorem pullClass_fibreClass {q : P ⟶ X} {x : X} {t : W ⟶ P} (ht : toPoint W ≫ pointMap x = t ≫ q)
    (g : V ⟶ W) (hg : toPoint V ≫ pointMap x = (g ≫ t) ≫ q) {m : ℤ}
    (ξ : DirectClass k q x m) :
    pullClass g (fibreClass ht ξ) = fibreClass hg ξ := by
  have h₁ := ξ.map_naturality (inverseImagePlusCompIso g (toPoint W)).hom
  rw [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp, ShiftedHom.comp_map] at h₁
  have h₂ : (pullConstantIso (k := k) g).inv ≫
      (inverseImagePlus k g).map (pullConstantIso (toPoint W)).inv ≫
        (inverseImagePlusCompIso g (toPoint W)).hom.app (constantPlus k _) =
          (pullConstantIso (toPoint V)).inv := by
    have h := pullConstantIso_comp (k := k) g (toPoint W)
    have h' : (inverseImagePlus k g).map (pullConstantIso (k := k) (toPoint W)).inv ≫
        (inverseImagePlus k g).map (pullConstantIso (toPoint W)).hom = 𝟙 _ := by
      rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
    rw [← cancel_mono (pullConstantIso (toPoint V)).hom, Category.assoc, Category.assoc,
      Iso.inv_hom_id]
    refine (congrArg (_ ≫ _ ≫ ·) h.symm).trans ?_
    rw [reassoc_of% h', Iso.inv_hom_id]
  have h₃ := congrArg (shiftFunctor _ m).map (map_restrictFibre (k := k) ht g hg)
  rw [Functor.map_comp, Functor.map_comp] at h₃
  simp only [ShiftedHom.map, Functor.map_comp, Category.assoc] at h₁
  simp only [pullClass, transport, fibreClass, ShiftedHom.map, Functor.map_comp, Category.assoc,
    Functor.commShiftIso_hom_naturality_assoc, h₃, reassoc_of% h₁, reassoc_of% h₂]
  rfl

/-- Classes of the fibre are determined by their restriction to the fibre of the total space. -/
theorem fibreClass_injective {q : P ⟶ X} {x : X} {t : W ⟶ P}
    (ht : toPoint W ≫ pointMap x = t ≫ q) [IsIso ((baseChange k ht).app (constantPlus k P))]
    (m : ℤ) : Function.Injective (fibreClass (k := k) ht (m := m)) := by
  let adj := directImageAdjunction k (toPoint W)
  have := adj.commShift_of_leftAdjoint ℤ
  have h₁ : pullDirect k ht = adj.homEquiv _ _ (restrictFibre k ht) :=
    pullDirect_eq_homEquiv ht rfl ht.symm
  have h₂ : IsIso (pullDirect k ht) := by
    rw [pullDirect]
    infer_instance
  intro ξ ξ' h
  rw [← cancel_mono ((shiftFunctor _ m).map (pullDirect k ht)), h₁]
  refine (shiftedHomEquiv_map_comp adj ξ _).symm.trans
    (Eq.trans ?_ (shiftedHomEquiv_map_comp adj ξ' _))
  exact congrArg _ ((cancel_epi _).1 h)

end Square

variable {k : Type} [CommRing k] {P X : TopCat.{0}}
  [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} k) X)]

/-- **Powers on the cohomology of a fibre.** If the fibre is a torus and the map of the total space
is the square map on it, then it acts on the cohomology of degree `m` of the fibre as `2 ^ m`. -/
theorem comp_fibreMap {q : P ⟶ X} {φ : X ⟶ X} {s : P ⟶ P} (h : q ≫ φ = s ≫ q) {x : X}
    (hx : pointMap x ≫ φ = pointMap x) {n : ℕ} {t : TopCat.of (Fin n → Circle) ⟶ P}
    (ht : toPoint _ ≫ pointMap x = t ≫ q) [IsIso ((baseChange k ht).app (constantPlus k P))]
    (hs : t ≫ s = powMap 2 (Fin n → Circle) ≫ t) (m : ℕ)
    (ξ : ShiftedHom (constantPlus k (TopCat.of PUnit.{1}))
      ((inverseImagePlus k (pointMap x)).obj ((directImagePlus k q).obj (constantPlus k P)))
      (m : ℤ)) :
    ξ ≫ (shiftFunctor _ (m : ℤ)).map (fibreMap k h hx) = (2 ^ m : k) • ξ := by
  have h₁ : toPoint _ ≫ pointMap x = (powMap 2 (Fin n → Circle) ≫ t) ≫ q := by
    rw [Category.assoc, ← ht]
    rfl
  apply fibreClass_injective ht
  have h₂ := fibreClass_comp_fibreMap h hx ht (hs ▸ h₁) ξ
  refine h₂.trans ?_
  have h₃ : fibreClass (hs ▸ h₁ : toPoint _ ≫ pointMap x = (t ≫ s) ≫ q) ξ =
      fibreClass h₁ ξ := by
    congr 1
  rw [h₃, ← pullClass_fibreClass ht (powMap 2 (Fin n → Circle)) h₁, pullClass_powMap_torus,
    fibreClass_smul]
  norm_num

end StatementNotions.WebsterWilliamson
