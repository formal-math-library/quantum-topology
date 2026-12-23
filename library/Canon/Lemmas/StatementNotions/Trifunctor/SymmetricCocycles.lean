/-
Cocycles as pseudofunctors between monoidal 2-categories.
-/
import Canon.Lemmas.Bicategory.PointProjection
import Canon.Lemmas.HigherCat.DeloopGamma
import Canon.Lemmas.StatementNotions.Tricategory.BicategoryNerve
import Canon.Lemmas.StatementNotions.Trifunctor.BarConstruction
import Canon.Lemmas.StatementNotions.Trifunctor.OfLabels

/-!
# Cocycles as pseudofunctors

A commutative monoid `L` is a monoidal category with one object. If the 3-morphisms of a tricategory
have labels in a commutative group, then a normalised 2-cocycle `c` on `L` gives a pseudofunctor
from it to the endomorphisms of an object. This is the action on arrows of a trifunctor precisely if
`c` is symmetric.

## Main definitions and results

* `StatementNotions.OneLabel.oneObject L`: the monoidal category, in Segal form.
* `StatementNotions.OneLabel.IsCocycle c`: the condition on `c`.
* `StatementNotions.OneLabel.ofCocycle`: the pseudofunctor.
* `StatementNotions.OneLabel.symmetricTrifunctor`: the trifunctor of a symmetric cocycle.
* `StatementNotions.OneLabel.comm_of_hom_eq`: there is no other one.
-/

universe w v u w' v' u' u₀ t

noncomputable section

open CategoryTheory HigherCat CobordismLurie Opposite AlgebraicTricategory
open CategoryTheory.Bicategory hiding idNat pasteNat
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.OneLabel

open Trifunctor Cocycle

section Monoid

variable (L : Type) [AddCommMonoid L]

/-- The monoidal category with one object and the elements of a commutative monoid as morphisms, in
Segal form. -/
abbrev oneObject : SegalGamma ⥤ Bicat.{0, 0, 0} :=
  gammaMon.obj (AddCommMonCat.of L) ⋙ MonCat.toCat ⋙ locallyDiscrete

/-- It satisfies the Segal condition. -/
theorem isSegal_oneObject : IsSegal (oneLabel ⋙ oneObject L) :=
  isSegal_locallyDiscrete
    (Q := oneLabel ⋙ gammaMon.obj (AddCommMonCat.of L) ⋙ MonCat.toCat) fun s => by
      have h (f : Fin s.len → L) (i : Fin s.len) := map_mkOfSucc (A := L) (m := s.len) f i
      refine ⟨⟨fun {x y f g} hfg => funext fun i : Fin s.len => ?_⟩, ⟨fun f => ?_⟩,
        ⟨fun x => ⟨⟨⟩, ⟨Iso.refl x⟩⟩⟩⟩
      · exact congrFun ((h f i).symm.trans ((congrFun hfg i).trans (h g i))) 0
      · refine ⟨fun i : Fin s.len => f i (0 : Fin 1), funext fun i => (h _ i).trans ?_⟩
        refine funext fun j : Fin 1 => ?_
        obtain rfl := Subsingleton.elim j 0
        rfl

variable {L}

section Elements

variable {x y z : (oneObject L).obj (1 : ℕ)} (f g : x ⟶ y)

/-- The element that a morphism is. -/
def element : L := Multiplicative.toAdd (α := Fin 1 → L) f.as 0

theorem element_comp (g : y ⟶ z) : element (f ≫ g) = element f + element g :=
  add_comm (element g) (element f)

variable {f g} in
theorem element_eq (η : f ⟶ g) : element f = element g :=
  congrArg element (Discrete.ext (Discrete.eq_of_hom η))

end Elements

variable (s : LabelledSimplex PUnit.{1}) {i j k : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k)
  {τ τ' τ'' : (oneLabel ⋙ oneObject L).obj (op s)} (g : τ ⟶ τ') (g' : τ' ⟶ τ'')

/-- The element on the arrow from `i` to `j` of a morphism of strings. -/
def elementOn : L := element ((arrow (oneObject L) s ij).map g)

/-- It is a sum of entries. -/
theorem elementOn_eq_sumOn :
    elementOn s ij g = sumOn (A := L) (m := s.len) (Multiplicative.toAdd g.as) ij :=
  rfl

theorem elementOn_restrict {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1)) {i j : Fin (m + 1)}
    (ij : i ≤ j) : elementOn ⟨m, s.vert ∘ θ⟩ ij ((restrict (oneLabel ⋙ oneObject L) s θ).map g) =
      elementOn s (θ.monotone ij) g :=
  sumOn_face (A := L) (m := s.len) (Multiplicative.toAdd g.as) θ ij

theorem elementOn_comp : elementOn s ij (g ≫ g') = elementOn s ij g + elementOn s ij g' :=
  (element_eq ((arrow (oneObject L) s ij).mapComp g g').hom).trans (element_comp _ _)

theorem elementOn_id : elementOn s ij (𝟙 τ) = 0 :=
  element_eq ((arrow (oneObject L) s ij).mapId τ).hom

theorem elementOn_eq {f g : τ ⟶ τ'} (η : f ⟶ g) : elementOn s ij f = elementOn s ij g :=
  element_eq ((arrow (oneObject L) s ij).map₂ η)

theorem elementOn_add : elementOn s ij g + elementOn s jk g = elementOn s (ij.trans jk) g :=
  sumOn_add (A := L) (m := s.len) (Multiplicative.toAdd g.as) ij jk

theorem elementOn_self : elementOn s (le_refl i) g = 0 :=
  sumOn_self (A := L) (m := s.len) (Multiplicative.toAdd g.as) i

end Monoid

/-- A normalised 2-cocycle of a commutative monoid. -/
structure IsCocycle {L : Type} [AddCommMonoid L] {A : Type t} [CommGroup A] (c : L → L → A) :
    Prop where
  zero_left x : c 0 x = 1
  zero_right x : c x 0 = 1
  assoc x y z : c x y * c (x + y) z = c y z * c x (y + z)

variable {L : Type} [AddCommMonoid L] {A : Type t} [CommGroup A] {c : L → L → A} (hc : IsCocycle c)

include hc in
/-- A symmetric cocycle is compatible with sums. -/
theorem IsCocycle.exchange (hs : ∀ x y, c x y = c y x) (x y x' y' : L) :
    (c (x + x') (y + y'))⁻¹ * c (x + y) (x' + y') =
      c x x' * c y y' * ((c x y)⁻¹ * (c x' y')⁻¹) := by
  have h₁ := hc.assoc (x + y) x' y'
  have h₂ := hc.assoc x y x'
  have h₃ := hc.assoc x x' y
  have h₄ := hc.assoc (x + x') y y'
  rw [hs y x', add_comm y x', ← h₃] at h₂
  rw [add_right_comm x y x'] at h₁
  rw [← mul_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq]
  calc c (x + y) (x' + y') * (c x y * c x' y')
      = c x y * (c x' y' * c (x + y) (x' + y')) := by ac_rfl
    _ = c x y * c (x + y) x' * c (x + x' + y) y' := by rw [← h₁, mul_assoc]
    _ = c x x' * (c (x + x') y * c (x + x' + y) y') := by rw [h₂, mul_assoc]
    _ = c (x + x') (y + y') * (c x x' * c y y') := by rw [h₄]; ac_rfl

variable {𝒯 : AlgebraicTricategory.{w', v', u', u₀}} (l : Labelling 𝒯 A) (a : 𝒯.Obj)

/-- The pseudofunctor of a cocycle: the composition isomorphisms have the labels `c x y`. -/
def ofCocycle : (oneObject L).obj (1 : ℕ) ⥤ᵖ 𝒯.Hom a a where
  obj _ := idObj 𝒯.id a
  map _ := 𝟙 _
  map₂ _ := 𝟙 _
  mapId _ := Iso.refl _
  mapComp f g := l.isoOf _ _ (c (element f) (element g))
  map₂_id _ := rfl
  map₂_comp _ _ := (Category.comp_id _).symm
  map₂_whisker_left _ _ _ η := l.ext (by simp [element_eq η])
  map₂_whisker_right η _ := l.ext (by simp [element_eq η])
  map₂_associator f g h := l.ext (by
    simp only [Labelling.map_comp, Labelling.map_whiskerLeft, Labelling.map_whiskerRight,
      Labelling.map_inv, Labelling.map_assoc, Labelling.map_isoOf, Labelling.map_id]
    rw [element_comp, element_comp, one_mul, ← mul_inv, ← hc.assoc, ← mul_assoc,
      mul_comm (c _ (element h)), mul_inv_cancel])
  map₂_left_unitor _ := l.ext (by
    simp
    exact (hc.zero_left _).symm)
  map₂_right_unitor _ := l.ext (by
    simp
    exact (hc.zero_right _).symm)

section Labels

variable (s : LabelledSimplex PUnit.{1}) {i j k : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k)
  {τ τ' τ'' : (oneLabel ⋙ oneObject L).obj (op s)}

/-- The values on an arrow of strings. -/
def onArrow : (oneLabel ⋙ oneObject L).obj (op s) ⥤ᵖ 𝒯.Hom a a :=
  (arrow (oneObject L) s ij).comp (ofCocycle hc l a)

theorem label_map₂ {f g : τ ⟶ τ'} (η : f ⟶ g) : l.label ((onArrow hc l a s ij).map₂ η) = 1 :=
  l.map_id _

theorem label_mapId : l.label ((onArrow hc l a s ij).mapId τ).hom = 1 :=
  (l.map_comp_mapId _ _ τ).trans
    ((congrArg₂ (· * ·) (l.map_id _) (l.map_id _)).trans (mul_one 1))

theorem label_mapComp (f : τ ⟶ τ') (g : τ' ⟶ τ'') :
    l.label ((onArrow hc l a s ij).mapComp f g).hom = c (elementOn s ij f) (elementOn s ij g) :=
  (l.map_comp_mapComp _ _ f g).trans
    ((congrArg₂ (· * ·) (l.map_id _) (l.map_isoOf _ _ _)).trans (one_mul _))

variable [∀ a b (x y : 𝒯.Hom a b), Unique (x ⟶ y)]

variable (hs : ∀ x y, c x y = c y x)

/-- The comparison of composites. -/
def comparison : Bicategory.Equivalence (tensor (onArrow hc l a s ij) (onArrow hc l a s jk))
    (onArrow hc l a s (ij.trans jk)) :=
  l.equivalence (fun g => (c (elementOn s ij g) (elementOn s jk g))⁻¹)
    (fun η => by
      rw [l.map_tensor_map₂, label_map₂, label_map₂, label_map₂, elementOn_eq s ij η,
        elementOn_eq s jk η, one_mul, one_mul, mul_one])
    (fun x => by
      rw [elementOn_id, elementOn_id, hc.zero_left, l.map_tensor_mapId, label_mapId, label_mapId,
        label_mapId, inv_one])
    fun f g => by
      rw [elementOn_comp, elementOn_comp, l.map_tensor_mapComp, label_mapComp, label_mapComp,
        label_mapComp, ← elementOn_add s ij jk, ← elementOn_add s ij jk, hc.exchange hs]

/-- The comparison of identities. -/
def unitComparison (i : Fin (s.len + 1)) :
    Bicategory.Equivalence (identity ((oneLabel ⋙ oneObject L).obj (op s)) a)
      (onArrow hc l a s (le_refl i)) :=
  l.equivalence (fun _ => 1) (fun η => by rw [l.map_identity_map₂, label_map₂])
    (fun x => by rw [l.map_identity_mapId, label_mapId, mul_one])
    fun f g => by
      rw [label_mapComp, elementOn_self, elementOn_self, hc.zero_left, l.map_identity_mapComp,
        one_mul, one_mul]

theorem square_comparison (g : τ ⟶ τ') : l.square (comparison hc l a s ij jk hs).hom g =
    (c (elementOn s ij g) (elementOn s jk g))⁻¹ := l.map_isoOf _ _ _

theorem square_unitComparison (i : Fin (s.len + 1)) (g : τ ⟶ τ') :
    l.square (unitComparison hc l a s i).hom g = 1 := l.map_isoOf _ _ _

variable [∀ a b, Subsingleton (𝒯.Hom a b)]

theorem restrict_comp_onArrow {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1)) {i j : Fin (m + 1)}
    (ij : i ≤ j) : (restrict (oneLabel ⋙ oneObject L) s θ).comp
      (onArrow hc l a ⟨m, s.vert ∘ θ⟩ ij) = onArrow hc l a s (θ.monotone ij) := by
  refine l.pseudofunctor_ext (fun η => ?_) (fun x => ?_) fun f g => ?_
  · exact (l.map_id _).trans (l.map_id _).symm
  · rw [l.map_comp_mapId, label_mapId, label_map₂, label_mapId, mul_one]
  · rw [l.map_comp_mapComp, label_mapComp, label_map₂, label_mapComp, one_mul, elementOn_restrict,
      elementOn_restrict]

/-- **A symmetric cocycle is a trifunctor.** -/
def symmetricTrifunctor : Trifunctor (oneLabel ⋙ oneObject L) 𝒯 :=
  l.trifunctor (isSegal_oneObject L) (fun _ => a) (fun s _ _ ij => onArrow hc l a s ij)
    (fun s _ θ _ _ ij => restrict_comp_onArrow hc l a s θ ij)
    (fun s _ _ _ ij jk => comparison hc l a s ij jk hs)
    (fun s m θ _ _ _ ij jk _ _ g => by
      rw [square_comparison, square_comparison, elementOn_restrict, elementOn_restrict])
    (fun s _ _ _ _ ij jk kl _ _ g => by
      rw [square_comparison, square_comparison, square_comparison, square_comparison, ← mul_inv,
        ← mul_inv, ← elementOn_add s ij jk, ← elementOn_add s jk kl, hc.assoc])
    (fun s i => unitComparison hc l a s i)
    (fun s m θ i _ _ g => by rw [square_unitComparison, square_unitComparison])
    (fun s _ _ ij _ _ g => by
      rw [square_unitComparison, square_comparison, elementOn_self, hc.zero_left, inv_one, mul_one])
    fun s _ _ ij _ _ g => by
      rw [square_unitComparison, square_comparison, elementOn_self, hc.zero_right, inv_one, mul_one]

end Labels

theorem hom_symmetricTrifunctor [∀ a b, Subsingleton (𝒯.Hom a b)]
    [∀ a b (x y : 𝒯.Hom a b), Unique (x ⟶ y)] (hs : ∀ x y, c x y = c y x) :
    (symmetricTrifunctor hc l a hs).hom (loops 1) (i := (0 : Fin 2)) (j := (1 : Fin 2))
      (Fin.zero_le 1) = ofCocycle hc l a :=
  (congrArg (fun R : (oneObject L).obj (1 : ℕ) ⥤ᵖ (oneObject L).obj (1 : ℕ) =>
    R.comp (ofCocycle hc l a)) arrow_zero_one).trans (Pseudofunctor.id_comp _)

/-- The morphism of pairs that two elements are. -/
def ofPair (m n : L) : (⟨⟨⟩⟩ : (oneObject L).obj (2 : ℕ)) ⟶ ⟨⟨⟩⟩ :=
  ⟨Multiplicative.ofAdd (α := Fin 2 → L) ![m, n]⟩

/-- **The cocycle of a trifunctor is symmetric.** -/
theorem comm_of_hom_eq {M : Trifunctor (oneLabel ⋙ oneObject L) 𝒯}
    (hM : M.hom (loops 1) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le 1) = ofCocycle hc l _)
    (m n : L) : c m n = c n m := by
  let D := (oneLabel ⋙ oneObject L).obj (op (loops 2))
  have e₀₁ : (0 : Fin 3) ≤ 1 := by decide
  have e₁₂ : (1 : Fin 3) ≤ 2 := by decide
  have h {i j : Fin 3} (ij : i ≤ j) {x y z : D} (f : x ⟶ y) (g : y ⟶ z) :
      l.label ((M.hom (loops 2) ij).mapComp f g).hom =
        c (elementOn (loops 2) ij f) (elementOn (loops 2) ij g) := by
    have h := map_arrowMap_comp M ij
    rw [hM] at h
    exact (congrArg (fun F => l.label (F.mapComp f g).hom) h.symm).trans
      (label_mapComp hc l _ (loops 2) ij f g)
  let u {x y : D} (f : x ⟶ y) : A := l.square (M.χ (loops 2) e₀₁ e₁₂).hom f
  have key {x y z : D} (f : x ⟶ y) (g : y ⟶ z) : u (f ≫ g) *
        c (elementOn (loops 2) (e₀₁.trans e₁₂) f) (elementOn (loops 2) (e₀₁.trans e₁₂) g) =
      c (elementOn (loops 2) e₀₁ f) (elementOn (loops 2) e₀₁ g) *
        c (elementOn (loops 2) e₁₂ f) (elementOn (loops 2) e₁₂ g) * (u f * u g) := by
    have := l.square_mul (M.χ (loops 2) e₀₁ e₁₂).hom f g
    rw [l.map_tensor_mapComp, h, h, h] at this
    exact this
  have e (m n : L) : elementOn (loops 2) e₀₁ (ofPair m n) = m ∧
      elementOn (loops 2) e₁₂ (ofPair m n) = n ∧
      elementOn (loops 2) (e₀₁.trans e₁₂) (ofPair m n) = m + n :=
    gammaPush_arrowMap ![m, n]
  have h₁ := key (ofPair m 0) (ofPair 0 n)
  have h₂ := key (ofPair 0 n) (ofPair m 0)
  have h₃ : ofPair m 0 ≫ ofPair 0 n = ofPair 0 n ≫ ofPair m 0 :=
    congrArg Discrete.mk (mul_comm (G := Multiplicative (Fin 2 → L)) _ _)
  simp only [e, hc.zero_left, hc.zero_right, add_zero, zero_add, one_mul] at h₁ h₂
  exact mul_left_cancel ((congrArg (u · * _) h₃).symm.trans
    (h₁.trans ((mul_comm _ _).trans h₂.symm)))

end StatementNotions.OneLabel
