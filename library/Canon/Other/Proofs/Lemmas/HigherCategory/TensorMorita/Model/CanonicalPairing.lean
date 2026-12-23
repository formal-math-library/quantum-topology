import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.TupleLevel
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.TuplingUnit
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.UnitData

/-!
# Canonical pairings with the empty colour

If the span at an empty colour is trivial and a pairing with it is the canonical one, the point,
the symmetry and the unit isomorphism that they determine are those of canonical unit data.

See more: Deligne, *Catégories tannakiennes*, Section 5; Douglas, Schommer-Pries, Snyder,
*Dualizable tensor categories*, Section 2.2.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon

universe w

variable {k : Type w} [Field k] {m : ℕ} {P : Type} [Preorder P] {B : Fin m → Collage k P}

namespace UnitVect.Copower

variable {C : Type w} [Category.{w} C] [Abelian C] [Linear k C]

/-- The comparison of copowers by the unit commutes with the unit isomorphisms. -/
theorem compareIso_unitIso (c d : Copower k C) (X : C) :
    (compareIso c d (𝟙_ (code k).Obj) X).hom ≫ (d.unitIso X).hom = (c.unitIso X).hom :=
  c.hom_ext_unit (by rw [ι_compareIso_hom_assoc, ι_unitIso_hom, ι_unitIso_hom])

end UnitVect.Copower

open UnitVect UnitVect.Copower

namespace CollageSpan

variable {E S T U W : Fin m → Bool} {hE : IsColourEmpty E} {i j : P} {h : i ≤ j}

/-- A part of a splitting that is empty leaves a canonical pairing if its span is trivial. -/
theorem exists_emptyLeft (span : ∀ S, CollageSpan B S) (d : IsColourSum T U W)
    (hT : IsColourEmpty T) (e : span T = trivial B hT)
    (c : ∀ (i j : P) (h : i ≤ j), Copower k ((span U).collage.Cell i j h)) :
    ∃ p : Pairing d (span T) (span U) (span W),
      HEq p (emptyLeftPairing hT (span U) c (hT.sum U)) := by
  obtain rfl : W = U := funext fun x ↦ by rw [(d x).2, hT x, Bool.false_or]
  generalize span T = X at e ⊢
  subst e
  exact ⟨_, HEq.rfl⟩

/-- A second part of a splitting that is empty leaves a canonical pairing if its span is
trivial. -/
theorem exists_emptyRight (span : ∀ S, CollageSpan B S) (d : IsColourSum T U W)
    (hU : IsColourEmpty U) (e : span U = trivial B hU)
    (c : ∀ (i j : P) (h : i ≤ j), Copower k ((span T).collage.Cell i j h)) :
    ∃ p : Pairing d (span T) (span U) (span W),
      HEq p (emptyRightPairing hU (span T) c (hU.sum T).symm) := by
  obtain rfl : W = T := funext fun x ↦ by rw [(d x).2, hU x, Bool.or_false]
  generalize span U = X at e ⊢
  subst e
  exact ⟨_, HEq.rfl⟩

/-- The point of the trivial span is the trivial point. -/
theorem heq_point {X : CollageSpan B E} (eX : X = trivial B hE) :
    HEq (X.point hE) (trivialPoint k P) := by
  subst eX
  refine heq_of_eq ?_
  unfold CollageSpan.point trivialPoint
  congr 1
  · funext i j l h h'
    exact Iso.ext (Category.comp_id _)
  · funext i
    exact Iso.ext (Category.comp_id _)

variable {X : CollageSpan B E} {Y : CollageSpan B S}
  {c : ∀ (i j : P) (h : i ≤ j), Copower k (Y.collage.Cell i j h)}

/-- The product of a canonical pairing is a copower. -/
theorem heq_leftProduct {d : IsColourSum E S S} {p : Pairing d X Y Y} (eX : X = trivial B hE)
    (e : HEq p (emptyLeftPairing hE Y c d)) : HEq p.prod (leftProduct Y.collage c) := by
  subst eX
  cases e
  rfl

/-- The product of a canonical pairing from the right is a copower. -/
theorem heq_rightProduct {d : IsColourSum S E S} {p : Pairing d Y X Y} (eX : X = trivial B hE)
    (e : HEq p (emptyRightPairing hE Y c d)) : HEq p.prod (rightProduct Y.collage c) := by
  subst eX
  cases e
  rfl

/-- The unit isomorphism of a canonical pairing is that of the copower. -/
theorem heq_unitIso {d : IsColourSum E S S} {p : Pairing d X Y Y} (eX : X = trivial B hE)
    (e : HEq p (emptyLeftPairing hE Y c d))
    (u : ∀ b, p.prod.obj h ((X.pure i j h).obj (TupleCell.nil B hE i j h)) b ≅ b)
    (n : ∀ {b b'} (g : b ⟶ b'), p.prod.map h (𝟙 _) g ≫ (u b').hom = (u b).hom ≫ g)
    (hu : ∀ y, (u ((Y.pure i j h).obj y)).hom = p.prod.map h ((X.pure i j h).map
        (TupleCell.emptyIso hE _ ((TupleCell.left d i j h).obj y)).hom) (𝟙 _) ≫ (p.ν h y).hom) :
    HEq u (fun b ↦ (c i j h).unitIso b) := by
  subst eX
  cases e
  refine heq_of_eq (funext fun b ↦ Iso.ext ?_)
  refine (Y.isSpanningBase i j h).hom_ext ((c i j h).rightExactLinear_left (𝟙_ _)) fun y g ↦ ?_
  have hy : (u ((Y.pure i j h).obj y)).hom =
      ((c i j h).unitIso ((Y.pure i j h).obj y)).hom := by
    rw [hu]
    change bimap (c i j h).act (𝟙 (𝟙_ (code k).Obj)) (𝟙 _) ≫ _ = _
    rw [bimap_id]
    exact Category.id_comp _
  have e₀ : ((c i j h).act.obj (𝟙_ (code k).Obj)).map g =
      bimap (c i j h).act (𝟙 (𝟙_ (code k).Obj)) g := by simp [bimap]
  rw [e₀]
  exact (n g).trans ((congrArg (· ≫ g) hy).trans (unitIso_naturality (c i j h) g).symm)

/-- The symmetry of canonical pairings is the comparison of copowers. -/
theorem heq_compareIso {d₁ : IsColourSum E S S} {d₂ : IsColourSum S E S}
    {p : Pairing d₁ X Y Y} {q : Pairing d₂ Y X Y}
    {c' : ∀ (i j : P) (h : i ≤ j), Copower k (Y.collage.Cell i j h)} (eX : X = trivial B hE)
    (e : HEq p (emptyLeftPairing hE Y c d₁)) (e' : HEq q (emptyRightPairing hE Y c' d₂))
    (s : ∀ a b, p.prod.obj h a b ≅ q.prod.obj h b a)
    (n : ∀ {a a'} (f : a ⟶ a') {b b'} (g : b ⟶ b'),
      p.prod.map h f g ≫ (s a' b').hom = (s a b).hom ≫ q.prod.map h g f)
    (hs : ∀ y, (s ((X.pure i j h).obj ((TupleCell.left d₁ i j h).obj y))
        ((Y.pure i j h).obj ((TupleCell.right d₁ i j h).obj y))).hom ≫ (q.ν h y).hom =
      (p.ν h y).hom) :
    HEq s (fun a b ↦ compareIso (c i j h) (c' i j h) a b) := by
  subst eX
  cases e
  cases e'
  refine heq_of_eq (funext fun a ↦ funext fun b ↦ Iso.ext ?_)
  refine (Y.isSpanningBase i j h).hom_ext ((c i j h).rightExactLinear_left a) fun y g ↦ ?_
  refine ((trivial B hE).isSpanningBase i j h).hom_ext
    ((c i j h).rightExactLinear_right ((Y.pure i j h).obj y)) fun x f ↦ ?_
  have hy : (s (𝟙_ (code k).Obj) ((Y.pure i j h).obj y)).hom =
      (compareIso (c i j h) (c' i j h) (𝟙_ (code k).Obj) ((Y.pure i j h).obj y)).hom := by
    exact (cancel_mono ((c' i j h).unitIso ((Y.pure i j h).obj y)).hom).1
      ((hs y).trans (compareIso_unitIso (c i j h) (c' i j h) _).symm)
  have e₀ : ∀ {Z} (r : ((c i j h).act.obj a).obj b ⟶ Z),
      ((c i j h).act.map f).app ((Y.pure i j h).obj y) ≫
        ((c i j h).act.obj a).map g ≫ r =
      bimap (c i j h).act f g ≫ r := fun r ↦ (Category.assoc _ _ _).symm
  refine (e₀ _).trans (Eq.trans ?_ (e₀ _).symm)
  refine Eq.trans ?_ (compareIso_naturality (c i j h) (c' i j h) f g).symm
  refine (n f g).trans ((congrArg (· ≫ _) hy).trans (congrArg (_ ≫ ·) ?_))
  exact bimap_flip (c' i j h).act f g

/-- The symmetry of two canonical pairings of trivial spans is the braiding. -/
theorem heq_braiding {d₁ d₂ : IsColourSum E E E} {p : Pairing d₁ X X X} {q : Pairing d₂ X X X}
    (eX : X = trivial B hE)
    (e : HEq p (emptyLeftPairing hE (trivial B hE) (fun _ _ _ ↦ tensorCopower) d₁))
    (e' : HEq q (emptyLeftPairing hE (trivial B hE) (fun _ _ _ ↦ tensorCopower) d₂))
    (s : ∀ a b, p.prod.obj h a b ≅ q.prod.obj h b a)
    (n : ∀ {a a'} (f : a ⟶ a') {b b'} (g : b ⟶ b'),
      p.prod.map h f g ≫ (s a' b').hom = (s a b).hom ≫ q.prod.map h g f)
    (hs : ∀ y, (s ((X.pure i j h).obj ((TupleCell.left d₁ i j h).obj y))
        ((X.pure i j h).obj ((TupleCell.right d₁ i j h).obj y))).hom ≫ (q.ν h y).hom =
      (p.ν h y).hom) :
    HEq s (fun (a b : (code k).Obj) ↦ β_ a b) := by
  subst eX
  cases e
  cases e'
  refine heq_of_eq (funext fun a ↦ funext fun b ↦ Iso.ext ?_)
  refine ((trivial B hE).isSpanningBase i j h).hom_ext
    ((tensorCopower (k := k)).rightExactLinear_left a) fun y g ↦ ?_
  refine ((trivial B hE).isSpanningBase i j h).hom_ext
    ((tensorCopower (k := k)).rightExactLinear_right _) fun x f ↦ ?_
  have hy : (s (𝟙_ (code k).Obj) (𝟙_ (code k).Obj)).hom =
      (β_ (𝟙_ (code k).Obj) (𝟙_ (code k).Obj)).hom := by
    refine (cancel_mono ((tensorCopower (k := k)).unitIso (𝟙_ (code k).Obj)).hom).1
      ((hs y).trans ?_)
    rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]
    exact (Category.id_comp _).symm
  have e₀ : ∀ {Z} (r : ((tensorCopower (k := k)).act.obj a).obj b ⟶ Z),
      ((tensorCopower (k := k)).act.map f).app (𝟙_ (code k).Obj) ≫
        ((tensorCopower (k := k)).act.obj a).map g ≫ r =
      bimap (tensorCopower (k := k)).act f g ≫ r := fun r ↦ (Category.assoc _ _ _).symm
  refine (e₀ _).trans (Eq.trans ?_ (e₀ _).symm)
  refine (n f g).trans ((congrArg (· ≫ _) hy).trans ?_)
  exact (colourσ_naturality (B := trivialCollage k P) (.left false) (.left false) h f g).symm

/-- The symmetry of canonical pairings in the other order is the comparison of copowers. -/
theorem heq_compareIso_symm {d₁ : IsColourSum S E S} {d₂ : IsColourSum E S S}
    {p : Pairing d₁ Y X Y} {q : Pairing d₂ X Y Y}
    {c' : ∀ (i j : P) (h : i ≤ j), Copower k (Y.collage.Cell i j h)} (eX : X = trivial B hE)
    (e : HEq p (emptyRightPairing hE Y c' d₁)) (e' : HEq q (emptyLeftPairing hE Y c d₂))
    (s : ∀ b a, p.prod.obj h b a ≅ q.prod.obj h a b)
    (n : ∀ {b b'} (g : b ⟶ b') {a a'} (f : a ⟶ a'),
      p.prod.map h g f ≫ (s b' a').hom = (s b a).hom ≫ q.prod.map h f g)
    (hs : ∀ y, (s ((Y.pure i j h).obj ((TupleCell.left d₁ i j h).obj y))
        ((X.pure i j h).obj ((TupleCell.right d₁ i j h).obj y))).hom ≫ (q.ν h y).hom =
      (p.ν h y).hom) :
    HEq s (fun b a ↦ compareIso (c' i j h) (c i j h) a b) := by
  have key := heq_compareIso eX e' e (fun a b ↦ (s b a).symm)
    (by
      intro a a' f b b' g
      rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, n,
      Iso.inv_hom_id_assoc])
    (fun y ↦ (Iso.inv_comp_eq _).2 (hs y).symm)
  subst eX
  cases e
  cases e'
  refine heq_of_eq (funext fun b ↦ funext fun a ↦ ?_)
  have hs' : (s b a).symm = compareIso (c i j h) (c' i j h) a b :=
    congrFun (congrFun (eq_of_heq key) a) b
  rw [← Iso.symm_symm_eq (s b a), hs']
  exact Iso.ext (Iso.inv_ext ((c i j h).hom_ext fun v ↦ by
    erw [ι_compareIso_hom_assoc, ι_compareIso_hom, Category.comp_id]))

/-- Copowers of the cells of the trivial span are tensor products. -/
theorem heq_emptyLeftPairing_trivial {d : IsColourSum E E E} (eX : X = trivial B hE) :
    HEq (emptyLeftPairing hE X (fun i j h ↦ copower (X.collage.hom i j h)) d)
      (emptyLeftPairing hE (trivial B hE) (fun _ _ _ ↦ tensorCopower) d) := by
  subst eX
  exact heq_of_eq (congrArg (emptyLeftPairing hE _ · d)
    (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ copower_code))

/-- The left product of copowers on the trivial span is the tensor product. -/
theorem heq_leftProduct_trivial (eX : X = trivial B hE) :
    HEq (leftProduct X.collage fun i j h ↦ copower (X.collage.hom i j h))
      (leftProduct (trivialCollage k P) fun _ _ _ ↦ tensorCopower) := by
  subst eX
  exact heq_of_eq (congrArg (leftProduct _)
    (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ copower_code))

/-- The unit isomorphism of copowers on the trivial span is that of the tensor product. -/
theorem heq_unitIso_trivial (eX : X = trivial B hE) :
    HEq (fun b ↦ (copower (X.collage.hom i j h)).unitIso b)
      (fun b ↦ (tensorCopower (k := k)).unitIso b) := by
  subst eX
  have key : ∀ c : Copower k (code k).Obj, c = tensorCopower →
      HEq (fun b ↦ c.unitIso b) (fun b ↦ (tensorCopower (k := k)).unitIso b) := fun c e ↦ by
    subst e
    rfl
  exact key _ copower_code

end CollageSpan

end Canon

end
