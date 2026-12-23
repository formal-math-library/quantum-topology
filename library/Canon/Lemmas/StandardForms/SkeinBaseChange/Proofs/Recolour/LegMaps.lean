/-
Maps between two colourings of the ribbons of one graph, and the colouring by pairs they give.
-/
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.Pair
import Canon.RibbonGraph.Monoidal

/-!
# Maps at the bases of coupons

Maps in both directions between two colours of every ribbon of a graph give maps between the
objects at the bases of its coupons: at a base where a ribbon points upwards the map of its
colours, elsewhere the mate of the map backwards. When the two composites are scalars, the two
colourings are the two components of one colouring by pairs of colours.

## Main definitions

* `StandardForms.SkeinBaseChange.baseMap`: the map at a base of a coupon.
* `StandardForms.SkeinBaseChange.pairColouring`: the colouring by pairs.

## Main results

* `StandardForms.SkeinBaseChange.isScaled_pairColouring`: a coupon of it is scaled when the first
  colour, carried to the second colours, is a multiple of the second.
-/

open CategoryTheory MonoidalCategory RibbonGraphB

universe v u w

noncomputable section

namespace StandardForms.SkeinBaseChange

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (Γ : RibbonGraphB) {X Y : Fin Γ.ribbons → C}

/-- The map between what a base of a ribbon contributes to a coupon in the two colourings. -/
def legMap (u : ∀ r, X r ⟶ Y r) (v : ∀ r, Y r ⟶ X r) (below : Bool)
    (b : Fin Γ.ribbons × Bool) : Γ.legColour X below b ⟶ Γ.legColour Y below b :=
  if h : Γ.upward b below = true then
    eqToHom (if_pos h) ≫ u b.1 ≫ eqToHom (if_pos h).symm
  else eqToHom (if_neg h) ≫ (v b.1)ᘁ ≫ eqToHom (if_neg h).symm

/-- The map between the products over a list of bases of ribbons. -/
def legsMap (u : ∀ r, X r ⟶ Y r) (v : ∀ r, Y r ⟶ X r) (below : Bool) :
    ∀ l : List (Fin Γ.ribbons × Bool), tensorList (l.map (Γ.legColour X below)) ⟶
      tensorList (l.map (Γ.legColour Y below))
  | [] => 𝟙 _
  | [b] => legMap Γ u v below b
  | b :: b' :: l => legMap Γ u v below b ⊗ₘ legsMap u v below (b' :: l)

/-- The map between the objects at a base of a coupon in the two colourings. -/
def baseMap (u : ∀ r, X r ⟶ Y r) (v : ∀ r, Y r ⟶ X r) (c : Fin Γ.coupons) (top : Bool) :
    Γ.baseColour X c top ⟶ Γ.baseColour Y c top :=
  legsMap Γ u v (!top) (Γ.legs c top)

variable [Preadditive C] {k : Type w} [CommRing k] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] (P : Fin Γ.ribbons → ColourPair C k)

omit [MonoidalCategory C] [RightRigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] in
/-- Components of the maps of pairs along an equality of pairs. -/
theorem fwd_of_eq {Q Q' : ColourPair C k} (h : Q = Q') :
    Q.fwd = eqToHom (congrArg ColourPair.left h) ≫ Q'.fwd ≫
      eqToHom (congrArg ColourPair.right h).symm ∧
    Q.bwd = eqToHom (congrArg ColourPair.right h) ≫ Q'.bwd ≫
      eqToHom (congrArg ColourPair.left h).symm := by
  subst h
  simp

/-- The colours at a base of a coupon are those of the components. -/
theorem left_legColour (below : Bool) (b : Fin Γ.ribbons × Bool) :
    (Γ.legColour P below b).left = Γ.legColour (fun r => (P r).left) below b ∧
      (Γ.legColour P below b).right = Γ.legColour (fun r => (P r).right) below b := by
  simp only [legColour]
  split <;> exact ⟨rfl, rfl⟩

/-- The components of the product of a list of bases. -/
theorem left_tensorList (below : Bool) : ∀ l : List (Fin Γ.ribbons × Bool),
    (tensorList (l.map (Γ.legColour P below))).left =
        tensorList (l.map (Γ.legColour (fun r => (P r).left) below)) ∧
      (tensorList (l.map (Γ.legColour P below))).right =
        tensorList (l.map (Γ.legColour (fun r => (P r).right) below))
  | [] => ⟨rfl, rfl⟩
  | [b] => left_legColour Γ P below b
  | b :: b' :: l => by
    obtain ⟨h₁, h₂⟩ := left_legColour Γ P below b
    obtain ⟨h₃, h₄⟩ := left_tensorList below (b' :: l)
    exact ⟨congrArg₂ (fun A B : C => A ⊗ B) h₁ h₃, congrArg₂ (fun A B : C => A ⊗ B) h₂ h₄⟩

/-- The maps of the pair at a leg are the maps at a leg. -/
theorem fwd_legColour (below : Bool) (b : Fin Γ.ribbons × Bool) :
    (Γ.legColour P below b).fwd = eqToHom (left_legColour Γ P below b).1 ≫
        legMap Γ (fun r => (P r).fwd) (fun r => (P r).bwd) below b ≫
          eqToHom (left_legColour Γ P below b).2.symm ∧
      (Γ.legColour P below b).bwd = eqToHom (left_legColour Γ P below b).2 ≫
        legMap Γ (fun r => (P r).bwd) (fun r => (P r).fwd) below b ≫
          eqToHom (left_legColour Γ P below b).1.symm := by
  by_cases h : Γ.upward b below = true
  · obtain ⟨h₁, h₂⟩ := fwd_of_eq (Q := Γ.legColour P below b) (Q' := P b.1)
      (by rw [legColour, if_pos h])
    rw [h₁, h₂]
    simp only [legMap, dif_pos h, Category.assoc]
    constructor <;> erw [eqToHom_trans_assoc, eqToHom_trans]
  · obtain ⟨h₁, h₂⟩ := fwd_of_eq (Q := Γ.legColour P below b) (Q' := (P b.1)ᘁ)
      (by rw [legColour, if_neg h])
    rw [h₁, h₂]
    simp only [legMap, dif_neg h, Category.assoc]
    constructor <;> erw [eqToHom_trans_assoc, eqToHom_trans] <;> rfl

omit [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- Tensor products of maps carried along equalities of objects. -/
theorem eqToHom_tensorHom_eqToHom {A A' B B' A₁ A₁' B₁ B₁' : C} (hA : A = A₁) (hB : B = B₁)
    (hA' : A₁' = A') (hB' : B₁' = B') (f : A₁ ⟶ A₁') (g : B₁ ⟶ B₁') :
    (eqToHom hA ≫ f ≫ eqToHom hA') ⊗ₘ (eqToHom hB ≫ g ≫ eqToHom hB') =
      eqToHom (congrArg₂ (fun A B : C => A ⊗ B) hA hB) ≫ (f ⊗ₘ g) ≫
        eqToHom (congrArg₂ (fun A B : C => A ⊗ B) hA' hB') := by
  subst hA hB hA' hB'
  simp

/-- The maps of the pair at a list of legs are the maps at the legs. -/
theorem fwd_tensorList (below : Bool) : ∀ l : List (Fin Γ.ribbons × Bool),
    (tensorList (l.map (Γ.legColour P below))).fwd = eqToHom (left_tensorList Γ P below l).1 ≫
        legsMap Γ (fun r => (P r).fwd) (fun r => (P r).bwd) below l ≫
          eqToHom (left_tensorList Γ P below l).2.symm ∧
      (tensorList (l.map (Γ.legColour P below))).bwd = eqToHom (left_tensorList Γ P below l).2 ≫
        legsMap Γ (fun r => (P r).bwd) (fun r => (P r).fwd) below l ≫
          eqToHom (left_tensorList Γ P below l).1.symm
  | [] => by
    constructor <;> exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  | [b] => fwd_legColour Γ P below b
  | b :: b' :: l => by
    obtain ⟨h₁, h₂⟩ := fwd_legColour Γ P below b
    obtain ⟨h₃, h₄⟩ := fwd_tensorList below (b' :: l)
    constructor
    · change (Γ.legColour P below b).fwd ⊗ₘ (tensorList ((b' :: l).map (Γ.legColour P below))).fwd
        = _
      rw [h₁, h₃, eqToHom_tensorHom_eqToHom]
      rfl
    · change (Γ.legColour P below b).bwd ⊗ₘ (tensorList ((b' :: l).map (Γ.legColour P below))).bwd
        = _
      rw [h₂, h₄, eqToHom_tensorHom_eqToHom]
      rfl

omit [MonoidalCategory C] [RightRigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] in
/-- A scaled square of maps carried along equalities of objects. -/
theorem comp_eq_smul_of_eq {A A' B B' L L' R R' : C} (hA : L = A) (hB : R = B) (hA' : L' = A')
    (hB' : R' = B') {g : A' ⟶ A} {f : A ⟶ B} {g' : B ⟶ B'} {f' : A' ⟶ B'} {a : k}
    (h : g ≫ f ≫ g' = a • f') :
    (eqToHom hA' ≫ g ≫ eqToHom hA.symm) ≫ (eqToHom hA ≫ f ≫ eqToHom hB.symm) ≫
      (eqToHom hB ≫ g' ≫ eqToHom hB'.symm) = a • (eqToHom hA' ≫ f' ≫ eqToHom hB'.symm) := by
  subst hA hB hA' hB'
  simpa using h

variable {Γ}

/-- The colouring by pairs from two colours of every coupon and a scalar. -/
def pairColouring (f₁ : ∀ c, Γ.baseColour (fun r => (P r).left) c false ⟶
      Γ.baseColour (fun r => (P r).left) c true)
    (f₂ : ∀ c, Γ.baseColour (fun r => (P r).right) c false ⟶
      Γ.baseColour (fun r => (P r).right) c true)
    (a : Fin Γ.coupons → k) : Γ.Colouring (ColourPair C k) where
  ribbon := P
  coupon c :=
    ⟨eqToHom (left_tensorList Γ P (!false) (Γ.legs c false)).1 ≫ f₁ c ≫
      eqToHom (left_tensorList Γ P (!true) (Γ.legs c true)).1.symm,
    eqToHom (left_tensorList Γ P (!false) (Γ.legs c false)).2 ≫ f₂ c ≫
      eqToHom (left_tensorList Γ P (!true) (Γ.legs c true)).2.symm, a c⟩

/-- A coupon of the colouring by pairs is scaled when the maps at the bases carry the first
colour to the multiple of the second. -/
theorem isScaled_pairColouring {f₁ : ∀ c, Γ.baseColour (fun r => (P r).left) c false ⟶
      Γ.baseColour (fun r => (P r).left) c true}
    {f₂ : ∀ c, Γ.baseColour (fun r => (P r).right) c false ⟶
      Γ.baseColour (fun r => (P r).right) c true}
    {a : Fin Γ.coupons → k} {c : Fin Γ.coupons}
    (h : baseMap Γ (fun r => (P r).bwd) (fun r => (P r).fwd) c false ≫ f₁ c ≫
      baseMap Γ (fun r => (P r).fwd) (fun r => (P r).bwd) c true = a c • f₂ c) :
    ColourPair.IsScaled (Arrow.mk ((pairColouring P f₁ f₂ a).coupon c)) := by
  change (tensorList ((Γ.legs c false).map (Γ.legColour P (!false)))).bwd ≫
    (eqToHom _ ≫ f₁ c ≫ eqToHom _) ≫
    (tensorList ((Γ.legs c true).map (Γ.legColour P (!true)))).fwd = a c • (eqToHom _ ≫ f₂ c ≫ _)
  rw [(fwd_tensorList Γ P _ _).2, (fwd_tensorList Γ P _ _).1]
  exact comp_eq_smul_of_eq (left_tensorList Γ P _ _).1 (left_tensorList Γ P _ _).1
    (left_tensorList Γ P _ _).2 (left_tensorList Γ P _ _).2 h

end StandardForms.SkeinBaseChange

end
