import Canon.Bridge.Proofs.TensorCat.TC.Composite
import Canon.Lemmas.Links3.Proofs.TensorCat.PairAction
import Canon.Other.Proofs.Lemmas.Category.Action.Product
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.BalancedPair.Componentwise
import Canon.TensorCat.Bimodule

/-!
# Componentwise actions on balanced pairs

The proofs let a monoidal category `K` act on both halves of the balanced pairs `(m, n)` of a right
module category `M` and a left module category `N` over `C`. The comparisons that this needs make
`M` and `N` bimodule categories, in the official sense. For the objects of the two outer categories
`A` and `C` of a composite of bimodule categories, the one acting on the first half and the other on
the second, the action is the official bimodule structure of the composite.

## Main definitions

* `Published3.Links.ComponentwiseAction.dataEquiv`: the comparisons are two bimodule categories.
* `Published3.Links.ComponentwiseAction.actIso`: the product of `(a ⊙ₗ m, n ⊙ᵣ γ)` is
  `a ⊙ₗ ((m ⊠ n) ⊙ᵣ γ)`.

## Main result

* `Published3.Links.ComponentwiseAction.productMap_action`: these isomorphisms are natural for all
  morphisms of balanced pairs.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat Canon.BalancedPair
open scoped MonoidalLeftAction MonoidalRightAction

noncomputable section

namespace Published3.Links.ComponentwiseAction

attribute [local instance] MonoidalRightAction.monoidalOppositeRightAction

section Data

variable {K C M N : Type u} [Category.{v} K] [MonoidalCategory K] [Category.{v} C]
  [MonoidalCategory C] [Category.{v} M] [MonoidalLeftAction K M] [MonoidalRightAction C M]
  [Category.{v} N] [MonoidalLeftAction K N] [MonoidalLeftAction C N]

/-- The comparisons on first halves, as a bimodule category. -/
abbrev fstBimodule (s : ComponentwiseData K C M N) : BimoduleCategory K C M where
  middleAssocIso p m c := (s.fstIso p m c).symm
  middleAssocIso_hom_naturality {p p' m m' c c'} f g h := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp,
      MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def,
      MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def]
    simp only [MonoidalRightAction.comp_actionHomLeft, MonoidalLeftAction.actionHomRight_comp,
      Category.assoc, s.fstIso_naturality_right, reassoc_of% (s.fstIso_naturality_middle p' g c),
      reassoc_of% (s.fstIso_naturality_left f m c)]
  pentagon_left p p' m c := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp,
      reassoc_of% (s.fstIso_tensor_left p p' m c)]
    simp
  pentagon_right p m c c' := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.symm_hom, Iso.inv_comp_eq,
      reassoc_of% (s.fstIso_tensor_right p m c c')]
    simp
  triangle_left m c := by
    rw [Iso.symm_hom, Iso.inv_comp_eq, s.fstIso_unit_left]
  triangle_right p m := by
    rw [Iso.symm_hom, Iso.inv_comp_eq, s.fstIso_unit_right]

/-- The comparisons on second halves, as a bimodule category on which `C` acts from the right
through its opposite. -/
abbrev sndBimodule (s : ComponentwiseData K C M N) : BimoduleCategory K Cᴹᵒᵖ N where
  middleAssocIso p n c := s.sndIso c.unmop p n
  middleAssocIso_hom_naturality {p p' n n' c c'} f g h := by
    change (h.unmop ⊙ₗₘ (f ⊙ₗₘ g)) ≫ (s.sndIso c'.unmop p' n').hom =
      (s.sndIso c.unmop p n).hom ≫ (f ⊙ₗₘ (h.unmop ⊙ₗₘ g))
    rw [MonoidalLeftAction.actionHom_def, MonoidalLeftAction.actionHom_def,
      MonoidalLeftAction.actionHom_def, MonoidalLeftAction.actionHom_def]
    simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc, s.sndIso_naturality_right,
      reassoc_of% (s.sndIso_naturality_middle c'.unmop f n),
      reassoc_of% (s.sndIso_naturality_left h.unmop p n),
      MonoidalLeftAction.action_exchange_assoc]
  pentagon_left p p' n c := (s.sndIso_tensor_left c.unmop p p' n).symm
  pentagon_right p n c c' := s.sndIso_tensor_right c'.unmop c.unmop p n
  triangle_left n c := s.sndIso_unit_left c.unmop n
  triangle_right p n := s.sndIso_unit_right p n

variable (K C M N) in
/-- **The data of a componentwise action** on balanced pairs are two bimodule categories. -/
def dataEquiv : ComponentwiseData K C M N ≃ BimoduleCategory K C M × BimoduleCategory K Cᴹᵒᵖ N where
  toFun s := (fstBimodule s, sndBimodule s)
  invFun b :=
    { fstIso p m c := (b.1.middleAssocIso p m c).symm
      sndIso c p n := b.2.middleAssocIso p n (.mop c)
      fstIso_naturality_left {p p'} φ m c := by
        have h := b.1.middleAssocIso_hom_naturality φ (𝟙 m) (𝟙 c)
        rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
        simpa using h.symm
      fstIso_naturality_middle p {m m'} g c := by
        have h := b.1.middleAssocIso_hom_naturality (𝟙 p) g (𝟙 c)
        rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
        simpa using h.symm
      fstIso_naturality_right p m {c c'} ψ := by
        have h := b.1.middleAssocIso_hom_naturality (𝟙 p) (𝟙 m) ψ
        rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
        simpa using h.symm
      sndIso_naturality_left {c c'} ψ p n := by
        have h := b.2.middleAssocIso_hom_naturality (𝟙 p) (𝟙 n) ψ.mop
        change (ψ ⊙ₗₘ (𝟙 p ⊙ₗₘ 𝟙 n)) ≫ _ = _ ≫ (𝟙 p ⊙ₗₘ (ψ ⊙ₗₘ 𝟙 n)) at h
        simpa using h
      sndIso_naturality_middle c {p p'} φ n := by
        have h := b.2.middleAssocIso_hom_naturality φ (𝟙 n) (𝟙 (.mop c))
        change (𝟙 c ⊙ₗₘ (φ ⊙ₗₘ 𝟙 n)) ≫ _ = _ ≫ (φ ⊙ₗₘ (𝟙 c ⊙ₗₘ 𝟙 n)) at h
        simpa using h
      sndIso_naturality_right c p {n n'} g := by
        have h := b.2.middleAssocIso_hom_naturality (𝟙 p) g (𝟙 (.mop c))
        change (𝟙 c ⊙ₗₘ (𝟙 p ⊙ₗₘ g)) ≫ _ = _ ≫ (𝟙 p ⊙ₗₘ (𝟙 c ⊙ₗₘ g)) at h
        simpa using h
      fstIso_tensor_left p q m c := by
        have h := b.1.pentagon_left p q m c
        rw [Iso.symm_hom, Iso.symm_hom, Iso.symm_hom, Iso.inv_comp_eq, ← reassoc_of% h]
        simp
      fstIso_unit_left m c := by
        rw [Iso.symm_hom, Iso.inv_comp_eq]
        exact (b.1.triangle_left m c).symm
      fstIso_tensor_right p m c c' := by
        have h := b.1.pentagon_right p m c c'
        rw [Iso.symm_hom, Iso.symm_hom, Iso.symm_hom, Iso.inv_comp_eq, reassoc_of% h]
        simp
      fstIso_unit_right p m := by
        rw [Iso.symm_hom, Iso.inv_comp_eq]
        exact (b.1.triangle_right p m).symm
      sndIso_tensor_left c p q n := (b.2.pentagon_left p q n (.mop c)).symm
      sndIso_unit_left c n := b.2.triangle_left n (.mop c)
      sndIso_tensor_right c c' p n := b.2.pentagon_right p n (.mop c') (.mop c)
      sndIso_unit_right p n := b.2.triangle_right p n }
  left_inv _ := rfl
  right_inv _ := rfl

end Data

section Opposite

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

variable (C D M : Type u) [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D] [Category.{v} M] [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [BimoduleCategory C D M]

/-- A bimodule category with its two sides exchanged. -/
abbrev oppositeBimodule : BimoduleCategory Dᴹᵒᵖ Cᴹᵒᵖ M where
  middleAssocIso d m c := (BimoduleCategory.middleAssocIso c.unmop m d.unmop).symm
  middleAssocIso_hom_naturality f g h := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (BimoduleCategory.middleAssocIso_hom_naturality h.unmop g f.unmop).symm
  pentagon_left d d' m c := by
    change c.unmop ⊴ₗ (αᵣ m d'.unmop d.unmop).hom ≫
      (BimoduleCategory.middleAssocIso c.unmop (m ⊙ᵣ d'.unmop) d.unmop).inv ≫
        (BimoduleCategory.middleAssocIso c.unmop m d'.unmop).inv ⊵ᵣ d.unmop =
      (BimoduleCategory.middleAssocIso c.unmop m (d'.unmop ⊗ d.unmop)).inv ≫
        (αᵣ (c.unmop ⊙ₗ m) d'.unmop d.unmop).hom
    rw [Iso.eq_inv_comp,
      reassoc_of% (BimoduleCategory.pentagon_right c.unmop m d'.unmop d.unmop)]
    simp
  pentagon_right d m c c' := by
    change (BimoduleCategory.middleAssocIso (c'.unmop ⊗ c.unmop) m d.unmop).inv ≫
        (αₗ c'.unmop c.unmop m).hom ⊵ᵣ d.unmop =
      (αₗ c'.unmop c.unmop (m ⊙ᵣ d.unmop)).hom ≫
        c'.unmop ⊴ₗ (BimoduleCategory.middleAssocIso c.unmop m d.unmop).inv ≫
          (BimoduleCategory.middleAssocIso c'.unmop (c.unmop ⊙ₗ m) d.unmop).inv
    rw [Iso.inv_comp_eq,
      ← reassoc_of% (BimoduleCategory.pentagon_left c'.unmop c.unmop m d.unmop)]
    simp
  triangle_left m c := by
    rw [Iso.symm_hom, Iso.inv_comp_eq]
    exact (BimoduleCategory.triangle_right c.unmop m).symm
  triangle_right d m := by
    rw [Iso.symm_hom, Iso.inv_comp_eq]
    exact (BimoduleCategory.triangle_left m d.unmop).symm

end Opposite

section Action

open PairAction Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

attribute [local instance] Canon.fstLeftAction Canon.sndLeftAction
  MonoidalLeftAction.monoidalOppositeLeftAction

variable {k : Type w} [Field k] {A B C : FinTensorCat.{w, v, u} k} (M : FinBimodCat k A B)
  (N : FinBimodCat k B C)

/-- Pairs of objects of the outer categories act componentwise on balanced pairs, the first object
on the first half and the second on the second half. -/
def outerData : ComponentwiseData (A.carrier × C.carrierᴹᵒᵖ) B.carrier M.carrier N.carrier :=
  let N₁ := oppositeBimodule B.carrier C.carrier N.carrier
  (dataEquiv (A.carrier × C.carrierᴹᵒᵖ) B.carrier M.carrier N.carrier).symm
    ({  middleAssocIso p m b := BimoduleCategory.middleAssocIso p.1 m b
        middleAssocIso_hom_naturality f g h :=
          BimoduleCategory.middleAssocIso_hom_naturality f.1 g h
        pentagon_left p p' m b := BimoduleCategory.pentagon_left p.1 p'.1 m b
        pentagon_right p m b b' := BimoduleCategory.pentagon_right p.1 m b b'
        triangle_left m b := BimoduleCategory.triangle_left m b
        triangle_right p m := BimoduleCategory.triangle_right p.1 m },
      { middleAssocIso p n b := N₁.middleAssocIso p.2 n b
        middleAssocIso_hom_naturality f g h := N₁.middleAssocIso_hom_naturality f.2 g h
        pentagon_left p p' n b := N₁.pentagon_left p.2 p'.2 n b
        pentagon_right p n b b' := N₁.pentagon_right p.2 n b b'
        triangle_left n b := N₁.triangle_left n b
        triangle_right p n := N₁.triangle_right p.2 n })

variable {M N} {P : FinBimodCat k A C} (c : FinBimodCat.Composite M N P) (a : A.carrier)
  (γ : C.carrier) {x y : Canon.BalancedPair k B.carrier M.carrier N.carrier}

/-- The isomorphisms `m ⊠ (n ⊙ᵣ γ) ≅ (m ⊠ n) ⊙ᵣ γ` are natural for the morphisms of balanced
pairs, on which `γ` acts through the second half. -/
theorem productMap_actSndMap (p : x ⟶ y) :
    productMap c (x := actSnd x γ) (y := actSnd y γ) (actSndMap γ p) ≫
        δᵣ (c.functor.functor.obj y.fst) y.snd γ =
      δᵣ (c.functor.functor.obj x.fst) x.snd γ ≫ productMap c p ⊵ᵣ γ := by
  obtain ⟨_, _, _⟩ := Canon.BimoduleCategory.right_actionRight (k := k) (C := A.carrier)
    (M := P.carrier) γ
  refine LinearMap.congr_fun
    (f := Linear.rightComp k _ (δᵣ (c.functor.functor.obj y.fst) y.snd γ) ∘ₗ
      productMap c (x := actSnd x γ) (y := actSnd y γ) ∘ₗ actSndMap γ)
    (g := Linear.leftComp k _ (δᵣ (c.functor.functor.obj x.fst) x.snd γ) ∘ₗ
      Functor.mapLinearMap k (MonoidalRightAction.actionRight P.carrier γ) ∘ₗ productMap c)
    (linearMap_ext fun b f g => ?_) p
  change productMap c (x := actSnd x γ) (y := actSnd y γ) (actSndMap γ (homMk b f g)) ≫
    δᵣ (c.functor.functor.obj y.fst) y.snd γ =
      δᵣ (c.functor.functor.obj x.fst) x.snd γ ≫ productMap c (homMk b f g) ⊵ᵣ γ
  have h₁ := c.isBimoduleBalanced.2.1 f x.snd γ
  have h₂ := c.isBimoduleBalanced.2.2.2.2 y.fst b x.snd γ
  have h₃ := δᵣ_naturality_left (c.functor.functor.obj y.fst) g γ
  rw [actSndMap_homMk, productMap_homMk, productMap_homMk]
  simp only [MonoidalRightAction.comp_actionHomLeft, Functor.map_comp, Category.assoc]
  refine (congrArg _ (congrArg _ (congrArg _ h₃))).trans ?_
  refine (congrArg _ ((reassoc_of% h₂) _)).trans ?_
  exact (reassoc_of% h₁) _

local instance (p : A.carrier × C.carrierᴹᵒᵖ) :
    (MonoidalLeftAction.actionLeft M.carrier p).Additive := by
  obtain ⟨h, _, _⟩ := Canon.BimoduleCategory.left_actionLeft (k := k) (D := B.carrier)
    (M := M.carrier) p.1
  exact h

local instance (p : A.carrier × C.carrierᴹᵒᵖ) :
    (MonoidalLeftAction.actionLeft M.carrier p).Linear k := by
  obtain ⟨_, h, _⟩ := Canon.BimoduleCategory.left_actionLeft (k := k) (D := B.carrier)
    (M := M.carrier) p.1
  exact h

local instance (p : A.carrier × C.carrierᴹᵒᵖ) :
    (MonoidalLeftAction.actionLeft N.carrier p).Additive := by
  obtain ⟨h, _, _⟩ := Canon.BimoduleCategory.right_actionRight (k := k) (C := B.carrier)
    (M := N.carrier) p.2.unmop
  exact h

local instance (p : A.carrier × C.carrierᴹᵒᵖ) :
    (MonoidalLeftAction.actionLeft N.carrier p).Linear k := by
  obtain ⟨_, h, _⟩ := Canon.BimoduleCategory.right_actionRight (k := k) (C := B.carrier)
    (M := N.carrier) p.2.unmop
  exact h

local instance (b : B.carrier) : (MonoidalRightAction.actionRight M.carrier b).Additive := by
  obtain ⟨h, _, _⟩ := Canon.BimoduleCategory.right_actionRight (k := k) (C := A.carrier)
    (M := M.carrier) b
  exact h

local instance (b : B.carrier) : (MonoidalRightAction.actionRight M.carrier b).Linear k := by
  obtain ⟨_, h, _⟩ := Canon.BimoduleCategory.right_actionRight (k := k) (C := A.carrier)
    (M := M.carrier) b
  exact h

local instance (b : B.carrier) : (MonoidalLeftAction.actionLeft N.carrier b).Additive := by
  obtain ⟨h, _, _⟩ := Canon.BimoduleCategory.left_actionLeft (k := k) (D := C.carrier)
    (M := N.carrier) b
  exact h

local instance (b : B.carrier) : (MonoidalLeftAction.actionLeft N.carrier b).Linear k := by
  obtain ⟨_, h, _⟩ := Canon.BimoduleCategory.left_actionLeft (k := k) (D := C.carrier)
    (M := N.carrier) b
  exact h

/-- Acting on the second half of a balanced pair is acting from the right on its product. -/
def actSndIso (x : Canon.BalancedPair k B.carrier M.carrier N.carrier) :
    product c (actSnd x γ) ≅ product c x ⊙ᵣ γ where
  hom := δᵣ (c.functor.functor.obj x.fst) x.snd γ
  inv := μᵣ (c.functor.functor.obj x.fst) x.snd γ
  hom_inv_id := Functor.RightLinear.δᵣ_comp_μᵣ _ _ _
  inv_hom_id := Functor.RightLinear.μᵣ_comp_δᵣ _ _ _

/-- Acting componentwise on a balanced pair is acting from both sides on its product. -/
def actIso (x : Canon.BalancedPair k B.carrier M.carrier N.carrier) :
    product c (ComponentwiseData.act (a, MonoidalOpposite.mop γ) x) ≅ a ⊙ₗ (product c x ⊙ᵣ γ) :=
  actFstIso c a (actSnd x γ) ≪≫
    (MonoidalLeftAction.actionLeft P.carrier a).mapIso (actSndIso c γ x)

/-- The componentwise action on morphisms is the action on the one half after that on the other. -/
theorem outerData_map (p : x ⟶ y) :
    (outerData M N).map (a, MonoidalOpposite.mop γ) p =
      actFstMap a (x := actSnd x γ) (y := actSnd y γ) (actSndMap γ p) := by
  refine LinearMap.congr_fun (f := (outerData M N).map (a, MonoidalOpposite.mop γ))
    (g := actFstMap a (x := actSnd x γ) (y := actSnd y γ) ∘ₗ actSndMap γ)
    (linearMap_ext fun b f g => ?_) p
  rw [ComponentwiseData.map_homMk, LinearMap.comp_apply, actSndMap_homMk, actFstMap_homMk]
  rfl

/-- **The componentwise action** on balanced pairs is, on the products in a composite, the bimodule
structure of the composite. -/
theorem productMap_action (p : x ⟶ y) :
    letI := (outerData M N).action k
    productMap c (x := ComponentwiseData.act (a, MonoidalOpposite.mop γ) x)
        (y := ComponentwiseData.act (a, MonoidalOpposite.mop γ) y)
        (MonoidalLeftAction.actionHomRight (a, MonoidalOpposite.mop γ) p) ≫ (actIso c a γ y).hom =
      (actIso c a γ x).hom ≫ a ⊴ₗ (productMap c p ⊵ᵣ γ) := by
  have h := productMap_actFstMap c a (x := actSnd x γ) (y := actSnd y γ) (actSndMap γ p)
  have h' := congrArg (a ⊴ₗ ·) (productMap_actSndMap c γ p)
  simp only [MonoidalLeftAction.actionHomRight_comp] at h'
  change productMap c (x := ComponentwiseData.act (a, MonoidalOpposite.mop γ) x)
    (y := ComponentwiseData.act (a, MonoidalOpposite.mop γ) y)
    ((outerData M N).map (a, MonoidalOpposite.mop γ) p) ≫ (actFstIso c a (actSnd y γ)).hom ≫
      a ⊴ₗ δᵣ (c.functor.functor.obj y.fst) y.snd γ = _
  rw [outerData_map]
  refine ((reassoc_of% h) _).trans ?_
  rw [h']
  exact (Category.assoc _ _ _).symm

end Action

end Published3.Links.ComponentwiseAction
