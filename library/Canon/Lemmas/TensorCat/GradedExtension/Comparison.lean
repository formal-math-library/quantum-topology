/-
Composites of bimodule categories mapped into an extension by its tensor product.
-/
import Canon.TensorCat.GradedExtension
import Canon.TensorCat.Picard.BimodClass

/-!
# Composites mapped to the tensor product of an extension

A comparison between a composite `M ⊠ N → Q` and bimodule functors from `M`, `N`, `Q` into an
extension is an isomorphism of `m ⊠ n` with the tensor product of the images, compatible with the
balancing and the actions. Four comparisons with a fully faithful functor on the final category
give an associativity isomorphism, the preimage of the associator, so the pentagon holds exactly.

* `TensorCat.GradedExtension.Comparison`, `TensorCat.GradedExtension.Comparison.assocIso`.
* `TensorCat.GradedExtension.Comparison.assocIso_pentagon`: the pentagon.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w t

namespace GradedExtension

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]
  {E : GradedExtension C G} {M N Q : FinBimodCat k C C}

/-- A bimodule functor into an extension, as a functor to the category of the extension. -/
abbrev intoTotal (q : Q ⟶ E.toBimod) : Q.carrier ⥤ E.total.carrier := q.toFunctor

/-- The left lineator of a bimodule functor into an extension. -/
abbrev leftLineator (q : Q ⟶ E.toBimod) (c : C.carrier) (y : Q.carrier) :
    (intoTotal q).obj (c ⊙ₗ y) ⟶ (E.ι.obj c).obj ⊗ (intoTotal q).obj y :=
  δₗ q.toFunctor c y

/-- The right lineator of a bimodule functor into an extension. -/
abbrev rightLineator (q : Q ⟶ E.toBimod) (y : Q.carrier) (c : C.carrier) :
    (intoTotal q).obj (y ⊙ᵣ c) ⟶ (intoTotal q).obj y ⊗ (E.ι.obj c).obj :=
  δᵣ q.toFunctor y c

instance (q : Q ⟶ E.toBimod) (c : C.carrier) (y : Q.carrier) : IsIso (leftLineator q c y) :=
  inferInstanceAs (IsIso (δₗ q.toFunctor c y))

instance (q : Q ⟶ E.toBimod) (y : Q.carrier) (c : C.carrier) : IsIso (rightLineator q y c) :=
  inferInstanceAs (IsIso (δᵣ q.toFunctor y c))

theorem leftLineator_naturality (q : Q ⟶ E.toBimod) (c : C.carrier) {y y' : Q.carrier}
    (f : y ⟶ y') :
    (intoTotal q).map (c ⊴ₗ f) ≫ leftLineator q c y' =
      leftLineator q c y ≫ (E.ι.obj c).obj ◁ (intoTotal q).map f :=
  δₗ_naturality_right q.toFunctor c f

theorem rightLineator_naturality (q : Q ⟶ E.toBimod) {y y' : Q.carrier} (f : y ⟶ y')
    (c : C.carrier) :
    (intoTotal q).map (f ⊵ᵣ c) ≫ rightLineator q y' c =
      rightLineator q y c ≫ (intoTotal q).map f ▷ (E.ι.obj c).obj :=
  δᵣ_naturality_left q.toFunctor f c

/-- An isomorphism of the images of a composite with the tensor products of the images, natural
and compatible with the balancing and the two outer actions. -/
structure Comparison (c : FinBimodCat.Composite M N Q) (a : M ⟶ E.toBimod) (b : N ⟶ E.toBimod)
    (q : Q ⟶ E.toBimod) where
  /-- The isomorphisms. -/
  iso (u : M.carrier) (v : N.carrier) :
    (intoTotal q).obj ((c.functor.functor.obj u).obj v) ≅
      (intoTotal a).obj u ⊗ (intoTotal b).obj v
  /-- They are natural in the first variable. -/
  naturality_left {u u' : M.carrier} (f : u ⟶ u') (v : N.carrier) :
    (intoTotal q).map ((c.functor.functor.map f).app v) ≫ (iso u' v).hom =
      (iso u v).hom ≫ (intoTotal a).map f ▷ (intoTotal b).obj v
  /-- They are natural in the second variable. -/
  naturality_right (u : M.carrier) {v v' : N.carrier} (f : v ⟶ v') :
    (intoTotal q).map ((c.functor.functor.obj u).map f) ≫ (iso u v').hom =
      (iso u v).hom ≫ (intoTotal a).obj u ◁ (intoTotal b).map f
  /-- They carry the balancing to the associator. -/
  balancing (u : M.carrier) (β : C.carrier) (v : N.carrier) :
    (intoTotal q).map (c.functor.balancing u β v).hom ≫ (iso u (β ⊙ₗ v)).hom ≫
        (intoTotal a).obj u ◁ leftLineator b β v =
      (iso (u ⊙ᵣ β) v).hom ≫ rightLineator a u β ▷ (intoTotal b).obj v ≫
        (α_ ((intoTotal a).obj u) (E.ι.obj β).obj ((intoTotal b).obj v)).hom
  /-- They commute with the left actions. -/
  left (d : C.carrier) (u : M.carrier) (v : N.carrier) :
    (intoTotal q).map (δₗ (c.functor.functor.flip.obj v) d u) ≫
        leftLineator q d ((c.functor.functor.obj u).obj v) ≫ (E.ι.obj d).obj ◁ (iso u v).hom =
      (iso (d ⊙ₗ u) v).hom ≫ leftLineator a d u ▷ (intoTotal b).obj v ≫
        (α_ (E.ι.obj d).obj ((intoTotal a).obj u) ((intoTotal b).obj v)).hom
  /-- They commute with the right actions. -/
  right (u : M.carrier) (v : N.carrier) (d : C.carrier) :
    (intoTotal q).map (δᵣ (c.functor.functor.obj u) v d) ≫
        rightLineator q ((c.functor.functor.obj u).obj v) d ≫ (iso u v).hom ▷ (E.ι.obj d).obj =
      (iso u (v ⊙ᵣ d)).hom ≫ (intoTotal a).obj u ◁ rightLineator b v d ≫
        (α_ ((intoTotal a).obj u) ((intoTotal b).obj v) (E.ι.obj d).obj).inv

namespace Comparison

/-- Comparisons with equal isomorphisms are equal. -/
theorem ext' {M N Q : FinBimodCat k C C} {c : FinBimodCat.Composite M N Q} {a : M ⟶ E.toBimod}
    {b : N ⟶ E.toBimod} {q : Q ⟶ E.toBimod} {κ κ' : Comparison c a b q}
    (h : ∀ u v, (κ.iso u v).hom = (κ'.iso u v).hom) : κ = κ' := by
  obtain ⟨i, _, _, _, _, _⟩ := κ
  obtain ⟨i', _, _, _, _, _⟩ := κ'
  obtain rfl : i = i' := funext fun u => funext fun v => Iso.ext (h u v)
  rfl

variable {M₁ M₂ M₃ M₁₂ M₂₃ X : FinBimodCat k C C}
  {cP : FinBimodCat.Composite M₁ M₂ M₁₂} {cX : FinBimodCat.Composite M₁₂ M₃ X}
  {cQ : FinBimodCat.Composite M₂ M₃ M₂₃} {cY : FinBimodCat.Composite M₁ M₂₃ X}
  {a₁ : M₁ ⟶ E.toBimod} {a₂ : M₂ ⟶ E.toBimod} {a₃ : M₃ ⟶ E.toBimod}
  {aP : M₁₂ ⟶ E.toBimod} {aQ : M₂₃ ⟶ E.toBimod} {q : X ⟶ E.toBimod}
  (kP : Comparison cP a₁ a₂ aP) (kX : Comparison cX aP a₃ q)
  (kQ : Comparison cQ a₂ a₃ aQ) (kY : Comparison cY a₁ aQ q)
  [(intoTotal q).Full] [(intoTotal q).Faithful]

/-- The preimage of the associator of the extension. -/
def assocMap (u : M₁.carrier) (v : M₂.carrier) (x : M₃.carrier) :
    (cX.functor.functor.obj ((cP.functor.functor.obj u).obj v)).obj x ≅
      (cY.functor.functor.obj u).obj ((cQ.functor.functor.obj v).obj x) :=
  (intoTotal q).preimageIso (kX.iso _ x ≪≫ whiskerRightIso (kP.iso u v) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (kQ.iso v x).symm ≪≫ (kY.iso u _).symm)

@[reassoc]
theorem map_assocMap (u : M₁.carrier) (v : M₂.carrier) (x : M₃.carrier) :
    (intoTotal q).map (assocMap kP kX kQ kY u v x).hom ≫ (kY.iso u _).hom ≫
        (intoTotal a₁).obj u ◁ (kQ.iso v x).hom =
      (kX.iso _ x).hom ≫ (kP.iso u v).hom ▷ (intoTotal a₃).obj x ≫ (α_ _ _ _).hom := by
  simp [assocMap]

theorem assocMap_naturality {u u' : M₁.carrier} {v v' : M₂.carrier} {x x' : M₃.carrier}
    (f : u ⟶ u') (g : v ⟶ v') (h : x ⟶ x') :
    (cX.functor.functor.map ((cP.functor.functor.map f).app v ≫
          (cP.functor.functor.obj u').map g)).app x ≫
        (cX.functor.functor.obj ((cP.functor.functor.obj u').obj v')).map h ≫
          (assocMap kP kX kQ kY u' v' x').hom =
      (assocMap kP kX kQ kY u v x).hom ≫
        (cY.functor.functor.map f).app ((cQ.functor.functor.obj v).obj x) ≫
          (cY.functor.functor.obj u').map
            ((cQ.functor.functor.map g).app x ≫ (cQ.functor.functor.obj v').map h) := by
  apply (intoTotal q).map_injective
  rw [← cancel_mono ((kY.iso u' _).hom ≫ (intoTotal a₁).obj u' ◁ (kQ.iso v' x').hom)]
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc, map_assocMap]
  simp only [reassoc_of% kX.naturality_right, reassoc_of% kX.naturality_left,
    reassoc_of% kY.naturality_right, reassoc_of% kY.naturality_left]
  simp only [whisker_exchange_assoc]
  simp only [← comp_whiskerRight_assoc]
  rw [kP.naturality_right, reassoc_of% kP.naturality_left, ← whiskerLeft_comp, ← whiskerLeft_comp,
    kQ.naturality_right, reassoc_of% kQ.naturality_left, whiskerLeft_comp,
    ← whisker_exchange_assoc ((intoTotal a₁).map f) (kQ.iso v x).hom, map_assocMap_assoc]
  simp

theorem assocMap_balancing_left (u : M₁.carrier) (β : C.carrier) (v : M₂.carrier)
    (x : M₃.carrier) :
    (cX.functor.functor.map (cP.functor.balancing u β v).hom).app x ≫
        (assocMap kP kX kQ kY u (β ⊙ₗ v) x).hom ≫
          (cY.functor.functor.obj u).map (δₗ (cQ.functor.functor.flip.obj x) β v) =
      (assocMap kP kX kQ kY (u ⊙ᵣ β) v x).hom ≫
        (cY.functor.balancing u β ((cQ.functor.functor.obj v).obj x)).hom := by
  apply (intoTotal q).map_injective
  rw [← cancel_mono ((kY.iso u _).hom ≫
    (intoTotal a₁).obj u ◁ leftLineator aQ β ((cQ.functor.functor.obj v).obj x) ≫
      (intoTotal a₁).obj u ◁ ((E.ι.obj β).obj ◁ (kQ.iso v x).hom))]
  simp only [Functor.map_comp, Category.assoc]
  erw [reassoc_of% kY.naturality_right]
  rw [← whiskerLeft_comp, ← whiskerLeft_comp]
  erw [kQ.left]
  simp only [whiskerLeft_comp]
  rw [reassoc_of% kY.balancing]
  erw [← associator_naturality_right, ← whisker_exchange_assoc]
  rw [map_assocMap_assoc, map_assocMap_assoc, reassoc_of% kX.naturality_left,
    ← comp_whiskerRight_assoc]
  congr 1
  have h := congrArg (· ▷ (intoTotal a₃).obj x) (kP.balancing u β v)
  calc _ = ((intoTotal aP).map (cP.functor.balancing u β v).hom ≫ (kP.iso u (β ⊙ₗ v)).hom ≫
        (intoTotal a₁).obj u ◁ leftLineator a₂ β v) ▷ (intoTotal a₃).obj x ⊗≫ 𝟙 _ := by monoidal
    _ = ((kP.iso (u ⊙ᵣ β) v).hom ≫ rightLineator a₁ u β ▷ (intoTotal a₂).obj v ≫
        (α_ _ _ _).hom) ▷ (intoTotal a₃).obj x ⊗≫ 𝟙 _ := by rw [kP.balancing u β v]
    _ = _ := by monoidal

theorem assocMap_balancing_right (u : M₁.carrier) (v : M₂.carrier) (γ : C.carrier)
    (x : M₃.carrier) :
    (cX.functor.functor.map (δᵣ (cP.functor.functor.obj u) v γ)).app x ≫
        (cX.functor.balancing ((cP.functor.functor.obj u).obj v) γ x).hom ≫
          (assocMap kP kX kQ kY u v (γ ⊙ₗ x)).hom =
      (assocMap kP kX kQ kY u (v ⊙ᵣ γ) x).hom ≫
        (cY.functor.functor.obj u).map (cQ.functor.balancing v γ x).hom := by
  apply (intoTotal q).map_injective
  rw [← cancel_mono ((kY.iso u _).hom ≫ (intoTotal a₁).obj u ◁ (kQ.iso v (γ ⊙ₗ x)).hom ≫
    (intoTotal a₁).obj u ◁ ((intoTotal a₂).obj v ◁ leftLineator a₃ γ x))]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% kY.naturality_right, ← whiskerLeft_comp, ← whiskerLeft_comp, kQ.balancing]
  simp only [whiskerLeft_comp]
  rw [map_assocMap_assoc, map_assocMap_assoc, ← associator_naturality_right,
    ← whisker_exchange_assoc, reassoc_of% kX.balancing, reassoc_of% kX.naturality_left]
  congr 1
  calc _ = ((intoTotal aP).map (δᵣ (cP.functor.functor.obj u) v γ) ≫
        rightLineator aP ((cP.functor.functor.obj u).obj v) γ ≫
          (kP.iso u v).hom ▷ (E.ι.obj γ).obj) ▷ (intoTotal a₃).obj x ⊗≫ 𝟙 _ := by monoidal
    _ = ((kP.iso u (v ⊙ᵣ γ)).hom ≫ (intoTotal a₁).obj u ◁ rightLineator a₂ v γ ≫
        (α_ _ _ _).inv) ▷ (intoTotal a₃).obj x ⊗≫ 𝟙 _ := by rw [kP.right u v γ]
    _ = _ := by monoidal

theorem assocMap_left (d : C.carrier) (u : M₁.carrier) (v : M₂.carrier) (x : M₃.carrier) :
    (cX.functor.functor.map (δₗ (cP.functor.functor.flip.obj v) d u)).app x ≫
        δₗ (cX.functor.functor.flip.obj x) d ((cP.functor.functor.obj u).obj v) ≫
          d ⊴ₗ (assocMap kP kX kQ kY u v x).hom =
      (assocMap kP kX kQ kY (d ⊙ₗ u) v x).hom ≫
        δₗ (cY.functor.functor.flip.obj ((cQ.functor.functor.obj v).obj x)) d u := by
  apply (intoTotal q).map_injective
  rw [← cancel_mono (leftLineator q d _ ≫
    (E.ι.obj d).obj ◁ (kY.iso u ((cQ.functor.functor.obj v).obj x)).hom ≫
      (E.ι.obj d).obj ◁ ((intoTotal a₁).obj u ◁ (kQ.iso v x).hom))]
  simp only [Functor.map_comp, Category.assoc]
  erw [reassoc_of% leftLineator_naturality, reassoc_of% kY.left]
  erw [← associator_naturality_right, ← whisker_exchange_assoc]
  rw [map_assocMap_assoc, ← whiskerLeft_comp, ← whiskerLeft_comp, map_assocMap]
  simp only [whiskerLeft_comp]
  erw [reassoc_of% kX.left, reassoc_of% kX.naturality_left]
  congr 1
  calc _ = ((intoTotal aP).map (δₗ (cP.functor.functor.flip.obj v) d u) ≫
        leftLineator aP d ((cP.functor.functor.obj u).obj v) ≫
          (E.ι.obj d).obj ◁ (kP.iso u v).hom) ▷ (intoTotal a₃).obj x ⊗≫ 𝟙 _ := by monoidal
    _ = ((kP.iso (d ⊙ₗ u) v).hom ≫ leftLineator a₁ d u ▷ (intoTotal a₂).obj v ≫
        (α_ _ _ _).hom) ▷ (intoTotal a₃).obj x ⊗≫ 𝟙 _ := by rw [kP.left d u v]
    _ = _ := by monoidal

theorem assocMap_right (u : M₁.carrier) (v : M₂.carrier) (x : M₃.carrier) (d : C.carrier) :
    δᵣ (cX.functor.functor.obj ((cP.functor.functor.obj u).obj v)) x d ≫
        ((assocMap kP kX kQ kY u v x).hom ⊵ᵣ d) =
      (assocMap kP kX kQ kY u v (x ⊙ᵣ d)).hom ≫
        (cY.functor.functor.obj u).map (δᵣ (cQ.functor.functor.obj v) x d) ≫
          δᵣ (cY.functor.functor.obj u) ((cQ.functor.functor.obj v).obj x) d := by
  apply (intoTotal q).map_injective
  rw [← cancel_mono (rightLineator q _ d ≫
    (kY.iso u ((cQ.functor.functor.obj v).obj x)).hom ▷ (E.ι.obj d).obj ≫
      ((intoTotal a₁).obj u ◁ (kQ.iso v x).hom) ▷ (E.ι.obj d).obj)]
  simp only [Functor.map_comp, Category.assoc]
  erw [reassoc_of% rightLineator_naturality, reassoc_of% kY.right]
  rw [← comp_whiskerRight, ← comp_whiskerRight, map_assocMap]
  simp only [comp_whiskerRight]
  erw [reassoc_of% kX.right, reassoc_of% kY.naturality_right]
  calc _ = (kX.iso ((cP.functor.functor.obj u).obj v) (x ⊙ᵣ d)).hom ≫
        ((intoTotal aP).obj ((cP.functor.functor.obj u).obj v) ◁ rightLineator a₃ x d ≫
          (kP.iso u v).hom ▷ ((intoTotal a₃).obj x ⊗ (E.ι.obj d).obj)) ⊗≫ 𝟙 _ := by monoidal
    _ = ((kX.iso ((cP.functor.functor.obj u).obj v) (x ⊙ᵣ d)).hom ≫
        (kP.iso u v).hom ▷ (intoTotal a₃).obj (x ⊙ᵣ d) ≫ (α_ _ _ _).hom) ≫
          (intoTotal a₁).obj u ◁ ((intoTotal a₂).obj v ◁ rightLineator a₃ x d) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = (intoTotal q).map (assocMap kP kX kQ kY u v (x ⊙ᵣ d)).hom ≫ (kY.iso u _).hom ≫
        (intoTotal a₁).obj u ◁ ((kQ.iso v (x ⊙ᵣ d)).hom ≫
          (intoTotal a₂).obj v ◁ rightLineator a₃ x d ≫ (α_ _ _ _).inv) ⊗≫ 𝟙 _ := by
      rw [← map_assocMap kP kX kQ kY u v (x ⊙ᵣ d)]; monoidal
    _ = _ := by rw [← kQ.right v x d]; monoidal

/-- The associativity isomorphism given by four comparisons. -/
def assocIso : BimodClass.AssocIso cP cX cQ cY where
  iso := assocMap kP kX kQ kY
  iso_naturality := assocMap_naturality kP kX kQ kY
  iso_balancing_left := assocMap_balancing_left kP kX kQ kY
  iso_balancing_right := assocMap_balancing_right kP kX kQ kY
  iso_left := assocMap_left kP kX kQ kY
  iso_right := assocMap_right kP kX kQ kY

end Comparison

namespace Comparison

variable {M₁ M₂ M₃ M₄ M₁₂ M₂₃ M₃₄ L R Z : FinBimodCat k C C}
  {c₁ : FinBimodCat.Composite M₁ M₂ M₁₂} {c₂ : FinBimodCat.Composite M₂ M₃ M₂₃}
  {c₃ : FinBimodCat.Composite M₃ M₄ M₃₄} {c₄ : FinBimodCat.Composite M₁₂ M₃ L}
  {c₅ : FinBimodCat.Composite M₁ M₂₃ L} {c₆ : FinBimodCat.Composite M₂₃ M₄ R}
  {c₇ : FinBimodCat.Composite M₂ M₃₄ R} {c₈ : FinBimodCat.Composite L M₄ Z}
  {c₉ : FinBimodCat.Composite M₁₂ M₃₄ Z} {c₁₀ : FinBimodCat.Composite M₁ R Z}
  {a₁ : M₁ ⟶ E.toBimod} {a₂ : M₂ ⟶ E.toBimod} {a₃ : M₃ ⟶ E.toBimod} {a₄ : M₄ ⟶ E.toBimod}
  {a₁₂ : M₁₂ ⟶ E.toBimod} {a₂₃ : M₂₃ ⟶ E.toBimod} {a₃₄ : M₃₄ ⟶ E.toBimod}
  {aL : L ⟶ E.toBimod} {aR : R ⟶ E.toBimod} {q : Z ⟶ E.toBimod}
  (k₁ : Comparison c₁ a₁ a₂ a₁₂) (k₂ : Comparison c₂ a₂ a₃ a₂₃) (k₃ : Comparison c₃ a₃ a₄ a₃₄)
  (k₄ : Comparison c₄ a₁₂ a₃ aL) (k₅ : Comparison c₅ a₁ a₂₃ aL) (k₆ : Comparison c₆ a₂₃ a₄ aR)
  (k₇ : Comparison c₇ a₂ a₃₄ aR) (k₈ : Comparison c₈ aL a₄ q) (k₉ : Comparison c₉ a₁₂ a₃₄ q)
  (k₁₀ : Comparison c₁₀ a₁ aR q)
  [(intoTotal aL).Full] [(intoTotal aL).Faithful] [(intoTotal aR).Full] [(intoTotal aR).Faithful]
  [(intoTotal q).Full] [(intoTotal q).Faithful]

/-- The associativity isomorphisms given by comparisons satisfy the pentagon. -/
theorem assocIso_pentagon (u : M₁.carrier) (v : M₂.carrier) (r : M₃.carrier) (s : M₄.carrier) :
    (assocMap k₄ k₈ k₃ k₉ ((c₁.functor.functor.obj u).obj v) r s).hom ≫
        (assocMap k₁ k₉ k₇ k₁₀ u v ((c₃.functor.functor.obj r).obj s)).hom =
      (c₈.functor.functor.map (assocMap k₁ k₄ k₂ k₅ u v r).hom).app s ≫
        (assocMap k₅ k₈ k₆ k₁₀ u ((c₂.functor.functor.obj v).obj r) s).hom ≫
          (c₁₀.functor.functor.obj u).map (assocMap k₂ k₆ k₃ k₇ v r s).hom := by
  apply (intoTotal q).map_injective
  rw [← cancel_mono ((k₁₀.iso u _).hom ≫
    (intoTotal a₁).obj u ◁ (k₇.iso v ((c₃.functor.functor.obj r).obj s)).hom ≫
      (intoTotal a₁).obj u ◁ ((intoTotal a₂).obj v ◁ (k₃.iso r s).hom))]
  simp only [Functor.map_comp, Category.assoc]
  rw [map_assocMap_assoc k₁ k₉ k₇ k₁₀, ← associator_naturality_right,
    ← whisker_exchange_assoc, map_assocMap_assoc k₄ k₈ k₃ k₉,
    reassoc_of% k₁₀.naturality_right, ← whiskerLeft_comp, ← whiskerLeft_comp, map_assocMap,
    whiskerLeft_comp, map_assocMap_assoc k₅ k₈ k₆ k₁₀, reassoc_of% k₈.naturality_left]
  congr 1
  calc _ = ((k₄.iso ((c₁.functor.functor.obj u).obj v) r).hom ≫
        (k₁.iso u v).hom ▷ (intoTotal a₃).obj r ≫ (α_ _ _ _).hom) ▷ (intoTotal a₄).obj s ⊗≫
          𝟙 _ := by monoidal
    _ = ((intoTotal aL).map (assocMap k₁ k₄ k₂ k₅ u v r).hom ≫ (k₅.iso u _).hom ≫
        (intoTotal a₁).obj u ◁ (k₂.iso v r).hom) ▷ (intoTotal a₄).obj s ⊗≫ 𝟙 _ := by
      rw [map_assocMap]
    _ = _ := by monoidal

end Comparison

end GradedExtension

end TensorCat

end
