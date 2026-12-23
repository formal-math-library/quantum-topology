import Canon.Lemmas.WebsterWilliamson.Resolution.MayerVietoris
import Canon.Lemmas.WebsterWilliamson.Resolution.Unimodular
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
import Mathlib.CategoryTheory.Subfunctor.Image

/-!
# Unimodular families are acyclic

Let `T` be a functor from presheaves of sets to an abelian category, such as the functor of the free
sheaves of modules, and let `V` be an object of this category. The classes of `V` on a presheaf `Z`
are the extensions of `T Z` by `V`. Assume that the classes on the affine line over `Z` come from
`Z`, for enough presheaves `Z`, and that covers by two loci of invertible functions have
Mayer–Vietoris sequences. Then the classes on the product of `Z` and the presheaf of the unimodular
families of `M + 1` matrices come from `Z`, in the degrees below `M`.

The proof is by induction on `M`. Where the first matrix is invertible, the other members are
arbitrary. Where one minus the first summand is invertible, the first member is arbitrary.

## Main definitions

* `WebsterWilliamson.Resolution.IsAcyclicBelow T V 𝒵 M F`: the classes of `V` on the product of `F`
  and members of `𝒵` come from the members, in the degrees below `M`.

## Main results

* `WebsterWilliamson.Resolution.isAcyclicBelow_unimodular`
-/

universe w v u v' u'

open CategoryTheory Opposite Abelian FunctorToTypes

noncomputable section

namespace WebsterWilliamson.Resolution

variable {C : Type u} [Category.{v} C] {A : Type u'} [Category.{v'} A] [Abelian A] [HasExt.{w} A]
  (T : (C ⥤ Type v) ⥤ A) (V : A)

/-- Maps of functors to sets are equal, if they are equal on elements. -/
theorem hom_ext_apply {F G : C ⥤ Type v} {f g : F ⟶ G} (h : ∀ q x, f.app q x = g.app q x) :
    f = g :=
  NatTrans.ext (funext fun q ↦ ConcreteCategory.hom_ext _ _ (h q))

/-- A natural function, as a map of functors to sets. -/
@[simps]
def homMk {F G : C ⥤ Type v} (g : ∀ q, F.obj q → G.obj q)
    (h : ∀ {q r} (f : q ⟶ r) (x : F.obj q), g r (F.map f x) = G.map f (g q x)) : F ⟶ G where
  app q := ↾(g q)
  naturality _ _ f := ConcreteCategory.hom_ext _ _ (h f)

section Classes

variable {X Y Z : C ⥤ Type v} {m : ℕ}

variable {V} in
/-- The inverse image of a class. -/
def pullClass (f : X ⟶ Y) : Ext (T.obj Y) V m →+ Ext (T.obj X) V m :=
  (Ext.mk₀ (T.map f)).precomp V (zero_add m)

variable {T V}

theorem pullClass_pullClass (f : X ⟶ Y) (g : Y ⟶ Z) (x : Ext (T.obj Z) V m) :
    pullClass T f (pullClass T g x) = pullClass T (f ≫ g) x :=
  (Ext.mk₀_comp_mk₀_assoc _ _ _).trans
    (congrArg (fun f ↦ (Ext.mk₀ f).comp x (zero_add m)) (T.map_comp f g).symm)

theorem pullClass_id (x : Ext (T.obj X) V m) : pullClass T (𝟙 X) x = x :=
  (congrArg (fun f ↦ (Ext.mk₀ f).comp x (zero_add m)) (T.map_id X)).trans (Ext.mk₀_id_comp x)

variable (T V) in
/-- For the functors `Z` in a class, the classes of `V` on the product of `Z` and `F` in the degrees
below `M` come from `Z`. -/
def IsAcyclicBelow (𝒵 : ObjectProperty (C ⥤ Type v)) (M : ℕ∞) (F : C ⥤ Type v) : Prop :=
  ∀ (Z : C ⥤ Type v) (_ : 𝒵 Z) (m : ℕ) (_ : m < M) (x : Ext (T.obj (prod Z F)) V m),
    ∃ y, pullClass T prod.fst y = x

variable {𝒵 : ObjectProperty (C ⥤ Type v)}

/-- Two sections of the projection give the same inverse images. -/
theorem IsAcyclicBelow.pullClass_eq {F : C ⥤ Type v} (h : IsAcyclicBelow T V 𝒵 ⊤ F) (hZ : 𝒵 Z)
    (f g : Z ⟶ F) (γ : prod Z F ⟶ Y) (x : Ext (T.obj Y) V m) :
    pullClass T (prod.lift (𝟙 Z) f ≫ γ) x = pullClass T (prod.lift (𝟙 Z) g ≫ γ) x := by
  obtain ⟨y, hy⟩ := h Z hZ m (WithTop.coe_lt_top _) (pullClass T γ x)
  rw [← pullClass_pullClass, ← pullClass_pullClass, ← hy, pullClass_pullClass, pullClass_pullClass,
    prod.lift_fst, prod.lift_fst]

end Classes

section Contraction

variable {T V} {O : C ⥤ CommRingCat.{v}}

/-- The constant map to an element of all values of a functor. -/
abbrev constMap {F : C ⥤ Type v} (p : ∀ q, F.obj q) (hp : ∀ {q r} (f : q ⟶ r), F.map f (p q) = p r)
    (Z : C ⥤ Type v) : Z ⟶ F where
  app _ := ↾fun _ ↦ p _
  naturality _ _ f := by
    ext
    exact (hp f).symm

variable {𝒵 : ObjectProperty (C ⥤ Type v)}

/-- A functor with a contraction is acyclic, if the functor of the functions is. -/
theorem isAcyclicBelow_of_contraction (hO : IsAcyclicBelow T V 𝒵 ⊤ (O ⋙ forget _))
    {F : C ⥤ Type v} (hF : ∀ {Z}, 𝒵 Z → 𝒵 (prod Z F)) (H : prod F (O ⋙ forget _) ⟶ F)
    {p : ∀ q, F.obj q} (hp : ∀ {q r} (f : q ⟶ r), F.map f (p q) = p r)
    (h₀ : ∀ q x, H.app q (x, (0 : O.obj q)) = p q) (h₁ : ∀ q x, H.app q (x, (1 : O.obj q)) = x) :
    IsAcyclicBelow T V 𝒵 ⊤ F := by
  intro Z hZ m _ x
  let f : prod Z F ⟶ O ⋙ forget _ := constMap (fun q ↦ (0 : O.obj q))
    (fun f ↦ map_zero (O.map f).hom) _
  let g : prod Z F ⟶ O ⋙ forget _ := constMap (fun q ↦ (1 : O.obj q))
    (fun f ↦ map_one (O.map f).hom) _
  let γ : prod (prod Z F) (O ⋙ forget _) ⟶ prod Z F :=
    prod.lift (prod.fst ≫ prod.fst) (prod.lift (prod.fst ≫ prod.snd) prod.snd ≫ H)
  have h := hO.pullClass_eq (hF hZ) f g γ x
  have e₁ : prod.lift (𝟙 _) g ≫ γ = 𝟙 _ :=
    hom_ext_apply fun q x ↦ Prod.ext rfl (h₁ q x.2)
  have e₀ : prod.lift (𝟙 _) f ≫ γ = prod.fst ≫ prod.lift (𝟙 _) (constMap p hp Z) :=
    hom_ext_apply fun q x ↦ Prod.ext rfl (h₀ q x.2)
  rw [e₁, e₀, pullClass_id, ← pullClass_pullClass] at h
  exact ⟨_, h⟩

variable {n : Type} {M : ℕ}

/-- The functor of the families of matrices with coefficients is acyclic. -/
theorem isAcyclicBelow_weightedMatrices (hO : IsAcyclicBelow T V 𝒵 ⊤ (O ⋙ forget _))
    (h : ∀ {Z}, 𝒵 Z → 𝒵 (prod Z (O ⋙ weightedMatrices n M))) :
    IsAcyclicBelow T V 𝒵 ⊤ (O ⋙ weightedMatrices n M) :=
  isAcyclicBelow_of_contraction hO h (p := fun q ↦ (0 : Fin M → WeightedMatrix n (O.obj q)))
    { app q := ↾fun x ↦
        (show O.obj q from x.2) • (show Fin M → WeightedMatrix n (O.obj q) from x.1)
      naturality _ _ f := ConcreteCategory.hom_ext _ _ fun _ ↦
        (funext fun _ ↦ Prod.ext (Matrix.ext fun _ _ ↦ map_mul (O.map f).hom _ _)
          (map_mul (O.map f).hom _ _)).symm }
    (fun f ↦ funext fun _ ↦ Prod.ext (Matrix.ext fun _ _ ↦ map_zero (O.map f).hom)
      (map_zero (O.map f).hom))
    (fun q x ↦ zero_smul _ (show Fin M → WeightedMatrix n (O.obj q) from x))
    fun q x ↦ one_smul _ (show Fin M → WeightedMatrix n (O.obj q) from x)

end Contraction

section Cover

variable {O : C ⥤ CommRingCat.{v}} {W W' : C ⥤ Type v}

/-- The value of a function. -/
def value (a : W ⟶ O ⋙ forget _) {q : C} (w : W.obj q) : O.obj q := a.app q w

theorem value_map (a : W ⟶ O ⋙ forget _) {q r : C} (f : q ⟶ r) (w : W.obj q) :
    value a (W.map f w) = (O.map f).hom (value a w) :=
  congr($(a.naturality f) w)

/-- The elements on which a function is invertible. -/
def unitLocus (a : W ⟶ O ⋙ forget _) : Subfunctor W where
  obj _ := {w | IsUnit (value a w)}
  map f w hw := (congrArg IsUnit (value_map a f w)).mpr (hw.map (O.map f).hom)

/-- The elements on which two functions are invertible. -/
theorem unitLocus_mul (a b : W ⟶ O ⋙ forget _) :
    unitLocus (homMk (fun _ w ↦ value a w * value b w) fun f w ↦ (congrArg₂ (· * ·)
      (value_map a f w) (value_map b f w)).trans (map_mul (O.map f).hom _ _).symm) =
        unitLocus a ⊓ unitLocus b :=
  Subfunctor.ext (funext fun _ ↦ Set.ext fun _ ↦ IsUnit.mul_iff)

/-- Two subfunctors with their intersection, as a square. -/
abbrev interSquare (G₁ G₂ : Subfunctor W) : Square (C ⥤ Type v) where
  X₁ := (G₁ ⊓ G₂).toFunctor
  X₂ := G₁.toFunctor
  X₃ := G₂.toFunctor
  X₄ := W
  f₁₂ := Subfunctor.homOfLe inf_le_left
  f₁₃ := Subfunctor.homOfLe inf_le_right
  f₂₄ := G₁.ι
  f₃₄ := G₂.ι
  fac := rfl

/-- The map of squares of the preimages of two subfunctors. -/
def interSquareMap (π : W ⟶ W') (G₁ G₂ : Subfunctor W') :
    interSquare (G₁.preimage π) (G₂.preimage π) ⟶ interSquare G₁ G₂ where
  τ₁ := (G₁ ⊓ G₂).fromPreimage π
  τ₂ := G₁.fromPreimage π
  τ₃ := G₂.fromPreimage π
  τ₄ := π

variable (O) in
/-- The functor `T` takes the cover of `W` by the elements where `a` is invertible and those where
`b` is invertible to a pushout, if a multiple of `a` and `b` have the sum one. -/
def IsUnitLocal : Prop :=
  ∀ (W : C ⥤ Type v) (a b : W ⟶ O ⋙ forget _),
    (∀ (q : C) (w : W.obj q), ∃ c, c * value a w + value b w = 1) →
      ((interSquare (unitLocus a) (unitLocus b)).map T).IsPullback ∧
        ((interSquare (unitLocus a) (unitLocus b)).map T).IsCovered

variable (O) in
/-- A class of functors that contains the products with families of matrices and the elements where
a function is invertible. -/
structure IsUnimodularClass (n : Type) [Fintype n] [DecidableEq n]
    (𝒵 : ObjectProperty (C ⥤ Type v)) : Prop where
  prod_weightedMatrices {Z : C ⥤ Type v} (M : ℕ) : 𝒵 Z → 𝒵 (prod Z (O ⋙ weightedMatrices n M))
  prod_unimodular {Z : C ⥤ Type v} (M : ℕ) : 𝒵 Z → 𝒵 (prod Z (O ⋙ unimodular n M))
  unitLocus {W : C ⥤ Type v} (a : W ⟶ O ⋙ forget _) : 𝒵 W → 𝒵 (unitLocus a).toFunctor

end Cover

section Unimodular

variable {T V} {O : C ⥤ CommRingCat.{v}} {n : Type} [Fintype n] [DecidableEq n] {M : ℕ}
  {Z : C ⥤ Type v} {𝒵 : ObjectProperty (C ⥤ Type v)}

open WeightedMatrix

/-- The determinant of the first matrix. -/
def firstDet : O ⋙ weightedMatrices n 1 ⟶ O ⋙ forget _ where
  app _ := ↾fun x ↦ (x 0).1.det
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x ↦ det_map (O.map f).hom (x 0)

/-- One minus the first summand. -/
def firstRest : O ⋙ weightedMatrices n 1 ⟶ O ⋙ forget _ where
  app _ := ↾fun x ↦ 1 - (x 0).value
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x ↦
    (congrArg (1 - ·) (WeightedMatrix.value_map (O.map f).hom (x 0))).trans
      (((O.map f).hom.map_sub _ _).trans (congrArg (· - _) (map_one (O.map f).hom))).symm

/-- The first matrix with its coefficient. -/
def first : prod Z (O ⋙ unimodular n (M + 1)) ⟶ prod Z (O ⋙ weightedMatrices n 1) where
  app _ := ↾fun x ↦ (x.1, fun _ ↦ x.2.1 0)

/-- The unimodular families whose first matrix is invertible. -/
abbrev firstLocus : Subfunctor (prod Z (O ⋙ unimodular n (M + 1))) :=
  (unitLocus (prod.snd ≫ firstDet)).preimage first

/-- The unimodular families whose other members generate the unit ideal. -/
abbrev restLocus : Subfunctor (prod Z (O ⋙ unimodular n (M + 1))) :=
  (unitLocus (prod.snd ≫ firstRest)).preimage first

/-- The families with a given first matrix and given other members. -/
def withTail : prod (firstLocus (O := O) (n := n) (M := M) (Z := Z)).toFunctor
    (O ⋙ weightedMatrices n M) ⟶ prod Z (O ⋙ unimodular n (M + 1)) :=
  homMk (fun _ x ↦ (x.1.1.1, Unimodular.withTail x.1.1.2 x.1.2 x.2)) fun f x ↦ Prod.ext rfl
    (Unimodular.map_withTail (O.map f).hom x.1.1.2 x.1.2 x.2 (firstLocus.map f x.1.2)).symm

/-- The families with a given first member and with multiples of the other members. -/
def withHead : prod (restLocus (O := O) (n := n) (M := M) (Z := Z)).toFunctor
    (O ⋙ weightedMatrices n 1) ⟶ prod Z (O ⋙ unimodular n (M + 1)) :=
  homMk (fun _ x ↦ (x.1.1.1, Unimodular.cons (x.2 0) (Unimodular.tail x.1.1.2 x.1.2)))
    fun f x ↦ Prod.ext rfl ((Unimodular.map_cons (O.map f).hom (x.2 0) _).trans
      (congrArg (Unimodular.cons _)
        (Unimodular.map_tail (O.map f).hom x.1.1.2 x.1.2 (restLocus.map f x.1.2)))).symm

variable (O n M Z) in
/-- The unimodular families of two unit matrices with the coefficients zero and one. -/
def zeroOne : Z ⟶ prod Z (O ⋙ unimodular n (M + 2)) :=
  homMk (fun q z ↦ (z, Unimodular.cons (1, 0) (Unimodular.one n M (O.obj q)))) fun f _ ↦
    Prod.ext rfl ((Unimodular.map_cons (O.map f).hom _ _).trans (congrArg₂ Unimodular.cons
      (WeightedMatrix.map_one_zero (O.map f).hom) (Unimodular.map_one (O.map f).hom))).symm

theorem pullClass_zeroOne (h𝒵 : IsUnimodularClass O n 𝒵)
    (hO : IsAcyclicBelow T V 𝒵 ⊤ (O ⋙ forget _)) (hZ : 𝒵 Z) {m : ℕ}
    (x : Ext (T.obj (prod Z (O ⋙ unimodular n (M + 2)))) V m) :
    pullClass T firstLocus.ι x = pullClass T (firstLocus.ι ≫ prod.fst ≫ zeroOne O n M Z) x ∧
      pullClass T restLocus.ι x = pullClass T (restLocus.ι ≫ prod.fst ≫ zeroOne O n M Z) x := by
  let F := firstLocus (O := O) (n := n) (M := M + 1) (Z := Z)
  let G := restLocus (O := O) (n := n) (M := M + 1) (Z := Z)
  let t : F.toFunctor ⟶ O ⋙ weightedMatrices n (M + 1) :=
    homMk (fun _ w j ↦ w.1.2.1 j.succ) fun f w ↦ rfl
  let t₁ : F.toFunctor ⟶ O ⋙ weightedMatrices n (M + 1) :=
    homMk (fun q _ ↦ (Unimodular.one n M (O.obj q)).1)
      fun f w ↦ (congrArg Subtype.val (Unimodular.map_one (O.map f).hom)).symm
  let p : G.toFunctor ⟶ O ⋙ weightedMatrices n 1 := homMk (fun _ w _ ↦ w.1.2.1 0) fun f w ↦ rfl
  let p₁ : G.toFunctor ⟶ O ⋙ weightedMatrices n 1 := homMk (fun _ _ _ ↦ (1, 0)) fun f w ↦
    (funext fun _ ↦ WeightedMatrix.map_one_zero (O.map f).hom).symm
  have hF : 𝒵 F.toFunctor := h𝒵.unitLocus (first ≫ prod.snd ≫ firstDet) (h𝒵.prod_unimodular _ hZ)
  have hG : 𝒵 G.toFunctor := h𝒵.unitLocus (first ≫ prod.snd ≫ firstRest) (h𝒵.prod_unimodular _ hZ)
  have h₁ := (isAcyclicBelow_weightedMatrices hO (h𝒵.prod_weightedMatrices _)).pullClass_eq hF
    t t₁ withTail x
  have h₂ := (isAcyclicBelow_weightedMatrices hO (h𝒵.prod_weightedMatrices _)).pullClass_eq hG
    p p₁ withHead x
  have e₁ : prod.lift (𝟙 _) t ≫ withTail = F.ι :=
    hom_ext_apply fun q w ↦ Prod.ext rfl (Unimodular.withTail_self w.1.2 w.2)
  have e₂ : prod.lift (𝟙 _) p ≫ withHead = G.ι :=
    hom_ext_apply fun q w ↦ Prod.ext rfl (Unimodular.cons_tail w.1.2 w.2)
  rw [e₁] at h₁
  rw [e₂] at h₂
  have hs₁ (q : C) (w : F.toFunctor.obj q) :
      IsUnit (1 - ((w.1.2.withTail w.2 (Unimodular.one n M (O.obj q)).1).1 0).value) :=
    Unimodular.isUnit_withTail w.1.2 w.2 _
  have hs₂ (q : C) (w : G.toFunctor.obj q) :
      IsUnit ((Unimodular.cons (1, 0) (w.1.2.tail w.2)).1 0).1.det :=
    (congrArg IsUnit Matrix.det_one).mpr isUnit_one
  let s₁ : F.toFunctor ⟶ G.toFunctor := Subfunctor.lift (prod.lift (𝟙 _) t₁ ≫ withTail) <| by
    rintro q _ ⟨w, rfl⟩
    exact hs₁ q w
  let s₂ : G.toFunctor ⟶ F.toFunctor := Subfunctor.lift (prod.lift (𝟙 _) p₁ ≫ withHead) <| by
    rintro q _ ⟨w, rfl⟩
    exact hs₂ q w
  have e₃ : s₁ ≫ prod.lift (𝟙 _) p₁ ≫ withHead = F.ι ≫ prod.fst ≫ zeroOne O n M Z :=
    hom_ext_apply fun q w ↦ Prod.ext rfl
      (congrArg (Unimodular.cons _) (Unimodular.tail_withTail w.1.2 w.2 _ (hs₁ q w)))
  have e₄ : s₂ ≫ prod.lift (𝟙 _) t₁ ≫ withTail = G.ι ≫ prod.fst ≫ zeroOne O n M Z :=
    hom_ext_apply fun q w ↦ Prod.ext rfl (Unimodular.withTail_cons (w.1.2.tail w.2) _ (hs₂ q w))
  constructor
  · exact h₁.trans ((pullClass_pullClass s₁ G.ι x).symm.trans ((congrArg _ h₂).trans
      ((pullClass_pullClass _ _ _).trans (congrArg (pullClass T · x) e₃))))
  · exact h₂.trans ((pullClass_pullClass s₂ F.ι x).symm.trans ((congrArg _ h₁).trans
      ((pullClass_pullClass _ _ _).trans (congrArg (pullClass T · x) e₄))))

/-- The unimodular families from a first member and the other ones. -/
def consInter : prod (unitLocus (prod.snd (F := Z) ≫ firstDet (O := O) (n := n)) ⊓
      unitLocus (prod.snd ≫ firstRest)).toFunctor (O ⋙ unimodular n M) ⟶
    (firstLocus (O := O) (n := n) (M := M) (Z := Z) ⊓ restLocus).toFunctor :=
  homMk (fun _ w ↦ ⟨(w.1.1.1, Unimodular.cons (w.1.1.2 0) w.2), w.1.2⟩) fun f _ ↦
    Subtype.ext (Prod.ext rfl (Unimodular.map_cons (O.map f).hom _ _).symm)

/-- The other members of a unimodular family. -/
def tailInter : (firstLocus (O := O) (n := n) (M := M) (Z := Z) ⊓ restLocus).toFunctor ⟶
    O ⋙ unimodular n M :=
  homMk (fun _ w ↦ Unimodular.tail w.1.2 w.2.2) fun f w ↦
    (Unimodular.map_tail (O.map f).hom w.1.2 w.2.2 (restLocus.map f w.2.2)).symm

theorem isAcyclicBelow_unimodular_succ (hT : IsUnitLocal T O) (h𝒵 : IsUnimodularClass O n 𝒵)
    (hO : IsAcyclicBelow T V 𝒵 ⊤ (O ⋙ forget _)) {d : ℕ}
    (h : IsAcyclicBelow T V 𝒵 d (O ⋙ unimodular n (M + 1))) :
    IsAcyclicBelow T V 𝒵 (d + 1 : ℕ) (O ⋙ unimodular n (M + 2)) := by
  intro Z hZ m hm x
  let a : prod Z (O ⋙ weightedMatrices n 1) ⟶ O ⋙ forget _ := prod.snd ≫ firstDet
  let b : prod Z (O ⋙ weightedMatrices n 1) ⟶ O ⋙ forget _ := prod.snd ≫ firstRest
  let π : prod Z (O ⋙ unimodular n (M + 2)) ⟶ prod Z (O ⋙ weightedMatrices n 1) := first
  have hab (q : C) (w : (prod Z (O ⋙ weightedMatrices n 1)).obj q) :
      ∃ c, c * value a w + value b w = 1 :=
    ⟨(w.2 0).2, add_sub_cancel _ _⟩
  obtain ⟨hs, hs'⟩ := hT _ (π ≫ a) (π ≫ b) fun q w ↦ hab q (π.app q w)
  obtain ⟨ht, ht'⟩ := hT _ a b hab
  let f := interSquareMap π (unitLocus a) (unitLocus b)
  let x' := x - pullClass T (prod.fst ≫ zeroOne O n M Z) x
  have h₁ (m' : ℕ) (hm' : m' < m) (ξ : Ext (T.obj ((unitLocus a).preimage π ⊓
      (unitLocus b).preimage π).toFunctor) V m') : ∃ y, pullClass T f.τ₁ y = ξ := by
    have h' : 𝒵 (unitLocus a ⊓ unitLocus b).toFunctor :=
      unitLocus_mul a b ▸ h𝒵.unitLocus _ (h𝒵.prod_weightedMatrices 1 hZ)
    have hm : m < d + 1 := by exact_mod_cast hm
    obtain ⟨y, hy⟩ := h _ h' m' (by exact_mod_cast hm'.trans_le (Nat.lt_succ_iff.1 hm))
      (pullClass T consInter ξ)
    refine ⟨y, ?_⟩
    have e : prod.lift f.τ₁ tailInter ≫ consInter = 𝟙 _ :=
      hom_ext_apply fun q w ↦ Subtype.ext (Prod.ext rfl (Unimodular.cons_tail w.1.2 w.2.2))
    have := congrArg (pullClass T (prod.lift f.τ₁ tailInter)) hy
    rwa [pullClass_pullClass, pullClass_pullClass, e, pullClass_id, prod.lift_fst] at this
  have h₂ : pullClass T (firstLocus (O := O) (n := n) (M := M + 1) (Z := Z)).ι x' = 0 := by
    rw [map_sub, pullClass_pullClass, (pullClass_zeroOne h𝒵 hO hZ x).1, sub_self]
  have h₃ : pullClass T (restLocus (O := O) (n := n) (M := M + 1) (Z := Z)).ι x' = 0 := by
    rw [map_sub, pullClass_pullClass, (pullClass_zeroOne h𝒵 hO hZ x).2, sub_self]
  obtain ⟨y, hy⟩ := hs.exists_comp_eq hs' ht ht' (T.mapSquare.map f) h₁ x' h₂ h₃
  obtain ⟨y, rfl⟩ := isAcyclicBelow_weightedMatrices hO (h𝒵.prod_weightedMatrices 1) _ hZ m
    (WithTop.coe_lt_top _) y
  refine ⟨y + pullClass T (zeroOne O n M Z) x, (map_add _ _ _).trans ((congrArg₂ (· + ·)
    ((pullClass_pullClass π prod.fst y).symm.trans hy) (pullClass_pullClass _ _ _)).trans
    (sub_add_cancel _ _))⟩

/-- The functor of the unimodular families of `M + 1` matrices is acyclic below `M`. -/
theorem isAcyclicBelow_unimodular (hT : IsUnitLocal T O) (h𝒵 : IsUnimodularClass O n 𝒵)
    (hO : IsAcyclicBelow T V 𝒵 ⊤ (O ⋙ forget _)) (M : ℕ) :
    IsAcyclicBelow T V 𝒵 M (O ⋙ unimodular n (M + 1)) := by
  induction M with
  | zero => exact fun _ _ _ h ↦ (not_lt_zero h).elim
  | succ M ih => exact isAcyclicBelow_unimodular_succ hT h𝒵 hO ih

end Unimodular

end WebsterWilliamson.Resolution
