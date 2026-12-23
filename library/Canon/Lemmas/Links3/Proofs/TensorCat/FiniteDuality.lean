/-
The duality of a finite tensor category with its monoidal opposite, in the sense of the proofs and
in the official one.
-/
import Canon.Bridge.Proofs.TensorCat.TC.Composite
import Canon.Bridge.Proofs.TensorCat.TC.Product
import Canon.Lemmas.TensorCat.Dual.ProductSwap
import Canon.Lemmas.TensorCat.Dual.TwoDualizableAssembly
import Canon.Other.Proofs.HigherCategory.TensorMorita.Dualizable
import Canon.TensorCat.TC.Dualizable
import Canon.Lemmas.TensorCat.Dual.ComparisonInverse

/-!
# Dualities of finite tensor categories

A duality of a finite tensor category `C` is stated twice.

* `Canon.TensorDuality`, in the proofs: the dual is a monoidal opposite `Dᵐᵒᵖ`, the evaluation is a
  `C`–`D` bimodule category with its right action moved to the left, the coevaluation a `D`–`C`
  bimodule category with its left action moved to the right, and the zigzags say that the two
  bimodule categories compose to identities.
* `TensorCat.FinTensorCat.Duality`, the official one: the zigzags are composites of external
  products of the evaluation and of the coevaluation with identities.

This file gives both on the same data, for every `C` over a perfect field: the dual `Cᵐᵒᵖ`, a
product `C ⊠ Cᵐᵒᵖ`, and the category `C` acted on by that product as evaluation and as coevaluation.

## Main results

* `Published3.Links.FiniteDuality.isDeligneProduct_box`: products with a monoidal opposite
* `Published3.Links.FiniteDuality.isFlipToLeft_evaluation`, `isFlipToRight_coevaluation`
* `Published3.Links.FiniteDuality.tensorDuality_eq_duality`,
  `nonempty_tensorDuality_and_nonempty_duality`
-/

open CategoryTheory MonoidalCategory TensorCat MonoidalOpposite
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

universe w v u
variable {k : Type w} [Field k]

namespace Published3.Links.FiniteDuality

variable {C D E : FinTensorCat.{w, w, w + 1} k}

/-! ### Products with a monoidal opposite -/

/-- A finite tensor category is its monoidal opposite, as a category. -/
def toMop (D : FinTensorCat.{w, w, w + 1} k) : D.carrier ⥤ D.mop.carrier :=
  mopFunctor D.carrier

/-- The monoidal opposite of a finite tensor category is the category itself. -/
def ofMop (D : FinTensorCat.{w, w, w + 1} k) : D.mop.carrier ⥤ D.carrier :=
  unmopFunctor D.carrier

/-- The functor to the monoidal opposite is right exact and linear. -/
theorem isRightExactLinear_toMop : IsRightExactLinear k (toMop D) :=
  isRightExactLinear_mopFunctor D.carrier

/-- The functor from the monoidal opposite is right exact and linear. -/
theorem isRightExactLinear_ofMop : IsRightExactLinear k (ofMop D) :=
  isRightExactLinear_unmopFunctor D.carrier

/-- The functor of an official product with a monoidal opposite, in the form of the proofs. -/
abbrev box (P : FinTensorCat.Product C D.mop E) :
    C.toOther.carrier × D.toOther.carrierᴹᵒᵖ ⥤ E.toOther.carrier :=
  P.functor

instance (P : FinTensorCat.Product C D.mop E) : (box P).Monoidal :=
  P.monoidal

/-- An official product with a monoidal opposite is a Deligne product in the form of the proofs,
in which the second variable runs through the category itself. -/
theorem isDeligneProduct_box (P : FinTensorCat.Product C D.mop E) :
    Canon.IsDeligneProduct k (Functor.curry.obj
      ((𝟭 C.toOther.carrier).prod (mopFunctor D.toOther.carrier) ⋙ box P)) := by
  have h : Canon.IsDeligneProduct k (C := C.toOther.carrier) (D := D.mop.toOther.carrier)
      (P := E.toOther.carrier) (Functor.curry.obj P.functor) := P.isDeligneTensorProduct.toOther
  have hm : Canon.IsRightExactLinear k (toMop D) :=
    isRightExactLinear_iff_other.1 isRightExactLinear_toMop
  have hu : Canon.IsRightExactLinear k (ofMop D) :=
    isRightExactLinear_iff_other.1 isRightExactLinear_ofMop
  refine ⟨⟨fun X => hm.comp (h.isRightExactBilinear.1 X),
    fun Y => h.isRightExactBilinear.2 (mop Y)⟩, fun A _ _ _ F hF => ?_,
      fun A _ _ _ G G' hG hG' => ?_⟩
  · obtain ⟨G, hG, ⟨i⟩⟩ := h.exists_iso A
      (F ⋙ (Functor.whiskeringLeft D.mop.carrier D.carrier A).obj (ofMop D))
      ⟨fun X => hu.comp (hF.1 X), fun Y => hF.2 (unmop Y)⟩
    exact ⟨G, hG, ⟨Functor.isoWhiskerRight i
      ((Functor.whiskeringLeft D.carrier D.mop.carrier A).obj (toMop D))⟩⟩
  · have hb := h.map_bijective A G G' hG hG'
    refine ⟨fun η η' hη => hb.1 (NatTrans.ext (funext fun X => NatTrans.ext (funext fun Y =>
      congr_app (congr_app hη X) (unmop Y)))), fun θ => ?_⟩
    obtain ⟨η, hη⟩ := hb.2 (Functor.whiskerRight θ
      ((Functor.whiskeringLeft D.mop.carrier D.carrier A).obj (ofMop D)))
    exact ⟨η, NatTrans.ext (funext fun X => NatTrans.ext (funext fun Y =>
      congr_app (congr_app hη X) (mop Y)))⟩

/-! ### The evaluation and the coevaluation -/

/-- A commutative square with two parallel isomorphisms commutes with their inverses. -/
private theorem comp_inv_eq_inv_comp {M : Type*} [Category* M] {x y x' y' : M} {f : x ⟶ x'}
    {g : y ⟶ y'} (e : x ≅ y) (e' : x' ≅ y') (h : f ≫ e'.hom = e.hom ≫ g) :
    g ≫ e'.inv = e.inv ≫ f := by
  rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]

/-- The inverse of a comparison of left actions is compatible with the associators. -/
private theorem leftComparison_inv_associativity {B M : Type*} [Category* B]
    [MonoidalCategory B] [Category* M] [MonoidalLeftAction B M] {b b' b'' : B} {m n p q : M}
    (f : b ⊗ b' ⟶ b'') (g : b'' ⟶ b ⊗ b') (h : g ≫ f = 𝟙 b'') (e : b'' ⊙ₗ m ≅ q)
    (e' : b' ⊙ₗ m ≅ n) (e'' : b ⊙ₗ n ≅ p) (a : q ⟶ p)
    (w : f ⊵ₗ m ≫ e.hom ≫ a = (αₗ b b' m).hom ≫ b ⊴ₗ e'.hom ≫ e''.hom) :
    e.inv ≫ g ⊵ₗ m ≫ (αₗ b b' m).hom = a ≫ e''.inv ≫ b ⊴ₗ e'.inv := by
  have h₁ : g ⊵ₗ m ≫ f ⊵ₗ m = 𝟙 _ := by
    rw [← MonoidalLeftAction.comp_actionHomLeft, h, MonoidalLeftAction.id_actionHomLeft]
  have h₂ : e.hom ≫ a = g ⊵ₗ m ≫ (αₗ b b' m).hom ≫ b ⊴ₗ e'.hom ≫ e''.hom := by
    rw [← w, reassoc_of% h₁]
  have h₃ : b ⊴ₗ e'.hom ≫ b ⊴ₗ e'.inv = 𝟙 _ := by
    rw [← MonoidalLeftAction.actionHomRight_comp, Iso.hom_inv_id,
      MonoidalLeftAction.actionHomRight_id]
  rw [Iso.inv_comp_eq, reassoc_of% h₂, Iso.hom_inv_id_assoc, h₃, Category.comp_id]

/-- The inverse of a comparison of left actions is compatible with the unitors. -/
private theorem leftComparison_inv_unitality {B M : Type*} [Category* B]
    [MonoidalCategory B] [Category* M] [MonoidalLeftAction B M] {b : B} {m q : M}
    (f : 𝟙_ B ⟶ b) (g : b ⟶ 𝟙_ B) (h : g ≫ f = 𝟙 b) (e : b ⊙ₗ m ≅ q) (a : q ⟶ m)
    (w : f ⊵ₗ m ≫ e.hom ≫ a = (λₗ[B] m).hom) :
    e.inv ≫ g ⊵ₗ m ≫ (λₗ[B] m).hom = a := by
  have h₁ : g ⊵ₗ m ≫ f ⊵ₗ m = 𝟙 _ := by
    rw [← MonoidalLeftAction.comp_actionHomLeft, h, MonoidalLeftAction.id_actionHomLeft]
  rw [Iso.inv_comp_eq, ← w, reassoc_of% h₁]

/-- The right action on an object preserves one-sided inverses. -/
private theorem rightActionHomLeft_comp_eq_id {B M : Type*} [Category* B]
    [MonoidalCategory B] [Category* M] [MonoidalRightAction B M] (b : B) {m n : M}
    {u : m ⟶ n} {v : n ⟶ m} (h : u ≫ v = 𝟙 m) : u ⊵ᵣ b ≫ v ⊵ᵣ b = 𝟙 (m ⊙ᵣ b) := by
  simpa using congrArg (fun t => t ⊵ᵣ b) h

/-- The inverse of a comparison of right actions is compatible with the associators. -/
private theorem rightComparison_inv_associativity {B M : Type*} [Category* B]
    [MonoidalCategory B] [Category* M] [MonoidalRightAction B M] {b b' b'' : B} {m n p q : M}
    (f : b ⊗ b' ⟶ b'') (g : b'' ⟶ b ⊗ b') (h : g ≫ f = 𝟙 b'') (e : m ⊙ᵣ b'' ≅ q)
    (e' : m ⊙ᵣ b ≅ n) (e'' : n ⊙ᵣ b' ≅ p) (a : q ⟶ p)
    (w : m ⊴ᵣ f ≫ e.hom ≫ a = (αᵣ m b b').hom ≫ e'.hom ⊵ᵣ b' ≫ e''.hom) :
    e.inv ≫ m ⊴ᵣ g ≫ (αᵣ m b b').hom = a ≫ e''.inv ≫ e'.inv ⊵ᵣ b' := by
  have h₁ : m ⊴ᵣ g ≫ m ⊴ᵣ f = 𝟙 _ := by
    simpa using congrArg (fun t => m ⊴ᵣ t) h
  have h₂ : e.hom ≫ a = m ⊴ᵣ g ≫ (αᵣ m b b').hom ≫ e'.hom ⊵ᵣ b' ≫ e''.hom := by
    rw [← w, reassoc_of% h₁]
  have h₃ := rightActionHomLeft_comp_eq_id b' e'.hom_inv_id
  rw [Iso.inv_comp_eq, reassoc_of% h₂, Iso.hom_inv_id_assoc, h₃, Category.comp_id]

/-- The inverse of a comparison of right actions is compatible with the unitors. -/
private theorem rightComparison_inv_unitality {B M : Type*} [Category* B]
    [MonoidalCategory B] [Category* M] [MonoidalRightAction B M] {b : B} {m q : M}
    (f : 𝟙_ B ⟶ b) (g : b ⟶ 𝟙_ B) (h : g ≫ f = 𝟙 b) (e : m ⊙ᵣ b ≅ q) (a : q ⟶ m)
    (w : m ⊴ᵣ f ≫ e.hom ≫ a = (ρᵣ[B] m).hom) :
    e.inv ≫ m ⊴ᵣ g ≫ (ρᵣ[B] m).hom = a := by
  have h₁ : m ⊴ᵣ g ≫ m ⊴ᵣ f = 𝟙 _ := by
    simpa using congrArg (fun t => m ⊴ᵣ t) h
  rw [Iso.inv_comp_eq, ← w, reassoc_of% h₁]

/-- The official evaluation of `C` is `C` as a bimodule category over itself, with the right action
moved to the left. -/
theorem isFlipToLeft_evaluation (P : FinTensorCat.Product C C.mop E) :
    Canon.IsFlipToLeft (C := C.toOther) (D := C.toOther) (P := E.toOther) (box P)
      (FinBimodCat.regular C).toOther P.evaluation.toOther := by
  refine ⟨CategoryTheory.Equivalence.refl (C := C.carrier),
    fun c d m => (P.evaluationIso (c, mop d) m).symm, fun {c c'} f d m => ?_,
      fun c {d d'} g m => ?_, fun c d {m m'} h => ?_, fun c c' d d' m => ?_, fun m => ?_⟩
  · refine Eq.trans ?_ (comp_inv_eq_inv_comp _ _
      (P.evaluationIso_naturality_left (Prod.mkHom f (𝟙 (mop d))) m))
    exact congrArg (· ≫ (P.evaluationIso (c', mop d) m).inv) (tensorHom_id _ _).symm
  · refine Eq.trans ?_ (comp_inv_eq_inv_comp _ _
      (P.evaluationIso_naturality_left (Prod.mkHom (𝟙 c) g.mop) m))
    exact congrArg (· ≫ (P.evaluationIso (c, mop d') m).inv)
      ((id_tensorHom _ _).symm.trans (congrArg (· ⊗ₘ g) (id_whiskerRight c (m : C.carrier)).symm))
  · exact comp_inv_eq_inv_comp _ _ (P.evaluationIso_naturality_right (c, mop d) h)
  · exact leftComparison_inv_associativity (μ P.functor (c, mop d) (c', mop d'))
      (δ P.functor (c, mop d) (c', mop d')) (Functor.Monoidal.δ_μ _ _ _) _ _ _ _
      (P.evaluationIso_associativity (c, mop d) (c', mop d') m).symm
  · exact leftComparison_inv_unitality (ε P.functor) (η P.functor) (Functor.Monoidal.η_ε _) _ _
      (P.evaluationIso_unitality m).symm

/-- The inverse tensorator of the exchanged product is that of the product. -/
theorem swap_δ (T : FinTensorCat.Product C D E) (c c' : C.carrier) (d d' : D.carrier) :
    δ T.swap.functor (d, c) (d', c') = δ T.functor (c, d) (c', d') :=
  (congrArg (fun t => t ≫ δ T.functor (c, d) (c', d')) (T.functor.map_id _)).trans
    (Category.id_comp _)

/-- The inverse unit of the exchanged product is that of the product. -/
theorem swap_η (T : FinTensorCat.Product C D E) : η T.swap.functor = η T.functor :=
  (congrArg (fun t => t ≫ η T.functor) (T.functor.map_id _)).trans (Category.id_comp _)

/-- The official coevaluation of `C` is `C` as a bimodule category over itself, with the left
action moved to the right. -/
theorem isFlipToRight_coevaluation (P : FinTensorCat.Product C C.mop E) :
    Canon.IsFlipToRight (C := C.toOther) (D := C.toOther) (P := E.toOther) (box P)
      (FinBimodCat.regular C).toOther P.swap.coevaluation.toOther := by
  refine ⟨CategoryTheory.Equivalence.refl (C := C.carrier),
    fun c d m => (P.swap.coevaluationIso m (mop d, c)).symm, fun {c c'} f d m => ?_,
      fun c {d d'} g m => ?_, fun c d {m m'} h => ?_,
        fun c c' d d' (m : P.swap.coevaluation.carrier) => ?_,
          fun (m : P.swap.coevaluation.carrier) => ?_⟩
  · refine Eq.trans ?_ (comp_inv_eq_inv_comp _ _
      (P.swap.coevaluationIso_naturality_right m (Prod.mkHom (𝟙 (mop d)) f)))
    exact congrArg (· ≫ (P.swap.coevaluationIso m (mop d, c')).inv)
      ((id_tensorHom _ _).symm.trans (congrArg (· ⊗ₘ f) (id_whiskerRight d (m : C.carrier)).symm))
  · refine Eq.trans ?_ (comp_inv_eq_inv_comp _ _
      (P.swap.coevaluationIso_naturality_right m (Prod.mkHom g.mop (𝟙 c))))
    exact congrArg (· ≫ (P.swap.coevaluationIso m (mop d', c)).inv) (tensorHom_id _ _).symm
  · exact comp_inv_eq_inv_comp _ _ (P.swap.coevaluationIso_naturality_left h (mop d, c))
  · exact (congrArg (fun t => (P.swap.coevaluationIso m ((mop d, c) ⊗ (mop d', c'))).inv ≫ m ⊴ᵣ t ≫
      (αᵣ m (P.swap.functor.obj (mop d, c)) (P.swap.functor.obj (mop d', c'))).hom)
        (swap_δ P c c' (mop d) (mop d')).symm).trans
      (rightComparison_inv_associativity (μ P.swap.functor (mop d, c) (mop d', c'))
        (δ P.swap.functor (mop d, c) (mop d', c')) (Functor.Monoidal.δ_μ _ _ _) _ _ _ _
        (P.swap.coevaluationIso_associativity m (mop d, c) (mop d', c')).symm)
  · exact (congrArg (fun t => (P.swap.coevaluationIso m (𝟙_ (C.mop.carrier × C.carrier))).inv ≫
      m ⊴ᵣ t ≫ (ρᵣ m).hom) (swap_η P).symm).trans
      (rightComparison_inv_unitality (ε P.swap.functor) (η P.swap.functor)
        (Functor.Monoidal.η_ε _) _ _ (P.swap.coevaluationIso_unitality m).symm)

/-! ### Dualities -/

/-- The two zigzags of the proofs hold for a finite tensor category as a bimodule category over
itself. -/
theorem satisfiesZigzag_regular (C : FinTensorCat.{w, w, w + 1} k) :
    Canon.SatisfiesZigzag (A := C.toOther) (B := C.toOther) (FinBimodCat.regular C).toOther
      (FinBimodCat.regular C).toOther :=
  (FinBimodCat.nonempty_composite_iff (M := FinBimodCat.regular C) (N := FinBimodCat.regular C)
    (P := FinBimodCat.regular C)).2 ⟨FinBimodCat.Composite.leftUnit (FinBimodCat.regular C)⟩

/-- The official evaluation and coevaluation of `C`, as a duality of the proofs: the dual is the
monoidal opposite of `C`. -/
def tensorDuality (P : FinTensorCat.Product C C.mop E) : Canon.TensorDuality C.toOther where
  D := C.toOther
  P := E.toOther
  box := box P
  boxMonoidal := inferInstance
  isDeligneProduct := isDeligneProduct_box P
  evFactors := (FinBimodCat.regular C).toOther
  coevFactors := (FinBimodCat.regular C).toOther
  zigzag := satisfiesZigzag_regular C
  zigzag_dual := satisfiesZigzag_regular C
  ev := P.evaluation.toOther
  evFlip := isFlipToLeft_evaluation P
  coev := P.swap.coevaluation.toOther
  coevFlip := isFlipToRight_coevaluation P

/-- Over a perfect field the same data are an official duality of `C` with its monoidal opposite,
in which the second product is the first one with its factors exchanged. -/
def duality [PerfectField k] (P : FinTensorCat.Product C C.mop E) :
    FinTensorCat.Duality C C.mop where
  prod := E
  prodPresentation := P
  prod' := E
  prodPresentation' := P.swap
  ev := P.evaluation
  coev := P.swap.coevaluation
  zigzag := (FinTensorCat.exists_zigzag_of_equivalence_coevaluation P P.swap
    (Bicategory.Equivalence.id P.swap.coevaluation)).1
  zigzag' := (FinTensorCat.exists_zigzag_of_equivalence_coevaluation P P.swap
    (Bicategory.Equivalence.id P.swap.coevaluation)).2

/-- The two dualities are the same data: the same product, the same evaluation and the same
coevaluation. The official dual is the monoidal opposite of the dual of the proofs. -/
theorem tensorDuality_eq_duality [PerfectField k] (P : FinTensorCat.Product C C.mop E) :
    (tensorDuality P).D = C.toOther ∧ (tensorDuality P).P = (duality P).prod.toOther ∧
      (tensorDuality P).P = (duality P).prod'.toOther ∧
        (tensorDuality P).ev = (duality P).ev.toOther ∧
          (tensorDuality P).coev = (duality P).coev.toOther :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Over a perfect field every finite tensor category has a duality in the sense of the proofs and
an official duality with its monoidal opposite. -/
theorem nonempty_tensorDuality_and_nonempty_duality [PerfectField k]
    (C : FinTensorCat.{w, w, w + 1} k) :
    Nonempty (Canon.TensorDuality C.toOther) ∧ Nonempty (FinTensorCat.Duality C C.mop) := by
  obtain ⟨E, ⟨P⟩⟩ := FinTensorCat.exists_product C C.mop
  exact ⟨⟨tensorDuality P⟩, ⟨duality P⟩⟩

end Published3.Links.FiniteDuality
