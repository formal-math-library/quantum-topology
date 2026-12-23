/-
Comparisons of a balanced functor of bimodule categories with the composite of a relative
Deligne–Kelly tensor product and a functor, and the lineators that they prescribe.
-/
import Canon.Lemmas.PrTensor.BalancedCentering

/-!
# Comparisons of balanced functors of bimodule categories

Let `b : M × N → P` and `R : M × N → P'` be balanced functors of bimodule categories, over
`A`–`B`-, `B`–`C`- and `A`–`C`-bimodule categories, and let `H₀ : P ⥤ P'` be a functor with
isomorphisms `e m n : H₀ (b (m, n)) ≅ R (m, n)` that are natural in `m` and in `n` and take
the balancing of `b` to that of `R`. The lineators of `b` and of `R` then prescribe what the
lineators of `H₀` must be at the objects `b (m, n)`:

`H₀ (a ⊙ₗ b (m, n)) ≅ H₀ (b (a ⊙ₗ m, n)) ≅ R (a ⊙ₗ m, n) ≅ a ⊙ₗ R (m, n) ≅ a ⊙ₗ H₀ (b (m, n))`,

and likewise on the right. This file shows that these prescribed isomorphisms are natural in
both variables and compatible with the balancings, and that, when `b` is a relative
Deligne–Kelly tensor product and `H₀` is cocontinuous, they extend to natural families of
isomorphisms on all of `P`.

## Main definitions and results

* `PrTensorLemmas.IsBalancedComparison`: the isomorphisms `e m n` are natural in each
  variable and compatible with the balancings.
* `PrTensorLemmas.pureLeftLineator`, `PrTensorLemmas.pureRightLineator`: the prescribed
  lineators at the objects `b (m, n)`.
* `PrTensorLemmas.exists_leftLineator`, `PrTensorLemmas.exists_rightLineator`: their
  extensions to natural families of isomorphisms on a relative Deligne–Kelly tensor product.
-/

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory PrTensor

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

section Pure

variable {k : Type w} [Field k] {C D E : Type u} [Category.{v} C] [MonoidalCategory C]
  [Category.{v} D] [MonoidalCategory D] [Category.{v} E] [MonoidalCategory E]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [MonoidalRightAction D M] [TensorCat.BimoduleCategory C D M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction D N]
  [MonoidalRightAction E N] [TensorCat.BimoduleCategory D E N]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalLeftAction C P]
  [MonoidalRightAction E P] [TensorCat.BimoduleCategory C E P]
  {F : TensorCat.BalancedFunctor k D M N P}
  [∀ n : N, Functor.LeftLinear (F.functor.flip.obj n) C]
  [∀ m : M, Functor.RightLinear (F.functor.obj m) E]

/-- The inverse right lineators of a balanced functor of bimodule categories are natural in
the first variable. -/
theorem μᵣ_naturality_fst (hF : F.IsBimoduleBalanced C E) {m m' : M} (f : m ⟶ m') (n : N)
    (z : E) :
    ((F.functor.map f).app n ⊵ᵣ z) ≫ μᵣ (F.functor.obj m') n z =
      μᵣ (F.functor.obj m) n z ≫ (F.functor.map f).app (n ⊙ᵣ z) := by
  have h0 := hF.2.1 f n z
  rw [← cancel_epi (δᵣ (F.functor.obj m) n z), ← reassoc_of% h0]
  simp

/-- The inverse right lineators of a balanced functor of bimodule categories commute with
the balancing, up to the middle associator of the second bimodule category. -/
theorem μᵣ_balancing (hF : F.IsBimoduleBalanced C E) (m : M) (d : D) (n : N) (z : E) :
    ((F.balancing m d n).hom ⊵ᵣ z) ≫ μᵣ (F.functor.obj m) (d ⊙ₗ n) z =
      μᵣ (F.functor.obj (m ⊙ᵣ d)) n z ≫ (F.balancing m d (n ⊙ᵣ z)).hom ≫
        (F.functor.obj m).map (TensorCat.BimoduleCategory.middleAssocIso d n z).inv := by
  have h0 := hF.2.2.2.2 m d n z
  rw [← cancel_epi (δᵣ (F.functor.obj (m ⊙ᵣ d)) n z), ← reassoc_of% h0]
  simp

/-- The inverse lineators of a balanced functor of bimodule categories commute with each
other, up to the middle associator of the target. -/
theorem middleAssocIso_hom_μᵣ_μₗ (hF : F.IsBimoduleBalanced C E) (x : C) (m : M) (n : N)
    (z : E) :
    (TensorCat.BimoduleCategory.middleAssocIso x ((F.functor.obj m).obj n) z).hom ≫
        (x ⊴ₗ μᵣ (F.functor.obj m) n z) ≫ μₗ (F.functor.flip.obj (n ⊙ᵣ z)) x m =
      (μₗ (F.functor.flip.obj n) x m ⊵ᵣ z) ≫ μᵣ (F.functor.obj (x ⊙ₗ m)) n z := by
  have h := μₗ_δᵣ hF x m n z
  have h1 : (x ⊴ₗ μᵣ (F.functor.obj m) n z) ≫ (x ⊴ₗ δᵣ (F.functor.obj m) n z) = 𝟙 _ := by
    rw [← MonoidalLeftAction.actionHomRight_comp, Functor.RightLinear.μᵣ_comp_δᵣ,
      MonoidalLeftAction.actionHomRight_id]
  rw [← cancel_mono (δᵣ (F.functor.obj (x ⊙ₗ m)) n z)]
  simp only [Category.assoc]
  rw [h, reassoc_of% h1, Iso.hom_inv_id_assoc, Functor.RightLinear.μᵣ_comp_δᵣ]
  exact (Category.comp_id _).symm

end Pure

section comparison

variable {k : Type w} [Field k]
variable {A B C : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
  [MonoidalCategory B] [Category.{v} C] [MonoidalCategory C]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [TensorCat.BimoduleCategory A B M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N] [TensorCat.BimoduleCategory B C N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction A P] [MonoidalRightAction C P] [TensorCat.BimoduleCategory A C P]
variable {P' : Type u} [Category.{v} P'] [Preadditive P'] [Linear k P']
  [MonoidalLeftAction A P'] [MonoidalRightAction C P'] [TensorCat.BimoduleCategory A C P']
variable {b : TensorCat.BalancedFunctor k B M N P}
  [∀ n : N, Functor.LeftLinear (b.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (b.functor.obj m) C]
  {R : TensorCat.BalancedFunctor k B M N P'}
  [∀ n : N, Functor.LeftLinear (R.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (R.functor.obj m) C]
  {H₀ : P ⥤ P'}

variable (b R H₀) in
/-- The isomorphisms `e m n : H₀ (b (m, n)) ≅ R (m, n)` compare the composite of the balanced
functor `b` and the functor `H₀` with the balanced functor `R`: they are natural in `m` and
in `n` and take the balancing of `b` to that of `R`. -/
def IsBalancedComparison
    (e : ∀ (m : M) (n : N), H₀.obj ((b.functor.obj m).obj n) ≅ (R.functor.obj m).obj n) :
    Prop :=
  (∀ {m m' : M} (f : m ⟶ m') (n : N),
    H₀.map ((b.functor.map f).app n) ≫ (e m' n).hom =
      (e m n).hom ≫ (R.functor.map f).app n) ∧
  (∀ (m : M) {n n' : N} (g : n ⟶ n'),
    H₀.map ((b.functor.obj m).map g) ≫ (e m n').hom =
      (e m n).hom ≫ (R.functor.obj m).map g) ∧
  ∀ (m : M) (β : B) (n : N),
    H₀.map (b.balancing m β n).hom ≫ (e m (β ⊙ₗ n)).hom =
      (e (m ⊙ᵣ β) n).hom ≫ (R.balancing m β n).hom

variable (e : ∀ (m : M) (n : N), H₀.obj ((b.functor.obj m).obj n) ≅ (R.functor.obj m).obj n)

/-- The left lineator that a comparison `e m n : H₀ (b (m, n)) ≅ R (m, n)` prescribes for
`H₀` at the objects `b (m, n)`: the composite
`H₀ (a ⊙ₗ b (m, n)) ≅ H₀ (b (a ⊙ₗ m, n)) ≅ R (a ⊙ₗ m, n) ≅ a ⊙ₗ R (m, n) ≅ a ⊙ₗ H₀ (b (m, n))`
of the left lineators of `b` and of `R` with `e`. -/
def pureLeftLineator (a : A) (m : M) (n : N) :
    H₀.obj (a ⊙ₗ (b.functor.obj m).obj n) ≅ a ⊙ₗ H₀.obj ((b.functor.obj m).obj n) :=
  H₀.mapIso (Functor.LeftLinear.μₗIso (b.functor.flip.obj n) a m) ≪≫ e (a ⊙ₗ m) n ≪≫
    (Functor.LeftLinear.μₗIso (R.functor.flip.obj n) a m).symm ≪≫
      ((MonoidalLeftAction.curriedAction A P').obj a).mapIso (e m n).symm

omit [TensorCat.BimoduleCategory A B M] in
/-- The forward direction of the prescribed left lineator. -/
theorem pureLeftLineator_hom (a : A) (m : M) (n : N) :
    (pureLeftLineator e a m n).hom =
      H₀.map (μₗ (b.functor.flip.obj n) a m) ≫ (e (a ⊙ₗ m) n).hom ≫
        δₗ (R.functor.flip.obj n) a m ≫ (a ⊴ₗ (e m n).inv) :=
  rfl

/-- The right lineator that a comparison `e m n : H₀ (b (m, n)) ≅ R (m, n)` prescribes for
`H₀` at the objects `b (m, n)`: the composite
`H₀ (b (m, n) ⊙ᵣ c) ≅ H₀ (b (m, n ⊙ᵣ c)) ≅ R (m, n ⊙ᵣ c) ≅ R (m, n) ⊙ᵣ c ≅ H₀ (b (m, n)) ⊙ᵣ c`
of the right lineators of `b` and of `R` with `e`. -/
def pureRightLineator (m : M) (n : N) (c : C) :
    H₀.obj ((b.functor.obj m).obj n ⊙ᵣ c) ≅ H₀.obj ((b.functor.obj m).obj n) ⊙ᵣ c :=
  H₀.mapIso (Functor.RightLinear.μᵣIso (b.functor.obj m) n c) ≪≫ e m (n ⊙ᵣ c) ≪≫
    (Functor.RightLinear.μᵣIso (R.functor.obj m) n c).symm ≪≫
      ((MonoidalRightAction.curriedAction C P').obj c).mapIso (e m n).symm

omit [TensorCat.BimoduleCategory B C N] in
/-- The forward direction of the prescribed right lineator. -/
theorem pureRightLineator_hom (m : M) (n : N) (c : C) :
    (pureRightLineator e m n c).hom =
      H₀.map (μᵣ (b.functor.obj m) n c) ≫ (e m (n ⊙ᵣ c)).hom ≫
        δᵣ (R.functor.obj m) n c ≫ ((e m n).inv ⊵ᵣ c) :=
  rfl

variable {e}

/-- The inverses of a comparison are natural in the first variable. -/
theorem IsBalancedComparison.inv_naturality_left (he : IsBalancedComparison b R H₀ e)
    {m m' : M} (f : m ⟶ m') (n : N) :
    (R.functor.map f).app n ≫ (e m' n).inv =
      (e m n).inv ≫ H₀.map ((b.functor.map f).app n) := by
  rw [Iso.comp_inv_eq, Category.assoc, he.1 f n, Iso.inv_hom_id_assoc]

/-- The inverses of a comparison are natural in the second variable. -/
theorem IsBalancedComparison.inv_naturality_right (he : IsBalancedComparison b R H₀ e)
    (m : M) {n n' : N} (g : n ⟶ n') :
    (R.functor.obj m).map g ≫ (e m n').inv =
      (e m n).inv ≫ H₀.map ((b.functor.obj m).map g) := by
  rw [Iso.comp_inv_eq, Category.assoc, he.2.1 m g, Iso.inv_hom_id_assoc]

/-- The inverses of a comparison take the balancing of `R` to that of `b`. -/
theorem IsBalancedComparison.inv_balancing (he : IsBalancedComparison b R H₀ e)
    (m : M) (β : B) (n : N) :
    (R.balancing m β n).hom ≫ (e m (β ⊙ₗ n)).inv =
      (e (m ⊙ᵣ β) n).inv ≫ H₀.map (b.balancing m β n).hom := by
  rw [Iso.comp_inv_eq, Category.assoc, he.2.2 m β n, Iso.inv_hom_id_assoc]

omit [TensorCat.BimoduleCategory A B M] in
/-- The prescribed left lineators are natural in the first variable. -/
theorem pureLeftLineator_naturality_left (he : IsBalancedComparison b R H₀ e) (a : A)
    {m m' : M} (f : m ⟶ m') (n : N) :
    H₀.map (a ⊴ₗ (b.functor.map f).app n) ≫ (pureLeftLineator e a m' n).hom =
      (pureLeftLineator e a m n).hom ≫ (a ⊴ₗ H₀.map ((b.functor.map f).app n)) := by
  have h1 := congrArg H₀.map (μₗ_naturality_right (b.functor.flip.obj n) a f)
  have h2 := he.1 (a ⊴ₗ f) n
  have h3 := δₗ_naturality_right (R.functor.flip.obj n) a f
  have h4 : (a ⊴ₗ (R.functor.map f).app n) ≫ (a ⊴ₗ (e m' n).inv) =
      (a ⊴ₗ (e m n).inv) ≫ (a ⊴ₗ H₀.map ((b.functor.map f).app n)) := by
    rw [← MonoidalLeftAction.actionHomRight_comp, ← MonoidalLeftAction.actionHomRight_comp,
      he.inv_naturality_left f n]
  dsimp only [Functor.flip_obj_map, Functor.flip_obj_obj] at h1 h3
  simp only [Functor.map_comp] at h1
  rw [pureLeftLineator_hom, pureLeftLineator_hom]
  simp only [Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, h4]

/-- The prescribed left lineators are natural in the second variable. -/
theorem pureLeftLineator_naturality_right (hb : b.IsBimoduleBalanced A C)
    (hR : R.IsBimoduleBalanced A C) (he : IsBalancedComparison b R H₀ e) (a : A) (m : M)
    {n n' : N} (g : n ⟶ n') :
    H₀.map (a ⊴ₗ (b.functor.obj m).map g) ≫ (pureLeftLineator e a m n').hom =
      (pureLeftLineator e a m n).hom ≫ (a ⊴ₗ H₀.map ((b.functor.obj m).map g)) := by
  have h1 := congrArg H₀.map (μₗ_naturality_snd hb a m g)
  have h2 := he.2.1 (a ⊙ₗ m) g
  have h3 := hR.1 a m g
  have h4 : (a ⊴ₗ (R.functor.obj m).map g) ≫ (a ⊴ₗ (e m n').inv) =
      (a ⊴ₗ (e m n).inv) ≫ (a ⊴ₗ H₀.map ((b.functor.obj m).map g)) := by
    rw [← MonoidalLeftAction.actionHomRight_comp, ← MonoidalLeftAction.actionHomRight_comp,
      he.inv_naturality_right m g]
  simp only [Functor.map_comp] at h1
  rw [pureLeftLineator_hom, pureLeftLineator_hom]
  simp only [Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, h4]

/-- The prescribed left lineators commute with the balancing of `b`. -/
theorem pureLeftLineator_balancing (hb : b.IsBimoduleBalanced A C)
    (hR : R.IsBimoduleBalanced A C) (he : IsBalancedComparison b R H₀ e) (a : A) (m : M)
    (β : B) (n : N) :
    H₀.map (a ⊴ₗ (b.balancing m β n).hom) ≫ (pureLeftLineator e a m (β ⊙ₗ n)).hom =
      (pureLeftLineator e a (m ⊙ᵣ β) n).hom ≫ (a ⊴ₗ H₀.map (b.balancing m β n).hom) := by
  have h1 := congrArg H₀.map (μₗ_balancing hb a m β n)
  have h2 := he.2.2 (a ⊙ₗ m) β n
  have h3 := he.1 (TensorCat.BimoduleCategory.middleAssocIso a m β).inv n
  have h4 := hR.2.2.2.1 a m β n
  have h5 : (R.functor.map (TensorCat.BimoduleCategory.middleAssocIso a m β).inv).app n ≫
      (R.functor.map (TensorCat.BimoduleCategory.middleAssocIso a m β).hom).app n = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id]
    rfl
  have h6 : (a ⊴ₗ (R.balancing m β n).hom) ≫ (a ⊴ₗ (e m (β ⊙ₗ n)).inv) =
      (a ⊴ₗ (e (m ⊙ᵣ β) n).inv) ≫ (a ⊴ₗ H₀.map (b.balancing m β n).hom) := by
    rw [← MonoidalLeftAction.actionHomRight_comp, ← MonoidalLeftAction.actionHomRight_comp,
      he.inv_balancing m β n]
  simp only [Functor.map_comp] at h1
  rw [pureLeftLineator_hom, pureLeftLineator_hom]
  simp only [Category.assoc]
  rw [← reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, reassoc_of% h4, reassoc_of% h5, h6]

/-- The prescribed right lineators are natural in the first variable. -/
theorem pureRightLineator_naturality_left (hb : b.IsBimoduleBalanced A C)
    (hR : R.IsBimoduleBalanced A C) (he : IsBalancedComparison b R H₀ e) {m m' : M}
    (f : m ⟶ m') (n : N) (c : C) :
    H₀.map ((b.functor.map f).app n ⊵ᵣ c) ≫ (pureRightLineator e m' n c).hom =
      (pureRightLineator e m n c).hom ≫ (H₀.map ((b.functor.map f).app n) ⊵ᵣ c) := by
  have h1 := congrArg H₀.map (μᵣ_naturality_fst hb f n c)
  have h2 := he.1 f (n ⊙ᵣ c)
  have h3 := hR.2.1 f n c
  have h4 : ((R.functor.map f).app n ⊵ᵣ c) ≫ ((e m' n).inv ⊵ᵣ c) =
      ((e m n).inv ⊵ᵣ c) ≫ (H₀.map ((b.functor.map f).app n) ⊵ᵣ c) := by
    rw [← MonoidalRightAction.comp_actionHomLeft, ← MonoidalRightAction.comp_actionHomLeft,
      he.inv_naturality_left f n]
  simp only [Functor.map_comp] at h1
  rw [pureRightLineator_hom, pureRightLineator_hom]
  simp only [Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, h4]

omit [TensorCat.BimoduleCategory B C N] in
/-- The prescribed right lineators are natural in the second variable. -/
theorem pureRightLineator_naturality_right (he : IsBalancedComparison b R H₀ e) (m : M)
    {n n' : N} (g : n ⟶ n') (c : C) :
    H₀.map ((b.functor.obj m).map g ⊵ᵣ c) ≫ (pureRightLineator e m n' c).hom =
      (pureRightLineator e m n c).hom ≫ (H₀.map ((b.functor.obj m).map g) ⊵ᵣ c) := by
  have h1 := congrArg H₀.map (μᵣ_naturality_left (b.functor.obj m) g c)
  have h2 := he.2.1 m (g ⊵ᵣ c)
  have h3 := δᵣ_naturality_left (R.functor.obj m) g c
  have h4 : ((R.functor.obj m).map g ⊵ᵣ c) ≫ ((e m n').inv ⊵ᵣ c) =
      ((e m n).inv ⊵ᵣ c) ≫ (H₀.map ((b.functor.obj m).map g) ⊵ᵣ c) := by
    rw [← MonoidalRightAction.comp_actionHomLeft, ← MonoidalRightAction.comp_actionHomLeft,
      he.inv_naturality_right m g]
  simp only [Functor.map_comp] at h1
  rw [pureRightLineator_hom, pureRightLineator_hom]
  simp only [Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, h4]

/-- The prescribed right lineators commute with the balancing of `b`. -/
theorem pureRightLineator_balancing (hb : b.IsBimoduleBalanced A C)
    (hR : R.IsBimoduleBalanced A C) (he : IsBalancedComparison b R H₀ e) (m : M) (β : B)
    (n : N) (c : C) :
    H₀.map ((b.balancing m β n).hom ⊵ᵣ c) ≫ (pureRightLineator e m (β ⊙ₗ n) c).hom =
      (pureRightLineator e (m ⊙ᵣ β) n c).hom ≫ (H₀.map (b.balancing m β n).hom ⊵ᵣ c) := by
  have h1 := congrArg H₀.map (μᵣ_balancing hb m β n c)
  have h2 := he.2.1 m (TensorCat.BimoduleCategory.middleAssocIso β n c).inv
  have h3 := he.2.2 m β (n ⊙ᵣ c)
  have h4 := hR.2.2.2.2 m β n c
  have h6 : ((R.balancing m β n).hom ⊵ᵣ c) ≫ ((e m (β ⊙ₗ n)).inv ⊵ᵣ c) =
      ((e (m ⊙ᵣ β) n).inv ⊵ᵣ c) ≫ (H₀.map (b.balancing m β n).hom ⊵ᵣ c) := by
    rw [← MonoidalRightAction.comp_actionHomLeft, ← MonoidalRightAction.comp_actionHomLeft,
      he.inv_balancing m β n]
  simp only [Functor.map_comp] at h1
  rw [pureRightLineator_hom, pureRightLineator_hom]
  simp only [Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, reassoc_of% h4, h6]

end comparison

section locallyPresentable


variable {k : Type u} [Field k]
variable {A B C : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [Category.{u} B]
  [MonoidalCategory B] [Category.{u} C] [MonoidalCategory C]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [TensorCat.BimoduleCategory A B M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N] [TensorCat.BimoduleCategory B C N]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction A P] [MonoidalRightAction C P] [TensorCat.BimoduleCategory A C P]
variable {P' : Type (u + 1)} [Category.{u} P'] [Preadditive P'] [Linear k P']
  [MonoidalLeftAction A P'] [MonoidalRightAction C P'] [TensorCat.BimoduleCategory A C P']
variable {b : TensorCat.BalancedFunctor k B M N P}
  [∀ n : N, Functor.LeftLinear (b.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (b.functor.obj m) C]
  {R : TensorCat.BalancedFunctor k B M N P'}
  [∀ n : N, Functor.LeftLinear (R.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (R.functor.obj m) C]
  {H₀ : P ⥤ P'}

variable {e : ∀ (m : M) (n : N), H₀.obj ((b.functor.obj m).obj n) ≅ (R.functor.obj m).obj n}

variable (e) in
/-- On a relative Deligne–Kelly tensor product `b : M × N → P` of bimodule categories, the
left lineators that a comparison `e m n : H₀ (b (m, n)) ≅ R (m, n)` with a balanced functor
`R` of bimodule categories prescribes at the objects `b (m, n)` extend to a natural family
of isomorphisms `H₀ (a ⊙ₗ q) ≅ a ⊙ₗ H₀ q` on all of `P`. -/
theorem exists_leftLineator (hU : IsRelativeDeligneKellyProduct k b)
    [IsLocallyPresentable.{u} P'] (hb : b.IsBimoduleBalanced A C)
    (hR : R.IsBimoduleBalanced A C) (hH : IsCocontinuousLinear k H₀)
    (hPl : ∀ a : A, IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction A P).obj a))
    (hP'l : ∀ a : A, IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction A P').obj a))
    (he : IsBalancedComparison b R H₀ e) (a : A) :
    ∃ t : ∀ q : P, H₀.obj (a ⊙ₗ q) ≅ a ⊙ₗ H₀.obj q,
      (∀ {q q' : P} (f : q ⟶ q'), H₀.map (a ⊴ₗ f) ≫ (t q').hom = (t q).hom ≫ (a ⊴ₗ H₀.map f)) ∧
        ∀ (m : M) (n : N), (t ((b.functor.obj m).obj n)).hom = (pureLeftLineator e a m n).hom := by
  have := hU.isEquivalence P'
  let Φ := postcompBalanced k P' b hU.isCocontinuousBilinear
  let ε : b.postcomp ((MonoidalLeftAction.curriedAction A P).obj a ⋙ H₀)
        ((hPl a).comp k hH).isRightExactLinear ≅
      b.postcomp (H₀ ⋙ (MonoidalLeftAction.curriedAction A P').obj a)
        (hH.comp k (hP'l a)).isRightExactLinear :=
    TensorCat.BalancedFunctor.isoMk
      (NatIso.ofComponents
        (fun m => NatIso.ofComponents (fun n => pureLeftLineator e a m n)
          (fun g => pureLeftLineator_naturality_right hb hR he a m g))
        (fun f => by
          ext n
          exact pureLeftLineator_naturality_left he a f n))
      (fun m β n => pureLeftLineator_balancing hb hR he a m β n)
  let θ := Φ.preimageIso
    (X := ⟨(MonoidalLeftAction.curriedAction A P).obj a ⋙ H₀, (hPl a).comp k hH⟩)
    (Y := ⟨H₀ ⋙ (MonoidalLeftAction.curriedAction A P').obj a, hH.comp k (hP'l a)⟩)
    (ObjectProperty.isoMk _ ε)
  refine ⟨fun q => ((cocontinuousLinear k P P').ι.mapIso θ).app q,
    fun f => ((cocontinuousLinear k P P').ι.mapIso θ).hom.naturality f, fun m n => ?_⟩
  have h := Φ.map_preimage
    (X := ⟨(MonoidalLeftAction.curriedAction A P).obj a ⋙ H₀, (hPl a).comp k hH⟩)
    (Y := ⟨H₀ ⋙ (MonoidalLeftAction.curriedAction A P').obj a, hH.comp k (hP'l a)⟩)
    (ObjectProperty.isoMk _ ε).hom
  exact congrArg (fun t => (t.hom.natTrans.app m).app n) h

variable (e) in
/-- On a relative Deligne–Kelly tensor product `b : M × N → P` of bimodule categories, the
right lineators that a comparison `e m n : H₀ (b (m, n)) ≅ R (m, n)` with a balanced functor
`R` of bimodule categories prescribes at the objects `b (m, n)` extend to a natural family
of isomorphisms `H₀ (q ⊙ᵣ c) ≅ H₀ q ⊙ᵣ c` on all of `P`. -/
theorem exists_rightLineator (hU : IsRelativeDeligneKellyProduct k b)
    [IsLocallyPresentable.{u} P'] (hb : b.IsBimoduleBalanced A C)
    (hR : R.IsBimoduleBalanced A C) (hH : IsCocontinuousLinear k H₀)
    (hPr : ∀ c : C, IsCocontinuousLinear k ((MonoidalRightAction.curriedAction C P).obj c))
    (hP'r : ∀ c : C, IsCocontinuousLinear k ((MonoidalRightAction.curriedAction C P').obj c))
    (he : IsBalancedComparison b R H₀ e) (c : C) :
    ∃ t : ∀ q : P, H₀.obj (q ⊙ᵣ c) ≅ H₀.obj q ⊙ᵣ c,
      (∀ {q q' : P} (f : q ⟶ q'), H₀.map (f ⊵ᵣ c) ≫ (t q').hom = (t q).hom ≫ (H₀.map f ⊵ᵣ c)) ∧
        ∀ (m : M) (n : N),
          (t ((b.functor.obj m).obj n)).hom = (pureRightLineator e m n c).hom := by
  have := hU.isEquivalence P'
  let Φ := postcompBalanced k P' b hU.isCocontinuousBilinear
  let ε : b.postcomp ((MonoidalRightAction.curriedAction C P).obj c ⋙ H₀)
        ((hPr c).comp k hH).isRightExactLinear ≅
      b.postcomp (H₀ ⋙ (MonoidalRightAction.curriedAction C P').obj c)
        (hH.comp k (hP'r c)).isRightExactLinear :=
    TensorCat.BalancedFunctor.isoMk
      (NatIso.ofComponents
        (fun m => NatIso.ofComponents (fun n => pureRightLineator e m n c)
          (fun g => pureRightLineator_naturality_right he m g c))
        (fun f => by
          ext n
          exact pureRightLineator_naturality_left hb hR he f n c))
      (fun m β n => pureRightLineator_balancing hb hR he m β n c)
  let θ := Φ.preimageIso
    (X := ⟨(MonoidalRightAction.curriedAction C P).obj c ⋙ H₀, (hPr c).comp k hH⟩)
    (Y := ⟨H₀ ⋙ (MonoidalRightAction.curriedAction C P').obj c, hH.comp k (hP'r c)⟩)
    (ObjectProperty.isoMk _ ε)
  refine ⟨fun q => ((cocontinuousLinear k P P').ι.mapIso θ).app q,
    fun f => ((cocontinuousLinear k P P').ι.mapIso θ).hom.naturality f, fun m n => ?_⟩
  have h := Φ.map_preimage
    (X := ⟨(MonoidalRightAction.curriedAction C P).obj c ⋙ H₀, (hPr c).comp k hH⟩)
    (Y := ⟨H₀ ⋙ (MonoidalRightAction.curriedAction C P').obj c, hH.comp k (hP'r c)⟩)
    (ObjectProperty.isoMk _ ε).hom
  exact congrArg (fun t => (t.hom.natTrans.app m).app n) h

end locallyPresentable

end PrTensorLemmas
