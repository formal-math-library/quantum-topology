/-
Families of cocontinuous balanced functors, and the bifunctors through which they factor.
-/
import Canon.Lemmas.PrTensor.Bimodule
import Canon.Lemmas.PrTensor.RelativeProductGenerators
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Families of balanced functors out of a relative Deligne–Kelly tensor product

Let `U : M × N → Q` be a relative Deligne–Kelly tensor product, and let a category `A`
parametrise cocontinuous balanced functors `Φ a : M × N → P`, cocontinuously and linearly
in `a` at every pair `(m, n)`. Then the family factors through `U` by one functor of two
variables `A × Q → P` that is cocontinuous and linear in each variable.

* `PrTensorLemmas.exists_natIso_balanced`: natural balanced families of isomorphisms on the
  objects `U (m, n)` extend to natural isomorphisms.
* `PrTensorLemmas.isIso_of_isIso_balanced`: a transformation of cocontinuous linear functors
  that is invertible on the objects `U (m, n)` is invertible.
* `PrTensorLemmas.isCocontinuousLinear_colimit`: a colimit of cocontinuous linear functors is
  cocontinuous and linear.
* `PrTensorLemmas.exists_bifunctor_balanced`: the factorization of a family.
-/

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

universe u

section extension

variable {k : Type u} [Field k]
variable {B : Type (u + 1)} [Category.{u} B] [MonoidalCategory B]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalRightAction B M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N]
variable {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  [IsLocallyPresentable.{u} P]
variable {U : TensorCat.BalancedFunctor k B M N Q}

/-- A transformation between cocontinuous linear functors on a relative Deligne–Kelly tensor
product that is invertible at the objects `U (m, n)` is invertible. -/
theorem isIso_of_isIso_balanced (hU : IsRelativeDeligneKellyProduct k U) {H H' : Q ⥤ P}
    (hH : IsCocontinuousLinear k H) (hH' : IsCocontinuousLinear k H') (γ : H ⟶ H')
    (h : ∀ (m : M) (n : N), IsIso (γ.app ((U.functor.obj m).obj n))) : IsIso γ := by
  have := hU.isEquivalence P
  let Φ := postcompBalanced k P U hU.isCocontinuousBilinear
  let g : (⟨H, hH⟩ : (cocontinuousLinear k Q P).FullSubcategory) ⟶ ⟨H', hH'⟩ :=
    ObjectProperty.homMk γ
  have h₁ : IsIso (Φ.map g).hom.natTrans := by
    have h₂ : ∀ m, IsIso ((Φ.map g).hom.natTrans.app m) := fun m => by
      have h₃ : ∀ n, IsIso (((Φ.map g).hom.natTrans.app m).app n) := fun n => h m n
      exact NatIso.isIso_of_isIso_app _
    exact NatIso.isIso_of_isIso_app _
  have h₄ : IsIso (Φ.map g) := by
    let e := TensorCat.BalancedFunctor.isoMk (asIso (Φ.map g).hom.natTrans) (Φ.map g).hom.comm
    exact (ObjectProperty.isoMk _ e).isIso_hom
  have : IsIso g := isIso_of_reflects_iso g Φ
  exact (cocontinuousLinear k Q P).ι.map_isIso g

/-- A natural balanced family of isomorphisms at the objects `U (m, n)` extends to a natural
isomorphism of cocontinuous linear functors. -/
theorem exists_natIso_balanced (hU : IsRelativeDeligneKellyProduct k U) {H H' : Q ⥤ P}
    (hH : IsCocontinuousLinear k H) (hH' : IsCocontinuousLinear k H')
    (θ : ∀ (m : M) (n : N), H.obj ((U.functor.obj m).obj n) ≅ H'.obj ((U.functor.obj m).obj n))
    (hθ₁ : ∀ (m : M) {n n' : N} (g : n ⟶ n'), H.map ((U.functor.obj m).map g) ≫ (θ m n').hom =
      (θ m n).hom ≫ H'.map ((U.functor.obj m).map g))
    (hθ₂ : ∀ {m m' : M} (f : m ⟶ m') (n : N), H.map ((U.functor.map f).app n) ≫ (θ m' n).hom =
      (θ m n).hom ≫ H'.map ((U.functor.map f).app n))
    (hθ₃ : ∀ (m : M) (b : B) (n : N), H.map (U.balancing m b n).hom ≫ (θ m (b ⊙ₗ n)).hom =
      (θ (m ⊙ᵣ b) n).hom ≫ H'.map (U.balancing m b n).hom) :
    ∃ e : H ≅ H', ∀ (m : M) (n : N), e.hom.app ((U.functor.obj m).obj n) = (θ m n).hom := by
  obtain ⟨γ, hγ⟩ := hU.exists_natTrans_balanced hH hH' (fun m n => (θ m n).hom) hθ₁ hθ₂ hθ₃
  have := isIso_of_isIso_balanced hU hH hH' γ fun m n => by rw [hγ]; infer_instance
  exact ⟨asIso γ, hγ⟩

end extension

section colimits

variable {k : Type u} [Field k]
variable {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
variable {J : Type u} [Category.{u} J] [HasColimitsOfShape J P]

/-- A colimit of cocontinuous linear functors is cocontinuous and linear. -/
theorem isCocontinuousLinear_colimit (Φ : J ⥤ Q ⥤ P)
    (h : ∀ j, IsCocontinuousLinear k (Φ.obj j)) : IsCocontinuousLinear k (colimit Φ) := by
  have hext : ∀ {x : Q} {y : P} (f g : (colimit Φ).obj x ⟶ y),
      (∀ j, (colimit.ι Φ j).app x ≫ f = (colimit.ι Φ j).app x ≫ g) → f = g := fun {x y} f g H =>
    (isColimitOfPreserves ((evaluation Q P).obj x) (colimit.isColimit Φ)).hom_ext H
  have hadd : (colimit Φ).Additive := ⟨fun {x y f g} => hext _ _ fun j => by
    have := (h j).1
    simp only [Preadditive.comp_add, ← NatTrans.naturality, Functor.map_add,
      Preadditive.add_comp]⟩
  refine ⟨hadd, ⟨fun {x y} f r => hext _ _ fun j => by
    have := (h j).2.1
    simp only [Linear.comp_smul, ← NatTrans.naturality, Functor.map_smul, Linear.smul_comp]⟩, ?_⟩
  refine ⟨fun {K} _ => ?_⟩
  have hflip : PreservesColimitsOfShape K Φ.flip := ⟨fun {F} => ⟨fun {c} hc =>
    ⟨evaluationJointlyReflectsColimits _ fun j => by
      have := (h j).2.2
      exact isColimitOfPreserves (Φ.obj j) hc⟩⟩⟩
  have : PreservesColimitsOfSize.{u, u} (colim : (J ⥤ P) ⥤ P) :=
    colimConstAdj.leftAdjoint_preservesColimits
  let e : Φ.flip ⋙ colim ≅ colimit Φ := (colimitIsoFlipCompColim Φ).symm
  exact preservesColimitsOfShape_of_natIso e

end colimits

section families

variable {k : Type u} [Field k]
variable {A : Type (u + 1)} [Category.{u} A] [Preadditive A] [Linear k A]
variable {B : Type (u + 1)} [Category.{u} B] [MonoidalCategory B]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalRightAction B M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N]
variable {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  [IsLocallyPresentable.{u} P]
variable {U : TensorCat.BalancedFunctor k B M N Q}

/-- The value of a family of balanced functors at a pair of objects, as a functor of the
parameter. -/
def balancedFamilyValue (Φ : A ⥤ (cocontinuousBalanced k B M N P).FullSubcategory) (m : M)
    (n : N) : A ⥤ P where
  obj a := ((Φ.obj a).obj.functor.obj m).obj n
  map f := ((Φ.map f).hom.natTrans.app m).app n
  map_id a := by rw [Φ.map_id]; rfl
  map_comp f g := by rw [Φ.map_comp]; rfl

/-- A family of cocontinuous balanced functors `Φ a : M × N → P` whose values are cocontinuous
and linear in `a` factors through a relative Deligne–Kelly tensor product `U : M × N → Q` by
a functor of two variables `A × Q → P`, cocontinuous and linear in each variable, with
isomorphisms `v a m n` at the objects `U (m, n)` that are natural in the three variables and
take the balancing of `U` to that of `Φ a`. -/
theorem exists_bifunctor_balanced (hU : IsRelativeDeligneKellyProduct k U)
    (Φ : A ⥤ (cocontinuousBalanced k B M N P).FullSubcategory)
    (hΦ : ∀ (m : M) (n : N), IsCocontinuousLinear k (balancedFamilyValue Φ m n)) :
    ∃ (L : A ⥤ Q ⥤ P) (v : ∀ (a : A) (m : M) (n : N),
        (L.obj a).obj ((U.functor.obj m).obj n) ≅ ((Φ.obj a).obj.functor.obj m).obj n),
      IsCocontinuousBilinear k L ∧
      (∀ {a a' : A} (f : a ⟶ a') (m : M) (n : N),
        (L.map f).app ((U.functor.obj m).obj n) ≫ (v a' m n).hom =
          (v a m n).hom ≫ ((Φ.map f).hom.natTrans.app m).app n) ∧
      (∀ (a : A) {m m' : M} (f : m ⟶ m') (n : N),
        (L.obj a).map ((U.functor.map f).app n) ≫ (v a m' n).hom =
          (v a m n).hom ≫ ((Φ.obj a).obj.functor.map f).app n) ∧
      (∀ (a : A) (m : M) {n n' : N} (g : n ⟶ n'),
        (L.obj a).map ((U.functor.obj m).map g) ≫ (v a m n').hom =
          (v a m n).hom ≫ ((Φ.obj a).obj.functor.obj m).map g) ∧
      ∀ (a : A) (m : M) (b : B) (n : N),
        (L.obj a).map (U.balancing m b n).hom ≫ (v a m (b ⊙ₗ n)).hom =
          (v a (m ⊙ᵣ b) n).hom ≫ ((Φ.obj a).obj.balancing m b n).hom := by
  have := hU.isEquivalence P
  let R := postcompBalanced k P U hU.isCocontinuousBilinear
  let L₀ : A ⥤ (cocontinuousLinear k Q P).FullSubcategory := Φ ⋙ R.inv
  let ε : L₀ ⋙ R ≅ Φ :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft Φ R.asEquivalence.counitIso ≪≫
      Functor.rightUnitor Φ
  let L : A ⥤ Q ⥤ P := L₀ ⋙ (cocontinuousLinear k Q P).ι
  let v : ∀ (a : A) (m : M) (n : N),
      (L.obj a).obj ((U.functor.obj m).obj n) ≅ ((Φ.obj a).obj.functor.obj m).obj n := fun a m n =>
    ((TensorCat.BalancedFunctor.functorIso
      ((cocontinuousBalanced k B M N P).ι.mapIso (ε.app a))).app m).app n
  have hv : ∀ {a a' : A} (f : a ⟶ a') (m : M) (n : N),
      (L.map f).app ((U.functor.obj m).obj n) ≫ (v a' m n).hom =
        (v a m n).hom ≫ ((Φ.map f).hom.natTrans.app m).app n := fun f m n =>
    congrArg (fun t => (t.hom.natTrans.app m).app n) (ε.hom.naturality f)
  have hfst : ∀ (a : A) {m m' : M} (f : m ⟶ m') (n : N),
      (L.obj a).map ((U.functor.map f).app n) ≫ (v a m' n).hom =
        (v a m n).hom ≫ ((Φ.obj a).obj.functor.map f).app n := fun a _ _ f n =>
    congrArg (fun t => t.app n) ((ε.hom.app a).hom.natTrans.naturality f)
  have hsnd : ∀ (a : A) (m : M) {n n' : N} (g : n ⟶ n'),
      (L.obj a).map ((U.functor.obj m).map g) ≫ (v a m n').hom =
        (v a m n).hom ≫ ((Φ.obj a).obj.functor.obj m).map g := fun a m _ _ g =>
    ((ε.hom.app a).hom.natTrans.app m).naturality g
  have hbal : ∀ (a : A) (m : M) (b : B) (n : N),
      (L.obj a).map (U.balancing m b n).hom ≫ (v a m (b ⊙ₗ n)).hom =
        (v a (m ⊙ᵣ b) n).hom ≫ ((Φ.obj a).obj.balancing m b n).hom := fun a m b n =>
    (ε.hom.app a).hom.comm m b n
  have hL : ∀ a, IsCocontinuousLinear k (L.obj a) := fun a => (L₀.obj a).property
  have hev : ∀ (m : M) (n : N), IsCocontinuousLinear k
      (L ⋙ (evaluation Q P).obj ((U.functor.obj m).obj n)) := fun m n => by
    obtain ⟨ha, hl, hc⟩ := hΦ m n
    let e : balancedFamilyValue Φ m n ≅ L ⋙ (evaluation Q P).obj ((U.functor.obj m).obj n) :=
      (NatIso.ofComponents (fun a => v a m n) fun f => hv f m n).symm
    exact ⟨Functor.additive_of_iso e, Functor.linear_of_iso k e,
      preservesColimits_of_natIso e⟩
  have hmap : ∀ {a a' : A} (σ : L.obj a ⟶ L.obj a') (f : a ⟶ a'),
      (∀ (m : M) (n : N),
        σ.app ((U.functor.obj m).obj n) = (L.map f).app ((U.functor.obj m).obj n)) →
      L.map f = σ := fun σ f h =>
    hU.natTrans_ext (hL _) (hL _) _ _ fun m n => (h m n).symm
  have hadd : L.Additive := ⟨fun {a a' f g} => hmap _ _ fun m n => by
    have := (hev m n).1
    exact ((L ⋙ (evaluation Q P).obj ((U.functor.obj m).obj n)).map_add (f := f) (g := g)).symm⟩
  have hlin : L.Linear k := ⟨fun {a a'} f r => hmap _ _ fun m n => by
    have := (hev m n).2.1
    exact ((L ⋙ (evaluation Q P).obj ((U.functor.obj m).obj n)).map_smul r f).symm⟩
  obtain ⟨κ, hκ, hP⟩ := IsLocallyPresentable.exists_cardinal.{u} P
  have hcolim : HasColimitsOfSize.{u, u} P := inferInstance
  have hpres : PreservesColimitsOfSize.{u, u} L := by
    refine ⟨fun {J} _ => ⟨fun {K} => ⟨fun {t} ht => ?_⟩⟩⟩
    let θ : colimit (K ⋙ L) ⟶ L.obj t.pt := colimit.desc (K ⋙ L) (L.mapCocone t)
    have hθ : IsIso θ := isIso_of_isIso_balanced hU
      (isCocontinuousLinear_colimit _ fun j => hL (K.obj j)) (hL t.pt) θ fun m n => by
        have := (hev m n).2.2
        have h₁ := isColimitOfPreserves ((evaluation Q P).obj ((U.functor.obj m).obj n))
          (colimit.isColimit (K ⋙ L))
        have h₂ := isColimitOfPreserves (L ⋙ (evaluation Q P).obj ((U.functor.obj m).obj n)) ht
        have e : θ.app ((U.functor.obj m).obj n) = (h₁.coconePointUniqueUpToIso h₂).hom :=
          h₁.hom_ext fun j => by
            rw [IsColimit.comp_coconePointUniqueUpToIso_hom]
            exact congrArg (fun s => s.app ((U.functor.obj m).obj n))
              (colimit.ι_desc (L.mapCocone t) j)
        rw [e]
        infer_instance
    have : IsIso ((colimit.isColimit (K ⋙ L)).desc (L.mapCocone t)) := hθ
    exact ⟨IsColimit.ofPointIso (colimit.isColimit (K ⋙ L))⟩
  refine ⟨L, v, ⟨hL, fun q => ⟨⟨fun {a a' f g} => ?_⟩, ⟨fun {a a'} f r => ?_⟩, ?_⟩⟩,
    hv, hfst, hsnd, hbal⟩
  · exact congrArg (fun s => s.app q) (L.map_add (f := f) (g := g))
  · exact congrArg (fun s => s.app q) (L.map_smul r f)
  · change PreservesColimitsOfSize.{u, u} (L ⋙ (evaluation Q P).obj q)
    infer_instance

end families

end PrTensorLemmas
