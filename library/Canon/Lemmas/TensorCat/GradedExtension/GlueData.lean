/-
Products of bimodule categories with associativity isomorphisms that satisfy the pentagon.
-/
import Canon.Lemmas.GroupCohomology.TrivialCup
import Canon.Lemmas.TensorCat.Dual.BimoduleEquivalence
import Canon.Lemmas.TensorCat.Picard.EquivalenceProduct
import Canon.TensorCat.GradedExtension.PentagonDefect

/-!
# Gluing data

A lift with pentagon defect zero gives, after the associativity isomorphisms are rescaled by a
cochain, bimodule categories indexed by the group with products, associativity isomorphisms that
satisfy the pentagon exactly and an identification of the trivial one with `C`.

* `TensorCat.GluingData M`: such data on the bimodule categories `M g`.
* `TensorCat.BrauerPicardPresentation.IsPentagonDefect.exists_gluingData`: they exist when the
  defect is zero.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u t v₁ u₁

variable {k : Type w} [Field k]

/-- The left action is linear in the morphism. -/
theorem FinBimodCat.leftAction_smul {C D : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C D)
    (r : k) (c : C.carrier) {m n : M.carrier} (f : m ⟶ n) : c ⊴ₗ (r • f) = r • c ⊴ₗ f :=
  (M.leftAction_bilinear.1 c).2.1.map_smul f r

/-- The right action is linear in the morphism. -/
theorem FinBimodCat.rightAction_smul {C D : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C D)
    (r : k) {m n : M.carrier} (f : m ⟶ n) (d : D.carrier) : (r • f) ⊵ᵣ d = r • f ⊵ᵣ d :=
  (M.rightAction_bilinear.1 d).2.1.map_smul f r

namespace BimodClass.AssocIso

variable {C : FinTensorCat.{w, v, u} k} {M₁ M₂ M₃ M₁₂ M₂₃ X : FinBimodCat k C C}
  {cP : FinBimodCat.Composite M₁ M₂ M₁₂} {cX : FinBimodCat.Composite M₁₂ M₃ X}
  {cQ : FinBimodCat.Composite M₂ M₃ M₂₃} {cY : FinBimodCat.Composite M₁ M₂₃ X}

/-- An associativity isomorphism multiplied by a nonzero scalar. -/
def smul (r : kˣ) (a : BimodClass.AssocIso cP cX cQ cY) : BimodClass.AssocIso cP cX cQ cY where
  iso m n x := ⟨(r : k) • (a.iso m n x).hom, ((r⁻¹ : kˣ) : k) • (a.iso m n x).inv, by simp, by simp⟩
  iso_naturality f g h := by simp only [Linear.comp_smul, Linear.smul_comp, a.iso_naturality]
  iso_balancing_left := by simp [a.iso_balancing_left]
  iso_balancing_right := by simp [a.iso_balancing_right]
  iso_left := by simp [X.leftAction_smul, a.iso_left]
  iso_right := by simp [X.rightAction_smul, a.iso_right]

@[simp]
theorem smul_iso_hom (r : kˣ) (a : BimodClass.AssocIso cP cX cQ cY) (m : M₁.carrier)
    (n : M₂.carrier) (x : M₃.carrier) :
    ((a.smul r).iso m n x).hom = (r : k) • (a.iso m n x).hom :=
  rfl

end BimodClass.AssocIso

/-- Bimodule categories over `C` indexed by `G` with products in the degrees of the products,
associativity isomorphisms that satisfy the pentagon, and `C` as the one of degree one. -/
structure GluingData {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]
    (comp : G → FinBimodCat k C C) where
  /-- The products. -/
  prod {g h m : G} : g * h = m → FinBimodCat.Composite (comp g) (comp h) (comp m)
  /-- The associativity isomorphisms. -/
  assoc {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl) (p' : gh * l = m)
    (q' : g * hl = m) : BimodClass.AssocIso (prod p) (prod p') (prod q) (prod q')
  /-- They satisfy the pentagon. -/
  pentagon {g h l n gh hl ln ghl hln m : G} (p₁ : g * h = gh) (p₂ : h * l = hl)
    (p₃ : l * n = ln) (p₄ : gh * l = ghl) (p₅ : g * hl = ghl) (p₆ : hl * n = hln)
    (p₇ : h * ln = hln) (p₈ : ghl * n = m) (p₉ : gh * ln = m) (p₁₀ : g * hln = m)
    (u : (comp g).carrier) (v : (comp h).carrier) (r : (comp l).carrier) (s : (comp n).carrier) :
    ((assoc p₄ p₃ p₈ p₉).iso (((prod p₁).functor.functor.obj u).obj v) r s).hom ≫
        ((assoc p₁ p₇ p₉ p₁₀).iso u v (((prod p₃).functor.functor.obj r).obj s)).hom =
      ((prod p₈).functor.functor.map ((assoc p₁ p₂ p₄ p₅).iso u v r).hom).app s ≫
        ((assoc p₅ p₆ p₈ p₁₀).iso u (((prod p₂).functor.functor.obj v).obj r) s).hom ≫
          ((prod p₁₀).functor.functor.obj u).map ((assoc p₂ p₃ p₆ p₇).iso v r s).hom
  /-- The identification of `C` with the category of degree one. -/
  unit : FinBimodCat.regular C ⟶ comp 1
  /-- It is an equivalence. -/
  unit_isEquivalence : unit.toFunctor.IsEquivalence

variable {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G]
variable {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P]
variable {S : BrauerPicardPresentation k C P} {T : MonoidalFunctor (Discrete G) P}

/-- A cocycle of degree four whose class is zero is the differential of a cochain. -/
theorem exists_eq_coboundary_four {z : groupCohomology.cocycles (unitsModule k G) 4}
    (hz : groupCohomology.π (unitsModule k G) 4 z = 0) :
    ∃ γ : G → G → G → kˣ, ∀ g h l n : G,
      Additive.toMul (α := kˣ)
          (groupCohomology.iCocycles (unitsModule k G) 4 z ![g, h, l, n]) =
        γ h l n * (γ (g * h) l n)⁻¹ * γ g (h * l) n * (γ g h (l * n))⁻¹ * γ g h l := by
  have key := groupCohomology.TrivialCup.π_eq_zero_iff z
  rw [CochainComplex.prev_nat_succ] at key
  obtain ⟨b, hb⟩ := key.1 hz
  refine ⟨fun g h l => Additive.toMul (α := kˣ) (b ![g, h, l]), fun g h l n => ?_⟩
  have hd : groupCohomology.iCocycles (unitsModule k G) 4 z =
      inhomogeneousCochains.d (unitsModule k G) 3 b := by
    rw [← hb]
    have h := ConcreteCategory.congr_hom
      ((groupCohomology.inhomogeneousCochains (unitsModule k G)).toCycles_i 3 4) b
    rwa [groupCohomology.inhomogeneousCochains.d_def] at h
  rw [hd]
  erw [inhomogeneousCochains.d_hom_apply]
  rw [Fin.sum_univ_four]
  have e₀ : (fun i : Fin 3 => ![g, h, l, n] i.succ) = ![h, l, n] := by
    funext i; fin_cases i <;> rfl
  have e₁ : Fin.contractNth (0 : Fin 4) (· * ·) ![g, h, l, n] = ![g * h, l, n] := by
    funext i; fin_cases i <;> rfl
  have e₂ : Fin.contractNth (1 : Fin 4) (· * ·) ![g, h, l, n] = ![g, h * l, n] := by
    funext i; fin_cases i <;> rfl
  have e₃ : Fin.contractNth (2 : Fin 4) (· * ·) ![g, h, l, n] = ![g, h, l * n] := by
    funext i; fin_cases i <;> rfl
  have e₄ : Fin.contractNth (3 : Fin 4) (· * ·) ![g, h, l, n] = ![g, h, l] := by
    funext i; fin_cases i <;> rfl
  rw [e₀, e₁, e₂, e₃, e₄]
  have s₁ : ∀ x : Additive kˣ, (-1 : ULift.{w} ℤ) ^ (1 : ℕ) • x = -x := fun x => by simp
  have s₂ : ∀ x : Additive kˣ, (-1 : ULift.{w} ℤ) ^ (2 : ℕ) • x = x := fun x => by simp
  change Additive.toMul (α := kˣ) (b ![h, l, n] + _) = _
  simp [pow_succ, mul_comm, mul_left_comm]

/-- A lift with pentagon defect zero gives gluing data whose products are carried by the
tensorators from those of the presentation. -/
theorem BrauerPicardPresentation.IsPentagonDefect.exists_gluingData
    (hT : S.IsPentagonDefect T 0) :
    ∃ Γ : GluingData (fun g : G => (brauerPicardClass k C).toBimod (S.obj (T.obj ⟨g⟩))),
      ∀ {g h m : G} (p : g * h = m),
        (S.tensor (T.obj ⟨g⟩) (T.obj ⟨h⟩)).IsInduced (Γ.prod p) (𝟙 _) (𝟙 _)
          (S.map ((Functor.Monoidal.μIso T.toFunctor ⟨g⟩ ⟨h⟩).hom ≫
            eqToHom (congrArg (fun j => T.obj ⟨j⟩) p))) := by
  obtain ⟨t, a, z, hz, hind, hpent⟩ := hT
  obtain ⟨γ, hγ⟩ := exists_eq_coboundary_four hz
  obtain ⟨F, -, hF⟩ := S.exists_unit
  obtain ⟨J, ⟨η₁⟩, ⟨η₂⟩⟩ := FinBimodCat.exists_inverse_of_isEquivalence F hF
  have hJ : J.toFunctor.IsEquivalence := Functor.IsEquivalence.mk' F.toFunctor
    (FinBimodCat.toFunctorIso η₂).symm (FinBimodCat.toFunctorIso η₁)
  let ε := (Functor.Monoidal.εIso T.toFunctor).hom
  refine ⟨{
    prod := fun {g h m} p => t p
    assoc := fun {g h l gh hl m} p q p' q' => (a p q p' q').smul (γ g h l)
    pentagon := fun {g h l n gh hl ln ghl hln m} p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ u v r s => ?_
    unit := J ≫ S.map ε
    unit_isEquivalence := ?_ }, fun p => hind p⟩
  · obtain ⟨_, _, -⟩ := (t p₈).functor.isRightExactBilinear.2 s
    obtain ⟨_, _, -⟩ := (t p₁₀).functor.isRightExactBilinear.1 u
    have h₈ : ∀ {x y : _} (c : k) (f : x ⟶ y),
        ((t p₈).functor.functor.map (c • f)).app s =
          c • ((t p₈).functor.functor.map f).app s := fun c f =>
      ((t p₈).functor.functor.flip.obj s).map_smul c f
    simp only [BimodClass.AssocIso.smul_iso_hom, h₈, Functor.map_smul, Linear.smul_comp,
      Linear.comp_smul, smul_smul, hpent p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ u v r s, hγ]
    subst p₁ p₂ p₃
    congr 1
    simp only [Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp
  · have := (S.map_isEquiv ε).2
    change (J.toFunctor ⋙ (S.map ε).toFunctor).IsEquivalence
    infer_instance

end TensorCat

end
