import Canon.Other.Proofs.HigherCategory.TensorMorita.RelativeTensor
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The linear category of balanced pairs

For a right action of `C` on `M` and a left action on `N`, pairs `(m, n)` are the objects of a
linear category in which a morphism from `(m, n)` to `(m', n')` is a class of triples
`(c, m ⟶ m' ⊙ᵣ c, c ⊙ₗ n ⟶ n')`, bilinear in the two morphisms and natural in `c`. The pairing
`M ⥤ N ⥤ BalancedPair` is the universal balanced bifunctor into a linear category.

See more: D. Tambara, J. Algebra 241 (2001), Section 1.
-/

open CategoryTheory MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

/-- A pair of objects of a right and of a left `C`-module category, as an object of the linear
category of balanced pairs. -/
structure BalancedPair (k : Type w) (C : Type u₁) (M : Type u₂) (N : Type u₃) where
  /-- The object of the right module category. -/
  fst : M
  /-- The object of the left module category. -/
  snd : N

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]

namespace BalancedPair

/-- A representative of a morphism of balanced pairs. -/
abbrev Representative (x y : BalancedPair k C M N) :=
  Σ c : C, (x.fst ⟶ y.fst ⊙ᵣ c) × (c ⊙ₗ x.snd ⟶ y.snd)

/-- The relations between representatives: bilinearity, and naturality in the object of `C`. -/
inductive Relation (x y : BalancedPair k C M N) : (Representative x y →₀ k) → Prop
  | add_left (c : C) (f f' : x.fst ⟶ y.fst ⊙ᵣ c) (g : c ⊙ₗ x.snd ⟶ y.snd) :
      Relation x y (Finsupp.single ⟨c, f + f', g⟩ 1 - Finsupp.single ⟨c, f, g⟩ 1 -
        Finsupp.single ⟨c, f', g⟩ 1)
  | add_right (c : C) (f : x.fst ⟶ y.fst ⊙ᵣ c) (g g' : c ⊙ₗ x.snd ⟶ y.snd) :
      Relation x y (Finsupp.single ⟨c, f, g + g'⟩ 1 - Finsupp.single ⟨c, f, g⟩ 1 -
        Finsupp.single ⟨c, f, g'⟩ 1)
  | smul_left (c : C) (r : k) (f : x.fst ⟶ y.fst ⊙ᵣ c) (g : c ⊙ₗ x.snd ⟶ y.snd) :
      Relation x y (Finsupp.single ⟨c, r • f, g⟩ 1 - Finsupp.single ⟨c, f, g⟩ r)
  | smul_right (c : C) (r : k) (f : x.fst ⟶ y.fst ⊙ᵣ c) (g : c ⊙ₗ x.snd ⟶ y.snd) :
      Relation x y (Finsupp.single ⟨c, f, r • g⟩ 1 - Finsupp.single ⟨c, f, g⟩ r)
  | natural {c c' : C} (φ : c ⟶ c') (f : x.fst ⟶ y.fst ⊙ᵣ c) (g : c' ⊙ₗ x.snd ⟶ y.snd) :
      Relation x y (Finsupp.single ⟨c', f ≫ y.fst ⊴ᵣ φ, g⟩ 1 -
        Finsupp.single ⟨c, f, φ ⊵ₗ x.snd ≫ g⟩ 1)

/-- The span of the relations. -/
noncomputable def relations (x y : BalancedPair k C M N) : Submodule k (Representative x y →₀ k) :=
  Submodule.span k {z | Relation x y z}

/-- The morphisms of balanced pairs. -/
abbrev Hom' (x y : BalancedPair k C M N) :=
  (Representative x y →₀ k) ⧸ relations x y

instance : Quiver (BalancedPair k C M N) where
  Hom := Hom'

noncomputable instance (x y : BalancedPair k C M N) : AddCommGroup (x ⟶ y) :=
  inferInstanceAs (AddCommGroup (Hom' x y))

noncomputable instance (x y : BalancedPair k C M N) : Module k (x ⟶ y) :=
  inferInstanceAs (Module k (Hom' x y))

variable {x y z : BalancedPair k C M N}

/-- The class of a representative. -/
noncomputable def homMk (c : C) (f : x.fst ⟶ y.fst ⊙ᵣ c) (g : c ⊙ₗ x.snd ⟶ y.snd) : (x ⟶ y) :=
  Submodule.Quotient.mk (Finsupp.single ⟨c, f, g⟩ 1)

theorem mkQ_single (c : C) (f : x.fst ⟶ y.fst ⊙ᵣ c) (g : c ⊙ₗ x.snd ⟶ y.snd) (r : k) :
    (relations x y).mkQ (Finsupp.single ⟨c, f, g⟩ r) = r • homMk c f g := by
  rw [homMk, ← Submodule.Quotient.mk_smul, Finsupp.smul_single_one]
  rfl

theorem mkQ_eq_zero {z : Representative x y →₀ k} (h : Relation x y z) :
    (relations x y).mkQ z = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span h)

theorem homMk_add_left (c : C) (f f' : x.fst ⟶ y.fst ⊙ᵣ c) (g : c ⊙ₗ x.snd ⟶ y.snd) :
    homMk c (f + f') g = homMk c f g + homMk c f' g := by
  have := mkQ_eq_zero (Relation.add_left c f f' g)
  rwa [map_sub, map_sub, mkQ_single, mkQ_single, mkQ_single, one_smul, one_smul, one_smul,
    sub_sub, sub_eq_zero] at this

theorem homMk_add_right (c : C) (f : x.fst ⟶ y.fst ⊙ᵣ c) (g g' : c ⊙ₗ x.snd ⟶ y.snd) :
    homMk c f (g + g') = homMk c f g + homMk c f g' := by
  have := mkQ_eq_zero (Relation.add_right c f g g')
  rwa [map_sub, map_sub, mkQ_single, mkQ_single, mkQ_single, one_smul, one_smul, one_smul,
    sub_sub, sub_eq_zero] at this

theorem homMk_smul_left (c : C) (r : k) (f : x.fst ⟶ y.fst ⊙ᵣ c) (g : c ⊙ₗ x.snd ⟶ y.snd) :
    homMk c (r • f) g = r • homMk c f g := by
  have := mkQ_eq_zero (Relation.smul_left c r f g)
  rwa [map_sub, mkQ_single, mkQ_single, one_smul, sub_eq_zero] at this

theorem homMk_smul_right (c : C) (r : k) (f : x.fst ⟶ y.fst ⊙ᵣ c) (g : c ⊙ₗ x.snd ⟶ y.snd) :
    homMk c f (r • g) = r • homMk c f g := by
  have := mkQ_eq_zero (Relation.smul_right c r f g)
  rwa [map_sub, mkQ_single, mkQ_single, one_smul, sub_eq_zero] at this

/-- A morphism of `C` may be moved from one half of a representative to the other. -/
theorem homMk_natural {c c' : C} (φ : c ⟶ c') (f : x.fst ⟶ y.fst ⊙ᵣ c)
    (g : c' ⊙ₗ x.snd ⟶ y.snd) : homMk c' (f ≫ y.fst ⊴ᵣ φ) g = homMk c f (φ ⊵ₗ x.snd ≫ g) := by
  have := mkQ_eq_zero (Relation.natural φ f g)
  rwa [map_sub, mkQ_single, mkQ_single, one_smul, one_smul, sub_eq_zero] at this

/-- Linear maps out of the morphisms agree if they agree on representatives. -/
theorem linearMap_ext {V : Type*} [AddCommGroup V] [Module k V] {φ ψ : (x ⟶ y) →ₗ[k] V}
    (h : ∀ c f g, φ (homMk c f g) = ψ (homMk c f g)) : φ = ψ :=
  Submodule.linearMap_qext _ (Finsupp.lhom_ext fun ⟨c, f, g⟩ r ↦ by
    simpa only [LinearMap.comp_apply, mkQ_single, map_smul] using congrArg (r • ·) (h c f g))

/-- Every morphism lies in a submodule containing the classes of representatives. -/
theorem induction {p : (x ⟶ y) → Prop} (zero : p 0) (add : ∀ a b, p a → p b → p (a + b))
    (mk : ∀ c f g (r : k), p (r • homMk c f g)) (a : (x ⟶ y)) : p a := by
  obtain ⟨a, rfl⟩ := (relations x y).mkQ_surjective a
  induction a using Finsupp.induction_linear with
  | zero => simpa using zero
  | add a b ha hb => simpa using add _ _ ha hb
  | single q r =>
    obtain ⟨c, f, g⟩ := q
    rw [mkQ_single]
    exact mk c f g r

section Lift

variable {V : Type*} [AddCommGroup V] [Module k V]
  (F : ∀ c : C, (x.fst ⟶ y.fst ⊙ᵣ c) →ₗ[k] (c ⊙ₗ x.snd ⟶ y.snd) →ₗ[k] V)
  (hF : ∀ (c c' : C) (φ : c ⟶ c') (f : x.fst ⟶ y.fst ⊙ᵣ c) (g : c' ⊙ₗ x.snd ⟶ y.snd),
    F c' (f ≫ y.fst ⊴ᵣ φ) g = F c f (φ ⊵ₗ x.snd ≫ g))

/-- The linear map out of the morphisms given by a natural family of bilinear maps. -/
noncomputable def lift : (x ⟶ y) →ₗ[k] V :=
  (relations x y).liftQ (Finsupp.linearCombination k fun q ↦ F q.1 q.2.1 q.2.2) <| by
    refine Submodule.span_le.2 fun q hq ↦ ?_
    cases hq <;> simp [hF]

@[simp]
theorem lift_mk (c : C) (f : x.fst ⟶ y.fst ⊙ᵣ c) (g : c ⊙ₗ x.snd ⟶ y.snd) :
    lift F hF (homMk c f g) = F c f g := by
  exact (Finsupp.linearCombination_single k _ _).trans (one_smul k _)

end Lift

section Category

variable [∀ c : C, (MonoidalRightAction.actionRight M c).Additive]
  [∀ c : C, (MonoidalRightAction.actionRight M c).Linear k]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Additive]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Linear k]

omit [Linear k M] [∀ c : C, (MonoidalRightAction.actionRight M c).Linear k] in
theorem actionHomLeft_add {m m' : M} (f f' : m ⟶ m') (c : C) :
    (f + f') ⊵ᵣ c = f ⊵ᵣ c + f' ⊵ᵣ c :=
  (MonoidalRightAction.actionRight M c).map_add

omit [∀ c : C, (MonoidalRightAction.actionRight M c).Additive] in
theorem actionHomLeft_smul {m m' : M} (r : k) (f : m ⟶ m') (c : C) :
    (r • f) ⊵ᵣ c = r • f ⊵ᵣ c :=
  Functor.map_smul (MonoidalRightAction.actionRight M c) r f

omit [Linear k N] [∀ c : C, (MonoidalLeftAction.actionLeft N c).Linear k] in
theorem actionHomRight_add {n n' : N} (c : C) (g g' : n ⟶ n') :
    c ⊴ₗ (g + g') = c ⊴ₗ g + c ⊴ₗ g' :=
  (MonoidalLeftAction.actionLeft N c).map_add

omit [∀ c : C, (MonoidalLeftAction.actionLeft N c).Additive] in
theorem actionHomRight_smul {n n' : N} (r : k) (c : C) (g : n ⟶ n') :
    c ⊴ₗ (r • g) = r • c ⊴ₗ g :=
  Functor.map_smul (MonoidalLeftAction.actionLeft N c) r g

/-- The composite of two representatives, the second as a bilinear map in its two halves. -/
noncomputable def compRepr (c : C) (f : x.fst ⟶ y.fst ⊙ᵣ c) (g : c ⊙ₗ x.snd ⟶ y.snd) :
    (y ⟶ z) →ₗ[k] (x ⟶ z) :=
  lift (fun c' ↦ LinearMap.mk₂ k
      (fun f' g' ↦ homMk (c' ⊗ c) (f ≫ f' ⊵ᵣ c ≫ (αᵣ z.fst c' c).inv)
        ((αₗ c' c x.snd).hom ≫ c' ⊴ₗ g ≫ g'))
      (fun f₁ f₂ g' ↦ by
        simp [actionHomLeft_add, Preadditive.comp_add, Preadditive.add_comp, homMk_add_left])
      (fun r f' g' ↦ by
        simp [actionHomLeft_smul, Linear.comp_smul, Linear.smul_comp, homMk_smul_left])
      (fun f' g₁ g₂ ↦ by simp [Preadditive.comp_add, homMk_add_right])
      (fun r f' g' ↦ by simp [Linear.comp_smul, homMk_smul_right]))
    (fun c₁ c₂ φ f' g' ↦ by
      simp only [LinearMap.mk₂_apply]
      have hg : (φ ▷ c) ⊵ₗ x.snd ≫ (αₗ c₂ c x.snd).hom ≫ c₂ ⊴ₗ g ≫ g' =
          (αₗ c₁ c x.snd).hom ≫ c₁ ⊴ₗ g ≫ φ ⊵ₗ y.snd ≫ g' := by
        rw [MonoidalLeftAction.whiskerRight_actionHomLeft, Category.assoc, Category.assoc,
          Iso.inv_hom_id_assoc, MonoidalLeftAction.action_exchange_assoc]
      rw [← hg, ← homMk_natural]
      simp only [Category.assoc, MonoidalRightAction.comp_actionHomLeft,
        MonoidalRightAction.actionHomRight_whiskerRight, Iso.inv_hom_id_assoc])

omit [∀ c : C, (MonoidalLeftAction.actionLeft N c).Additive]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Linear k] in
theorem compRepr_mk (c : C) (f : x.fst ⟶ y.fst ⊙ᵣ c) (g : c ⊙ₗ x.snd ⟶ y.snd) (c' : C)
    (f' : y.fst ⟶ z.fst ⊙ᵣ c') (g' : c' ⊙ₗ y.snd ⟶ z.snd) :
    compRepr c f g (homMk c' f' g') = homMk (c' ⊗ c) (f ≫ f' ⊵ᵣ c ≫ (αᵣ z.fst c' c).inv)
      ((αₗ c' c x.snd).hom ≫ c' ⊴ₗ g ≫ g') :=
  by simp only [compRepr, lift_mk, LinearMap.mk₂_apply]

/-- Composition of morphisms of balanced pairs, as a bilinear map. -/
noncomputable def compHom : (x ⟶ y) →ₗ[k] (y ⟶ z) →ₗ[k] (x ⟶ z) :=
  lift (fun c ↦ LinearMap.mk₂ k (fun f g ↦ compRepr c f g)
      (fun f₁ f₂ g ↦ linearMap_ext fun c' f' g' ↦ by
        simp [compRepr_mk, Preadditive.add_comp, homMk_add_left])
      (fun r f g ↦ linearMap_ext fun c' f' g' ↦ by
        simp [compRepr_mk, Linear.smul_comp, homMk_smul_left])
      (fun f g₁ g₂ ↦ linearMap_ext fun c' f' g' ↦ by
        simp [compRepr_mk, actionHomRight_add, Preadditive.comp_add, Preadditive.add_comp,
          homMk_add_right])
      (fun r f g ↦ linearMap_ext fun c' f' g' ↦ by
        simp [compRepr_mk, actionHomRight_smul, Linear.comp_smul, Linear.smul_comp,
          homMk_smul_right]))
    (fun c₁ c₂ φ f g ↦ linearMap_ext fun c' f' g' ↦ by
      simp only [LinearMap.mk₂_apply, compRepr_mk]
      have hf : (f ≫ f' ⊵ᵣ c₁ ≫ (αᵣ z.fst c' c₁).inv) ≫ z.fst ⊴ᵣ (c' ◁ φ) =
          (f ≫ y.fst ⊴ᵣ φ) ≫ f' ⊵ᵣ c₂ ≫ (αᵣ z.fst c' c₂).inv := by
        simp only [Category.assoc, MonoidalRightAction.whiskerRight_actionHomLeft,
          Iso.inv_hom_id_assoc]
        rw [MonoidalRightAction.action_exchange_assoc]
      rw [← hf, homMk_natural]
      simp only [MonoidalLeftAction.whiskerLeft_actionHomLeft,
        MonoidalLeftAction.actionHomRight_comp, Category.assoc, Iso.inv_hom_id_assoc])

theorem compHom_mk (c : C) (f : x.fst ⟶ y.fst ⊙ᵣ c) (g : c ⊙ₗ x.snd ⟶ y.snd) (c' : C)
    (f' : y.fst ⟶ z.fst ⊙ᵣ c') (g' : c' ⊙ₗ y.snd ⟶ z.snd) :
    compHom (homMk c f g) (homMk c' f' g') = homMk (c' ⊗ c) (f ≫ f' ⊵ᵣ c ≫ (αᵣ z.fst c' c).inv)
      ((αₗ c' c x.snd).hom ≫ c' ⊴ₗ g ≫ g') := by
  simp only [compHom, lift_mk, LinearMap.mk₂_apply, compRepr_mk]

/-- A pair of morphisms, as a morphism of balanced pairs. -/
noncomputable def pair (f : x.fst ⟶ y.fst) (g : x.snd ⟶ y.snd) : (x ⟶ y) :=
  homMk (𝟙_ C) (f ≫ (ρᵣ y.fst).inv) ((λₗ x.snd).hom ≫ g)

theorem compHom_pair_mk (f : x.fst ⟶ y.fst) (g : x.snd ⟶ y.snd) (c : C)
    (f' : y.fst ⟶ z.fst ⊙ᵣ c) (g' : c ⊙ₗ y.snd ⟶ z.snd) :
    compHom (pair f g) (homMk c f' g') = homMk c (f ≫ f') (c ⊴ₗ g ≫ g') := by
  rw [pair, compHom_mk]
  have hg : (αₗ c (𝟙_ C) x.snd).hom ≫ c ⊴ₗ ((λₗ x.snd).hom ≫ g) ≫ g' =
      (ρ_ c).hom ⊵ₗ x.snd ≫ c ⊴ₗ g ≫ g' := by
    simp only [MonoidalLeftAction.rightUnitor_actionHom, MonoidalLeftAction.actionHomRight_comp,
      Category.assoc]
  rw [hg, ← homMk_natural]
  congr 1
  simp only [Category.assoc, MonoidalRightAction.actionHom_rightUnitor, Iso.inv_hom_id_assoc,
    ← MonoidalRightAction.actionUnitIso_hom_naturality]

theorem compHom_mk_pair (c : C) (f : x.fst ⟶ y.fst ⊙ᵣ c) (g : c ⊙ₗ x.snd ⟶ y.snd)
    (f' : y.fst ⟶ z.fst) (g' : y.snd ⟶ z.snd) :
    compHom (homMk c f g) (pair f' g') = homMk c (f ≫ f' ⊵ᵣ c) (g ≫ g') := by
  rw [pair, compHom_mk]
  have hg : (αₗ (𝟙_ C) c x.snd).hom ≫ 𝟙_ C ⊴ₗ g ≫ (λₗ y.snd).hom ≫ g' =
      (λ_ c).hom ⊵ₗ x.snd ≫ g ≫ g' := by
    rw [MonoidalLeftAction.leftUnitor_actionHom, Category.assoc,
      MonoidalLeftAction.actionUnitIso_hom_naturality_assoc]
  rw [hg, ← homMk_natural]
  congr 1
  simp only [Category.assoc, MonoidalRightAction.comp_actionHomLeft,
    MonoidalRightAction.actionHom_leftUnitor, Iso.inv_hom_id_assoc,
    MonoidalRightAction.inv_hom_actionHomLeft, Category.comp_id]

theorem compHom_pair_pair (f : x.fst ⟶ y.fst) (g : x.snd ⟶ y.snd) (f' : y.fst ⟶ z.fst)
    (g' : y.snd ⟶ z.snd) : compHom (pair f g) (pair f' g') = pair (f ≫ f') (g ≫ g') := by
  have h : pair f' g' = homMk (𝟙_ C) (f' ≫ (ρᵣ z.fst).inv) ((λₗ y.snd).hom ≫ g') := rfl
  rw [h, compHom_pair_mk, pair, Category.assoc,
    ← MonoidalLeftAction.actionUnitIso_hom_naturality_assoc]

theorem compHom_id (a : (x ⟶ y)) : compHom a (pair (𝟙 y.fst) (𝟙 y.snd)) = a :=
  LinearMap.congr_fun (f := compHom.flip (pair (𝟙 y.fst) (𝟙 y.snd))) (g := LinearMap.id)
    (linearMap_ext fun c f g ↦ by simp [compHom_mk_pair]) a

theorem id_compHom (a : (x ⟶ y)) : compHom (pair (𝟙 x.fst) (𝟙 x.snd)) a = a :=
  LinearMap.congr_fun (f := compHom (pair (𝟙 x.fst) (𝟙 x.snd))) (g := LinearMap.id)
    (linearMap_ext fun c f g ↦ by simp [compHom_pair_mk]) a

theorem compHom_assoc {t : BalancedPair k C M N} (a : (x ⟶ y)) (b : (y ⟶ z)) (d : (z ⟶ t)) :
    compHom (compHom a b) d = compHom a (compHom b d) := by
  induction a using induction with
  | zero => simp
  | add a a' h h' => simp [h, h']
  | mk c₁ f₁ g₁ r =>
    induction b using induction with
    | zero => simp
    | add a a' h h' => simp only [map_add, LinearMap.add_apply, h, h']
    | mk c₂ f₂ g₂ r₂ =>
      induction d using induction with
      | zero => simp
      | add a a' h h' => simp only [map_add, h, h']
      | mk c₃ f₃ g₃ r₃ =>
        simp only [map_smul, LinearMap.smul_apply, compHom_mk]
        have hg : (αₗ (c₃ ⊗ c₂) c₁ x.snd).hom ≫ (c₃ ⊗ c₂) ⊴ₗ g₁ ≫
              (αₗ c₃ c₂ y.snd).hom ≫ c₃ ⊴ₗ g₂ ≫ g₃ =
            (α_ c₃ c₂ c₁).hom ⊵ₗ x.snd ≫ (αₗ c₃ (c₂ ⊗ c₁) x.snd).hom ≫
              c₃ ⊴ₗ ((αₗ c₂ c₁ x.snd).hom ≫ c₂ ⊴ₗ g₁ ≫ g₂) ≫ g₃ := by
          simp only [MonoidalLeftAction.tensor_actionHomRight,
            MonoidalLeftAction.actionHomRight_comp, Category.assoc, Iso.inv_hom_id_assoc,
            MonoidalLeftAction.associator_actionHom_assoc]
        have hα : (αᵣ t.fst c₃ c₂).inv ⊵ᵣ c₁ ≫ (αᵣ t.fst (c₃ ⊗ c₂) c₁).inv ≫
            t.fst ⊴ᵣ (α_ c₃ c₂ c₁).hom =
              (αᵣ (t.fst ⊙ᵣ c₃) c₂ c₁).inv ≫ (αᵣ t.fst c₃ (c₂ ⊗ c₁)).inv := by
          rw [← cancel_mono ((αᵣ t.fst c₃ (c₂ ⊗ c₁)).hom ≫ (αᵣ (t.fst ⊙ᵣ c₃) c₂ c₁).hom)]
          simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
            MonoidalRightAction.actionHom_associator,
            MonoidalRightAction.inv_hom_actionHomLeft]
        rw [hg, ← homMk_natural]
        congr 4
        simp only [Category.assoc, MonoidalRightAction.comp_actionHomLeft,
          MonoidalRightAction.actionHomLeft_tensor, Iso.inv_hom_id_assoc, hα]

noncomputable instance : Category (BalancedPair k C M N) where
  id x := pair (𝟙 x.fst) (𝟙 x.snd)
  comp a b := compHom a b
  id_comp := id_compHom
  comp_id := compHom_id
  assoc := compHom_assoc

noncomputable instance : Preadditive (BalancedPair k C M N) where
  homGroup _ _ := inferInstance
  add_comp _ _ _ a a' b := LinearMap.map_add₂ compHom a a' b
  comp_add _ _ _ a b b' := map_add (compHom a) b b'

noncomputable instance : Linear k (BalancedPair k C M N) where
  homModule _ _ := inferInstance
  smul_comp _ _ _ r a b := LinearMap.map_smul₂ compHom r a b
  comp_smul _ _ _ a r b := map_smul (compHom a) r b

theorem comp_def (a : x ⟶ y) (b : y ⟶ z) : a ≫ b = compHom a b :=
  rfl

theorem id_def : 𝟙 x = pair (𝟙 x.fst) (𝟙 x.snd) :=
  rfl

variable (k C M N) in
/-- The pairing functor from `M` and `N` to balanced pairs. -/
@[simps]
noncomputable def pairing : M ⥤ N ⥤ BalancedPair k C M N where
  obj m :=
    { obj := fun n ↦ ⟨m, n⟩
      map := fun g ↦ pair (𝟙 m) g
      map_id := fun _ ↦ rfl
      map_comp := fun g g' ↦ by
        rw [comp_def, compHom_pair_pair, Category.id_comp] }
  map f :=
    { app := fun n ↦ pair f (𝟙 n)
      naturality := fun _ _ g ↦ by
        simp only [comp_def, compHom_pair_pair, Category.id_comp, Category.comp_id] }
  map_id _ := rfl
  map_comp f f' := by
    ext n
    simp only [NatTrans.comp_app, comp_def, compHom_pair_pair, Category.comp_id]

variable (k) in
/-- The balancing of the pairing. -/
noncomputable def balanceHom (m : M) (c : C) (n : N) :
    (⟨m ⊙ᵣ c, n⟩ : BalancedPair k C M N) ⟶ ⟨m, c ⊙ₗ n⟩ :=
  homMk c (𝟙 _) (𝟙 _)

theorem pair_comp_pair (f : x.fst ⟶ y.fst) (g : x.snd ⟶ y.snd) (f' : y.fst ⟶ z.fst)
    (g' : y.snd ⟶ z.snd) :
    (pair f g : x ⟶ y) ≫ (pair f' g' : y ⟶ z) = (pair (f ≫ f') (g ≫ g') : x ⟶ z) :=
  compHom_pair_pair f g f' g'

theorem pair_comp_homMk (f : x.fst ⟶ y.fst) (g : x.snd ⟶ y.snd) (c : C)
    (f' : y.fst ⟶ z.fst ⊙ᵣ c) (g' : c ⊙ₗ y.snd ⟶ z.snd) :
    (pair f g : x ⟶ y) ≫ (homMk c f' g' : y ⟶ z) =
      (homMk c (f ≫ f') (c ⊴ₗ g ≫ g') : x ⟶ z) :=
  compHom_pair_mk f g c f' g'

theorem homMk_comp_pair (c : C) (f : x.fst ⟶ y.fst ⊙ᵣ c) (g : c ⊙ₗ x.snd ⟶ y.snd)
    (f' : y.fst ⟶ z.fst) (g' : y.snd ⟶ z.snd) :
    (homMk c f g : x ⟶ y) ≫ (pair f' g' : y ⟶ z) =
      (homMk c (f ≫ f' ⊵ᵣ c) (g ≫ g') : x ⟶ z) :=
  compHom_mk_pair c f g f' g'

theorem homMk_comp_homMk (c : C) (f : x.fst ⟶ y.fst ⊙ᵣ c) (g : c ⊙ₗ x.snd ⟶ y.snd) (c' : C)
    (f' : y.fst ⟶ z.fst ⊙ᵣ c') (g' : c' ⊙ₗ y.snd ⟶ z.snd) :
    (homMk c f g : x ⟶ y) ≫ (homMk c' f' g' : y ⟶ z) =
      (homMk (c' ⊗ c) (f ≫ f' ⊵ᵣ c ≫ (αᵣ z.fst c' c).inv)
        ((αₗ c' c x.snd).hom ≫ c' ⊴ₗ g ≫ g') : x ⟶ z) :=
  compHom_mk c f g c' f' g'

/-- Every representative is a pair of morphisms around a balancing. -/
theorem homMk_eq_comp (c : C) (f : x.fst ⟶ y.fst ⊙ᵣ c) (g : c ⊙ₗ x.snd ⟶ y.snd) :
    (homMk c f g : x ⟶ y) = (pair f (𝟙 x.snd) : x ⟶ ⟨y.fst ⊙ᵣ c, x.snd⟩) ≫
      balanceHom k y.fst c x.snd ≫ (pair (𝟙 y.fst) g : ⟨y.fst, c ⊙ₗ x.snd⟩ ⟶ y) := by
  rw [balanceHom, homMk_comp_pair, pair_comp_homMk]
  simp only [Category.id_comp, Category.comp_id, MonoidalRightAction.id_actionHomLeft,
    MonoidalLeftAction.actionHomRight_id]

end Category

end BalancedPair

end Canon
