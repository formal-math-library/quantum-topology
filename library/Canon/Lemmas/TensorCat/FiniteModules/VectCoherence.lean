/-
Over vector spaces, natural transformations and natural isomorphisms are automatically
compatible with lineators and balancings.
-/
import Canon.Lemmas.TensorCat.FiniteModules.Presentation
import Canon.Lemmas.TensorCat.InducedFunctor
import Canon.Lemmas.TensorCat.RightExactLinear
import Mathlib.Algebra.Category.FGModuleCat.Basic

/-!
# Coherence over vector spaces

Let the monoidal category `FGModuleCat k` of finite-dimensional vector spaces act on
`k`-linear categories, by actions that are right exact and linear in each variable. Every
vector space is a finite direct sum of copies of the unit object, so a family of morphisms
that is natural in a vector space `V` is determined by its value at `V = k`
(`eq_of_natural_of_unit`), where the unit laws of lineators and balancings decide. Hence:

* `isBimoduleTransformation_of_natTrans`: every natural transformation between bimodule
  functors is a bimodule transformation;
* `isInducedFunctor_of_natIso`: a bimodule functor `H` is induced by `F` and `G` as soon as
  `H (b (m, n)) ≅ b' (F m, G n)` naturally.

The first lemmas of the file, valid over any monoidal categories, restate the naturality of
the balancing of a balanced functor in the acting object alone, and the naturality and the
unit law of the lineators of its functors of one variable.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

namespace TensorCat.FiniteModules

section Naturality

variable {k : Type w} [Field k]
variable {A B C : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
  [MonoidalCategory B] [Category.{v} C] [MonoidalCategory C]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N] [BimoduleCategory B C N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction A P] [MonoidalRightAction C P] [BimoduleCategory A C P]

/-- The balancing of a balanced functor is natural in the object moved across. -/
theorem balancing_naturality_middle (b : BalancedFunctor k B M N P) (m : M)
    {β β' : B} (g : β ⟶ β') (n : N) :
    (b.functor.map (m ⊴ᵣ g)).app n ≫ (b.balancing m β' n).hom =
      (b.balancing m β n).hom ≫ (b.functor.obj m).map (g ⊵ₗ n) := by
  have h := b.balancing_naturality (𝟙 m) g (𝟙 n)
  simpa using h

omit [BimoduleCategory A B M] in
/-- The left lineators of a functor of two variables are natural in the acting object. -/
theorem leftLineator_naturality_left (b : BalancedFunctor k B M N P)
    [∀ n : N, Functor.LeftLinear (b.functor.flip.obj n) A] {a a' : A} (f : a ⟶ a') (m : M)
    (n : N) :
    (b.functor.map (f ⊵ₗ m)).app n ≫ δₗ (b.functor.flip.obj n) a' m =
      δₗ (b.functor.flip.obj n) a m ≫ (f ⊵ₗ (b.functor.obj m).obj n) :=
  δₗ_naturality_left (b.functor.flip.obj n) f m

omit [BimoduleCategory A B M] in
/-- The left lineators of a functor of two variables at the unit object. -/
theorem leftLineator_unit (b : BalancedFunctor k B M N P)
    [∀ n : N, Functor.LeftLinear (b.functor.flip.obj n) A] (m : M) (n : N) :
    δₗ (b.functor.flip.obj n) (𝟙_ A) m ≫ (λₗ ((b.functor.obj m).obj n)).hom =
      (b.functor.map (λₗ m).hom).app n :=
  δₗ_unitality_hom (b.functor.flip.obj n) m

omit [BimoduleCategory B C N] in
/-- The right lineators of a functor of two variables are natural in the acting object. -/
theorem rightLineator_naturality_right (b : BalancedFunctor k B M N P)
    [∀ m : M, Functor.RightLinear (b.functor.obj m) C] (m : M) (n : N) {c c' : C}
    (f : c ⟶ c') :
    (b.functor.obj m).map (n ⊴ᵣ f) ≫ δᵣ (b.functor.obj m) n c' =
      δᵣ (b.functor.obj m) n c ≫ ((b.functor.obj m).obj n ⊴ᵣ f) :=
  δᵣ_naturality_right (b.functor.obj m) n f

omit [BimoduleCategory B C N] in
/-- The right lineators of a functor of two variables at the unit object. -/
theorem rightLineator_unit (b : BalancedFunctor k B M N P)
    [∀ m : M, Functor.RightLinear (b.functor.obj m) C] (m : M) (n : N) :
    δᵣ (b.functor.obj m) n (𝟙_ C) ≫ (ρᵣ ((b.functor.obj m).obj n)).hom =
      (b.functor.obj m).map (ρᵣ n).hom :=
  δᵣ_unitality_hom (b.functor.obj m) n

end Naturality

section Unit

variable {k : Type w} [Field k]
variable {L : Type (w + 1)} [Category.{w} L] [Preadditive L] [Linear k L]

/-- Two families of morphisms, both natural in a finite-dimensional vector space, from a
right exact linear functor to another functor agree as soon as they agree at the
one-dimensional space. -/
theorem eq_of_natural_of_unit {Φ Ψ : FGModuleCat.{w} k ⥤ L} (hΦ : IsRightExactLinear k Φ)
    (α β : ∀ V : FGModuleCat.{w} k, Φ.obj V ⟶ Ψ.obj V)
    (hα : ∀ {V V' : FGModuleCat.{w} k} (f : V ⟶ V'), Φ.map f ≫ α V' = α V ≫ Ψ.map f)
    (hβ : ∀ {V V' : FGModuleCat.{w} k} (f : V ⟶ V'), Φ.map f ≫ β V' = β V ≫ Ψ.map f)
    (h : α (𝟙_ (FGModuleCat.{w} k)) = β (𝟙_ (FGModuleCat.{w} k))) (V : FGModuleCat.{w} k) :
    α V = β V := by
  obtain ⟨hadd, -, hcolim⟩ := hΦ
  have key : (⟨α, fun _ _ f => hα f⟩ : Φ ⟶ Ψ) = ⟨β, fun _ _ f => hβ f⟩ :=
    natTrans_ext_of_app_ring h
  exact congrArg (fun t => t.app V) key

end Unit

section Transformation

variable {k : Type w} [Field k]
variable {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction (FGModuleCat.{w} k) M] [MonoidalRightAction (FGModuleCat.{w} k) M]
variable {N : Type (w + 1)} [Category.{w} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction (FGModuleCat.{w} k) N] [MonoidalRightAction (FGModuleCat.{w} k) N]

/-- Over finite-dimensional vector spaces every natural transformation between functors
that commute with the two actions is a bimodule transformation, provided the source functor
is right exact linear and the actions on the source category are right exact and linear in
each variable. -/
theorem isBimoduleTransformation_of_natTrans
    (hMl : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) M))
    (hMr : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M))
    {F G : M ⥤ N} [F.LeftLinear (FGModuleCat.{w} k)] [F.RightLinear (FGModuleCat.{w} k)]
    [G.LeftLinear (FGModuleCat.{w} k)] [G.RightLinear (FGModuleCat.{w} k)]
    (hF : IsRightExactLinear k F) (η : F ⟶ G) :
    IsBimoduleTransformation (FGModuleCat.{w} k) (FGModuleCat.{w} k) η := by
  constructor
  · intro c m
    refine eq_of_natural_of_unit
      (Φ := (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) M).flip.obj m ⋙ F)
      (Ψ := (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) N).flip.obj (G.obj m))
      ((hMl.2 m).comp hF)
      (fun V => δₗ F V m ≫ (V ⊴ₗ η.app m)) (fun V => η.app (V ⊙ₗ m) ≫ δₗ G V m) ?_ ?_ ?_ c
    · intro V V' f
      change F.map (f ⊵ₗ m) ≫ δₗ F V' m ≫ (V' ⊴ₗ η.app m) =
        (δₗ F V m ≫ (V ⊴ₗ η.app m)) ≫ (f ⊵ₗ G.obj m)
      rw [δₗ_naturality_left_assoc, Category.assoc, MonoidalLeftAction.action_exchange]
    · intro V V' f
      change F.map (f ⊵ₗ m) ≫ η.app (V' ⊙ₗ m) ≫ δₗ G V' m =
        (η.app (V ⊙ₗ m) ≫ δₗ G V m) ≫ (f ⊵ₗ G.obj m)
      rw [η.naturality_assoc, δₗ_naturality_left, Category.assoc]
    · change δₗ F (𝟙_ (FGModuleCat.{w} k)) m ≫ (𝟙_ (FGModuleCat.{w} k) ⊴ₗ η.app m) =
        η.app (𝟙_ (FGModuleCat.{w} k) ⊙ₗ m) ≫ δₗ G (𝟙_ (FGModuleCat.{w} k)) m
      rw [← cancel_mono (λₗ[FGModuleCat.{w} k] (G.obj m)).hom, Category.assoc, Category.assoc,
        δₗ_unitality_hom, ← MonoidalLeftAction.actionUnitIso_hom_naturality,
        δₗ_unitality_hom_assoc, η.naturality]
  · intro m d
    refine eq_of_natural_of_unit
      (Φ := (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M).flip.obj m ⋙ F)
      (Ψ := (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) N).flip.obj (G.obj m))
      ((hMr.2 m).comp hF)
      (fun V => δᵣ F m V ≫ (η.app m ⊵ᵣ V)) (fun V => η.app (m ⊙ᵣ V) ≫ δᵣ G m V) ?_ ?_ ?_ d
    · intro V V' f
      change F.map (m ⊴ᵣ f) ≫ δᵣ F m V' ≫ (η.app m ⊵ᵣ V') =
        (δᵣ F m V ≫ (η.app m ⊵ᵣ V)) ≫ (G.obj m ⊴ᵣ f)
      rw [δᵣ_naturality_right_assoc, Category.assoc, MonoidalRightAction.action_exchange]
    · intro V V' f
      change F.map (m ⊴ᵣ f) ≫ η.app (m ⊙ᵣ V') ≫ δᵣ G m V' =
        (η.app (m ⊙ᵣ V) ≫ δᵣ G m V) ≫ (G.obj m ⊴ᵣ f)
      rw [η.naturality_assoc, δᵣ_naturality_right, Category.assoc]
    · change δᵣ F m (𝟙_ (FGModuleCat.{w} k)) ≫ (η.app m ⊵ᵣ 𝟙_ (FGModuleCat.{w} k)) =
        η.app (m ⊙ᵣ 𝟙_ (FGModuleCat.{w} k)) ≫ δᵣ G m (𝟙_ (FGModuleCat.{w} k))
      rw [← cancel_mono (ρᵣ[FGModuleCat.{w} k] (G.obj m)).hom, Category.assoc, Category.assoc,
        δᵣ_unitality_hom, ← MonoidalRightAction.actionUnitIso_hom_naturality,
        δᵣ_unitality_hom_assoc, η.naturality]

end Transformation

section Induced

variable {k : Type w} [Field k]
variable {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction (FGModuleCat.{w} k) M] [MonoidalRightAction (FGModuleCat.{w} k) M]
  [BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) M]
variable {N : Type (w + 1)} [Category.{w} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction (FGModuleCat.{w} k) N] [MonoidalRightAction (FGModuleCat.{w} k) N]
  [BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) N]
variable {P : Type (w + 1)} [Category.{w} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction (FGModuleCat.{w} k) P] [MonoidalRightAction (FGModuleCat.{w} k) P]
  [BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) P]
variable {M' : Type (w + 1)} [Category.{w} M'] [Preadditive M'] [Linear k M']
  [MonoidalLeftAction (FGModuleCat.{w} k) M'] [MonoidalRightAction (FGModuleCat.{w} k) M']
  [BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) M']
variable {N' : Type (w + 1)} [Category.{w} N'] [Preadditive N'] [Linear k N']
  [MonoidalLeftAction (FGModuleCat.{w} k) N'] [MonoidalRightAction (FGModuleCat.{w} k) N']
  [BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) N']
variable {P' : Type (w + 1)} [Category.{w} P'] [Preadditive P'] [Linear k P']
  [MonoidalLeftAction (FGModuleCat.{w} k) P'] [MonoidalRightAction (FGModuleCat.{w} k) P']
  [BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) P']

/-- Over finite-dimensional vector spaces, a bimodule functor `H` is induced by the bimodule
functors `F` and `G`, with respect to balanced functors `b` and `b'` whose functors of one
variable are linear for the outer actions, as soon as there are isomorphisms
`H (b (m, n)) ≅ b' (F m, G n)` natural in `m` and `n`: their compatibility with the
balancings and with the lineators is automatic. The actions of vector spaces on the source
categories are assumed right exact and linear in each variable. -/
theorem isInducedFunctor_of_natIso
    (hMl : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) M))
    (hMr : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M))
    (hNr : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) N))
    (b : BalancedFunctor k (FGModuleCat.{w} k) M N P)
    [∀ n : N, Functor.LeftLinear (b.functor.flip.obj n) (FGModuleCat.{w} k)]
    [∀ m : M, Functor.RightLinear (b.functor.obj m) (FGModuleCat.{w} k)]
    (b' : BalancedFunctor k (FGModuleCat.{w} k) M' N' P')
    [∀ n : N', Functor.LeftLinear (b'.functor.flip.obj n) (FGModuleCat.{w} k)]
    [∀ m : M', Functor.RightLinear (b'.functor.obj m) (FGModuleCat.{w} k)]
    (F : BimoduleFunctor k (FGModuleCat.{w} k) (FGModuleCat.{w} k) M M')
    (G : BimoduleFunctor k (FGModuleCat.{w} k) (FGModuleCat.{w} k) N N')
    (H : BimoduleFunctor k (FGModuleCat.{w} k) (FGModuleCat.{w} k) P P')
    (e : ∀ (m : M) (n : N), H.toFunctor.obj ((b.functor.obj m).obj n) ≅
      (b'.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n))
    (he : ∀ {m m' : M} {n n' : N} (f : m ⟶ m') (g : n ⟶ n'),
      H.toFunctor.map ((b.functor.map f).app n ≫ (b.functor.obj m').map g) ≫ (e m' n').hom =
        (e m n).hom ≫ (b'.functor.map (F.toFunctor.map f)).app (G.toFunctor.obj n) ≫
          (b'.functor.obj (F.toFunctor.obj m')).map (G.toFunctor.map g)) :
    IsInducedFunctor b b' F G H := by
  have he₁ : ∀ {m m' : M} (f : m ⟶ m') (n : N),
      H.toFunctor.map ((b.functor.map f).app n) ≫ (e m' n).hom =
        (e m n).hom ≫ (b'.functor.map (F.toFunctor.map f)).app (G.toFunctor.obj n) := by
    intro m m' f n
    have h := he f (𝟙 n)
    simpa using h
  have he₂ : ∀ (m : M) {n n' : N} (g : n ⟶ n'),
      H.toFunctor.map ((b.functor.obj m).map g) ≫ (e m n').hom =
        (e m n).hom ≫ (b'.functor.obj (F.toFunctor.obj m)).map (G.toFunctor.map g) := by
    intro m n n' g
    have h := he (𝟙 m) g
    simpa using h
  refine ⟨e, he, ?_, ?_, ?_⟩
  · intro m β n
    refine eq_of_natural_of_unit
      (Φ := ((MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M).flip.obj m ⋙
        b.functor.flip.obj n) ⋙ H.toFunctor)
      (Ψ := (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) N').flip.obj
        (G.toFunctor.obj n) ⋙ b'.functor.obj (F.toFunctor.obj m))
      (((hMr.2 m).comp (b.isRightExactBilinear.2 n)).comp H.isRightExactLinear)
      (fun V => H.toFunctor.map (b.balancing m V n).hom ≫ (e m (V ⊙ₗ n)).hom ≫
        (b'.functor.obj (F.toFunctor.obj m)).map (δₗ G.toFunctor V n))
      (fun V => (e (m ⊙ᵣ V) n).hom ≫
        (b'.functor.map (δᵣ F.toFunctor m V)).app (G.toFunctor.obj n) ≫
          (b'.balancing (F.toFunctor.obj m) V (G.toFunctor.obj n)).hom) ?_ ?_ ?_ β
    · intro V V' f
      change H.toFunctor.map ((b.functor.map (m ⊴ᵣ f)).app n) ≫
          H.toFunctor.map (b.balancing m V' n).hom ≫ (e m (V' ⊙ₗ n)).hom ≫
            (b'.functor.obj (F.toFunctor.obj m)).map (δₗ G.toFunctor V' n) =
        (H.toFunctor.map (b.balancing m V n).hom ≫ (e m (V ⊙ₗ n)).hom ≫
          (b'.functor.obj (F.toFunctor.obj m)).map (δₗ G.toFunctor V n)) ≫
            (b'.functor.obj (F.toFunctor.obj m)).map (f ⊵ₗ G.toFunctor.obj n)
      rw [← H.toFunctor.map_comp_assoc, balancing_naturality_middle,
        H.toFunctor.map_comp_assoc, reassoc_of% he₂ m (f ⊵ₗ n), ← Functor.map_comp,
        δₗ_naturality_left, Functor.map_comp]
      simp only [Category.assoc]
    · intro V V' f
      change H.toFunctor.map ((b.functor.map (m ⊴ᵣ f)).app n) ≫ (e (m ⊙ᵣ V') n).hom ≫
          (b'.functor.map (δᵣ F.toFunctor m V')).app (G.toFunctor.obj n) ≫
            (b'.balancing (F.toFunctor.obj m) V' (G.toFunctor.obj n)).hom =
        ((e (m ⊙ᵣ V) n).hom ≫ (b'.functor.map (δᵣ F.toFunctor m V)).app (G.toFunctor.obj n) ≫
          (b'.balancing (F.toFunctor.obj m) V (G.toFunctor.obj n)).hom) ≫
            (b'.functor.obj (F.toFunctor.obj m)).map (f ⊵ₗ G.toFunctor.obj n)
      rw [reassoc_of% he₁ (m ⊴ᵣ f) n, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
        δᵣ_naturality_right, Functor.map_comp, NatTrans.comp_app, Category.assoc,
        Category.assoc, Category.assoc, balancing_naturality_middle]
    · change H.toFunctor.map (b.balancing m (𝟙_ (FGModuleCat.{w} k)) n).hom ≫
          (e m (𝟙_ (FGModuleCat.{w} k) ⊙ₗ n)).hom ≫
            (b'.functor.obj (F.toFunctor.obj m)).map
              (δₗ G.toFunctor (𝟙_ (FGModuleCat.{w} k)) n) =
        (e (m ⊙ᵣ 𝟙_ (FGModuleCat.{w} k)) n).hom ≫
          (b'.functor.map (δᵣ F.toFunctor m (𝟙_ (FGModuleCat.{w} k)))).app
            (G.toFunctor.obj n) ≫
            (b'.balancing (F.toFunctor.obj m) (𝟙_ (FGModuleCat.{w} k))
              (G.toFunctor.obj n)).hom
      rw [← cancel_mono ((b'.functor.obj (F.toFunctor.obj m)).map
        (λₗ[FGModuleCat.{w} k] (G.toFunctor.obj n)).hom)]
      simp only [Category.assoc]
      rw [← Functor.map_comp, δₗ_unitality_hom, ← he₂, ← H.toFunctor.map_comp_assoc,
        b.triangle, b'.triangle, ← NatTrans.comp_app, ← Functor.map_comp, δᵣ_unitality_hom,
        ← he₁]
  · intro a m n
    refine eq_of_natural_of_unit
      (Φ := ((MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) M).flip.obj m ⋙
        b.functor.flip.obj n) ⋙ H.toFunctor)
      (Ψ := (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) P').flip.obj
        ((b'.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n)))
      (((hMl.2 m).comp (b.isRightExactBilinear.2 n)).comp H.isRightExactLinear)
      (fun V => H.toFunctor.map (δₗ (b.functor.flip.obj n) V m) ≫
        δₗ H.toFunctor V ((b.functor.obj m).obj n) ≫ (V ⊴ₗ (e m n).hom))
      (fun V => (e (V ⊙ₗ m) n).hom ≫
        (b'.functor.map (δₗ F.toFunctor V m)).app (G.toFunctor.obj n) ≫
          δₗ (b'.functor.flip.obj (G.toFunctor.obj n)) V (F.toFunctor.obj m)) ?_ ?_ ?_ a
    · intro V V' f
      change H.toFunctor.map ((b.functor.map (f ⊵ₗ m)).app n) ≫
          H.toFunctor.map (δₗ (b.functor.flip.obj n) V' m) ≫
            δₗ H.toFunctor V' ((b.functor.obj m).obj n) ≫ (V' ⊴ₗ (e m n).hom) =
        (H.toFunctor.map (δₗ (b.functor.flip.obj n) V m) ≫
          δₗ H.toFunctor V ((b.functor.obj m).obj n) ≫ (V ⊴ₗ (e m n).hom)) ≫
            (f ⊵ₗ (b'.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n))
      rw [← H.toFunctor.map_comp_assoc, leftLineator_naturality_left,
        H.toFunctor.map_comp_assoc, δₗ_naturality_left_assoc,
        ← MonoidalLeftAction.action_exchange]
      simp only [Category.assoc]
    · intro V V' f
      change H.toFunctor.map ((b.functor.map (f ⊵ₗ m)).app n) ≫ (e (V' ⊙ₗ m) n).hom ≫
          (b'.functor.map (δₗ F.toFunctor V' m)).app (G.toFunctor.obj n) ≫
            δₗ (b'.functor.flip.obj (G.toFunctor.obj n)) V' (F.toFunctor.obj m) =
        ((e (V ⊙ₗ m) n).hom ≫ (b'.functor.map (δₗ F.toFunctor V m)).app (G.toFunctor.obj n) ≫
          δₗ (b'.functor.flip.obj (G.toFunctor.obj n)) V (F.toFunctor.obj m)) ≫
            (f ⊵ₗ (b'.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n))
      rw [reassoc_of% he₁ (f ⊵ₗ m) n, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
        δₗ_naturality_left, Functor.map_comp, NatTrans.comp_app, Category.assoc,
        Category.assoc, Category.assoc, leftLineator_naturality_left]
    · change H.toFunctor.map (δₗ (b.functor.flip.obj n) (𝟙_ (FGModuleCat.{w} k)) m) ≫
          δₗ H.toFunctor (𝟙_ (FGModuleCat.{w} k)) ((b.functor.obj m).obj n) ≫
            (𝟙_ (FGModuleCat.{w} k) ⊴ₗ (e m n).hom) =
        (e (𝟙_ (FGModuleCat.{w} k) ⊙ₗ m) n).hom ≫
          (b'.functor.map (δₗ F.toFunctor (𝟙_ (FGModuleCat.{w} k)) m)).app
            (G.toFunctor.obj n) ≫
            δₗ (b'.functor.flip.obj (G.toFunctor.obj n)) (𝟙_ (FGModuleCat.{w} k))
              (F.toFunctor.obj m)
      rw [← cancel_mono (λₗ[FGModuleCat.{w} k]
        ((b'.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n))).hom]
      simp only [Category.assoc]
      rw [← MonoidalLeftAction.actionUnitIso_hom_naturality, δₗ_unitality_hom_assoc,
        ← H.toFunctor.map_comp_assoc, leftLineator_unit, leftLineator_unit,
        ← NatTrans.comp_app, ← Functor.map_comp, δₗ_unitality_hom, ← he₁]
  · intro m n c
    refine eq_of_natural_of_unit
      (Φ := ((MonoidalRightAction.curriedAction (FGModuleCat.{w} k) N).flip.obj n ⋙
        b.functor.obj m) ⋙ H.toFunctor)
      (Ψ := (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) P').flip.obj
        ((b'.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n)))
      (((hNr.2 n).comp (b.isRightExactBilinear.1 m)).comp H.isRightExactLinear)
      (fun V => H.toFunctor.map (δᵣ (b.functor.obj m) n V) ≫
        δᵣ H.toFunctor ((b.functor.obj m).obj n) V ≫ ((e m n).hom ⊵ᵣ V))
      (fun V => (e m (n ⊙ᵣ V)).hom ≫
        (b'.functor.obj (F.toFunctor.obj m)).map (δᵣ G.toFunctor n V) ≫
          δᵣ (b'.functor.obj (F.toFunctor.obj m)) (G.toFunctor.obj n) V) ?_ ?_ ?_ c
    · intro V V' f
      change H.toFunctor.map ((b.functor.obj m).map (n ⊴ᵣ f)) ≫
          H.toFunctor.map (δᵣ (b.functor.obj m) n V') ≫
            δᵣ H.toFunctor ((b.functor.obj m).obj n) V' ≫ ((e m n).hom ⊵ᵣ V') =
        (H.toFunctor.map (δᵣ (b.functor.obj m) n V) ≫
          δᵣ H.toFunctor ((b.functor.obj m).obj n) V ≫ ((e m n).hom ⊵ᵣ V)) ≫
            ((b'.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n) ⊴ᵣ f)
      rw [← H.toFunctor.map_comp_assoc, rightLineator_naturality_right,
        H.toFunctor.map_comp_assoc, δᵣ_naturality_right_assoc,
        MonoidalRightAction.action_exchange]
      simp only [Category.assoc]
    · intro V V' f
      change H.toFunctor.map ((b.functor.obj m).map (n ⊴ᵣ f)) ≫ (e m (n ⊙ᵣ V')).hom ≫
          (b'.functor.obj (F.toFunctor.obj m)).map (δᵣ G.toFunctor n V') ≫
            δᵣ (b'.functor.obj (F.toFunctor.obj m)) (G.toFunctor.obj n) V' =
        ((e m (n ⊙ᵣ V)).hom ≫ (b'.functor.obj (F.toFunctor.obj m)).map (δᵣ G.toFunctor n V) ≫
          δᵣ (b'.functor.obj (F.toFunctor.obj m)) (G.toFunctor.obj n) V) ≫
            ((b'.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n) ⊴ᵣ f)
      rw [reassoc_of% he₂ m (n ⊴ᵣ f), ← Functor.map_comp_assoc, δᵣ_naturality_right,
        Functor.map_comp_assoc, Category.assoc, Category.assoc,
        rightLineator_naturality_right]
    · change H.toFunctor.map (δᵣ (b.functor.obj m) n (𝟙_ (FGModuleCat.{w} k))) ≫
          δᵣ H.toFunctor ((b.functor.obj m).obj n) (𝟙_ (FGModuleCat.{w} k)) ≫
            ((e m n).hom ⊵ᵣ 𝟙_ (FGModuleCat.{w} k)) =
        (e m (n ⊙ᵣ 𝟙_ (FGModuleCat.{w} k))).hom ≫
          (b'.functor.obj (F.toFunctor.obj m)).map
            (δᵣ G.toFunctor n (𝟙_ (FGModuleCat.{w} k))) ≫
            δᵣ (b'.functor.obj (F.toFunctor.obj m)) (G.toFunctor.obj n) (𝟙_ (FGModuleCat.{w} k))
      rw [← cancel_mono (ρᵣ[FGModuleCat.{w} k]
        ((b'.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n))).hom]
      simp only [Category.assoc]
      rw [← MonoidalRightAction.actionUnitIso_hom_naturality, δᵣ_unitality_hom_assoc,
        ← H.toFunctor.map_comp_assoc, rightLineator_unit, rightLineator_unit,
        ← Functor.map_comp, δᵣ_unitality_hom, ← he₂]

end Induced

end TensorCat.FiniteModules
