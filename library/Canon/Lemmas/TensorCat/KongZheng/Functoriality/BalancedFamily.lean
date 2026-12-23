/-
Balanced transformations between restrictions of a relative product come from module families.
-/
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.PushUniversal

/-!
# Balanced families and module families

Let `T : M × N → K` have the morphism spaces of a relative product, let `f f' : M₀ ⥤ M` and
`g g' : N₀ ⥤ N` commute with the actions, and let `τ` be an action family of a central object
`J` through which the action families at hand factor uniquely.  A family
`T (f m, g n) ⟶ T (f' m, g' n)`, natural and compatible with balancing, is made of `τ` and of
exactly one natural family `f m ⟶ f' m ⊙ᵣ J` commuting with the action through the
half-braiding of `J` (`TensorCat.BalancedFunctor.existsUnique_moduleFamily`).
-/

noncomputable section

namespace TensorCat.BalancedFunctor

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

variable {k : Type w} [Field k] {B : Type u} [Category.{v} B] [MonoidalCategory B]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction B M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
variable {K : Type u} [Category.{v} K] [Preadditive K] [Linear k K]
variable {M₀ : Type u} [Category.{v} M₀] [MonoidalRightAction B M₀] (f f' : M₀ ⥤ M)
  [f.RightLinear B] [f'.RightLinear B]
variable {N₀ : Type u} [Category.{v} N₀] [MonoidalLeftAction B N₀] (g g' : N₀ ⥤ N)
  [g.LeftLinear B] [g'.LeftLinear B]
variable (T : BalancedFunctor k B M N K)

/-- A family `f m ⟶ f' m ⊙ᵣ X` is natural and commutes with the action through the
half-braiding of `X`. -/
def IsModuleFamily (X : Center B) (v : ∀ m, f.obj m ⟶ f'.obj m ⊙ᵣ X.1) : Prop :=
  (∀ {m m' : M₀} (s : m ⟶ m'), f.map s ≫ v m' = v m ≫ f'.map s ⊵ᵣ X.1) ∧
    ∀ (m : M₀) (d : B), v (m ⊙ᵣ d) = δᵣ f m d ≫ translate (v m) d ≫ μᵣ f' m d ⊵ᵣ X.1

/-- A family `T (f m, g n) ⟶ T (f' m, g' n)` is natural and compatible with the balancing
restricted along the lineators. -/
def IsBalancedFamily
    (h : ∀ (m : M₀) (n : N₀), (T.functor.obj (f.obj m)).obj (g.obj n) ⟶
      (T.functor.obj (f'.obj m)).obj (g'.obj n)) : Prop :=
  (∀ {m m' : M₀} (s : m ⟶ m') (n : N₀),
      (T.functor.map (f.map s)).app (g.obj n) ≫ h m' n =
        h m n ≫ (T.functor.map (f'.map s)).app (g'.obj n)) ∧
    (∀ (m : M₀) {n n' : N₀} (s : n ⟶ n'),
      (T.functor.obj (f.obj m)).map (g.map s) ≫ h m n' =
        h m n ≫ (T.functor.obj (f'.obj m)).map (g'.map s)) ∧
    ∀ (m : M₀) (d : B) (n : N₀),
      h (m ⊙ᵣ d) n ≫ (T.functor.map (δᵣ f' m d)).app (g'.obj n) ≫
          (T.balancing (f'.obj m) d (g'.obj n)).hom =
        (T.functor.map (δᵣ f m d)).app (g.obj n) ≫ (T.balancing (f.obj m) d (g.obj n)).hom ≫
          (T.functor.obj (f.obj m)).map (μₗ g d n) ≫ h m (d ⊙ₗ n) ≫
          (T.functor.obj (f'.obj m)).map (δₗ g' d n)

/-- The family made of a module family and an action family. -/
def transform {X : Center B} (v : ∀ m, f.obj m ⟶ f'.obj m ⊙ᵣ X.1)
    (t : ∀ n, X.1 ⊙ₗ g.obj n ⟶ g'.obj n) (m : M₀) (n : N₀) :
    (T.functor.obj (f.obj m)).obj (g.obj n) ⟶ (T.functor.obj (f'.obj m)).obj (g'.obj n) :=
  (T.functor.map (v m)).app (g.obj n) ≫ (T.balancing (f'.obj m) X.1 (g.obj n)).hom ≫
    (T.functor.obj (f'.obj m)).map (t n)

/-- The translate family of a balanced family at an object. -/
def translateFamily
    (h : ∀ (m : M₀) (n : N₀), (T.functor.obj (f.obj m)).obj (g.obj n) ⟶
      (T.functor.obj (f'.obj m)).obj (g'.obj n)) (m : M₀) (Z : B) (n : N₀) :
    (T.functor.obj (f.obj m ⊙ᵣ Z)).obj (g.obj n) ⟶
      (T.functor.obj (f'.obj m ⊙ᵣ Z)).obj (g'.obj n) :=
  (T.functor.map (μᵣ f m Z)).app (g.obj n) ≫ h (m ⊙ᵣ Z) n ≫
    (T.functor.map (δᵣ f' m Z)).app (g'.obj n)

variable {f f' g g' T}

omit [g.LeftLinear B] [g'.LeftLinear B] [MonoidalLeftAction B N₀] in
/-- The translate family of the family made of a module and an action family is pushed. -/
theorem translateFamily_transform {X : Center B} {v : ∀ m, f.obj m ⟶ f'.obj m ⊙ᵣ X.1}
    (hv : IsModuleFamily f f' X v) (t : ∀ n, X.1 ⊙ₗ g.obj n ⟶ g'.obj n) (m : M₀) (Z : B)
    (n : N₀) :
    translateFamily f f' g g' T (T.transform f f' g g' v t) m Z n = T.push (v m) (t n) Z := by
  simp only [translateFamily, transform, push, hv.2, Functor.map_comp, NatTrans.comp_app,
    Category.assoc]
  rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, Functor.RightLinear.μᵣ_comp_δᵣ,
    CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
    NatTrans.naturality (T.functor.map (δᵣ f' m Z)), ← T.balancing_naturality_left_assoc,
    ← NatTrans.comp_app_assoc, ← Functor.map_comp]
  rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, Category.assoc,
    ← MonoidalRightAction.comp_actionHomLeft, Functor.RightLinear.μᵣ_comp_δᵣ,
    MonoidalRightAction.id_actionHomLeft, Category.comp_id]

/-- The translate family of a balanced family is a translate family. -/
theorem isTranslateFamily_translateFamily
    {h : ∀ (m : M₀) (n : N₀), (T.functor.obj (f.obj m)).obj (g.obj n) ⟶
      (T.functor.obj (f'.obj m)).obj (g'.obj n)}
    (hh : T.IsBalancedFamily f f' g g' h) (m : M₀) :
    T.IsTranslateFamily g g' (f.obj m) (f'.obj m) (translateFamily f f' g g' T h m) := by
  refine ⟨fun {Z Z'} r n => ?_, fun Z {n n'} s => ?_, fun Z d n => ?_⟩
  · simp only [translateFamily, Category.assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
      μᵣ_naturality_right]
    rw [Functor.map_comp, NatTrans.comp_app, Category.assoc, reassoc_of% (hh.1 (m ⊴ᵣ r) n)]
    simp only [← NatTrans.comp_app, ← Functor.map_comp, δᵣ_naturality_right]
  · simp only [translateFamily, Category.assoc, NatTrans.naturality_assoc]
    rw [reassoc_of% (hh.2.1 (m ⊙ᵣ Z) s), NatTrans.naturality]
  · have e1 : δᵣ f' m (Z ⊗ d) ≫ (αᵣ (f'.obj m) Z d).hom =
        f'.map (αᵣ m Z d).hom ≫ δᵣ f' (m ⊙ᵣ Z) d ≫ δᵣ f' m Z ⊵ᵣ d :=
      δᵣ_associativity f' m Z d
    simp only [translateFamily, Category.assoc]
    rw [← NatTrans.comp_app_assoc (T.functor.map (δᵣ f' m (Z ⊗ d))), ← Functor.map_comp, e1]
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
    rw [← reassoc_of% (hh.1 (αᵣ m Z d).hom n), T.balancing_naturality_left,
      reassoc_of% (hh.2.2 (m ⊙ᵣ Z) d n), NatTrans.naturality]
    simp only [← NatTrans.comp_app_assoc, ← Functor.map_comp, μᵣ_associativity_assoc,
      Functor.RightLinear.μᵣ_comp_δᵣ, Category.comp_id]
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
    rw [T.balancing_naturality_left_assoc, ← NatTrans.naturality_assoc]

omit [g.LeftLinear B] [g'.LeftLinear B] [MonoidalLeftAction B N₀] in
/-- A natural family is recovered from its translate families at the unit object. -/
theorem eq_of_translateFamily
    {h h' : ∀ (m : M₀) (n : N₀), (T.functor.obj (f.obj m)).obj (g.obj n) ⟶
      (T.functor.obj (f'.obj m)).obj (g'.obj n)}
    (hn : ∀ {m m' : M₀} (s : m ⟶ m') (n : N₀),
      (T.functor.map (f.map s)).app (g.obj n) ≫ h m' n =
        h m n ≫ (T.functor.map (f'.map s)).app (g'.obj n))
    (hn' : ∀ {m m' : M₀} (s : m ⟶ m') (n : N₀),
      (T.functor.map (f.map s)).app (g.obj n) ≫ h' m' n =
        h' m n ≫ (T.functor.map (f'.map s)).app (g'.obj n))
    (he : ∀ m n, translateFamily f f' g g' T h m (𝟙_ B) n =
      translateFamily f f' g g' T h' m (𝟙_ B) n) (m : M₀) (n : N₀) : h m n = h' m n := by
  have h1 := he m n
  simp only [translateFamily, cancel_epi, cancel_mono] at h1
  rw [← cancel_epi ((T.functor.map (f.map (ρᵣ[B] m).hom)).app (g.obj n)), hn, hn', h1]

variable [LeftRigidCategory B] [RightRigidCategory B]
  (hT : ∀ (m m' : M) {n n' : N} (h : InternalHom B n n'),
    Function.Bijective (T.homMap (m := m) (m' := m') h))
  (ih : ∀ b b' : N, InternalHom B b b')
  (hΩ : ∀ a a' : M, ∃ (Ω : B) (ω : a ⟶ a' ⊙ᵣ Ω), Corepresents ω)
  (L : ∀ Ω : B, ConjCoend Ω)
  {J : Center B} {τ : ∀ n, J.1 ⊙ₗ g.obj n ⟶ g'.obj n}
  (hinj : ∀ (Y : Center B) (φ φ' : Y ⟶ J),
    (∀ n, φ.f ⊵ₗ g.obj n ≫ τ n = φ'.f ⊵ₗ g.obj n ≫ τ n) → φ = φ')

include hT ih hΩ L hinj in
/-- **Balanced families are module families applied to the universal action family.**  The
hypothesis `hJ` asks that the action families pushing to the translate families of `h` factor
through `τ`. -/
theorem existsUnique_moduleFamily
    {h : ∀ (m : M₀) (n : N₀), (T.functor.obj (f.obj m)).obj (g.obj n) ⟶
      (T.functor.obj (f'.obj m)).obj (g'.obj n)}
    (hh : T.IsBalancedFamily f f' g g' h)
    (hJ : ∀ (m : M₀) (Y : Center B) (v : f.obj m ⟶ f'.obj m ⊙ᵣ Y.1)
      (t : ∀ n, Y.1 ⊙ₗ g.obj n ⟶ g'.obj n), IsActionFamily g g' Y t →
      (∀ Z n, T.push v (t n) Z = translateFamily f f' g g' T h m Z n) →
      (∀ s : ∀ n, Y.1 ⊙ₗ g.obj n ⟶ g'.obj n,
        (∀ Z n, T.push v (s n) Z = translateFamily f f' g g' T h m Z n) → s = t) →
      ∃ φ : Y ⟶ J, ∀ n, φ.f ⊵ₗ g.obj n ≫ τ n = t n) :
    ∃! v : ∀ m, f.obj m ⟶ f'.obj m ⊙ᵣ J.1,
      IsModuleFamily f f' J v ∧ T.transform f f' g g' v τ = h := by
  choose Ω ω hω using hΩ
  have ext : ∀ {a a' : M} {v v' : a ⟶ a' ⊙ᵣ J.1},
      (∀ Z n, T.push v (τ n) Z = T.push v' (τ n) Z) → v = v' := fun {a a'} =>
    push_universal_ext hT ih (hω a a') (L _) τ (hinj _)
  have key : ∀ m, ∃ v : f.obj m ⟶ f'.obj m ⊙ᵣ J.1,
      ∀ Z n, T.push v (τ n) Z = translateFamily f f' g g' T h m Z n := fun m =>
    exists_push_universal hT ih (hω _ _) (L _) τ (isTranslateFamily_translateFamily hh m)
      fun t ht hp => hJ m (L _).center _ t ht hp fun s hs => funext fun n =>
        push_ext (L _) hT (hω _ _) (ih _ _) fun Z => (hs Z n).trans (hp Z n).symm
  choose v hv using key
  have hnat : ∀ {m m' : M₀} (s : m ⟶ m'), f.map s ≫ v m' = v m ≫ f'.map s ⊵ᵣ J.1 := by
    intro m m' s
    refine ext fun Z n => ?_
    rw [← app_comp_push, ← push_comp_app, hv, hv, translateFamily, translateFamily,
      ← NatTrans.comp_app_assoc, ← Functor.map_comp, μᵣ_naturality_left, Functor.map_comp,
      NatTrans.comp_app, Category.assoc, reassoc_of% (hh.1 (s ⊵ᵣ Z) n)]
    simp only [Category.assoc, ← NatTrans.comp_app, ← Functor.map_comp, δᵣ_naturality_left]
  have hmod : ∀ (m : M₀) (d : B),
      v (m ⊙ᵣ d) = δᵣ f m d ≫ translate (v m) d ≫ μᵣ f' m d ⊵ᵣ J.1 := by
    intro m d
    refine ext fun Z n => ?_
    have e : T.push (translate (v m) d) (τ n) Z =
        (T.functor.map (αᵣ (f.obj m) d Z).inv).app (g.obj n) ≫ T.push (v m) (τ n) (d ⊗ Z) ≫
          (T.functor.map (αᵣ (f'.obj m) d Z).hom).app (g'.obj n) := by
      simp only [push, Category.assoc]
      rw [NatTrans.naturality, ← T.balancing_naturality_left_assoc,
        ← NatTrans.comp_app_assoc (T.functor.map (translate (v m) (d ⊗ Z))), ← Functor.map_comp,
        translate_tensor, ← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.inv_hom_id_assoc]
      simp [translate]
    rw [← app_comp_push, ← push_comp_app, e, hv, hv]
    simp only [translateFamily, Category.assoc, ← NatTrans.comp_app, ← Functor.map_comp]
    rw [← NatTrans.comp_app_assoc (T.functor.map (δᵣ f m d ⊵ᵣ Z)), ← Functor.map_comp,
      ← NatTrans.comp_app_assoc, ← Functor.map_comp]
    have e2 : (δᵣ f m d ⊵ᵣ Z ≫ (αᵣ (f.obj m) d Z).inv) ≫ μᵣ f m (d ⊗ Z) =
        μᵣ f (m ⊙ᵣ d) Z ≫ f.map (αᵣ m d Z).inv := by
      rw [Category.assoc, ← μᵣ_associativity_inv, ← MonoidalRightAction.comp_actionHomLeft_assoc,
        Functor.RightLinear.δᵣ_comp_μᵣ, MonoidalRightAction.id_actionHomLeft, Category.id_comp]
    have e3 : f'.map (αᵣ m d Z).inv ≫ δᵣ f' m (d ⊗ Z) ≫ (αᵣ (f'.obj m) d Z).hom ≫
        μᵣ f' m d ⊵ᵣ Z = δᵣ f' (m ⊙ᵣ d) Z := by
      rw [δᵣ_associativity_assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.id_comp,
        ← MonoidalRightAction.comp_actionHomLeft, Functor.RightLinear.δᵣ_comp_μᵣ,
        MonoidalRightAction.id_actionHomLeft, Category.comp_id]
    rw [e2, Functor.map_comp, NatTrans.comp_app, Category.assoc,
      reassoc_of% (hh.1 (αᵣ m d Z).inv n), ← NatTrans.comp_app, ← Functor.map_comp, e3]
  refine ⟨v, ⟨⟨fun {m m'} => hnat (m := m) (m' := m'), hmod⟩, funext fun m => funext fun n => ?_⟩,
    fun w hw => funext fun m => ext fun Z n => ?_⟩
  · refine eq_of_translateFamily (fun {m m'} s n => ?_) (fun {m m'} s n => hh.1 s n)
      (fun m n => ?_) m n
    · simp only [transform, ← NatTrans.comp_app_assoc, ← Functor.map_comp, hnat s, Category.assoc]
      simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
      rw [T.balancing_naturality_left_assoc, NatTrans.naturality]
    · rw [translateFamily_transform ⟨fun {m m'} => hnat (m := m) (m' := m'), hmod⟩, hv]
  · rw [← translateFamily_transform hw.1, hw.2, hv]

end TensorCat.BalancedFunctor
