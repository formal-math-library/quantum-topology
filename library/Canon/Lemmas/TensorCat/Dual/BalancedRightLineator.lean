/-
Right lineators of a balanced functor from right lineators of its restriction to generators.
-/
import Canon.Lemmas.TensorCat.Dual.BalancedLeftLineator
import Canon.Lemmas.TensorCat.Dual.CompositeRightAction

/-!
# Right lineators of balanced functors from generators

Let `B : M × N → L` be a `W`-balanced functor, where `N` is a `W`–`C`-bimodule category and
`C` acts on `L` from the right. Isomorphisms `B (m, n ⊙ᵣ c) ≅ B (m, n) ⊙ᵣ c` are obtained
from such isomorphisms for the restriction of `B` to generators, as for the left actions:
for every object `c` the functors `(m, n) ↦ B (m, n ⊙ᵣ c)` and `(m, n) ↦ B (m, n) ⊙ᵣ c` are
balanced, an isomorphism between their restrictions to generators extends to an isomorphism
of balanced functors, and the coherence of the extension is checked on generators.

* `TensorCat.BalancedFunctor.rightLineatorIso`: the isomorphism on generators.
* `TensorCat.BalancedFunctor.exists_rightLineator`: the extension.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

variable {k : Type w} [Field k]
  {X : Type u} [Category.{v} X] [MonoidalCategory X]
  {W : Type u} [Category.{v} W] [MonoidalCategory W]
  {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {Y : Type u} [Category.{v} Y] [MonoidalRightAction X Y]
  {Y' : Type u} [Category.{v} Y'] [MonoidalLeftAction X Y'] [MonoidalRightAction C Y']
  [BimoduleCategory X C Y']
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction W M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction W N]
  [MonoidalRightAction C N] [BimoduleCategory W C N]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L] [MonoidalRightAction C L]
  {U : X ⥤ W} [U.Monoidal] {V : Y ⥤ M} {V' : Y' ⥤ N}

omit [BimoduleCategory W C N] in
/-- Naturality in the first variable of the comparison of `B (m, n ⊙ᵣ c)` with
`B (m, n) ⊙ᵣ c` on objects `n` identified with generators. -/
private theorem rightLineatorIso_naturality_left (B : BalancedFunctor k W M N L) (c : C)
    {m₁ m₂ : M} {q n : N} (ι : q ≅ n ⊙ᵣ c) (f : m₁ ⟶ m₂)
    (σ₁ : (B.functor.obj m₁).obj q ≅ (B.functor.obj m₁).obj n ⊙ᵣ c)
    (σ₂ : (B.functor.obj m₂).obj q ≅ (B.functor.obj m₂).obj n ⊙ᵣ c)
    (hσ : (B.functor.map f).app q ≫ σ₂.hom = σ₁.hom ≫ (B.functor.map f).app n ⊵ᵣ c) :
    (B.functor.map f).app (n ⊙ᵣ c) ≫ (B.functor.obj m₂).map ι.inv ≫ σ₂.hom =
      ((B.functor.obj m₁).map ι.inv ≫ σ₁.hom) ≫ (B.functor.map f).app n ⊵ᵣ c := by
  rw [← reassoc_of% ((B.functor.map f).naturality ι.inv), hσ, Category.assoc]

omit [BimoduleCategory W C N] in
/-- Naturality in the second variable of the comparison of `B (m, n ⊙ᵣ c)` with
`B (m, n) ⊙ᵣ c` on objects `n` identified with generators. -/
private theorem rightLineatorIso_naturality_right (B : BalancedFunctor k W M N L) (c : C)
    (m : M) {q₁ q₂ n₁ n₂ : N} (ι₁ : q₁ ≅ n₁ ⊙ᵣ c) (ι₂ : q₂ ≅ n₂ ⊙ᵣ c) (g : n₁ ⟶ n₂)
    (g' : q₁ ⟶ q₂) (hg : g' ≫ ι₂.hom = ι₁.hom ≫ g ⊵ᵣ c)
    (σ₁ : (B.functor.obj m).obj q₁ ≅ (B.functor.obj m).obj n₁ ⊙ᵣ c)
    (σ₂ : (B.functor.obj m).obj q₂ ≅ (B.functor.obj m).obj n₂ ⊙ᵣ c)
    (hσ : (B.functor.obj m).map g' ≫ σ₂.hom = σ₁.hom ≫ (B.functor.obj m).map g ⊵ᵣ c) :
    (B.functor.obj m).map (g ⊵ᵣ c) ≫ (B.functor.obj m).map ι₂.inv ≫ σ₂.hom =
      ((B.functor.obj m).map ι₁.inv ≫ σ₁.hom) ≫ (B.functor.obj m).map g ⊵ᵣ c := by
  have h1 : g ⊵ᵣ c ≫ ι₂.inv = ι₁.inv ≫ g' := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, hg]
  rw [← CategoryTheory.Functor.map_comp_assoc, h1, CategoryTheory.Functor.map_comp,
    Category.assoc, hσ, Category.assoc]

/-- Compatibility with the balancings of the comparison of `B (m, n ⊙ᵣ c)` with
`B (m, n) ⊙ᵣ c` on objects identified with generators. -/
private theorem rightLineatorIso_comm (B : BalancedFunctor k W M N L) (c : C)
    {m q : M} {w : W} {n p n₁ n₁c pn : N} (ι : p ≅ n ⊙ᵣ c) (ℓ : n₁ ≅ w ⊙ₗ n)
    (ι' : n₁c ≅ n₁ ⊙ᵣ c) (ℓ' : pn ≅ w ⊙ₗ p) (μ : n₁c ≅ pn) (ρ : q ≅ m ⊙ᵣ w)
    (hro : μ.hom ≫ ℓ'.hom ≫ w ⊴ₗ ι.hom =
      ι'.hom ≫ ℓ.hom ⊵ᵣ c ≫ (BimoduleCategory.middleAssocIso w n c).hom)
    (σ₁ : (B.functor.obj m).obj n₁c ≅ (B.functor.obj m).obj n₁ ⊙ᵣ c)
    (σ₂ : (B.functor.obj q).obj p ≅ (B.functor.obj q).obj n ⊙ᵣ c)
    (hs : ((B.functor.map ρ.hom).app p ≫ (B.balancing m w p).hom ≫
          (B.functor.obj m).map ℓ'.inv) ≫ (B.functor.obj m).map μ.inv ≫ σ₁.hom =
        σ₂.hom ≫ ((B.functor.map ρ.hom).app n ≫ (B.balancing m w n).hom ≫
          (B.functor.obj m).map ℓ.inv) ⊵ᵣ c) :
    ((B.functor.map ρ.hom).app (n ⊙ᵣ c) ≫
        ((B.balancing m w (n ⊙ᵣ c)).hom ≫
          (B.functor.obj m).map (BimoduleCategory.middleAssocIso w n c).inv) ≫
            (B.functor.obj m).map (ℓ.inv ⊵ᵣ c)) ≫
        (B.functor.obj m).map ι'.inv ≫ σ₁.hom =
      ((B.functor.obj q).map ι.inv ≫ σ₂.hom) ≫
        (B.functor.map ρ.hom).app n ⊵ᵣ c ≫ (B.balancing m w n).hom ⊵ᵣ c ≫
          (B.functor.obj m).map ℓ.inv ⊵ᵣ c := by
  have h3 : w ⊴ₗ ι.inv ≫ ℓ'.inv ≫ μ.inv =
      (BimoduleCategory.middleAssocIso w n c).inv ≫ ℓ.inv ⊵ᵣ c ≫ ι'.inv := by
    rw [← cancel_epi (w ⊴ₗ ι.hom), ← cancel_epi ℓ'.hom, ← cancel_epi μ.hom]
    conv_rhs => rw [reassoc_of% hro]
    simp only [Iso.hom_inv_id_assoc, ← MonoidalLeftAction.actionHomRight_comp_assoc,
      ← MonoidalRightAction.comp_actionHomLeft_assoc, Iso.hom_inv_id,
      MonoidalLeftAction.actionHomRight_id, MonoidalRightAction.id_actionHomLeft,
      Category.id_comp]
  have h2 := B.balancing_naturality (𝟙 m) (𝟙 w) ι.inv
  rw [MonoidalRightAction.actionHom_id, MonoidalRightAction.id_actionHomLeft,
    CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
    CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
    MonoidalLeftAction.id_actionHom] at h2
  have h1 : (B.functor.map ρ.hom).app (n ⊙ᵣ c) ≫ (B.functor.obj (m ⊙ᵣ w)).map ι.inv =
      (B.functor.obj q).map ι.inv ≫ (B.functor.map ρ.hom).app p :=
    ((B.functor.map ρ.hom).naturality ι.inv).symm
  calc _ = (B.functor.map ρ.hom).app (n ⊙ᵣ c) ≫ (B.balancing m w (n ⊙ᵣ c)).hom ≫
          (B.functor.obj m).map ((BimoduleCategory.middleAssocIso w n c).inv ≫
            ℓ.inv ⊵ᵣ c ≫ ι'.inv) ≫ σ₁.hom := by
        simp only [Category.assoc, CategoryTheory.Functor.map_comp]
    _ = (B.functor.obj q).map ι.inv ≫ ((B.functor.map ρ.hom).app p ≫
          (B.balancing m w p).hom ≫ (B.functor.obj m).map ℓ'.inv) ≫
            (B.functor.obj m).map μ.inv ≫ σ₁.hom := by
        rw [← h3]
        simp only [Category.assoc, CategoryTheory.Functor.map_comp]
        rw [← reassoc_of% h2, reassoc_of% h1]
    _ = _ := by
        rw [hs, Category.assoc, MonoidalRightAction.comp_actionHomLeft,
          MonoidalRightAction.comp_actionHomLeft]

/-- The isomorphism, on generators, between the balanced functors `(m, n) ↦ B (m, n ⊙ᵣ c)`
and `(m, n) ↦ B (m, n) ⊙ᵣ c` that a right lineator of the restriction of `B` to generators
defines. -/
noncomputable def BalancedFunctor.rightLineatorIso
    (hCN : ∀ c : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C N).obj c))
    (hCL : ∀ c : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C L).obj c))
    (r : RightLinearOver U V) {l : LeftLinearOver U V'} {ro : RightLinearOver (𝟭 C) V'}
    (hro : IsBilinearOver l ro) (B : BalancedFunctor k W M N L)
    (s : (B.restrictData r l).RightLineator C) (c : C) :
    ((B.precompRightAction hCN c).restrictData r l).Iso
      ((B.postcomp ((MonoidalRightAction.curriedAction C L).obj c) (hCL c)).restrictData r l)
      where
  iso y y' := (B.functor.obj (V.obj y)).mapIso (ro.iso y' c).symm ≪≫ s.iso y y' c
  naturality_left {y₁ y₂} f y' :=
    rightLineatorIso_naturality_left B c (ro.iso y' c) (V.map f) (s.iso y₁ y' c)
      (s.iso y₂ y' c) (s.naturality_left f y' c)
  naturality_right y {y₁' y₂'} g :=
    rightLineatorIso_naturality_right B c (V.obj y) (ro.iso y₁' c) (ro.iso y₂' c) (V'.map g)
      (V'.map (g ⊵ᵣ c)) (ro.naturality_left g c) (s.iso y y₁' c) (s.iso y y₂' c)
      (s.naturality_middle y g c)
  comm y x y' :=
    rightLineatorIso_comm B c (ro.iso y' c) (l.iso x y') (ro.iso (x ⊙ₗ y') c)
      (l.iso x (y' ⊙ᵣ c)) (V'.mapIso (BimoduleCategory.middleAssocIso x y' c)) (r.iso y x)
      (hro x y' c) (s.iso y (x ⊙ₗ y') c) (s.iso (y ⊙ᵣ x) y' c) (s.balancing y x y' c)

variable [Preadditive W] [Linear k W]

/-- A right lineator of the restriction of a balanced functor `B` to generators extends to a
right lineator of `B`: the generators are the objects in the images of functors `V : Y ⥤ M`
and `V' : Y' ⥤ N` that are dense for right exact functors and commute with the actions
through a dense monoidal functor `U : X ⥤ W`, the functor `V'` commutes with the right
actions of `C` compatibly with the left actions, and all actions are right exact linear in
the module variable. At the generators the lineator is the given one, up to the isomorphism
`V' (y' ⊙ᵣ c) ≅ V' y' ⊙ᵣ c`. -/
theorem BalancedFunctor.exists_rightLineator
    (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›)
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction W M))
    (hCN : ∀ c : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C N).obj c))
    (hCL : ∀ c : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C L).obj c))
    (hU : IsRexDense k U) (hV : IsRexDense k V) (hV' : IsRexDense k V')
    (r : RightLinearOver U V) {l : LeftLinearOver U V'} {ro : RightLinearOver (𝟭 C) V'}
    (hro : IsBilinearOver l ro) (B : BalancedFunctor k W M N L)
    (s : (B.restrictData r l).RightLineator C) :
    ∃ S : B.toBalancedData.RightLineator C, ∀ (y : Y) (y' : Y') (c : C),
      (S.iso (V.obj y) (V'.obj y') c).hom =
        (B.functor.obj (V.obj y)).map (ro.iso y' c).inv ≫ (s.iso y y' c).hom := by
  have hφ := fun c => BalancedFunctor.exists_iso_of_restrictData hL hM hU hV hV' r l
    (B.precompRightAction hCN c) (B.postcomp _ (hCL c)) (B.rightLineatorIso hCN hCL r hro s c)
  choose φ hφ using hφ
  obtain ⟨δ, hδ⟩ : ∃ δ : ∀ (m : M) (n : N) (c : C),
      (B.functor.obj m).obj (n ⊙ᵣ c) ≅ (B.functor.obj m).obj n ⊙ᵣ c,
      ∀ m n c, (δ m n c).hom = ((φ c).hom.natTrans.app m).app n :=
    ⟨fun m n c => ((functorIso (φ c)).app m).app n, fun _ _ _ => rfl⟩
  obtain ⟨ι, hιr, hιa, hιu, hι⟩ : ∃ ι : ∀ (y' : Y') (c : C),
      V'.obj (y' ⊙ᵣ c) ≅ V'.obj y' ⊙ᵣ c,
      (∀ (y' : Y') {c c' : C} (f : c ⟶ c'),
        V'.map (y' ⊴ᵣ f) ≫ (ι y' c').hom = (ι y' c).hom ≫ V'.obj y' ⊴ᵣ f) ∧
      (∀ (y' : Y') (c c' : C), (ι y' (c ⊗ c')).hom ≫ (αᵣ (V'.obj y') c c').hom =
        V'.map (αᵣ y' c c').hom ≫ (ι (y' ⊙ᵣ c) c').hom ≫ (ι y' c).hom ⊵ᵣ c') ∧
      (∀ y' : Y', (ι y' (𝟙_ C)).hom ≫ (ρᵣ (V'.obj y')).hom = V'.map (ρᵣ y').hom) ∧
      ∀ y' c, ι y' c = ro.iso y' c :=
    ⟨fun y' c => ro.iso y' c, fun y' _ _ f => ro.naturality_right y' f,
      fun y' c c' => by simpa using ro.associativity y' c c',
      fun y' => by simpa using ro.unitality y', fun _ _ => rfl⟩
  obtain ⟨τ, hτr, hτa, hτu, hτ⟩ : ∃ τ : ∀ (y : Y) (y' : Y') (c : C),
      (B.functor.obj (V.obj y)).obj (V'.obj (y' ⊙ᵣ c)) ≅
        (B.functor.obj (V.obj y)).obj (V'.obj y') ⊙ᵣ c,
      (∀ (y : Y) (y' : Y') {c c' : C} (f : c ⟶ c'),
        (B.functor.obj (V.obj y)).map (V'.map (y' ⊴ᵣ f)) ≫ (τ y y' c').hom =
          (τ y y' c).hom ≫ (B.functor.obj (V.obj y)).obj (V'.obj y') ⊴ᵣ f) ∧
      (∀ (y : Y) (y' : Y') (c c' : C), (τ y y' (c ⊗ c')).hom ≫
          (αᵣ ((B.functor.obj (V.obj y)).obj (V'.obj y')) c c').hom =
        (B.functor.obj (V.obj y)).map (V'.map (αᵣ y' c c').hom) ≫ (τ y (y' ⊙ᵣ c) c').hom ≫
          (τ y y' c).hom ⊵ᵣ c') ∧
      (∀ (y : Y) (y' : Y'), (τ y y' (𝟙_ C)).hom ≫
          (ρᵣ ((B.functor.obj (V.obj y)).obj (V'.obj y'))).hom =
        (B.functor.obj (V.obj y)).map (V'.map (ρᵣ y').hom)) ∧
      ∀ y y' c, τ y y' c = s.iso y y' c :=
    ⟨fun y y' c => s.iso y y' c, fun y y' _ _ f => s.naturality_right y y' f,
      fun y y' c c' => s.associativity y y' c c', fun y y' => s.unitality y y',
      fun _ _ _ => rfl⟩
  have hgen : ∀ (y : Y) (y' : Y') (c : C), (δ (V.obj y) (V'.obj y') c).hom =
      (B.functor.obj (V.obj y)).map (ι y' c).inv ≫ (τ y y' c).hom := by
    intro y y' c
    rw [hδ, hι, hτ]
    exact hφ c y y'
  have hleft : ∀ {m m' : M} (g : m ⟶ m') (n : N) (c : C),
      (B.functor.map g).app (n ⊙ᵣ c) ≫ (δ m' n c).hom =
        (δ m n c).hom ≫ (B.functor.map g).app n ⊵ᵣ c := by
    intro m m' g n c
    rw [hδ, hδ]
    exact congrArg (fun t => t.app n) ((φ c).hom.natTrans.naturality g)
  have hmid : ∀ (m : M) {n n' : N} (h : n ⟶ n') (c : C),
      (B.functor.obj m).map (h ⊵ᵣ c) ≫ (δ m n' c).hom =
        (δ m n c).hom ≫ (B.functor.obj m).map h ⊵ᵣ c := by
    intro m n n' h c
    rw [hδ, hδ]
    exact ((φ c).hom.natTrans.app m).naturality h
  have hbal : ∀ (m : M) (w : W) (n : N) (c : C),
      (B.balancing m w (n ⊙ᵣ c)).hom ≫
          (B.functor.obj m).map (BimoduleCategory.middleAssocIso w n c).inv ≫
            (δ m (w ⊙ₗ n) c).hom =
        (δ (m ⊙ᵣ w) n c).hom ≫ (B.balancing m w n).hom ⊵ᵣ c := by
    intro m w n c
    rw [hδ, hδ]
    exact (Category.assoc _ _ _).symm.trans ((φ c).hom.comm m w n)
  have hright : ∀ (m : M) (n : N) {c c' : C} (f : c ⟶ c'),
      (B.functor.obj m).map (n ⊴ᵣ f) ≫ (δ m n c').hom =
        (δ m n c).hom ≫ (B.functor.obj m).obj n ⊴ᵣ f := by
    intro m n c c' f
    have h₁ : ∀ {m m' : M} (g : m ⟶ m') (n : N),
        (B.functor.map g).app (n ⊙ᵣ c) ≫ (B.functor.obj m').map (n ⊴ᵣ f) ≫ (δ m' n c').hom =
          ((B.functor.obj m).map (n ⊴ᵣ f) ≫ (δ m n c').hom) ≫
            (B.functor.map g).app n ⊵ᵣ c' := by
      intro m m' g n
      rw [← reassoc_of% ((B.functor.map g).naturality (n ⊴ᵣ f)), hleft, Category.assoc]
    have h₂ : ∀ (m : M) {n n' : N} (h : n ⟶ n'),
        (B.functor.obj m).map (h ⊵ᵣ c) ≫ (B.functor.obj m).map (n' ⊴ᵣ f) ≫ (δ m n' c').hom =
          ((B.functor.obj m).map (n ⊴ᵣ f) ≫ (δ m n c').hom) ≫
            (B.functor.obj m).map h ⊵ᵣ c' := by
      intro m n n' h
      rw [← CategoryTheory.Functor.map_comp_assoc, ← MonoidalRightAction.action_exchange,
        CategoryTheory.Functor.map_comp, Category.assoc, hmid, Category.assoc]
    have h₁' : ∀ {m m' : M} (g : m ⟶ m') (n : N),
        (B.functor.map g).app (n ⊙ᵣ c) ≫ (δ m' n c).hom ≫ (B.functor.obj m').obj n ⊴ᵣ f =
          ((δ m n c).hom ≫ (B.functor.obj m).obj n ⊴ᵣ f) ≫
            (B.functor.map g).app n ⊵ᵣ c' := by
      intro m m' g n
      rw [reassoc_of% (hleft g n c), Category.assoc, MonoidalRightAction.action_exchange]
    have h₂' : ∀ (m : M) {n n' : N} (h : n ⟶ n'),
        (B.functor.obj m).map (h ⊵ᵣ c) ≫ (δ m n' c).hom ≫ (B.functor.obj m).obj n' ⊴ᵣ f =
          ((δ m n c).hom ≫ (B.functor.obj m).obj n ⊴ᵣ f) ≫
            (B.functor.obj m).map h ⊵ᵣ c' := by
      intro m n n' h
      rw [reassoc_of% (hmid m h c), Category.assoc, MonoidalRightAction.action_exchange]
    have hg : ∀ (y : Y) (y' : Y'),
        (B.functor.obj (V.obj y)).map (V'.obj y' ⊴ᵣ f) ≫ (δ (V.obj y) (V'.obj y') c').hom =
          (δ (V.obj y) (V'.obj y') c).hom ≫
            (B.functor.obj (V.obj y)).obj (V'.obj y') ⊴ᵣ f := by
      intro y y'
      have h1 : V'.obj y' ⊴ᵣ f ≫ (ι y' c').inv = (ι y' c).inv ≫ V'.map (y' ⊴ᵣ f) := by
        rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, hιr]
      rw [hgen, hgen, ← CategoryTheory.Functor.map_comp_assoc, h1,
        CategoryTheory.Functor.map_comp, Category.assoc, hτr, Category.assoc]
    exact hV.hom_ext₂ hV'
      (F := B.functor ⋙ (Functor.whiskeringLeft N N L).obj
        ((MonoidalRightAction.curriedAction C N).obj c))
      (G := B.functor ⋙ (Functor.whiskeringRight N L L).obj
        ((MonoidalRightAction.curriedAction C L).obj c'))
      (B.precompRightAction hCN c).isRightExactBilinear h₁ h₂ h₁' h₂' hg m n
  have hassoc : ∀ (m : M) (n : N) (c c' : C),
      (δ m n (c ⊗ c')).hom ≫ (αᵣ ((B.functor.obj m).obj n) c c').hom =
        (B.functor.obj m).map (αᵣ n c c').hom ≫ (δ m (n ⊙ᵣ c) c').hom ≫
          (δ m n c).hom ⊵ᵣ c' := by
    intro m n c c'
    have h₁ : ∀ {m m' : M} (g : m ⟶ m') (n : N),
        (B.functor.map g).app (n ⊙ᵣ (c ⊗ c')) ≫ (δ m' n (c ⊗ c')).hom ≫
            (αᵣ ((B.functor.obj m').obj n) c c').hom =
          ((δ m n (c ⊗ c')).hom ≫ (αᵣ ((B.functor.obj m).obj n) c c').hom) ≫
            ((B.functor.map g).app n ⊵ᵣ c) ⊵ᵣ c' := by
      intro m m' g n
      rw [reassoc_of% (hleft g n (c ⊗ c')), MonoidalRightAction.actionHomLeft_tensor]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have h₂ : ∀ (m : M) {n n' : N} (h : n ⟶ n'),
        (B.functor.obj m).map (h ⊵ᵣ (c ⊗ c')) ≫ (δ m n' (c ⊗ c')).hom ≫
            (αᵣ ((B.functor.obj m).obj n') c c').hom =
          ((δ m n (c ⊗ c')).hom ≫ (αᵣ ((B.functor.obj m).obj n) c c').hom) ≫
            ((B.functor.obj m).map h ⊵ᵣ c) ⊵ᵣ c' := by
      intro m n n' h
      rw [reassoc_of% (hmid m h (c ⊗ c')), MonoidalRightAction.actionHomLeft_tensor]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have h₁' : ∀ {m m' : M} (g : m ⟶ m') (n : N),
        (B.functor.map g).app (n ⊙ᵣ (c ⊗ c')) ≫ (B.functor.obj m').map (αᵣ n c c').hom ≫
            (δ m' (n ⊙ᵣ c) c').hom ≫ (δ m' n c).hom ⊵ᵣ c' =
          ((B.functor.obj m).map (αᵣ n c c').hom ≫ (δ m (n ⊙ᵣ c) c').hom ≫
            (δ m n c).hom ⊵ᵣ c') ≫ ((B.functor.map g).app n ⊵ᵣ c) ⊵ᵣ c' := by
      intro m m' g n
      rw [← reassoc_of% ((B.functor.map g).naturality (αᵣ n c c').hom),
        reassoc_of% (hleft g (n ⊙ᵣ c) c'), ← MonoidalRightAction.comp_actionHomLeft, hleft,
        MonoidalRightAction.comp_actionHomLeft, Category.assoc, Category.assoc]
    have h₂' : ∀ (m : M) {n n' : N} (h : n ⟶ n'),
        (B.functor.obj m).map (h ⊵ᵣ (c ⊗ c')) ≫ (B.functor.obj m).map (αᵣ n' c c').hom ≫
            (δ m (n' ⊙ᵣ c) c').hom ≫ (δ m n' c).hom ⊵ᵣ c' =
          ((B.functor.obj m).map (αᵣ n c c').hom ≫ (δ m (n ⊙ᵣ c) c').hom ≫
            (δ m n c).hom ⊵ᵣ c') ≫ ((B.functor.obj m).map h ⊵ᵣ c) ⊵ᵣ c' := by
      intro m n n' h
      have e1 : h ⊵ᵣ (c ⊗ c') ≫ (αᵣ n' c c').hom = (αᵣ n c c').hom ≫ (h ⊵ᵣ c) ⊵ᵣ c' := by
        rw [MonoidalRightAction.actionHomLeft_tensor]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [← CategoryTheory.Functor.map_comp_assoc, e1, CategoryTheory.Functor.map_comp,
        Category.assoc, reassoc_of% (hmid m (h ⊵ᵣ c) c'),
        ← MonoidalRightAction.comp_actionHomLeft, hmid,
        MonoidalRightAction.comp_actionHomLeft, Category.assoc, Category.assoc]
    have hg : ∀ (y : Y) (y' : Y'),
        (δ (V.obj y) (V'.obj y') (c ⊗ c')).hom ≫
            (αᵣ ((B.functor.obj (V.obj y)).obj (V'.obj y')) c c').hom =
          (B.functor.obj (V.obj y)).map (αᵣ (V'.obj y') c c').hom ≫
            (δ (V.obj y) (V'.obj y' ⊙ᵣ c) c').hom ≫ (δ (V.obj y) (V'.obj y') c).hom ⊵ᵣ c' := by
      intro y y'
      have e1 : (δ (V.obj y) (V'.obj y' ⊙ᵣ c) c').hom =
          (B.functor.obj (V.obj y)).map ((ι y' c).inv ⊵ᵣ c') ≫
            (δ (V.obj y) (V'.obj (y' ⊙ᵣ c)) c').hom ≫
              (B.functor.obj (V.obj y)).map (ι y' c).hom ⊵ᵣ c' := by
        rw [← hmid (V.obj y) (ι y' c).hom c', ← CategoryTheory.Functor.map_comp_assoc,
          ← MonoidalRightAction.comp_actionHomLeft, Iso.inv_hom_id,
          MonoidalRightAction.id_actionHomLeft, CategoryTheory.Functor.map_id,
          Category.id_comp]
      have e2 : (ι y' (c ⊗ c')).inv ≫ V'.map (αᵣ y' c c').hom =
          (αᵣ (V'.obj y') c c').hom ≫ (ι y' c).inv ⊵ᵣ c' ≫ (ι (y' ⊙ᵣ c) c').inv := by
        rw [Iso.inv_comp_eq, reassoc_of% (hιa y' c c'),
          ← MonoidalRightAction.comp_actionHomLeft_assoc, Iso.hom_inv_id,
          MonoidalRightAction.id_actionHomLeft, Category.id_comp, Iso.hom_inv_id,
          Category.comp_id]
      rw [e1, hgen, hgen, hgen, Category.assoc, hτa]
      simp only [Category.assoc, MonoidalRightAction.comp_actionHomLeft]
      rw [← CategoryTheory.Functor.map_comp_assoc, e2]
      simp only [CategoryTheory.Functor.map_comp, Category.assoc]
      congr 4
      rw [← MonoidalRightAction.comp_actionHomLeft_assoc, ← CategoryTheory.Functor.map_comp,
        Iso.hom_inv_id, CategoryTheory.Functor.map_id, MonoidalRightAction.id_actionHomLeft,
        Category.id_comp]
    exact hV.hom_ext₂ hV'
      (F := B.functor ⋙ (Functor.whiskeringLeft N N L).obj
        ((MonoidalRightAction.curriedAction C N).obj (c ⊗ c')))
      (G := B.functor ⋙ (Functor.whiskeringRight N L L).obj
        ((MonoidalRightAction.curriedAction C L).obj c ⋙
          (MonoidalRightAction.curriedAction C L).obj c'))
      (B.precompRightAction hCN (c ⊗ c')).isRightExactBilinear h₁ h₂ h₁' h₂' hg m n
  have hunit : ∀ (m : M) (n : N),
      (δ m n (𝟙_ C)).hom ≫ (ρᵣ ((B.functor.obj m).obj n)).hom =
        (B.functor.obj m).map (ρᵣ n).hom := by
    have h₁ : ∀ {m m' : M} (g : m ⟶ m') (n : N),
        (B.functor.map g).app (n ⊙ᵣ 𝟙_ C) ≫ (δ m' n (𝟙_ C)).hom ≫
            (ρᵣ ((B.functor.obj m').obj n)).hom =
          ((δ m n (𝟙_ C)).hom ≫ (ρᵣ ((B.functor.obj m).obj n)).hom) ≫
            (B.functor.map g).app n := by
      intro m m' g n
      rw [reassoc_of% (hleft g n (𝟙_ C)), MonoidalRightAction.unit_actionHomRight]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have h₂ : ∀ (m : M) {n n' : N} (h : n ⟶ n'),
        (B.functor.obj m).map (h ⊵ᵣ 𝟙_ C) ≫ (δ m n' (𝟙_ C)).hom ≫
            (ρᵣ ((B.functor.obj m).obj n')).hom =
          ((δ m n (𝟙_ C)).hom ≫ (ρᵣ ((B.functor.obj m).obj n)).hom) ≫
            (B.functor.obj m).map h := by
      intro m n n' h
      rw [reassoc_of% (hmid m h (𝟙_ C)), MonoidalRightAction.unit_actionHomRight]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have h₁' : ∀ {m m' : M} (g : m ⟶ m') (n : N),
        (B.functor.map g).app (n ⊙ᵣ 𝟙_ C) ≫ (B.functor.obj m').map (ρᵣ n).hom =
          (B.functor.obj m).map (ρᵣ n).hom ≫ (B.functor.map g).app n :=
      fun g n => ((B.functor.map g).naturality (ρᵣ n).hom).symm
    have h₂' : ∀ (m : M) {n n' : N} (h : n ⟶ n'),
        (B.functor.obj m).map (h ⊵ᵣ 𝟙_ C) ≫ (B.functor.obj m).map (ρᵣ n').hom =
          (B.functor.obj m).map (ρᵣ n).hom ≫ (B.functor.obj m).map h := by
      intro m n n' h
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
        MonoidalRightAction.unit_actionHomRight]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hg : ∀ (y : Y) (y' : Y'),
        (δ (V.obj y) (V'.obj y') (𝟙_ C)).hom ≫
            (ρᵣ ((B.functor.obj (V.obj y)).obj (V'.obj y'))).hom =
          (B.functor.obj (V.obj y)).map (ρᵣ (V'.obj y')).hom := by
      intro y y'
      have e2 : (ι y' (𝟙_ C)).inv ≫ V'.map (ρᵣ y').hom = (ρᵣ (V'.obj y')).hom := by
        rw [Iso.inv_comp_eq, hιu]
      rw [hgen, Category.assoc, hτu, ← CategoryTheory.Functor.map_comp, e2]
    exact hV.hom_ext₂ hV'
      (F := B.functor ⋙ (Functor.whiskeringLeft N N L).obj
        ((MonoidalRightAction.curriedAction C N).obj (𝟙_ C))) (G := B.functor)
      (B.precompRightAction hCN (𝟙_ C)).isRightExactBilinear h₁ h₂ h₁' h₂' hg
  exact ⟨{ iso := δ
           naturality_left := hleft
           naturality_middle := hmid
           naturality_right := hright
           associativity := hassoc
           unitality := hunit
           balancing := hbal }, fun y y' c => by rw [← hι, ← hτ]; exact hgen y y' c⟩

end TensorCat
