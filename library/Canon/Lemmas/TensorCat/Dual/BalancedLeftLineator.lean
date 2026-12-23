/-
Left lineators of a balanced functor from left lineators of its restriction to generators.
-/
import Canon.Lemmas.TensorCat.Dual.BalancedDataLineator
import Canon.Lemmas.TensorCat.Dual.BalancedGeneratorsIso
import Canon.Lemmas.TensorCat.Dual.CompositeLeftAction

/-!
# Left lineators of balanced functors from generators

Let `B : M × N → L` be a `W`-balanced functor, where `M` is an `A`–`W`-bimodule category and
`A` acts on `L` from the left. Isomorphisms `B (a ⊙ₗ m, n) ≅ a ⊙ₗ B (m, n)` are obtained
from such isomorphisms for the restriction of `B` to generators: for every object `a` the
functors `(m, n) ↦ B (a ⊙ₗ m, n)` and `(m, n) ↦ a ⊙ₗ B (m, n)` are balanced, an isomorphism
between their restrictions to generators extends to an isomorphism of balanced functors,
and the coherence of the extension is checked on generators.

* `TensorCat.BalancedFunctor.toBalancedData`: the functor of two variables with a balancing
  underlying a balanced functor.
* `TensorCat.IsRexDense.hom_ext₂`: families of morphisms natural in two variables are
  determined by their values at generators.
* `TensorCat.BalancedFunctor.leftLineatorIso`: the isomorphism on generators.
* `TensorCat.BalancedFunctor.exists_leftLineator`: the extension.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

variable {k : Type w} [Field k]
  {X : Type u} [Category.{v} X] [MonoidalCategory X]
  {W : Type u} [Category.{v} W] [MonoidalCategory W]
  {A : Type u} [Category.{v} A] [MonoidalCategory A]
  {Y : Type u} [Category.{v} Y] [MonoidalRightAction X Y] [MonoidalLeftAction A Y]
  [BimoduleCategory A X Y]
  {Y' : Type u} [Category.{v} Y'] [MonoidalLeftAction X Y']
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction W M]
  [MonoidalLeftAction A M] [BimoduleCategory A W M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction W N]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L] [MonoidalLeftAction A L]
  {U : X ⥤ W} [U.Monoidal] {V : Y ⥤ M} {V' : Y' ⥤ N}

omit [BimoduleCategory A W M] in
/-- Naturality in the first variable of the comparison of `B (a ⊙ₗ m, n)` with
`a ⊙ₗ B (m, n)` on objects `m` identified with generators. -/
private theorem leftLineatorIso_naturality_left (B : BalancedFunctor k W M N L) (a : A)
    {p₁ p₂ m₁ m₂ : M} (n : N) (ι₁ : p₁ ≅ a ⊙ₗ m₁) (ι₂ : p₂ ≅ a ⊙ₗ m₂) (f : m₁ ⟶ m₂)
    (f' : p₁ ⟶ p₂) (hf : f' ≫ ι₂.hom = ι₁.hom ≫ a ⊴ₗ f)
    (τ₁ : (B.functor.obj p₁).obj n ≅ a ⊙ₗ (B.functor.obj m₁).obj n)
    (τ₂ : (B.functor.obj p₂).obj n ≅ a ⊙ₗ (B.functor.obj m₂).obj n)
    (hτ : (B.functor.map f').app n ≫ τ₂.hom = τ₁.hom ≫ a ⊴ₗ (B.functor.map f).app n) :
    (B.functor.map (a ⊴ₗ f)).app n ≫ (B.functor.map ι₂.inv).app n ≫ τ₂.hom =
      ((B.functor.map ι₁.inv).app n ≫ τ₁.hom) ≫ a ⊴ₗ (B.functor.map f).app n := by
  have h1 : a ⊴ₗ f ≫ ι₂.inv = ι₁.inv ≫ f' := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, hf]
  rw [← NatTrans.comp_app_assoc, ← CategoryTheory.Functor.map_comp, h1,
    CategoryTheory.Functor.map_comp, NatTrans.comp_app, Category.assoc, hτ, Category.assoc]

omit [BimoduleCategory A W M] in
/-- Naturality in the second variable of the comparison of `B (a ⊙ₗ m, n)` with
`a ⊙ₗ B (m, n)` on objects `m` identified with generators. -/
private theorem leftLineatorIso_naturality_right (B : BalancedFunctor k W M N L) (a : A)
    {p m : M} {n₁ n₂ : N} (ι : p ≅ a ⊙ₗ m) (g : n₁ ⟶ n₂)
    (τ₁ : (B.functor.obj p).obj n₁ ≅ a ⊙ₗ (B.functor.obj m).obj n₁)
    (τ₂ : (B.functor.obj p).obj n₂ ≅ a ⊙ₗ (B.functor.obj m).obj n₂)
    (hτ : (B.functor.obj p).map g ≫ τ₂.hom = τ₁.hom ≫ a ⊴ₗ (B.functor.obj m).map g) :
    (B.functor.obj (a ⊙ₗ m)).map g ≫ (B.functor.map ι.inv).app n₂ ≫ τ₂.hom =
      ((B.functor.map ι.inv).app n₁ ≫ τ₁.hom) ≫ a ⊴ₗ (B.functor.obj m).map g := by
  rw [reassoc_of% ((B.functor.map ι.inv).naturality g), hτ, Category.assoc]

/-- Compatibility with the balancings of the comparison of `B (a ⊙ₗ m, n)` with
`a ⊙ₗ B (m, n)` on objects identified with generators. -/
private theorem leftLineatorIso_comm (B : BalancedFunctor k W M N L) (a : A)
    {m p q pq qp : M} {w : W} {n n₁ : N} (ι : p ≅ a ⊙ₗ m) (ρ : q ≅ m ⊙ᵣ w)
    (ρ' : pq ≅ p ⊙ᵣ w) (ι' : qp ≅ a ⊙ₗ q) (μ : pq ≅ qp) (ℓ : n₁ ≅ w ⊙ₗ n)
    (hlo : μ.hom ≫ ι'.hom ≫ a ⊴ₗ ρ.hom =
      ρ'.hom ≫ ι.hom ⊵ᵣ w ≫ (BimoduleCategory.middleAssocIso a m w).hom)
    (τ₁ : (B.functor.obj p).obj n₁ ≅ a ⊙ₗ (B.functor.obj m).obj n₁)
    (τ₂ : (B.functor.obj qp).obj n ≅ a ⊙ₗ (B.functor.obj q).obj n)
    (ht : ((B.functor.map ρ'.hom).app n ≫ (B.balancing p w n).hom ≫
          (B.functor.obj p).map ℓ.inv) ≫ τ₁.hom =
        (B.functor.map μ.hom).app n ≫ τ₂.hom ≫
          a ⊴ₗ ((B.functor.map ρ.hom).app n ≫ (B.balancing m w n).hom ≫
            (B.functor.obj m).map ℓ.inv)) :
    ((B.functor.map (a ⊴ₗ ρ.hom)).app n ≫
        ((B.functor.map (BimoduleCategory.middleAssocIso a m w).inv).app n ≫
          (B.balancing (a ⊙ₗ m) w n).hom) ≫ (B.functor.obj (a ⊙ₗ m)).map ℓ.inv) ≫
        (B.functor.map ι.inv).app n₁ ≫ τ₁.hom =
      ((B.functor.map ι'.inv).app n ≫ τ₂.hom) ≫
        a ⊴ₗ (B.functor.map ρ.hom).app n ≫ a ⊴ₗ (B.balancing m w n).hom ≫
          a ⊴ₗ (B.functor.obj m).map ℓ.inv := by
  have h3 : a ⊴ₗ ρ.hom ≫ (BimoduleCategory.middleAssocIso a m w).inv ≫ ι.inv ⊵ᵣ w =
      ι'.inv ≫ μ.inv ≫ ρ'.hom := by
    rw [← cancel_epi ι'.hom, ← cancel_epi μ.hom, reassoc_of% hlo]
    simp only [Iso.hom_inv_id_assoc, ← MonoidalRightAction.comp_actionHomLeft,
      Iso.hom_inv_id, MonoidalRightAction.id_actionHomLeft, Category.comp_id]
  have h2 := B.balancing_naturality ι.inv (𝟙 w) (𝟙 n)
  rw [MonoidalRightAction.actionHom_id, CategoryTheory.Functor.map_id, Category.id_comp,
    MonoidalLeftAction.actionHom_id, MonoidalLeftAction.id_actionHomLeft,
    CategoryTheory.Functor.map_id, Category.comp_id] at h2
  have h1 : (B.functor.obj (a ⊙ₗ m)).map ℓ.inv ≫ (B.functor.map ι.inv).app n₁ =
      (B.functor.map ι.inv).app (w ⊙ₗ n) ≫ (B.functor.obj p).map ℓ.inv :=
    (B.functor.map ι.inv).naturality ℓ.inv
  have h4 : (B.functor.map μ.inv).app n ≫ (B.functor.map μ.hom).app n = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, NatTrans.id_app]
  calc _ = (B.functor.map (a ⊴ₗ ρ.hom ≫ (BimoduleCategory.middleAssocIso a m w).inv ≫
            ι.inv ⊵ᵣ w)).app n ≫ (B.balancing p w n).hom ≫ (B.functor.obj p).map ℓ.inv ≫
              τ₁.hom := by
        simp only [Category.assoc, CategoryTheory.Functor.map_comp, NatTrans.comp_app]
        rw [reassoc_of% h1, ← reassoc_of% h2]
    _ = (B.functor.map ι'.inv).app n ≫ (B.functor.map μ.inv).app n ≫
          ((B.functor.map ρ'.hom).app n ≫ (B.balancing p w n).hom ≫
            (B.functor.obj p).map ℓ.inv) ≫ τ₁.hom := by
        rw [h3]
        simp only [Category.assoc, CategoryTheory.Functor.map_comp, NatTrans.comp_app]
    _ = _ := by
        rw [ht, reassoc_of% h4, Category.assoc, MonoidalLeftAction.actionHomRight_comp,
          MonoidalLeftAction.actionHomRight_comp]

/-- The isomorphism, on generators, between the balanced functors `(m, n) ↦ B (a ⊙ₗ m, n)`
and `(m, n) ↦ a ⊙ₗ B (m, n)` that a left lineator of the restriction of `B` to generators
defines. -/
noncomputable def BalancedFunctor.leftLineatorIso
    (hAM : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A M).obj a))
    (hAL : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A L).obj a))
    {r : RightLinearOver U V} (l : LeftLinearOver U V') {lo : LeftLinearOver (𝟭 A) V}
    (hlo : IsBilinearOver lo r) (B : BalancedFunctor k W M N L)
    (t : (B.restrictData r l).LeftLineator A) (a : A) :
    ((B.precompLeftAction hAM a).restrictData r l).Iso
      ((B.postcomp ((MonoidalLeftAction.curriedAction A L).obj a) (hAL a)).restrictData r l)
      where
  iso y y' := (B.functor.mapIso (lo.iso a y).symm).app (V'.obj y') ≪≫ t.iso a y y'
  naturality_left {y₁ y₂} f y' :=
    leftLineatorIso_naturality_left B a (V'.obj y') (lo.iso a y₁) (lo.iso a y₂) (V.map f)
      (V.map (a ⊴ₗ f)) (lo.naturality_right a f) (t.iso a y₁ y') (t.iso a y₂ y')
      (t.naturality_middle a f y')
  naturality_right y {y₁' y₂'} g :=
    leftLineatorIso_naturality_right B a (lo.iso a y) (V'.map g) (t.iso a y y₁')
      (t.iso a y y₂') (t.naturality_right a y g)
  comm y x y' :=
    leftLineatorIso_comm B a (lo.iso a y) (r.iso y x) (r.iso (a ⊙ₗ y) x)
      (lo.iso a (y ⊙ᵣ x)) (V.mapIso (BimoduleCategory.middleAssocIso a y x)) (l.iso x y')
      (hlo a y x) (t.iso a y (x ⊙ₗ y')) (t.iso a (y ⊙ᵣ x) y') (t.balancing a y x y')

/-- The functor of two variables with a balancing that underlies a balanced functor. -/
def BalancedFunctor.toBalancedData (B : BalancedFunctor k W M N L) : BalancedData W M N L where
  functor := B.functor
  balancing := B.balancing
  balancing_naturality := B.balancing_naturality
  pentagon := B.pentagon
  triangle := B.triangle

/-- Two families of morphisms between the values of two functors of two variables, each
natural in both variables, agree when they agree at the pairs of objects in the images of two
dense functors and the source functor is right exact linear in each variable. -/
theorem IsRexDense.hom_ext₂ {Z Z' : Type u} [Category.{v} Z] [Category.{v} Z'] {V : Z ⥤ M}
    {V' : Z' ⥤ N} (hV : IsRexDense k V) (hV' : IsRexDense k V') {F G : M ⥤ N ⥤ L}
    (hF : IsRightExactBilinear k F) {γ γ' : ∀ (m : M) (n : N), (F.obj m).obj n ⟶ (G.obj m).obj n}
    (h₁ : ∀ {m m' : M} (f : m ⟶ m') (n : N),
      (F.map f).app n ≫ γ m' n = γ m n ≫ (G.map f).app n)
    (h₂ : ∀ (m : M) {n n' : N} (g : n ⟶ n'),
      (F.obj m).map g ≫ γ m n' = γ m n ≫ (G.obj m).map g)
    (h₁' : ∀ {m m' : M} (f : m ⟶ m') (n : N),
      (F.map f).app n ≫ γ' m' n = γ' m n ≫ (G.map f).app n)
    (h₂' : ∀ (m : M) {n n' : N} (g : n ⟶ n'),
      (F.obj m).map g ≫ γ' m n' = γ' m n ≫ (G.obj m).map g)
    (h : ∀ (z : Z) (z' : Z'), γ (V.obj z) (V'.obj z') = γ' (V.obj z) (V'.obj z')) (m : M)
    (n : N) : γ m n = γ' m n := by
  let Γ : F ⟶ G :=
    { app := fun m => { app := fun n => γ m n, naturality := fun _ _ g => h₂ m g }
      naturality := fun _ _ f => by
        ext n
        exact h₁ f n }
  let Γ' : F ⟶ G :=
    { app := fun m => { app := fun n => γ' m n, naturality := fun _ _ g => h₂' m g }
      naturality := fun _ _ f => by
        ext n
        exact h₁' f n }
  have key : Γ = Γ' := hV.natTrans_ext₂ hV' hF h
  exact congrArg (fun t => (t.app m).app n) key

variable [Preadditive W] [Linear k W]

/-- A left lineator of the restriction of a balanced functor `B` to generators extends to a
left lineator of `B`: the generators are the objects in the images of functors `V : Y ⥤ M`
and `V' : Y' ⥤ N` that are dense for right exact functors and commute with the actions
through a dense monoidal functor `U : X ⥤ W`, the functor `V` commutes with the left actions
of `A` compatibly with the right actions, and all actions are right exact linear in the
module variable. At the generators the lineator is the given one, up to the isomorphism
`V (a ⊙ₗ y) ≅ a ⊙ₗ V y`. -/
theorem BalancedFunctor.exists_leftLineator
    (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›)
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction W M))
    (hAM : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A M).obj a))
    (hAL : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A L).obj a))
    (hU : IsRexDense k U) (hV : IsRexDense k V) (hV' : IsRexDense k V')
    {r : RightLinearOver U V} (l : LeftLinearOver U V') {lo : LeftLinearOver (𝟭 A) V}
    (hlo : IsBilinearOver lo r) (B : BalancedFunctor k W M N L)
    (t : (B.restrictData r l).LeftLineator A) :
    ∃ T : B.toBalancedData.LeftLineator A, ∀ (a : A) (y : Y) (y' : Y'),
      (T.iso a (V.obj y) (V'.obj y')).hom =
        (B.functor.map (lo.iso a y).inv).app (V'.obj y') ≫ (t.iso a y y').hom := by
  have hφ := fun a => BalancedFunctor.exists_iso_of_restrictData hL hM hU hV hV' r l
    (B.precompLeftAction hAM a) (B.postcomp _ (hAL a)) (B.leftLineatorIso hAM hAL l hlo t a)
  choose φ hφ using hφ
  obtain ⟨δ, hδ⟩ : ∃ δ : ∀ (a : A) (m : M) (n : N),
      (B.functor.obj (a ⊙ₗ m)).obj n ≅ a ⊙ₗ (B.functor.obj m).obj n,
      ∀ a m n, (δ a m n).hom = ((φ a).hom.natTrans.app m).app n :=
    ⟨fun a m n => ((functorIso (φ a)).app m).app n, fun _ _ _ => rfl⟩
  obtain ⟨ι, hιl, hιa, hιu, hι⟩ : ∃ ι : ∀ (a : A) (y : Y), V.obj (a ⊙ₗ y) ≅ a ⊙ₗ V.obj y,
      (∀ {a a' : A} (f : a ⟶ a') (y : Y),
        V.map (f ⊵ₗ y) ≫ (ι a' y).hom = (ι a y).hom ≫ f ⊵ₗ V.obj y) ∧
      (∀ (a a' : A) (y : Y), (ι (a ⊗ a') y).hom ≫ (αₗ a a' (V.obj y)).hom =
        V.map (αₗ a a' y).hom ≫ (ι a (a' ⊙ₗ y)).hom ≫ a ⊴ₗ (ι a' y).hom) ∧
      (∀ y : Y, (ι (𝟙_ A) y).hom ≫ (λₗ (V.obj y)).hom = V.map (λₗ y).hom) ∧
      ∀ a y, ι a y = lo.iso a y :=
    ⟨fun a y => lo.iso a y, fun f y => lo.naturality_left f y,
      fun a a' y => by simpa using lo.associativity a a' y,
      fun y => by simpa using lo.unitality y, fun _ _ => rfl⟩
  obtain ⟨τ, hτl, hτa, hτu, hτ⟩ : ∃ τ : ∀ (a : A) (y : Y) (y' : Y'),
      (B.functor.obj (V.obj (a ⊙ₗ y))).obj (V'.obj y') ≅
        a ⊙ₗ (B.functor.obj (V.obj y)).obj (V'.obj y'),
      (∀ {a a' : A} (f : a ⟶ a') (y : Y) (y' : Y'),
        (B.functor.map (V.map (f ⊵ₗ y))).app (V'.obj y') ≫ (τ a' y y').hom =
          (τ a y y').hom ≫ f ⊵ₗ (B.functor.obj (V.obj y)).obj (V'.obj y')) ∧
      (∀ (a a' : A) (y : Y) (y' : Y'), (τ (a ⊗ a') y y').hom ≫
          (αₗ a a' ((B.functor.obj (V.obj y)).obj (V'.obj y'))).hom =
        (B.functor.map (V.map (αₗ a a' y).hom)).app (V'.obj y') ≫ (τ a (a' ⊙ₗ y) y').hom ≫
          a ⊴ₗ (τ a' y y').hom) ∧
      (∀ (y : Y) (y' : Y'), (τ (𝟙_ A) y y').hom ≫
          (λₗ ((B.functor.obj (V.obj y)).obj (V'.obj y'))).hom =
        (B.functor.map (V.map (λₗ y).hom)).app (V'.obj y')) ∧
      ∀ a y y', τ a y y' = t.iso a y y' :=
    ⟨fun a y y' => t.iso a y y', fun f y y' => t.naturality_left f y y',
      fun a a' y y' => t.associativity a a' y y', fun y y' => t.unitality y y',
      fun _ _ _ => rfl⟩
  have hgen : ∀ (a : A) (y : Y) (y' : Y'), (δ a (V.obj y) (V'.obj y')).hom =
      (B.functor.map (ι a y).inv).app (V'.obj y') ≫ (τ a y y').hom := by
    intro a y y'
    rw [hδ, hι, hτ]
    exact hφ a y y'
  have hmid : ∀ (a : A) {m m' : M} (g : m ⟶ m') (n : N),
      (B.functor.map (a ⊴ₗ g)).app n ≫ (δ a m' n).hom =
        (δ a m n).hom ≫ a ⊴ₗ (B.functor.map g).app n := by
    intro a m m' g n
    rw [hδ, hδ]
    exact congrArg (fun t => t.app n) ((φ a).hom.natTrans.naturality g)
  have hright : ∀ (a : A) (m : M) {n n' : N} (h : n ⟶ n'),
      (B.functor.obj (a ⊙ₗ m)).map h ≫ (δ a m n').hom =
        (δ a m n).hom ≫ a ⊴ₗ (B.functor.obj m).map h := by
    intro a m n n' h
    rw [hδ, hδ]
    exact ((φ a).hom.natTrans.app m).naturality h
  have hbal : ∀ (a : A) (m : M) (w : W) (n : N),
      (B.balancing (a ⊙ₗ m) w n).hom ≫ (δ a m (w ⊙ₗ n)).hom =
        (B.functor.map (BimoduleCategory.middleAssocIso a m w).hom).app n ≫
          (δ a (m ⊙ᵣ w) n).hom ≫ a ⊴ₗ (B.balancing m w n).hom := by
    intro a m w n
    have h : ((B.functor.map (BimoduleCategory.middleAssocIso a m w).inv).app n ≫
          (B.balancing (a ⊙ₗ m) w n).hom) ≫ (δ a m (w ⊙ₗ n)).hom =
        (δ a (m ⊙ᵣ w) n).hom ≫ a ⊴ₗ (B.balancing m w n).hom := by
      rw [hδ, hδ]
      exact (φ a).hom.comm m w n
    rw [← cancel_epi ((B.functor.map (BimoduleCategory.middleAssocIso a m w).inv).app n),
      ← Category.assoc, h, ← NatTrans.comp_app_assoc, ← CategoryTheory.Functor.map_comp,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  have hleft : ∀ {a a' : A} (f : a ⟶ a') (m : M) (n : N),
      (B.functor.map (f ⊵ₗ m)).app n ≫ (δ a' m n).hom =
        (δ a m n).hom ≫ f ⊵ₗ (B.functor.obj m).obj n := by
    intro a a' f
    have h₁ : ∀ {m m' : M} (g : m ⟶ m') (n : N),
        (B.functor.map (a ⊴ₗ g)).app n ≫ (B.functor.map (f ⊵ₗ m')).app n ≫ (δ a' m' n).hom =
          ((B.functor.map (f ⊵ₗ m)).app n ≫ (δ a' m n).hom) ≫
            a' ⊴ₗ (B.functor.map g).app n := by
      intro m m' g n
      rw [← NatTrans.comp_app_assoc, ← CategoryTheory.Functor.map_comp,
        MonoidalLeftAction.action_exchange, CategoryTheory.Functor.map_comp,
        NatTrans.comp_app, Category.assoc, hmid, Category.assoc]
    have h₂ : ∀ (m : M) {n n' : N} (h : n ⟶ n'),
        (B.functor.obj (a ⊙ₗ m)).map h ≫ (B.functor.map (f ⊵ₗ m)).app n' ≫ (δ a' m n').hom =
          ((B.functor.map (f ⊵ₗ m)).app n ≫ (δ a' m n).hom) ≫
            a' ⊴ₗ (B.functor.obj m).map h := by
      intro m n n' h
      rw [reassoc_of% ((B.functor.map (f ⊵ₗ m)).naturality h), hright, Category.assoc]
    have h₁' : ∀ {m m' : M} (g : m ⟶ m') (n : N),
        (B.functor.map (a ⊴ₗ g)).app n ≫ (δ a m' n).hom ≫ f ⊵ₗ (B.functor.obj m').obj n =
          ((δ a m n).hom ≫ f ⊵ₗ (B.functor.obj m).obj n) ≫
            a' ⊴ₗ (B.functor.map g).app n := by
      intro m m' g n
      rw [reassoc_of% (hmid a g n), Category.assoc, MonoidalLeftAction.action_exchange]
    have h₂' : ∀ (m : M) {n n' : N} (h : n ⟶ n'),
        (B.functor.obj (a ⊙ₗ m)).map h ≫ (δ a m n').hom ≫ f ⊵ₗ (B.functor.obj m).obj n' =
          ((δ a m n).hom ≫ f ⊵ₗ (B.functor.obj m).obj n) ≫
            a' ⊴ₗ (B.functor.obj m).map h := by
      intro m n n' h
      rw [reassoc_of% (hright a m h), Category.assoc, MonoidalLeftAction.action_exchange]
    have hg : ∀ (y : Y) (y' : Y'),
        (B.functor.map (f ⊵ₗ V.obj y)).app (V'.obj y') ≫ (δ a' (V.obj y) (V'.obj y')).hom =
          (δ a (V.obj y) (V'.obj y')).hom ≫
            f ⊵ₗ (B.functor.obj (V.obj y)).obj (V'.obj y') := by
      intro y y'
      have h1 : f ⊵ₗ V.obj y ≫ (ι a' y).inv = (ι a y).inv ≫ V.map (f ⊵ₗ y) := by
        rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, hιl]
      rw [hgen, hgen, ← NatTrans.comp_app_assoc, ← CategoryTheory.Functor.map_comp, h1,
        CategoryTheory.Functor.map_comp, NatTrans.comp_app, Category.assoc, hτl,
        Category.assoc]
    exact hV.hom_ext₂ hV'
      (F := (MonoidalLeftAction.curriedAction A M).obj a ⋙ B.functor)
      (G := B.functor ⋙ (Functor.whiskeringRight N L L).obj
        ((MonoidalLeftAction.curriedAction A L).obj a'))
      (B.precompLeftAction hAM a).isRightExactBilinear h₁ h₂ h₁' h₂' hg
  have hassoc : ∀ (a a' : A) (m : M) (n : N),
      (δ (a ⊗ a') m n).hom ≫ (αₗ a a' ((B.functor.obj m).obj n)).hom =
        (B.functor.map (αₗ a a' m).hom).app n ≫ (δ a (a' ⊙ₗ m) n).hom ≫
          a ⊴ₗ (δ a' m n).hom := by
    intro a a'
    have h₁ : ∀ {m m' : M} (g : m ⟶ m') (n : N),
        (B.functor.map ((a ⊗ a') ⊴ₗ g)).app n ≫ (δ (a ⊗ a') m' n).hom ≫
            (αₗ a a' ((B.functor.obj m').obj n)).hom =
          ((δ (a ⊗ a') m n).hom ≫ (αₗ a a' ((B.functor.obj m).obj n)).hom) ≫
            a ⊴ₗ a' ⊴ₗ (B.functor.map g).app n := by
      intro m m' g n
      rw [reassoc_of% (hmid (a ⊗ a') g n), MonoidalLeftAction.tensor_actionHomRight]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have h₂ : ∀ (m : M) {n n' : N} (h : n ⟶ n'),
        (B.functor.obj ((a ⊗ a') ⊙ₗ m)).map h ≫ (δ (a ⊗ a') m n').hom ≫
            (αₗ a a' ((B.functor.obj m).obj n')).hom =
          ((δ (a ⊗ a') m n).hom ≫ (αₗ a a' ((B.functor.obj m).obj n)).hom) ≫
            a ⊴ₗ a' ⊴ₗ (B.functor.obj m).map h := by
      intro m n n' h
      rw [reassoc_of% (hright (a ⊗ a') m h), MonoidalLeftAction.tensor_actionHomRight]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have h₁' : ∀ {m m' : M} (g : m ⟶ m') (n : N),
        (B.functor.map ((a ⊗ a') ⊴ₗ g)).app n ≫ (B.functor.map (αₗ a a' m').hom).app n ≫
            (δ a (a' ⊙ₗ m') n).hom ≫ a ⊴ₗ (δ a' m' n).hom =
          ((B.functor.map (αₗ a a' m).hom).app n ≫ (δ a (a' ⊙ₗ m) n).hom ≫
            a ⊴ₗ (δ a' m n).hom) ≫ a ⊴ₗ a' ⊴ₗ (B.functor.map g).app n := by
      intro m m' g n
      have e1 : (a ⊗ a') ⊴ₗ g ≫ (αₗ a a' m').hom = (αₗ a a' m).hom ≫ a ⊴ₗ a' ⊴ₗ g := by
        rw [MonoidalLeftAction.tensor_actionHomRight]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [← NatTrans.comp_app_assoc, ← CategoryTheory.Functor.map_comp, e1,
        CategoryTheory.Functor.map_comp, NatTrans.comp_app, Category.assoc,
        reassoc_of% (hmid a (a' ⊴ₗ g) n), ← MonoidalLeftAction.actionHomRight_comp, hmid,
        MonoidalLeftAction.actionHomRight_comp, Category.assoc, Category.assoc]
    have h₂' : ∀ (m : M) {n n' : N} (h : n ⟶ n'),
        (B.functor.obj ((a ⊗ a') ⊙ₗ m)).map h ≫ (B.functor.map (αₗ a a' m).hom).app n' ≫
            (δ a (a' ⊙ₗ m) n').hom ≫ a ⊴ₗ (δ a' m n').hom =
          ((B.functor.map (αₗ a a' m).hom).app n ≫ (δ a (a' ⊙ₗ m) n).hom ≫
            a ⊴ₗ (δ a' m n).hom) ≫ a ⊴ₗ a' ⊴ₗ (B.functor.obj m).map h := by
      intro m n n' h
      rw [reassoc_of% ((B.functor.map (αₗ a a' m).hom).naturality h),
        reassoc_of% (hright a (a' ⊙ₗ m) h), ← MonoidalLeftAction.actionHomRight_comp, hright,
        MonoidalLeftAction.actionHomRight_comp, Category.assoc, Category.assoc]
    have hg : ∀ (y : Y) (y' : Y'),
        (δ (a ⊗ a') (V.obj y) (V'.obj y')).hom ≫
            (αₗ a a' ((B.functor.obj (V.obj y)).obj (V'.obj y'))).hom =
          (B.functor.map (αₗ a a' (V.obj y)).hom).app (V'.obj y') ≫
            (δ a (a' ⊙ₗ V.obj y) (V'.obj y')).hom ≫ a ⊴ₗ (δ a' (V.obj y) (V'.obj y')).hom := by
      intro y y'
      have e1 : (δ a (a' ⊙ₗ V.obj y) (V'.obj y')).hom =
          (B.functor.map (a ⊴ₗ (ι a' y).inv)).app (V'.obj y') ≫
            (δ a (V.obj (a' ⊙ₗ y)) (V'.obj y')).hom ≫
              a ⊴ₗ (B.functor.map (ι a' y).hom).app (V'.obj y') := by
        rw [← hmid a (ι a' y).hom (V'.obj y'), ← NatTrans.comp_app_assoc,
          ← CategoryTheory.Functor.map_comp, ← MonoidalLeftAction.actionHomRight_comp,
          Iso.inv_hom_id, MonoidalLeftAction.actionHomRight_id,
          CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
      have e2 : (ι (a ⊗ a') y).inv ≫ V.map (αₗ a a' y).hom =
          (αₗ a a' (V.obj y)).hom ≫ a ⊴ₗ (ι a' y).inv ≫ (ι a (a' ⊙ₗ y)).inv := by
        rw [Iso.inv_comp_eq, reassoc_of% (hιa a a' y),
          ← MonoidalLeftAction.actionHomRight_comp_assoc, Iso.hom_inv_id,
          MonoidalLeftAction.actionHomRight_id, Category.id_comp, Iso.hom_inv_id,
          Category.comp_id]
      rw [e1, hgen, hgen, hgen, Category.assoc, hτa]
      simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp]
      rw [← NatTrans.comp_app_assoc, ← CategoryTheory.Functor.map_comp, e2]
      simp only [CategoryTheory.Functor.map_comp, NatTrans.comp_app, Category.assoc]
      congr 4
      rw [← MonoidalLeftAction.actionHomRight_comp_assoc, ← NatTrans.comp_app,
        ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
        NatTrans.id_app, MonoidalLeftAction.actionHomRight_id, Category.id_comp]
    exact hV.hom_ext₂ hV'
      (F := (MonoidalLeftAction.curriedAction A M).obj (a ⊗ a') ⋙ B.functor)
      (G := B.functor ⋙ (Functor.whiskeringRight N L L).obj
        ((MonoidalLeftAction.curriedAction A L).obj a' ⋙
          (MonoidalLeftAction.curriedAction A L).obj a))
      (B.precompLeftAction hAM (a ⊗ a')).isRightExactBilinear h₁ h₂ h₁' h₂' hg
  have hunit : ∀ (m : M) (n : N),
      (δ (𝟙_ A) m n).hom ≫ (λₗ ((B.functor.obj m).obj n)).hom =
        (B.functor.map (λₗ m).hom).app n := by
    have h₁ : ∀ {m m' : M} (g : m ⟶ m') (n : N),
        (B.functor.map (𝟙_ A ⊴ₗ g)).app n ≫ (δ (𝟙_ A) m' n).hom ≫
            (λₗ ((B.functor.obj m').obj n)).hom =
          ((δ (𝟙_ A) m n).hom ≫ (λₗ ((B.functor.obj m).obj n)).hom) ≫
            (B.functor.map g).app n := by
      intro m m' g n
      rw [reassoc_of% (hmid (𝟙_ A) g n), MonoidalLeftAction.unit_actionHomRight]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have h₂ : ∀ (m : M) {n n' : N} (h : n ⟶ n'),
        (B.functor.obj (𝟙_ A ⊙ₗ m)).map h ≫ (δ (𝟙_ A) m n').hom ≫
            (λₗ ((B.functor.obj m).obj n')).hom =
          ((δ (𝟙_ A) m n).hom ≫ (λₗ ((B.functor.obj m).obj n)).hom) ≫
            (B.functor.obj m).map h := by
      intro m n n' h
      rw [reassoc_of% (hright (𝟙_ A) m h), MonoidalLeftAction.unit_actionHomRight]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have h₁' : ∀ {m m' : M} (g : m ⟶ m') (n : N),
        (B.functor.map (𝟙_ A ⊴ₗ g)).app n ≫ (B.functor.map (λₗ m').hom).app n =
          (B.functor.map (λₗ m).hom).app n ≫ (B.functor.map g).app n := by
      intro m m' g n
      rw [← NatTrans.comp_app, ← CategoryTheory.Functor.map_comp, ← NatTrans.comp_app,
        ← CategoryTheory.Functor.map_comp, MonoidalLeftAction.unit_actionHomRight]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have h₂' : ∀ (m : M) {n n' : N} (h : n ⟶ n'),
        (B.functor.obj (𝟙_ A ⊙ₗ m)).map h ≫ (B.functor.map (λₗ m).hom).app n' =
          (B.functor.map (λₗ m).hom).app n ≫ (B.functor.obj m).map h :=
      fun m _ _ h => (B.functor.map (λₗ m).hom).naturality h
    have hg : ∀ (y : Y) (y' : Y'),
        (δ (𝟙_ A) (V.obj y) (V'.obj y')).hom ≫
            (λₗ ((B.functor.obj (V.obj y)).obj (V'.obj y'))).hom =
          (B.functor.map (λₗ (V.obj y)).hom).app (V'.obj y') := by
      intro y y'
      have e2 : (ι (𝟙_ A) y).inv ≫ V.map (λₗ y).hom = (λₗ (V.obj y)).hom := by
        rw [Iso.inv_comp_eq, hιu]
      rw [hgen, Category.assoc, hτu, ← NatTrans.comp_app, ← CategoryTheory.Functor.map_comp,
        e2]
    exact hV.hom_ext₂ hV'
      (F := (MonoidalLeftAction.curriedAction A M).obj (𝟙_ A) ⋙ B.functor) (G := B.functor)
      (B.precompLeftAction hAM (𝟙_ A)).isRightExactBilinear h₁ h₂ h₁' h₂' hg
  exact ⟨{ iso := δ
           naturality_left := hleft
           naturality_middle := hmid
           naturality_right := hright
           associativity := hassoc
           unitality := hunit
           balancing := hbal }, fun a y y' => by rw [← hι, ← hτ]; exact hgen a y y'⟩

end TensorCat
