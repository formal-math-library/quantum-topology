/-
Bimodule transformations between induced functors are balanced families compatible with the
outer actions.
-/
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.BimoduleFamily
import Canon.TensorCat.RelativeDeligne.Sanity
import Canon.TensorCat.TC.Composite

/-!
# Transformations between induced functors

Let `H`, `H' : P ⟶ P'` be bimodule functors of composites that isomorphisms `e`, `e'` exhibit
as induced by `(F, G)` and by `(F', G')`. Restricting to the objects `m ⊠ n` identifies the
bimodule transformations `H ⟶ H'` with the families `F m ⊠ G n ⟶ F' m ⊠ G' n` that are
balanced and commute with the outer actions
(`TensorCat.FinBimodCat.Composite.IsInducedIso.existsUnique_hom`,
`TensorCat.FinBimodCat.Composite.IsInducedIso.isBalancedFamily_conj`,
`TensorCat.FinBimodCat.Composite.IsInducedIso.isOuterCompatible_conj`).
-/

noncomputable section

namespace TensorCat.FinBimodCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

variable {k : Type w} [Field k] {A B C : FinTensorCat.{w, v, u} k} {M M' : FinBimodCat k A B}
  {N N' : FinBimodCat k B C} {P P' : FinBimodCat k A C}
  {c : Composite M N P} {c' : Composite M' N' P'}
  {F F' : M ⟶ M'} {G G' : N ⟶ N'} {H H' : P ⟶ P'}
  {e : ∀ (m : M.carrier) (n : N.carrier),
    H.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
      (c'.functor.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n)}
  {e' : ∀ (m : M.carrier) (n : N.carrier),
    H'.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
      (c'.functor.functor.obj (F'.toFunctor.obj m)).obj (G'.toFunctor.obj n)}

open Limits in
/-- An abelian category has only one preadditive structure. -/
private theorem subsingleton_preadditive (L : Type u) [Category.{v} L] [Abelian L] :
    Subsingleton (Preadditive L) :=
  subsingleton_preadditive_of_hasBinaryBiproducts

/-- The category underlying a finite bimodule category is abelian. -/
private theorem nonempty_abelian (Q : FinBimodCat k A C) : Nonempty (Abelian Q.carrier) := by
  obtain ⟨a, _⟩ := Q.isFiniteAbelian.abelian
  exact ⟨a⟩

/-- Transformations of right exact linear functors out of a composite agree if they agree at
the objects `m ⊠ n`. -/
private theorem Composite.natTrans_ext (c : Composite M N P) {L : Type u} [Category.{v} L]
    [p : Preadditive L] [Linear k L] (hL : Nonempty (Abelian L)) {K K' : P.carrier ⥤ L}
    (hK : IsRightExactLinear k K) (hK' : IsRightExactLinear k K') {θ θ' : K ⟶ K'}
    (hθ : ∀ (m : M.carrier) (n : N.carrier),
      θ.app ((c.functor.functor.obj m).obj n) = θ'.app ((c.functor.functor.obj m).obj n)) :
    θ = θ' := by
  obtain ⟨a⟩ := hL
  obtain rfl : a.toPreadditive = p := (subsingleton_preadditive L).elim _ _
  have := c.isRelativeDeligneProduct.isEquivalence L
  let t : (⟨K, hK⟩ : (rightExactLinear k P.carrier L).FullSubcategory) ⟶ ⟨K', hK'⟩ :=
    ObjectProperty.homMk θ
  let t' : (⟨K, hK⟩ : (rightExactLinear k P.carrier L).FullSubcategory) ⟶ ⟨K', hK'⟩ :=
    ObjectProperty.homMk θ'
  have h : (c.functor.postcompFunctor L).map t = (c.functor.postcompFunctor L).map t' := by
    apply BalancedFunctor.Hom.ext
    ext m n
    exact hθ m n
  exact congrArg (fun s => s.hom) ((c.functor.postcompFunctor L).map_injective h)

/-- A balanced natural family at the objects `m ⊠ n` extends to a transformation. -/
private theorem Composite.exists_natTrans (c : Composite M N P) {L : Type u} [Category.{v} L]
    [p : Preadditive L] [Linear k L] (hL : Nonempty (Abelian L)) {K K' : P.carrier ⥤ L}
    (hK : IsRightExactLinear k K) (hK' : IsRightExactLinear k K')
    (θ : ∀ (m : M.carrier) (n : N.carrier),
      K.obj ((c.functor.functor.obj m).obj n) ⟶ K'.obj ((c.functor.functor.obj m).obj n))
    (hθ : ∀ {m m' : M.carrier} {n n' : N.carrier} (s : m ⟶ m') (t : n ⟶ n'),
      K.map ((c.functor.functor.map s).app n ≫ (c.functor.functor.obj m').map t) ≫ θ m' n' =
        θ m n ≫ K'.map ((c.functor.functor.map s).app n ≫ (c.functor.functor.obj m').map t))
    (hb : ∀ (m : M.carrier) (d : B.carrier) (n : N.carrier),
      θ (m ⊙ᵣ d) n ≫ K'.map (c.functor.balancing m d n).hom =
        K.map (c.functor.balancing m d n).hom ≫ θ m (d ⊙ₗ n)) :
    ∃ γ : K ⟶ K', ∀ (m : M.carrier) (n : N.carrier),
      γ.app ((c.functor.functor.obj m).obj n) = θ m n := by
  obtain ⟨a⟩ := hL
  obtain rfl : a.toPreadditive = p := (subsingleton_preadditive L).elim _ _
  have := c.isRelativeDeligneProduct.isEquivalence L
  have h₁ : ∀ (m : M.carrier) {n n' : N.carrier} (t : n ⟶ n'),
      K.map ((c.functor.functor.obj m).map t) ≫ θ m n' =
        θ m n ≫ K'.map ((c.functor.functor.obj m).map t) := fun m _ _ t => by
    simpa using hθ (𝟙 m) t
  have h₂ : ∀ {m m' : M.carrier} (s : m ⟶ m') (n : N.carrier),
      K.map ((c.functor.functor.map s).app n) ≫ θ m' n =
        θ m n ≫ K'.map ((c.functor.functor.map s).app n) := fun s n => by
    simpa using hθ s (𝟙 n)
  let X : (rightExactLinear k P.carrier L).FullSubcategory := ⟨K, hK⟩
  let Y : (rightExactLinear k P.carrier L).FullSubcategory := ⟨K', hK'⟩
  let t : (c.functor.postcompFunctor L).obj X ⟶ (c.functor.postcompFunctor L).obj Y :=
    ⟨{ app := fun m =>
        { app := fun n => θ m n
          naturality := fun _ _ t => h₁ m t }
       naturality := fun _ _ s => NatTrans.ext (funext fun n => h₂ s n) }, by
      intros
      exact (hb _ _ _).symm⟩
  obtain ⟨f, hf⟩ := (c.functor.postcompFunctor L).map_surjective t
  refine ⟨f.hom, fun m n => ?_⟩
  have h₃ := congrArg (fun s : (c.functor.postcompFunctor L).obj X ⟶
    (c.functor.postcompFunctor L).obj Y => (s.1.app m).app n) hf
  exact h₃

namespace Composite.IsInducedIso

/-- A bimodule transformation between induced functors restricts to a balanced family. -/
theorem isBalancedFamily_conj (he : c.IsInducedIso c' F G H e)
    (he' : c.IsInducedIso c' F' G' H' e') (γ : H ⟶ H') :
    c'.functor.IsBalancedFamily F.toFunctor F'.toFunctor G.toFunctor G'.toFunctor fun m n =>
      (e m n).inv ≫ γ.1.app ((c.functor.functor.obj m).obj n) ≫ (e' m n).hom := by
  obtain ⟨hn, hb, -, -⟩ := he
  obtain ⟨hn', hb', -, -⟩ := he'
  refine ⟨fun {m m'} s n => ?_, fun m {n n'} s => ?_, fun m d n => ?_⟩
  · have h₁ : H.toFunctor.map ((c.functor.functor.map s).app n) ≫ (e m' n).hom =
        (e m n).hom ≫ (c'.functor.functor.map (F.toFunctor.map s)).app (G.toFunctor.obj n) := by
      simpa using hn s (𝟙 n)
    have h₂ : H'.toFunctor.map ((c.functor.functor.map s).app n) ≫ (e' m' n).hom =
        (e' m n).hom ≫
          (c'.functor.functor.map (F'.toFunctor.map s)).app (G'.toFunctor.obj n) := by
      simpa using hn' s (𝟙 n)
    rw [← cancel_epi (e m n).hom, ← reassoc_of% h₁, Iso.hom_inv_id_assoc,
      Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, γ.1.naturality_assoc, h₂]
  · have h₁ : H.toFunctor.map ((c.functor.functor.obj m).map s) ≫ (e m n').hom =
        (e m n).hom ≫ (c'.functor.functor.obj (F.toFunctor.obj m)).map (G.toFunctor.map s) := by
      simpa using hn (𝟙 m) s
    have h₂ : H'.toFunctor.map ((c.functor.functor.obj m).map s) ≫ (e' m n').hom =
        (e' m n).hom ≫
          (c'.functor.functor.obj (F'.toFunctor.obj m)).map (G'.toFunctor.map s) := by
      simpa using hn' (𝟙 m) s
    rw [← cancel_epi (e m n).hom, ← reassoc_of% h₁, Iso.hom_inv_id_assoc,
      Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, γ.1.naturality_assoc, h₂]
  · have h₁ := hb m d n
    have h₂ := hb' m d n
    dsimp only
    rw [← cancel_epi (e (m ⊙ᵣ d) n).hom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← h₂, ← γ.1.naturality_assoc, ← reassoc_of% h₁, ← Functor.map_comp_assoc,
      Functor.LeftLinear.δₗ_comp_μₗ, CategoryTheory.Functor.map_id, Category.id_comp,
      Iso.hom_inv_id_assoc]

/-- A bimodule transformation between induced functors restricts to a family commuting with
the outer actions. -/
theorem isOuterCompatible_conj (he : c.IsInducedIso c' F G H e)
    (he' : c.IsInducedIso c' F' G' H' e') (γ : H ⟶ H') :
    c'.functor.IsOuterCompatible (A := A.carrier) (C := C.carrier) F.toFunctor F'.toFunctor
      G.toFunctor G'.toFunctor fun m n =>
        (e m n).inv ≫ γ.1.app ((c.functor.functor.obj m).obj n) ≫ (e' m n).hom := by
  obtain ⟨-, -, hl, hr⟩ := he
  obtain ⟨-, -, hl', hr'⟩ := he'
  refine ⟨fun a m n => ?_, fun m n x => ?_⟩
  · dsimp only
    rw [← cancel_epi (e (a ⊙ₗ m) n).hom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← hl' a m n, ← γ.1.naturality_assoc, ← reassoc_of% (hl a m n),
      ← MonoidalLeftAction.actionHomRight_comp, Iso.hom_inv_id_assoc,
      MonoidalLeftAction.actionHomRight_comp, reassoc_of% (γ.2.1 a _)]
    rfl
  · dsimp only
    rw [← cancel_epi (e m (n ⊙ᵣ x)).hom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← hr' m n x, ← γ.1.naturality_assoc, ← reassoc_of% (hr m n x),
      ← MonoidalRightAction.comp_actionHomLeft, Iso.hom_inv_id_assoc,
      MonoidalRightAction.comp_actionHomLeft, reassoc_of% (γ.2.2 _ x)]

/-- A balanced family commuting with the outer actions is the restriction of exactly one
bimodule transformation between the induced functors. -/
theorem existsUnique_hom (he : c.IsInducedIso c' F G H e)
    (he' : c.IsInducedIso c' F' G' H' e')
    {h : ∀ (m : M.carrier) (n : N.carrier),
      (c'.functor.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n) ⟶
        (c'.functor.functor.obj (F'.toFunctor.obj m)).obj (G'.toFunctor.obj n)}
    (hh : c'.functor.IsBalancedFamily F.toFunctor F'.toFunctor G.toFunctor G'.toFunctor h)
    (ho : c'.functor.IsOuterCompatible (A := A.carrier) (C := C.carrier) F.toFunctor
      F'.toFunctor G.toFunctor G'.toFunctor h) :
    ∃! γ : H ⟶ H', ∀ (m : M.carrier) (n : N.carrier),
      (e m n).inv ≫ γ.1.app ((c.functor.functor.obj m).obj n) ≫ (e' m n).hom = h m n := by
  obtain ⟨hn, hb, hl, hr⟩ := he
  obtain ⟨hn', hb', hl', hr'⟩ := he'
  have hex : ∃ γ₀ : H.toFunctor ⟶ H'.toFunctor, ∀ (m : M.carrier) (n : N.carrier),
      γ₀.app ((c.functor.functor.obj m).obj n) = (e m n).hom ≫ h m n ≫ (e' m n).inv :=
    Composite.exists_natTrans c (nonempty_abelian P')
      H.isRightExactLinear H'.isRightExactLinear
      (fun m n => (e m n).hom ≫ h m n ≫ (e' m n).inv)
      (fun {m m' n n'} s t => by
        try dsimp only
        rw [reassoc_of% (hn s t), reassoc_of% (hh.2.1 m' t), reassoc_of% (hh.1 s n),
          ← cancel_mono (e' m' n').hom]
        simp only [Category.assoc, hn', Iso.inv_hom_id, Iso.inv_hom_id_assoc,
          Category.comp_id])
      (fun m d n => by
        try dsimp only
        rw [← cancel_mono (e' m (d ⊙ₗ n)).hom,
          ← cancel_mono ((c'.functor.functor.obj (F'.toFunctor.obj m)).map
            (δₗ G'.toFunctor d n))]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [hb' m d n, Iso.inv_hom_id_assoc, hh.2.2 m d n, ← reassoc_of% (hb m d n),
          ← Functor.map_comp_assoc, Functor.LeftLinear.δₗ_comp_μₗ,
          CategoryTheory.Functor.map_id, Category.id_comp])
  obtain ⟨γ₀, hγ₀⟩ := hex
  have hleft : ∀ (a : A.carrier) (p : P.carrier),
      δₗ H.toFunctor a p ≫ (a ⊴ₗ γ₀.app p) = γ₀.app (a ⊙ₗ p) ≫ δₗ H'.toFunctor a p := by
    intro a
    let ν₁ : (MonoidalLeftAction.curriedAction A.carrier P.carrier).obj a ⋙ H.toFunctor ⟶
        H'.toFunctor ⋙ (MonoidalLeftAction.curriedAction A.carrier P'.carrier).obj a :=
      { app := fun p => δₗ H.toFunctor a p ≫ (a ⊴ₗ γ₀.app p)
        naturality := fun p p' f => by
          change H.toFunctor.map (a ⊴ₗ f) ≫ δₗ H.toFunctor a p' ≫ (a ⊴ₗ γ₀.app p') =
            (δₗ H.toFunctor a p ≫ (a ⊴ₗ γ₀.app p)) ≫ (a ⊴ₗ H'.toFunctor.map f)
          rw [← Category.assoc, δₗ_naturality_right, Category.assoc, Category.assoc,
            ← MonoidalLeftAction.actionHomRight_comp, ← MonoidalLeftAction.actionHomRight_comp,
            γ₀.naturality] }
    let ν₂ : (MonoidalLeftAction.curriedAction A.carrier P.carrier).obj a ⋙ H.toFunctor ⟶
        H'.toFunctor ⋙ (MonoidalLeftAction.curriedAction A.carrier P'.carrier).obj a :=
      { app := fun p => γ₀.app (a ⊙ₗ p) ≫ δₗ H'.toFunctor a p
        naturality := fun p p' f => by
          change H.toFunctor.map (a ⊴ₗ f) ≫ γ₀.app (a ⊙ₗ p') ≫ δₗ H'.toFunctor a p' =
            (γ₀.app (a ⊙ₗ p) ≫ δₗ H'.toFunctor a p) ≫ (a ⊴ₗ H'.toFunctor.map f)
          rw [← Category.assoc, γ₀.naturality, Category.assoc, Category.assoc,
            δₗ_naturality_right] }
    have hν : ν₁ = ν₂ := by
      refine Composite.natTrans_ext c (nonempty_abelian P')
        ((P.leftAction_bilinear.1 a).comp H.isRightExactLinear)
        (H'.isRightExactLinear.comp (P'.leftAction_bilinear.1 a)) (fun m n => ?_)
      change δₗ H.toFunctor a ((c.functor.functor.obj m).obj n) ≫
          (a ⊴ₗ γ₀.app ((c.functor.functor.obj m).obj n)) =
        γ₀.app (a ⊙ₗ (c.functor.functor.obj m).obj n) ≫
          δₗ H'.toFunctor a ((c.functor.functor.obj m).obj n)
      have hnat : H.toFunctor.map (δₗ (c.functor.functor.flip.obj n) a m) ≫
          γ₀.app (a ⊙ₗ (c.functor.functor.obj m).obj n) =
          γ₀.app ((c.functor.functor.obj (a ⊙ₗ m)).obj n) ≫
            H'.toFunctor.map (δₗ (c.functor.functor.flip.obj n) a m) :=
        γ₀.naturality (δₗ (c.functor.functor.flip.obj n) a m)
      rw [← cancel_mono (a ⊴ₗ (e' m n).hom),
        ← cancel_epi (H.toFunctor.map (δₗ (c.functor.functor.flip.obj n) a m))]
      simp only [Category.assoc]
      rw [reassoc_of% hnat, hl' a m n, hγ₀ (a ⊙ₗ m) n, hγ₀ m n]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalLeftAction.actionHomRight_comp,
        Iso.inv_hom_id, Category.comp_id]
      rw [MonoidalLeftAction.actionHomRight_comp, reassoc_of% (hl a m n), ← ho.1 a m n]
    intro p
    exact congrArg (fun ν => ν.app p) hν
  have hright : ∀ (p : P.carrier) (x : C.carrier),
      δᵣ H.toFunctor p x ≫ (γ₀.app p ⊵ᵣ x) = γ₀.app (p ⊙ᵣ x) ≫ δᵣ H'.toFunctor p x := by
    intro p x
    let ν₁ : (MonoidalRightAction.curriedAction C.carrier P.carrier).obj x ⋙ H.toFunctor ⟶
        H'.toFunctor ⋙ (MonoidalRightAction.curriedAction C.carrier P'.carrier).obj x :=
      { app := fun p => δᵣ H.toFunctor p x ≫ (γ₀.app p ⊵ᵣ x)
        naturality := fun p p' f => by
          change H.toFunctor.map (f ⊵ᵣ x) ≫ δᵣ H.toFunctor p' x ≫ (γ₀.app p' ⊵ᵣ x) =
            (δᵣ H.toFunctor p x ≫ (γ₀.app p ⊵ᵣ x)) ≫ (H'.toFunctor.map f ⊵ᵣ x)
          rw [← Category.assoc, δᵣ_naturality_left, Category.assoc, Category.assoc,
            ← MonoidalRightAction.comp_actionHomLeft, ← MonoidalRightAction.comp_actionHomLeft,
            γ₀.naturality] }
    let ν₂ : (MonoidalRightAction.curriedAction C.carrier P.carrier).obj x ⋙ H.toFunctor ⟶
        H'.toFunctor ⋙ (MonoidalRightAction.curriedAction C.carrier P'.carrier).obj x :=
      { app := fun p => γ₀.app (p ⊙ᵣ x) ≫ δᵣ H'.toFunctor p x
        naturality := fun p p' f => by
          change H.toFunctor.map (f ⊵ᵣ x) ≫ γ₀.app (p' ⊙ᵣ x) ≫ δᵣ H'.toFunctor p' x =
            (γ₀.app (p ⊙ᵣ x) ≫ δᵣ H'.toFunctor p x) ≫ (H'.toFunctor.map f ⊵ᵣ x)
          rw [← Category.assoc, γ₀.naturality, Category.assoc, Category.assoc,
            δᵣ_naturality_left] }
    have hν : ν₁ = ν₂ := by
      refine Composite.natTrans_ext c (nonempty_abelian P')
        ((P.rightAction_bilinear.1 x).comp H.isRightExactLinear)
        (H'.isRightExactLinear.comp (P'.rightAction_bilinear.1 x)) (fun m n => ?_)
      change δᵣ H.toFunctor ((c.functor.functor.obj m).obj n) x ≫
          (γ₀.app ((c.functor.functor.obj m).obj n) ⊵ᵣ x) =
        γ₀.app ((c.functor.functor.obj m).obj n ⊙ᵣ x) ≫
          δᵣ H'.toFunctor ((c.functor.functor.obj m).obj n) x
      have hnat : H.toFunctor.map (δᵣ (c.functor.functor.obj m) n x) ≫
          γ₀.app ((c.functor.functor.obj m).obj n ⊙ᵣ x) =
          γ₀.app ((c.functor.functor.obj m).obj (n ⊙ᵣ x)) ≫
            H'.toFunctor.map (δᵣ (c.functor.functor.obj m) n x) :=
        γ₀.naturality (δᵣ (c.functor.functor.obj m) n x)
      rw [← cancel_mono ((e' m n).hom ⊵ᵣ x),
        ← cancel_epi (H.toFunctor.map (δᵣ (c.functor.functor.obj m) n x))]
      simp only [Category.assoc]
      rw [reassoc_of% hnat, hr' m n x, hγ₀ m (n ⊙ᵣ x), hγ₀ m n]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalRightAction.comp_actionHomLeft,
        Iso.inv_hom_id, Category.comp_id]
      rw [MonoidalRightAction.comp_actionHomLeft, reassoc_of% (hr m n x), ← ho.2 m n x]
    exact congrArg (fun ν => ν.app p) hν
  refine ⟨⟨γ₀, hleft, hright⟩, fun m n => ?_, fun γ hγ => BimoduleFunctor.hom_ext ?_⟩
  · simp [hγ₀]
  · refine Composite.natTrans_ext c (nonempty_abelian P')
      H.isRightExactLinear H'.isRightExactLinear (fun m n => ?_)
    rw [hγ₀, ← hγ m n]
    simp

end Composite.IsInducedIso

end TensorCat.FinBimodCat
