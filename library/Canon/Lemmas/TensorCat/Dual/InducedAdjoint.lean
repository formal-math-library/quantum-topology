/-
The right adjoint of a 2-morphism induced on composites of finite bimodule categories is
induced by the right adjoints.
-/
import Canon.Lemmas.TensorCat.InducedFunctorComp
import Canon.Lemmas.TensorCat.InducedTransformationExistence
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Adjoints of induced 2-morphisms

Let `c` and `c'` present `P` and `P'` as composites of finite bimodule categories, the
relative Deligne tensor products of `M`, `N` and of `M'`, `N'`, and let the 2-morphism
`H : P ⟶ P'` be induced by 2-morphisms `F : M ⟶ M'` and `G : N ⟶ N'`
(`TensorCat.FinBimodCat.Composite.IsInduced`). Adjunctions are those of the bicategory of
finite bimodule categories, bimodule functors and bimodule transformations.

## Main results

* `TensorCat.FinBimodCat.Composite.IsInducedIso.nonempty_adjunction`: if `F ⊣ F'` and
  `G ⊣ G'`, then `H` is left adjoint to every 2-morphism `K : P' ⟶ P` induced by `F'` and
  `G'`. The unit and the counit are the bimodule transformations induced by the units and
  the counits (`Composite.IsInducedIso.exists_hom`), and the triangle identities hold
  because they hold at the objects `m ⊠ n`.
* `TensorCat.FinBimodCat.Composite.IsInduced.of_adjunction`: if `F ⊣ F'`, `G ⊣ G'` and
  `H ⊣ H'`, then `H'` is induced by `F'` and `G'`: taking right adjoints commutes with the
  composition of 2-morphisms along an object.
-/

namespace TensorCat

open CategoryTheory

universe w v u

namespace FinBimodCat

section Triangle

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} {M N : FinBimodCat k C D}

/-- The left triangle identity of an adjunction between 2-morphisms of finite bimodule
categories, at an object: `f (unit m)` followed by `counit (f m)` is the identity of
`f m`. -/
theorem adjunction_left_triangle_app {f : M ⟶ N} {g : N ⟶ M} (adj : Bicategory.Adjunction f g)
    (m : M.carrier) :
    f.toFunctor.map (adj.unit.1.app m) ≫ adj.counit.1.app (f.toFunctor.obj m) =
      𝟙 (f.toFunctor.obj m) := by
  have h := congrArg (fun t => t.1.app m) adj.left_triangle
  simp [Bicategory.leftZigzag, bicategoricalComp] at h
  erw [Category.id_comp, Category.id_comp] at h
  exact h

/-- The right triangle identity of an adjunction between 2-morphisms of finite bimodule
categories, at an object: `unit (g n)` followed by `g (counit n)` is the identity of
`g n`. -/
theorem adjunction_right_triangle_app {f : M ⟶ N} {g : N ⟶ M} (adj : Bicategory.Adjunction f g)
    (n : N.carrier) :
    adj.unit.1.app (g.toFunctor.obj n) ≫ g.toFunctor.map (adj.counit.1.app n) =
      𝟙 (g.toFunctor.obj n) := by
  have h := congrArg (fun t => t.1.app n) adj.right_triangle
  simp [Bicategory.rightZigzag, bicategoricalComp] at h
  erw [Category.id_comp, Category.id_comp] at h
  exact h

end Triangle

section Induced

variable {k : Type w} [Field k] {A B C : FinTensorCat.{w, v, u} k} {M M' : FinBimodCat k A B}
  {N N' : FinBimodCat k B C} {P P' : FinBimodCat k A C}

/-- The identity isomorphisms exhibit the identity 2-morphism of a composite as induced by
the identity 2-morphisms of its two factors. -/
theorem Composite.isInducedIso_refl (c : Composite M N P) :
    c.IsInducedIso c (𝟙 M) (𝟙 N) (𝟙 P) (fun _ _ => Iso.refl _) := by
  change IsInducedFunctorIso c.functor c.functor (BimoduleFunctor.id k _ _ _)
    (BimoduleFunctor.id k _ _ _) (BimoduleFunctor.id k _ _ _) (fun _ _ => Iso.refl _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m m' n n' f g
    simp
  · intro m β n
    simp
  · intro a m n
    simp
    rfl
  · intro m n c
    simp
    rfl

variable {c : Composite M N P} {c' : Composite M' N' P'} {F : M ⟶ M'} {G : N ⟶ N'}
  {H : P ⟶ P'} {F' : M' ⟶ M} {G' : N' ⟶ N} {K : P' ⟶ P}
  {e : ∀ (m : M.carrier) (n : N.carrier),
    H.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
      (c'.functor.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n)}
  {e' : ∀ (m : M'.carrier) (n : N'.carrier),
    K.toFunctor.obj ((c'.functor.functor.obj m).obj n) ≅
      (c.functor.functor.obj (F'.toFunctor.obj m)).obj (G'.toFunctor.obj n)}

/-- The triangle identities on composites follow from those on the factors. Let isomorphisms
`e` exhibit `H : P ⟶ P'` as induced by `F` and `G`, and isomorphisms `e'` exhibit
`K : P' ⟶ P` as induced by `F'` and `G'`. Let `u`, `v` be families of morphisms
`m ⟶ F' (F m)` and `F (F' m) ⟶ m` that satisfy the two triangle identities, and `u'`, `v'`
such families for `G` and `G'`. If `η p : p ⟶ K (H p)` and `ε p : H (K p) ⟶ p` are natural
families whose components at the objects `m ⊠ n` are carried by `e` and `e'` to
`u m ⊠ u' n` and to `v m ⊠ v' n`, then `η` and `ε` satisfy the two triangle identities.
Both sides of each identity are natural transformations between right exact linear functors
on a relative Deligne tensor product, so it suffices to compare them at the objects
`m ⊠ n`. -/
theorem Composite.IsInducedIso.triangles (he : c.IsInducedIso c' F G H e)
    (he' : c'.IsInducedIso c F' G' K e')
    {u : ∀ m : M.carrier, m ⟶ F'.toFunctor.obj (F.toFunctor.obj m)}
    {v : ∀ m : M'.carrier, F.toFunctor.obj (F'.toFunctor.obj m) ⟶ m}
    (huv : ∀ m, F.toFunctor.map (u m) ≫ v (F.toFunctor.obj m) = 𝟙 _)
    (hvu : ∀ m, u (F'.toFunctor.obj m) ≫ F'.toFunctor.map (v m) = 𝟙 _)
    {u' : ∀ n : N.carrier, n ⟶ G'.toFunctor.obj (G.toFunctor.obj n)}
    {v' : ∀ n : N'.carrier, G.toFunctor.obj (G'.toFunctor.obj n) ⟶ n}
    (huv' : ∀ n, G.toFunctor.map (u' n) ≫ v' (G.toFunctor.obj n) = 𝟙 _)
    (hvu' : ∀ n, u' (G'.toFunctor.obj n) ≫ G'.toFunctor.map (v' n) = 𝟙 _)
    {η : ∀ p : P.carrier, p ⟶ K.toFunctor.obj (H.toFunctor.obj p)}
    (hηn : ∀ {p p' : P.carrier} (f : p ⟶ p'),
      f ≫ η p' = η p ≫ K.toFunctor.map (H.toFunctor.map f))
    (hηc : ∀ (m : M.carrier) (n : N.carrier),
      η ((c.functor.functor.obj m).obj n) ≫ K.toFunctor.map (e m n).hom ≫
          (e' (F.toFunctor.obj m) (G.toFunctor.obj n)).hom =
        (c.functor.functor.map (u m)).app n ≫
          (c.functor.functor.obj (F'.toFunctor.obj (F.toFunctor.obj m))).map (u' n))
    {ε : ∀ p : P'.carrier, H.toFunctor.obj (K.toFunctor.obj p) ⟶ p}
    (hεn : ∀ {p p' : P'.carrier} (f : p ⟶ p'),
      H.toFunctor.map (K.toFunctor.map f) ≫ ε p' = ε p ≫ f)
    (hεc : ∀ (m : M'.carrier) (n : N'.carrier),
      ε ((c'.functor.functor.obj m).obj n) =
        H.toFunctor.map (e' m n).hom ≫ (e (F'.toFunctor.obj m) (G'.toFunctor.obj n)).hom ≫
          (c'.functor.functor.map (v m)).app (G.toFunctor.obj (G'.toFunctor.obj n)) ≫
            (c'.functor.functor.obj m).map (v' n)) :
    (∀ p : P.carrier, H.toFunctor.map (η p) ≫ ε (H.toFunctor.obj p) = 𝟙 _) ∧
      ∀ p : P'.carrier, η (K.toFunctor.obj p) ≫ K.toFunctor.map (ε p) = 𝟙 _ := by
  obtain ⟨hn, -, -, -⟩ := he
  obtain ⟨hn', -, -, -⟩ := he'
  constructor
  · let t : H.toFunctor ⟶ H.toFunctor :=
      { app := fun p => H.toFunctor.map (η p) ≫ ε (H.toFunctor.obj p)
        naturality := fun p p' f => by
          have h₁ := hεn (H.toFunctor.map f)
          have h₂ := congrArg H.toFunctor.map (hηn f)
          simp only [Functor.map_comp] at h₂
          rw [Category.assoc, ← h₁, ← reassoc_of% h₂] }
    have ht : t = 𝟙 H.toFunctor := by
      refine c.isRelativeDeligneProduct.natTrans_ext P'.isFiniteAbelian.abelian
        H.isRightExactLinear H.isRightExactLinear fun m n => ?_
      change H.toFunctor.map (η ((c.functor.functor.obj m).obj n)) ≫
        ε (H.toFunctor.obj ((c.functor.functor.obj m).obj n)) = 𝟙 _
      have h₁ := congrArg H.toFunctor.map (hηc m n)
      simp only [Functor.map_comp] at h₁
      have h₂ := hn (u m) (u' n)
      simp only [Functor.map_comp, Category.assoc] at h₂
      have h₃ := (c'.functor.functor.map (v (F.toFunctor.obj m))).naturality
        (G.toFunctor.map (u' n))
      have h₄ : (c'.functor.functor.map (F.toFunctor.map (u m))).app (G.toFunctor.obj n) ≫
          (c'.functor.functor.map (v (F.toFunctor.obj m))).app (G.toFunctor.obj n) = 𝟙 _ := by
        rw [← NatTrans.comp_app, ← Functor.map_comp, huv, CategoryTheory.Functor.map_id,
          NatTrans.id_app]
      have h₅ : (c'.functor.functor.obj (F.toFunctor.obj m)).map (G.toFunctor.map (u' n)) ≫
          (c'.functor.functor.obj (F.toFunctor.obj m)).map (v' (G.toFunctor.obj n)) = 𝟙 _ := by
        rw [← Functor.map_comp, huv', CategoryTheory.Functor.map_id]
      rw [← cancel_mono (e m n).hom, Category.assoc, ← hεn (e m n).hom, hεc,
        reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, reassoc_of% h₄, h₅, Category.comp_id,
        Category.id_comp]
    exact fun p => congrArg (fun s => s.app p) ht
  · let t : K.toFunctor ⟶ K.toFunctor :=
      { app := fun p => η (K.toFunctor.obj p) ≫ K.toFunctor.map (ε p)
        naturality := fun p p' f => by
          have h₁ := hηn (K.toFunctor.map f)
          have h₂ := congrArg K.toFunctor.map (hεn f)
          simp only [Functor.map_comp] at h₂
          rw [reassoc_of% h₁, h₂, Category.assoc] }
    have ht : t = 𝟙 K.toFunctor := by
      refine c'.isRelativeDeligneProduct.natTrans_ext P.isFiniteAbelian.abelian
        K.isRightExactLinear K.isRightExactLinear fun m n => ?_
      change η (K.toFunctor.obj ((c'.functor.functor.obj m).obj n)) ≫
        K.toFunctor.map (ε ((c'.functor.functor.obj m).obj n)) = 𝟙 _
      have h₁ := congrArg K.toFunctor.map (hεc m n)
      simp only [Functor.map_comp] at h₁
      have h₂ := hn' (v m) (v' n)
      simp only [Functor.map_comp, Category.assoc] at h₂
      have h₃ := hηn (e' m n).hom
      have h₄ := hηc (F'.toFunctor.obj m) (G'.toFunctor.obj n)
      have h₅ := (c.functor.functor.map (F'.toFunctor.map (v m))).naturality
        (u' (G'.toFunctor.obj n))
      have h₆ : (c.functor.functor.map (u (F'.toFunctor.obj m))).app (G'.toFunctor.obj n) ≫
          (c.functor.functor.map (F'.toFunctor.map (v m))).app (G'.toFunctor.obj n) = 𝟙 _ := by
        rw [← NatTrans.comp_app, ← Functor.map_comp, hvu, CategoryTheory.Functor.map_id,
          NatTrans.id_app]
      have h₇ : (c.functor.functor.obj (F'.toFunctor.obj m)).map (u' (G'.toFunctor.obj n)) ≫
          (c.functor.functor.obj (F'.toFunctor.obj m)).map (G'.toFunctor.map (v' n)) = 𝟙 _ := by
        rw [← Functor.map_comp, hvu', CategoryTheory.Functor.map_id]
      rw [← cancel_mono (e' m n).hom, Category.assoc, h₁]
      simp only [Category.assoc]
      rw [h₂, ← reassoc_of% h₃, reassoc_of% h₄, reassoc_of% h₅, reassoc_of% h₆, h₇,
        Category.comp_id, Category.id_comp]
    exact fun p => congrArg (fun s => s.app p) ht

/-- Induced 2-morphisms of adjoint 2-morphisms are adjoint: if isomorphisms `e` exhibit
`H : P ⟶ P'` as induced on composites by `F` and `G`, isomorphisms `e'` exhibit
`K : P' ⟶ P` as induced by `F'` and `G'`, and `F ⊣ F'` and `G ⊣ G'` in the bicategories of
finite bimodule categories, then `H ⊣ K`. The unit `𝟙 ⟶ H ≫ K` is the bimodule
transformation induced by the two units and the counit `K ≫ H ⟶ 𝟙` the one induced by the
two counits. -/
theorem Composite.IsInducedIso.nonempty_adjunction (he : c.IsInducedIso c' F G H e)
    (he' : c'.IsInducedIso c F' G' K e') (aF : Bicategory.Adjunction F F')
    (aG : Bicategory.Adjunction G G') : Nonempty (Bicategory.Adjunction H K) := by
  have hcomp : c.IsInducedIso c (F ≫ F') (G ≫ G') (H ≫ K)
      (fun m n => K.toFunctor.mapIso (e m n) ≪≫ e' (F.toFunctor.obj m) (G.toFunctor.obj n)) :=
    IsInducedFunctorIso.comp he he'
  have hcomp' : c'.IsInducedIso c' (F' ≫ F) (G' ≫ G) (K ≫ H)
      (fun m n => H.toFunctor.mapIso (e' m n) ≪≫ e (F'.toFunctor.obj m) (G'.toFunctor.obj n)) :=
    IsInducedFunctorIso.comp he' he
  obtain ⟨η, hη⟩ := c.isInducedIso_refl.exists_hom hcomp aF.unit aG.unit
  obtain ⟨ε, hε⟩ := hcomp'.exists_hom c'.isInducedIso_refl aF.counit aG.counit
  have hη' : ∀ (m : M.carrier) (n : N.carrier),
      η.1.app ((c.functor.functor.obj m).obj n) ≫ K.toFunctor.map (e m n).hom ≫
          (e' (F.toFunctor.obj m) (G.toFunctor.obj n)).hom =
        (c.functor.functor.map (aF.unit.1.app m)).app n ≫
          (c.functor.functor.obj (F'.toFunctor.obj (F.toFunctor.obj m))).map
            (aG.unit.1.app n) := by
    intro m n
    have h : η.1.app ((c.functor.functor.obj m).obj n) ≫ K.toFunctor.map (e m n).hom ≫
          (e' (F.toFunctor.obj m) (G.toFunctor.obj n)).hom =
        𝟙 ((c.functor.functor.obj m).obj n) ≫
          (c.functor.functor.map (aF.unit.1.app m)).app n ≫
            (c.functor.functor.obj (F'.toFunctor.obj (F.toFunctor.obj m))).map
              (aG.unit.1.app n) := hη m n
    rwa [Category.id_comp] at h
  have hε' : ∀ (m : M'.carrier) (n : N'.carrier),
      ε.1.app ((c'.functor.functor.obj m).obj n) =
        H.toFunctor.map (e' m n).hom ≫ (e (F'.toFunctor.obj m) (G'.toFunctor.obj n)).hom ≫
          (c'.functor.functor.map (aF.counit.1.app m)).app
              (G.toFunctor.obj (G'.toFunctor.obj n)) ≫
            (c'.functor.functor.obj m).map (aG.counit.1.app n) := by
    intro m n
    have h : ε.1.app ((c'.functor.functor.obj m).obj n) ≫ 𝟙 ((c'.functor.functor.obj m).obj n) =
        (H.toFunctor.map (e' m n).hom ≫ (e (F'.toFunctor.obj m) (G'.toFunctor.obj n)).hom) ≫
          (c'.functor.functor.map (aF.counit.1.app m)).app
              (G.toFunctor.obj (G'.toFunctor.obj n)) ≫
            (c'.functor.functor.obj m).map (aG.counit.1.app n) := hε m n
    erw [Category.comp_id] at h
    rwa [Category.assoc] at h
  obtain ⟨T1, T2⟩ := he.triangles he' (u := fun m => aF.unit.1.app m)
    (v := fun m => aF.counit.1.app m) (adjunction_left_triangle_app aF)
    (adjunction_right_triangle_app aF) (u' := fun n => aG.unit.1.app n)
    (v' := fun n => aG.counit.1.app n) (adjunction_left_triangle_app aG)
    (adjunction_right_triangle_app aG) (η := fun p => η.1.app p) (fun f => η.1.naturality f)
    hη' (ε := fun p => ε.1.app p) (fun f => ε.1.naturality f) hε'
  refine ⟨{ unit := η, counit := ε, left_triangle := ?_, right_triangle := ?_ }⟩
  · apply BimoduleFunctor.hom_ext
    ext p
    simp [Bicategory.leftZigzag, bicategoricalComp]
    erw [Category.id_comp, Category.id_comp]
    exact T1 p
  · apply BimoduleFunctor.hom_ext
    ext p
    simp [Bicategory.rightZigzag, bicategoricalComp]
    erw [Category.id_comp, Category.id_comp]
    exact T2 p

end Induced

section RightAdjoint

variable {k : Type u} [Field k] {A B C : FinTensorCat.{u, u, u + 1} k}
  {M M' : FinBimodCat k A B} {N N' : FinBimodCat k B C} {P P' : FinBimodCat k A C}
  {c : Composite M N P} {c' : Composite M' N' P'} {F : M ⟶ M'} {G : N ⟶ N'} {H : P ⟶ P'}
  {F' : M' ⟶ M} {G' : N' ⟶ N} {H' : P' ⟶ P}

/-- Taking right adjoints commutes with the composition of 2-morphisms along an object: if
the 2-morphism `H : P ⟶ P'` between composites of finite bimodule categories is induced by
`F : M ⟶ M'` and `G : N ⟶ N'`, and `F ⊣ F'`, `G ⊣ G'` and `H ⊣ H'` in the bicategories of
finite bimodule categories, then `H' : P' ⟶ P` is induced by `F'` and `G'`. Indeed `F'` and
`G'` induce some 2-morphism `K : P' ⟶ P`, which is right adjoint to `H`
(`Composite.IsInducedIso.nonempty_adjunction`), and right adjoints are unique up to
isomorphism. -/
theorem Composite.IsInduced.of_adjunction (h : c.IsInduced c' F G H)
    (aF : Bicategory.Adjunction F F') (aG : Bicategory.Adjunction G G')
    (aH : Bicategory.Adjunction H H') : c'.IsInduced c F' G' H' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨K, e', he'⟩ := c'.isRelativeDeligneProduct.exists_isInducedFunctor
    P.isFiniteAbelian.abelian c'.isBimoduleBalanced c.isBimoduleBalanced
    (fun a => P'.leftAction_bilinear.1 a) (fun x => P'.rightAction_bilinear.1 x)
    (fun a => P.leftAction_bilinear.1 a) (fun x => P.rightAction_bilinear.1 x) F' G'
  obtain ⟨aK⟩ := Composite.IsInducedIso.nonempty_adjunction (K := K) he he' aF aG
  exact IsInducedFunctor.of_iso (Bicategory.conjugateIsoEquiv aK aH (Iso.refl H)) ⟨e', he'⟩

end RightAdjoint

end FinBimodCat

end TensorCat
