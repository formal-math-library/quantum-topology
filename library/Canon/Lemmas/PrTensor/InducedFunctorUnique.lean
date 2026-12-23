/-
The functor induced on a composite of centered bimodule categories by two centered bimodule
functors is unique up to isomorphism of centered bimodule functors.
-/
import Canon.Lemmas.PrTensor.Bimodule
import Canon.Lemmas.PrTensor.IsoSquare
import Canon.Lemmas.TensorCat.InducedFunctorComp
import Canon.PrTensor.CenteredComposite

/-!
# Uniqueness of induced functors on composites of centered bimodules

* `PrTensorLemmas.nonempty_bimoduleFunctor_iso_of_isInducedFunctor`: two bimodule functors
  induced by the same pair of bimodule functors, out of a relative Deligne–Kelly tensor
  product, are isomorphic bimodule functors.
* `PrTensorLemmas.nonempty_iso_of_isInducedFunctor`: two centered bimodule functors induced
  by the same pair of centered bimodule functors on composites are isomorphic 1-morphisms of
  the bicategory of centered bimodule categories.
-/

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory PrTensor

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe u

section general

variable {k : Type u} [Field k]
variable {A B C : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [Category.{u} B]
  [MonoidalCategory B] [Category.{u} C] [MonoidalCategory C]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [TensorCat.BimoduleCategory A B M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N] [TensorCat.BimoduleCategory B C N]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction A P] [MonoidalRightAction C P] [TensorCat.BimoduleCategory A C P]
variable {M' : Type (u + 1)} [Category.{u} M'] [Preadditive M'] [Linear k M']
  [MonoidalLeftAction A M'] [MonoidalRightAction B M'] [TensorCat.BimoduleCategory A B M']
variable {N' : Type (u + 1)} [Category.{u} N'] [Preadditive N'] [Linear k N']
  [MonoidalLeftAction B N'] [MonoidalRightAction C N'] [TensorCat.BimoduleCategory B C N']
variable {P' : Type (u + 1)} [Category.{u} P'] [Preadditive P'] [Linear k P']
  [MonoidalLeftAction A P'] [MonoidalRightAction C P'] [TensorCat.BimoduleCategory A C P']
variable {b : TensorCat.BalancedFunctor k B M N P}
  [∀ n : N, Functor.LeftLinear (b.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (b.functor.obj m) C]
  {b' : TensorCat.BalancedFunctor k B M' N' P'}
  [∀ n : N', Functor.LeftLinear (b'.functor.flip.obj n) A]
  [∀ m : M', Functor.RightLinear (b'.functor.obj m) C]
  {F : TensorCat.BimoduleFunctor k A B M M'} {G : TensorCat.BimoduleFunctor k B C N N'}
  {H H' : TensorCat.BimoduleFunctor k A C P P'}

/-- Two families of isomorphisms `e m n : H (b (m, n)) ≅ b' (F m, G n)` and
`e' m n : H' (b (m, n)) ≅ b' (F m, G n)` that exhibit `H` and `H'` as induced by the same
pair of bimodule functors, out of a relative Deligne–Kelly tensor product `b`, compare the
two functors: there is a natural transformation `H ⟶ H'` with components
`(e m n).hom ≫ (e' m n).inv` at the objects `b (m, n)`. -/
theorem exists_natTrans_of_isInducedFunctorIso (hb : IsRelativeDeligneKellyProduct k b)
    [IsLocallyPresentable.{u} P'] (hH : IsCocontinuousLinear k H.toFunctor)
    (hH' : IsCocontinuousLinear k H'.toFunctor)
    {e : ∀ (m : M) (n : N), H.toFunctor.obj ((b.functor.obj m).obj n) ≅
      (b'.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n)}
    {e' : ∀ (m : M) (n : N), H'.toFunctor.obj ((b.functor.obj m).obj n) ≅
      (b'.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n)}
    (h : TensorCat.IsInducedFunctorIso b b' F G H e)
    (h' : TensorCat.IsInducedFunctorIso b b' F G H' e') :
    ∃ φ : H.toFunctor ⟶ H'.toFunctor, ∀ (m : M) (n : N),
      φ.app ((b.functor.obj m).obj n) = (e m n).hom ≫ (e' m n).inv := by
  obtain ⟨he, hbal, -, -⟩ := h
  obtain ⟨he', hbal', -, -⟩ := h'
  have hn : ∀ (m : M) {n n' : N} (g : n ⟶ n'),
      H.toFunctor.map ((b.functor.obj m).map g) ≫ (e m n' ≪≫ (e' m n').symm).hom =
        (e m n ≪≫ (e' m n).symm).hom ≫ H'.toFunctor.map ((b.functor.obj m).map g) := by
    intro m n n' g
    have hid : (b.functor.map (𝟙 m)).app n ≫ (b.functor.obj m).map g =
        (b.functor.obj m).map g := by simp
    have w := he (𝟙 m) g
    have w' := he' (𝟙 m) g
    rw [hid] at w w'
    exact comp_trans_symm_hom_eq _ _ _ _ _ _ _ w w'
  have hm : ∀ {m m' : M} (f : m ⟶ m') (n : N),
      H.toFunctor.map ((b.functor.map f).app n) ≫ (e m' n ≪≫ (e' m' n).symm).hom =
        (e m n ≪≫ (e' m n).symm).hom ≫ H'.toFunctor.map ((b.functor.map f).app n) := by
    intro m m' f n
    have hid : (b.functor.map f).app n ≫ (b.functor.obj m').map (𝟙 n) =
        (b.functor.map f).app n := by simp
    have w := he f (𝟙 n)
    have w' := he' f (𝟙 n)
    rw [hid] at w w'
    exact comp_trans_symm_hom_eq _ _ _ _ _ _ _ w w'
  let β : b.postcomp H.toFunctor hH.isRightExactLinear ≅
      b.postcomp H'.toFunctor hH'.isRightExactLinear :=
    TensorCat.BalancedFunctor.isoMk
      (NatIso.ofComponents
        (fun m => NatIso.ofComponents (fun n => e m n ≪≫ (e' m n).symm) (fun g => hn m g))
        (fun f => NatTrans.ext (funext fun n => hm f n)))
      (fun m d n => comp_trans_symm_hom_eq_of_comp _ _ _ _ _ _ _
        ((b'.functor.obj (F.toFunctor.obj m)).map (μₗ G.toFunctor d n)) _
        (((b'.functor.obj _).map_comp _ _).symm.trans
          ((congrArg (b'.functor.obj _).map (Functor.LeftLinear.δₗ_comp_μₗ G.toFunctor d n)).trans
            ((b'.functor.obj _).map_id _)))
        (hbal m d n) (hbal' m d n))
  obtain ⟨φ, hφ, -⟩ := hb.existsUnique_natTrans hH hH' β.hom
  exact ⟨φ, fun m n => hφ m n⟩

/-- A natural transformation `φ : H ⟶ H'` with components `(e m n).hom ≫ (e' m n).inv` at
the objects `b (m, n)`, where `e` and `e'` exhibit `H` and `H'` as induced by the same pair
of bimodule functors out of a relative Deligne–Kelly tensor product `b`, commutes with the
left lineators, when the left actions on the source and the target are cocontinuous and
linear in the module variable. -/
theorem δₗ_comp_actionHomRight_of_isInducedFunctorIso
    (hb : IsRelativeDeligneKellyProduct k b) [IsLocallyPresentable.{u} P']
    (hH : IsCocontinuousLinear k H.toFunctor) (hH' : IsCocontinuousLinear k H'.toFunctor)
    (hPl : ∀ a : A, IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction A P).obj a))
    (hP'l : ∀ a : A, IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction A P').obj a))
    {e : ∀ (m : M) (n : N), H.toFunctor.obj ((b.functor.obj m).obj n) ≅
      (b'.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n)}
    {e' : ∀ (m : M) (n : N), H'.toFunctor.obj ((b.functor.obj m).obj n) ≅
      (b'.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n)}
    (h : TensorCat.IsInducedFunctorIso b b' F G H e)
    (h' : TensorCat.IsInducedFunctorIso b b' F G H' e') (φ : H.toFunctor ⟶ H'.toFunctor)
    (hφ : ∀ (m : M) (n : N),
      φ.app ((b.functor.obj m).obj n) = (e m n).hom ≫ (e' m n).inv) (a : A) (p : P) :
    δₗ H.toFunctor a p ≫ (a ⊴ₗ φ.app p) = φ.app (a ⊙ₗ p) ≫ δₗ H'.toFunctor a p := by
  obtain ⟨-, -, hl, -⟩ := h
  obtain ⟨-, -, hl', -⟩ := h'
  let τ₁ : (MonoidalLeftAction.curriedAction A P).obj a ⋙ H.toFunctor ⟶
      H'.toFunctor ⋙ (MonoidalLeftAction.curriedAction A P').obj a :=
    { app := fun p => δₗ H.toFunctor a p ≫ (a ⊴ₗ φ.app p)
      naturality := fun p p' f => by
        change H.toFunctor.map (a ⊴ₗ f) ≫ δₗ H.toFunctor a p' ≫ (a ⊴ₗ φ.app p') =
          (δₗ H.toFunctor a p ≫ (a ⊴ₗ φ.app p)) ≫ (a ⊴ₗ H'.toFunctor.map f)
        rw [δₗ_naturality_right_assoc, Category.assoc,
          ← MonoidalLeftAction.actionHomRight_comp, ← MonoidalLeftAction.actionHomRight_comp,
          φ.naturality] }
  let τ₂ : (MonoidalLeftAction.curriedAction A P).obj a ⋙ H.toFunctor ⟶
      H'.toFunctor ⋙ (MonoidalLeftAction.curriedAction A P').obj a :=
    { app := fun p => φ.app (a ⊙ₗ p) ≫ δₗ H'.toFunctor a p
      naturality := fun p p' f => by
        change H.toFunctor.map (a ⊴ₗ f) ≫ φ.app (a ⊙ₗ p') ≫ δₗ H'.toFunctor a p' =
          (φ.app (a ⊙ₗ p) ≫ δₗ H'.toFunctor a p) ≫ (a ⊴ₗ H'.toFunctor.map f)
        rw [← Category.assoc, φ.naturality, Category.assoc, Category.assoc,
          δₗ_naturality_right] }
  have key : τ₁ = τ₂ := by
    refine hb.natTrans_ext ((hPl a).comp k hH) (hH'.comp k (hP'l a)) τ₁ τ₂ (fun m n => ?_)
    change δₗ H.toFunctor a ((b.functor.obj m).obj n) ≫
        (a ⊴ₗ φ.app ((b.functor.obj m).obj n)) =
      φ.app (a ⊙ₗ (b.functor.obj m).obj n) ≫ δₗ H'.toFunctor a ((b.functor.obj m).obj n)
    have h1 := φ.naturality (δₗ (b.functor.flip.obj n) a m)
    change H.toFunctor.map (δₗ (b.functor.flip.obj n) a m) ≫
        φ.app (a ⊙ₗ (b.functor.obj m).obj n) =
      φ.app ((b.functor.obj (a ⊙ₗ m)).obj n) ≫
        H'.toFunctor.map (δₗ (b.functor.flip.obj n) a m) at h1
    have h2 := hl a m n
    have h3 := hl' a m n
    rw [← cancel_epi (H.toFunctor.map (δₗ (b.functor.flip.obj n) a m)), reassoc_of% h1,
      hφ, hφ, MonoidalLeftAction.actionHomRight_comp, reassoc_of% h2, Category.assoc]
    congr 1
    rw [Iso.eq_inv_comp, ← reassoc_of% h3, ← MonoidalLeftAction.actionHomRight_comp,
      Iso.hom_inv_id, MonoidalLeftAction.actionHomRight_id, Category.comp_id]
  exact congrArg (fun t => t.app p) key

/-- A natural transformation `φ : H ⟶ H'` with components `(e m n).hom ≫ (e' m n).inv` at
the objects `b (m, n)`, where `e` and `e'` exhibit `H` and `H'` as induced by the same pair
of bimodule functors out of a relative Deligne–Kelly tensor product `b`, commutes with the
right lineators, when the right actions on the source and the target are cocontinuous and
linear in the module variable. -/
theorem δᵣ_comp_actionHomLeft_of_isInducedFunctorIso
    (hb : IsRelativeDeligneKellyProduct k b) [IsLocallyPresentable.{u} P']
    (hH : IsCocontinuousLinear k H.toFunctor) (hH' : IsCocontinuousLinear k H'.toFunctor)
    (hPr : ∀ c : C, IsCocontinuousLinear k ((MonoidalRightAction.curriedAction C P).obj c))
    (hP'r : ∀ c : C, IsCocontinuousLinear k ((MonoidalRightAction.curriedAction C P').obj c))
    {e : ∀ (m : M) (n : N), H.toFunctor.obj ((b.functor.obj m).obj n) ≅
      (b'.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n)}
    {e' : ∀ (m : M) (n : N), H'.toFunctor.obj ((b.functor.obj m).obj n) ≅
      (b'.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n)}
    (h : TensorCat.IsInducedFunctorIso b b' F G H e)
    (h' : TensorCat.IsInducedFunctorIso b b' F G H' e') (φ : H.toFunctor ⟶ H'.toFunctor)
    (hφ : ∀ (m : M) (n : N),
      φ.app ((b.functor.obj m).obj n) = (e m n).hom ≫ (e' m n).inv) (p : P) (c : C) :
    δᵣ H.toFunctor p c ≫ (φ.app p ⊵ᵣ c) = φ.app (p ⊙ᵣ c) ≫ δᵣ H'.toFunctor p c := by
  obtain ⟨-, -, -, hr⟩ := h
  obtain ⟨-, -, -, hr'⟩ := h'
  let τ₁ : (MonoidalRightAction.curriedAction C P).obj c ⋙ H.toFunctor ⟶
      H'.toFunctor ⋙ (MonoidalRightAction.curriedAction C P').obj c :=
    { app := fun p => δᵣ H.toFunctor p c ≫ (φ.app p ⊵ᵣ c)
      naturality := fun p p' f => by
        change H.toFunctor.map (f ⊵ᵣ c) ≫ δᵣ H.toFunctor p' c ≫ (φ.app p' ⊵ᵣ c) =
          (δᵣ H.toFunctor p c ≫ (φ.app p ⊵ᵣ c)) ≫ (H'.toFunctor.map f ⊵ᵣ c)
        rw [δᵣ_naturality_left_assoc, Category.assoc,
          ← MonoidalRightAction.comp_actionHomLeft, ← MonoidalRightAction.comp_actionHomLeft,
          φ.naturality] }
  let τ₂ : (MonoidalRightAction.curriedAction C P).obj c ⋙ H.toFunctor ⟶
      H'.toFunctor ⋙ (MonoidalRightAction.curriedAction C P').obj c :=
    { app := fun p => φ.app (p ⊙ᵣ c) ≫ δᵣ H'.toFunctor p c
      naturality := fun p p' f => by
        change H.toFunctor.map (f ⊵ᵣ c) ≫ φ.app (p' ⊙ᵣ c) ≫ δᵣ H'.toFunctor p' c =
          (φ.app (p ⊙ᵣ c) ≫ δᵣ H'.toFunctor p c) ≫ (H'.toFunctor.map f ⊵ᵣ c)
        rw [← Category.assoc, φ.naturality, Category.assoc, Category.assoc,
          δᵣ_naturality_left] }
  have key : τ₁ = τ₂ := by
    refine hb.natTrans_ext ((hPr c).comp k hH) (hH'.comp k (hP'r c)) τ₁ τ₂ (fun m n => ?_)
    change δᵣ H.toFunctor ((b.functor.obj m).obj n) c ≫
        (φ.app ((b.functor.obj m).obj n) ⊵ᵣ c) =
      φ.app ((b.functor.obj m).obj n ⊙ᵣ c) ≫ δᵣ H'.toFunctor ((b.functor.obj m).obj n) c
    have h1 := φ.naturality (δᵣ (b.functor.obj m) n c)
    have h2 := hr m n c
    have h3 := hr' m n c
    rw [← cancel_epi (H.toFunctor.map (δᵣ (b.functor.obj m) n c)), reassoc_of% h1, hφ,
      hφ, MonoidalRightAction.comp_actionHomLeft, reassoc_of% h2, Category.assoc]
    congr 1
    rw [Iso.eq_inv_comp, ← reassoc_of% h3, ← MonoidalRightAction.comp_actionHomLeft,
      Iso.hom_inv_id, MonoidalRightAction.id_actionHomLeft, Category.comp_id]
  exact congrArg (fun t => t.app p) key

/-- The induced functor is unique up to isomorphism of bimodule functors, in the presentable
setting: when `b` is a relative Deligne–Kelly tensor product, the target is locally
presentable, and the outer actions on the source and the target are cocontinuous and linear
in the module variable, two cocontinuous bimodule functors induced by the same pair of
bimodule functors are isomorphic bimodule functors. -/
theorem nonempty_bimoduleFunctor_iso_of_isInducedFunctor
    (hb : IsRelativeDeligneKellyProduct k b) [IsLocallyPresentable.{u} P']
    (hH : IsCocontinuousLinear k H.toFunctor) (hH' : IsCocontinuousLinear k H'.toFunctor)
    (hPl : ∀ a : A, IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction A P).obj a))
    (hPr : ∀ c : C, IsCocontinuousLinear k ((MonoidalRightAction.curriedAction C P).obj c))
    (hP'l : ∀ a : A, IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction A P').obj a))
    (hP'r : ∀ c : C, IsCocontinuousLinear k ((MonoidalRightAction.curriedAction C P').obj c))
    (h : TensorCat.IsInducedFunctor b b' F G H)
    (h' : TensorCat.IsInducedFunctor b b' F G H') : Nonempty (H ≅ H') := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  obtain ⟨φ, hφ⟩ := exists_natTrans_of_isInducedFunctorIso hb hH hH' he he'
  obtain ⟨ψ, hψ⟩ := exists_natTrans_of_isInducedFunctorIso hb hH' hH he' he
  have hφψ : φ ≫ ψ = 𝟙 H.toFunctor :=
    hb.natTrans_ext hH hH _ _ fun m n => by
      rw [NatTrans.comp_app, hφ, hψ, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
        NatTrans.id_app]
  have hψφ : ψ ≫ φ = 𝟙 H'.toFunctor :=
    hb.natTrans_ext hH' hH' _ _ fun m n => by
      rw [NatTrans.comp_app, hφ, hψ, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
        NatTrans.id_app]
  let η : H ⟶ H' :=
    ⟨φ, δₗ_comp_actionHomRight_of_isInducedFunctorIso hb hH hH' hPl hP'l he he' φ hφ,
      δᵣ_comp_actionHomLeft_of_isInducedFunctorIso hb hH hH' hPr hP'r he he' φ hφ⟩
  have hη : IsIso η := TensorCat.BimoduleFunctor.isIso_of_isIso_val η ⟨ψ, hφψ, hψφ⟩
  exact ⟨asIso η⟩

end general

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D E : CentralAlg A B}
  {M M' : CenteredBimod C D} {N N' : CenteredBimod D E} {Q Q' : CenteredBimod C E}

/-- The functor induced on composites is unique up to isomorphism of centered bimodule
functors: if `H` and `H'` are both induced by `F` and `G`, with respect to the universal
balanced functors of the composites `c` and `c'`, then `H` and `H'` are isomorphic
1-morphisms of the bicategory of centered bimodule categories, that is, there is an
invertible bimodule transformation between them. -/
theorem nonempty_iso_of_isInducedFunctor (c : CenteredBimod.Composite M N Q)
    (c' : CenteredBimod.Composite M' N' Q') {F : M ⟶ M'} {G : N ⟶ N'} {H H' : Q ⟶ Q'}
    (h : TensorCat.IsInducedFunctor c.toComposite.functor c'.toComposite.functor
      F.toHom.toBimoduleFunctor G.toHom.toBimoduleFunctor H.toHom.toBimoduleFunctor)
    (h' : TensorCat.IsInducedFunctor c.toComposite.functor c'.toComposite.functor
      F.toHom.toBimoduleFunctor G.toHom.toBimoduleFunctor H'.toHom.toBimoduleFunctor) :
    Nonempty (H ≅ H') := by
  have := Q'.toBimodCatB.isLocallyPresentable
  have hH : IsCocontinuousLinear k H.toHom.toBimoduleFunctor.toFunctor :=
    ⟨H.toHom.toBimoduleFunctor.isRightExactLinear.1,
      H.toHom.toBimoduleFunctor.isRightExactLinear.2.1, H.toHom.preservesColimits⟩
  have hH' : IsCocontinuousLinear k H'.toHom.toBimoduleFunctor.toFunctor :=
    ⟨H'.toHom.toBimoduleFunctor.isRightExactLinear.1,
      H'.toHom.toBimoduleFunctor.isRightExactLinear.2.1, H'.toHom.preservesColimits⟩
  obtain ⟨η⟩ := nonempty_bimoduleFunctor_iso_of_isInducedFunctor
    c.toComposite.isRelativeDeligneKellyProduct hH hH' Q.toBimodCatB.leftAction_bilinear.1
    Q.toBimodCatB.rightAction_bilinear.1 Q'.toBimodCatB.leftAction_bilinear.1
    Q'.toBimodCatB.rightAction_bilinear.1 h h'
  exact ⟨⟨η.hom, η.inv, η.hom_inv_id, η.inv_hom_id⟩⟩

end PrTensorLemmas
