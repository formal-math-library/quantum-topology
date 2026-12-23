/-
Existence of the bimodule functor induced on relative Deligne tensor products of bimodule
categories by two bimodule functors.
-/
import Canon.Lemmas.PrTensor.InducedFunctorExistence
import Canon.Lemmas.TensorCat.DeligneGenerators
import Canon.Lemmas.TensorCat.LineatorDetection
import Canon.Lemmas.TensorCat.RightExactLinear

/-!
# Existence of induced functors on relative Deligne tensor products

Let `b : M × N → P` be a relative Deligne tensor product that is a balanced functor of
bimodule categories, and let `R : M × N → P'` be a balanced functor of bimodule categories
into an abelian category. The right exact linear functor `H₀ : P ⥤ P'` through which `R`
factors carries lineators for the two actions, prescribed at the objects `b (m, n)` by the
lineators of `b` and of `R` and extended to all of `P` by the universal property; the laws
of the lineators are detected on the objects `b (m, n)` (`TensorCat.leftLineator_associativity`
and the results next to it). So `R` factors through `b` by a bimodule functor. Applied to
`R (m, n) = b' (F m, G n)`, for bimodule functors `F` and `G` and a second balanced functor
`b'` of bimodule categories, this gives the bimodule functor induced by `F` and `G`.

## Main results

* `TensorCat.IsRelativeDeligneProduct.detectsNatTrans`: natural transformations between
  right exact linear functors out of a relative Deligne tensor product are detected on the
  objects `b (m, n)`.
* `TensorCat.IsRelativeDeligneProduct.exists_bimoduleFunctor_isBalancedComparison`: the
  universal property for balanced functors of bimodule categories.
* `TensorCat.IsRelativeDeligneProduct.exists_isInducedFunctor`: every pair of bimodule
  functors induces a bimodule functor on relative Deligne tensor products.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

open PrTensorLemmas (IsBalancedComparison pureLeftLineator pureRightLineator
  pureLeftLineator_hom pureRightLineator_hom pureLeftLineator_naturality_left
  pureLeftLineator_naturality_right pureLeftLineator_balancing
  pureRightLineator_naturality_left pureRightLineator_naturality_right
  pureRightLineator_balancing restrictBalanced restrictBalanced_isBimoduleBalanced
  isInducedFunctorIso_of_isBalancedComparison)

universe w v u

variable {k : Type w} [Field k]
variable {A B C : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
  [MonoidalCategory B] [Category.{v} C] [MonoidalCategory C]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N] [BimoduleCategory B C N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction A P] [MonoidalRightAction C P] [BimoduleCategory A C P]
variable {P' : Type u} [Category.{v} P'] [Preadditive P'] [Linear k P']
  [MonoidalLeftAction A P'] [MonoidalRightAction C P'] [BimoduleCategory A C P']

section comparison

variable {b : BalancedFunctor k B M N P}

omit [MonoidalCategory A] [MonoidalCategory C] [MonoidalLeftAction A M]
  [BimoduleCategory A B M] [MonoidalRightAction C N] [BimoduleCategory B C N]
  [MonoidalLeftAction A P] [MonoidalRightAction C P] [BimoduleCategory A C P]
  [MonoidalLeftAction A P'] [MonoidalRightAction C P'] [BimoduleCategory A C P'] in
/-- Natural transformations between right exact linear functors from a relative Deligne
tensor product to an abelian category are detected on the objects `b (m, n)`. -/
theorem IsRelativeDeligneProduct.detectsNatTrans (hU : IsRelativeDeligneProduct k b)
    (hL : ∃ a : Abelian P', a.toPreadditive = ‹Preadditive P'›) {F G : P ⥤ P'}
    (hF : IsRightExactLinear k F) (hG : IsRightExactLinear k G) : b.DetectsNatTrans F G :=
  fun _ _ h => hU.natTrans_ext hL hF hG h

variable [∀ n : N, Functor.LeftLinear (b.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (b.functor.obj m) C]
  {R : BalancedFunctor k B M N P'}
  [∀ n : N, Functor.LeftLinear (R.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (R.functor.obj m) C]
  {H₀ : P ⥤ P'}

variable (e : ∀ (m : M) (n : N), H₀.obj ((b.functor.obj m).obj n) ≅ (R.functor.obj m).obj n)

/-- On a relative Deligne tensor product `b : M × N → P` of bimodule categories, the left
lineators that a comparison `e m n : H₀ (b (m, n)) ≅ R (m, n)` with a balanced functor `R`
of bimodule categories prescribes at the objects `b (m, n)` extend to a natural family of
isomorphisms `H₀ (a ⊙ₗ q) ≅ a ⊙ₗ H₀ q` on all of `P`. -/
theorem IsRelativeDeligneProduct.exists_leftLineator (hU : IsRelativeDeligneProduct k b)
    (hL : ∃ a : Abelian P', a.toPreadditive = ‹Preadditive P'›)
    (hb : b.IsBimoduleBalanced A C) (hR : R.IsBimoduleBalanced A C)
    (hH : IsRightExactLinear k H₀)
    (hPl : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A P).obj a))
    (hP'l : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A P').obj a))
    (he : IsBalancedComparison b R H₀ e) (a : A) :
    ∃ t : ∀ q : P, H₀.obj (a ⊙ₗ q) ≅ a ⊙ₗ H₀.obj q,
      (∀ {q q' : P} (f : q ⟶ q'), H₀.map (a ⊴ₗ f) ≫ (t q').hom = (t q).hom ≫ (a ⊴ₗ H₀.map f)) ∧
        ∀ (m : M) (n : N), (t ((b.functor.obj m).obj n)).hom = (pureLeftLineator e a m n).hom := by
  obtain ⟨φ, hφ⟩ := hU.exists_iso hL ((hPl a).comp hH) (hH.comp (hP'l a))
    (fun m n => pureLeftLineator e a m n)
    (fun {m m' n n'} f g => by
      change H₀.map (a ⊴ₗ ((b.functor.map f).app n ≫ (b.functor.obj m').map g)) ≫
          (pureLeftLineator e a m' n').hom =
        (pureLeftLineator e a m n).hom ≫
          (a ⊴ₗ H₀.map ((b.functor.map f).app n ≫ (b.functor.obj m').map g))
      rw [MonoidalLeftAction.actionHomRight_comp, H₀.map_comp, Category.assoc,
        pureLeftLineator_naturality_right hb hR he a m' g,
        reassoc_of% (pureLeftLineator_naturality_left he a f n), H₀.map_comp,
        MonoidalLeftAction.actionHomRight_comp])
    (fun m β n => pureLeftLineator_balancing hb hR he a m β n)
  exact ⟨fun q => φ.app q, fun f => φ.hom.naturality f, hφ⟩

/-- On a relative Deligne tensor product `b : M × N → P` of bimodule categories, the right
lineators that a comparison `e m n : H₀ (b (m, n)) ≅ R (m, n)` with a balanced functor `R`
of bimodule categories prescribes at the objects `b (m, n)` extend to a natural family of
isomorphisms `H₀ (q ⊙ᵣ c) ≅ H₀ q ⊙ᵣ c` on all of `P`. -/
theorem IsRelativeDeligneProduct.exists_rightLineator (hU : IsRelativeDeligneProduct k b)
    (hL : ∃ a : Abelian P', a.toPreadditive = ‹Preadditive P'›)
    (hb : b.IsBimoduleBalanced A C) (hR : R.IsBimoduleBalanced A C)
    (hH : IsRightExactLinear k H₀)
    (hPr : ∀ c : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C P).obj c))
    (hP'r : ∀ c : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C P').obj c))
    (he : IsBalancedComparison b R H₀ e) (c : C) :
    ∃ t : ∀ q : P, H₀.obj (q ⊙ᵣ c) ≅ H₀.obj q ⊙ᵣ c,
      (∀ {q q' : P} (f : q ⟶ q'), H₀.map (f ⊵ᵣ c) ≫ (t q').hom = (t q).hom ≫ (H₀.map f ⊵ᵣ c)) ∧
        ∀ (m : M) (n : N),
          (t ((b.functor.obj m).obj n)).hom = (pureRightLineator e m n c).hom := by
  obtain ⟨φ, hφ⟩ := hU.exists_iso hL ((hPr c).comp hH) (hH.comp (hP'r c))
    (fun m n => pureRightLineator e m n c)
    (fun {m m' n n'} f g => by
      change H₀.map (((b.functor.map f).app n ≫ (b.functor.obj m').map g) ⊵ᵣ c) ≫
          (pureRightLineator e m' n' c).hom =
        (pureRightLineator e m n c).hom ≫
          (H₀.map ((b.functor.map f).app n ≫ (b.functor.obj m').map g) ⊵ᵣ c)
      rw [MonoidalRightAction.comp_actionHomLeft, H₀.map_comp, Category.assoc,
        pureRightLineator_naturality_right he m' g c,
        reassoc_of% (pureRightLineator_naturality_left hb hR he f n c), H₀.map_comp,
        MonoidalRightAction.comp_actionHomLeft])
    (fun m β n => pureRightLineator_balancing hb hR he m β n c)
  exact ⟨fun q => φ.app q, fun f => φ.hom.naturality f, hφ⟩

/-- The universal property of a relative Deligne tensor product `b : M × N → P` of bimodule
categories, for balanced functors of bimodule categories: a balanced functor `R : M × N → P'`
of bimodule categories into an abelian category factors through `b` by a bimodule functor
`H : P → P'`, with isomorphisms `e m n : H (b (m, n)) ≅ R (m, n)` that are natural, take the
balancing of `b` to that of `R`, and take the left and right lineators of `b` and of `H` to
those of `R`. The actions on `P` and `P'` are assumed right exact and linear in the object
acted on. -/
theorem IsRelativeDeligneProduct.exists_bimoduleFunctor_isBalancedComparison
    (hU : IsRelativeDeligneProduct k b)
    (hL : ∃ a : Abelian P', a.toPreadditive = ‹Preadditive P'›)
    (hb : b.IsBimoduleBalanced A C) (hR : R.IsBimoduleBalanced A C)
    (hPl : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A P).obj a))
    (hPr : ∀ c : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C P).obj c))
    (hP'l : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A P').obj a))
    (hP'r : ∀ c : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C P').obj c)) :
    ∃ (H : BimoduleFunctor k A C P P')
      (e : ∀ (m : M) (n : N),
        H.toFunctor.obj ((b.functor.obj m).obj n) ≅ (R.functor.obj m).obj n),
      IsBalancedComparison b R H.toFunctor e ∧
        (∀ (a : A) (m : M) (n : N),
          H.toFunctor.map (δₗ (b.functor.flip.obj n) a m) ≫
              δₗ H.toFunctor a ((b.functor.obj m).obj n) ≫ (a ⊴ₗ (e m n).hom) =
            (e (a ⊙ₗ m) n).hom ≫ δₗ (R.functor.flip.obj n) a m) ∧
        ∀ (m : M) (n : N) (c : C),
          H.toFunctor.map (δᵣ (b.functor.obj m) n c) ≫
              δᵣ H.toFunctor ((b.functor.obj m).obj n) c ≫ ((e m n).hom ⊵ᵣ c) =
            (e m (n ⊙ᵣ c)).hom ≫ δᵣ (R.functor.obj m) n c := by
  obtain ⟨H₀, hH, ⟨φ⟩⟩ : ∃ (H₀ : P ⥤ P') (hH : IsRightExactLinear k H₀),
      Nonempty (b.postcomp H₀ hH ≅ R) := by
    obtain ⟨ab, hab⟩ := hL
    subst hab
    have := hU.isEquivalence P'
    exact ⟨_, ((b.postcompFunctor P').objPreimage R).property,
      ⟨(b.postcompFunctor P').objObjPreimageIso R⟩⟩
  let e : ∀ (m : M) (n : N), H₀.obj ((b.functor.obj m).obj n) ≅ (R.functor.obj m).obj n :=
    fun m n => ((BalancedFunctor.functorIso φ).app m).app n
  have he : IsBalancedComparison b R H₀ e :=
    ⟨fun f n => congrArg (fun t => t.app n)
        ((BalancedFunctor.functorIso φ).hom.naturality f),
      fun m _ _ g => ((BalancedFunctor.functorIso φ).hom.app m).naturality g,
      fun m β n => φ.hom.comm m β n⟩
  choose tl htl hpl using fun a => hU.exists_leftLineator e hL hb hR hH hPl hP'l he a
  choose tr htr hpr using fun c => hU.exists_rightLineator e hL hb hR hH hPr hP'r he c
  let H : BimoduleFunctor k A C P P' :=
    { toFunctor := H₀
      leftLinear := leftLinearOfLineator H₀ tl
        (fun {a a'} f q => leftLineator_naturality_obj he f
          (hU.detectsNatTrans hL ((hPl a).comp hH) (hH.comp (hP'l a')))
          (fun q => (tl a q).hom) (htl a) (hpl a) (fun q => (tl a' q).hom) (htl a') (hpl a') q)
        (fun a _ _ g => htl a g)
        (fun a a' q => leftLineator_associativity he a a'
          (hU.detectsNatTrans hL ((hPl (a ⊗ a')).comp hH)
            (hH.comp ((hP'l a').comp (hP'l a))))
          (fun q => (tl a q).hom) (htl a) (hpl a) (fun q => (tl a' q).hom) (htl a') (hpl a')
          (fun q => (tl (a ⊗ a') q).hom) (htl (a ⊗ a')) (hpl (a ⊗ a')) q)
        (fun q => leftLineator_unitality he
          (hU.detectsNatTrans hL ((hPl (𝟙_ A)).comp hH) hH) (fun q => (tl (𝟙_ A) q).hom)
          (htl (𝟙_ A)) (hpl (𝟙_ A)) q)
      rightLinear := rightLinearOfLineator H₀ (fun q c => tr c q)
        (fun q {c c'} f => rightLineator_naturality_obj he f
          (hU.detectsNatTrans hL ((hPr c).comp hH) (hH.comp (hP'r c')))
          (fun q => (tr c q).hom) (htr c) (hpr c) (fun q => (tr c' q).hom) (htr c') (hpr c') q)
        (fun g c => htr c g)
        (fun q c c' => rightLineator_associativity he c c'
          (hU.detectsNatTrans hL ((hPr (c ⊗ c')).comp hH)
            (hH.comp ((hP'r c).comp (hP'r c'))))
          (fun q => (tr c q).hom) (htr c) (hpr c) (fun q => (tr c' q).hom) (htr c') (hpr c')
          (fun q => (tr (c ⊗ c') q).hom) (htr (c ⊗ c')) (hpr (c ⊗ c')) q)
        (fun q => rightLineator_unitality he
          (hU.detectsNatTrans hL ((hPr (𝟙_ C)).comp hH) hH) (fun q => (tr (𝟙_ C) q).hom)
          (htr (𝟙_ C)) (hpr (𝟙_ C)) q)
      isRightExactLinear := hH
      middle := fun a q c => lineators_middle hb hR a c
        (hU.detectsNatTrans hL ((hPl a).comp ((hPr c).comp hH))
          (hH.comp ((hP'r c).comp (hP'l a))))
        (fun q => (tl a q).hom) (htl a) (hpl a) (fun q => (tr c q).hom) (htr c) (hpr c) q }
  refine ⟨H, e, he, fun a m n => ?_, fun m n c => ?_⟩
  · have h1 : H₀.map (δₗ (b.functor.flip.obj n) a m) ≫ H₀.map (μₗ (b.functor.flip.obj n) a m) =
        𝟙 _ := by
      rw [← H₀.map_comp, Functor.LeftLinear.δₗ_comp_μₗ, H₀.map_id]
    have h2 : (a ⊴ₗ (e m n).inv) ≫ (a ⊴ₗ (e m n).hom) = 𝟙 _ := by
      rw [← MonoidalLeftAction.actionHomRight_comp, Iso.inv_hom_id,
        MonoidalLeftAction.actionHomRight_id]
    change H₀.map (δₗ (b.functor.flip.obj n) a m) ≫ (tl a ((b.functor.obj m).obj n)).hom ≫
      (a ⊴ₗ (e m n).hom) = (e (a ⊙ₗ m) n).hom ≫ δₗ (R.functor.flip.obj n) a m
    rw [hpl a m n, pureLeftLineator_hom]
    simp only [Category.assoc]
    rw [reassoc_of% h1, h2]
    exact (Category.assoc _ _ _).symm.trans (Category.comp_id _)
  · have h1 : H₀.map (δᵣ (b.functor.obj m) n c) ≫ H₀.map (μᵣ (b.functor.obj m) n c) =
        𝟙 _ := by
      rw [← H₀.map_comp, Functor.RightLinear.δᵣ_comp_μᵣ, H₀.map_id]
    have h2 : ((e m n).inv ⊵ᵣ c) ≫ ((e m n).hom ⊵ᵣ c) = 𝟙 _ := by
      rw [← MonoidalRightAction.comp_actionHomLeft, Iso.inv_hom_id,
        MonoidalRightAction.id_actionHomLeft]
    change H₀.map (δᵣ (b.functor.obj m) n c) ≫ (tr c ((b.functor.obj m).obj n)).hom ≫
      ((e m n).hom ⊵ᵣ c) = (e m (n ⊙ᵣ c)).hom ≫ δᵣ (R.functor.obj m) n c
    rw [hpr c m n, pureRightLineator_hom]
    simp only [Category.assoc]
    rw [reassoc_of% h1, h2]
    exact (Category.assoc _ _ _).symm.trans (Category.comp_id _)

end comparison

section induced

variable {M' : Type u} [Category.{v} M'] [Preadditive M'] [Linear k M']
  [MonoidalLeftAction A M'] [MonoidalRightAction B M'] [BimoduleCategory A B M']
variable {N' : Type u} [Category.{v} N'] [Preadditive N'] [Linear k N']
  [MonoidalLeftAction B N'] [MonoidalRightAction C N'] [BimoduleCategory B C N']
variable {b : BalancedFunctor k B M N P}
  [∀ n : N, Functor.LeftLinear (b.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (b.functor.obj m) C]
  {b' : BalancedFunctor k B M' N' P'}
  [∀ n : N', Functor.LeftLinear (b'.functor.flip.obj n) A]
  [∀ m : M', Functor.RightLinear (b'.functor.obj m) C]

/-- Existence of the functor induced on relative Deligne tensor products of bimodule
categories: for a relative Deligne tensor product `b : M × N → P` and a balanced functor
`b' : M' × N' → P'` of bimodule categories into an abelian category, every pair of bimodule
functors `F : M → M'` and `G : N → N'` induces a bimodule functor `H : P → P'`, the
factorization of `(m, n) ↦ b' (F m, G n)` through `b`. The actions on `P` and `P'` are
assumed right exact and linear in the object acted on. -/
theorem IsRelativeDeligneProduct.exists_isInducedFunctor (hU : IsRelativeDeligneProduct k b)
    (hL : ∃ a : Abelian P', a.toPreadditive = ‹Preadditive P'›)
    (hb : b.IsBimoduleBalanced A C) (hb' : b'.IsBimoduleBalanced A C)
    (hPl : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A P).obj a))
    (hPr : ∀ c : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C P).obj c))
    (hP'l : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A P').obj a))
    (hP'r : ∀ c : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C P').obj c))
    (F : BimoduleFunctor k A B M M') (G : BimoduleFunctor k B C N N') :
    ∃ H : BimoduleFunctor k A C P P', IsInducedFunctor b b' F G H := by
  obtain ⟨H, e, he, hl, hr⟩ := hU.exists_bimoduleFunctor_isBalancedComparison hL
    (R := restrictBalanced b' F G) hb (restrictBalanced_isBimoduleBalanced b' F G hb')
    hPl hPr hP'l hP'r
  exact ⟨H, e, isInducedFunctorIso_of_isBalancedComparison he hl hr⟩

end induced

end TensorCat
