/-
Functors out of a composite of four bimodule categories that are universal for one category.
-/
import Canon.Lemmas.TensorCat.Dual.QuadrupleBracketing
import Canon.Lemmas.TensorCat.FullyFaithfulBalanced.Transformation

/-!
# Re-bracketing a composite of four bimodule categories

Two bimodule functors out of `((M ⊠ N) ⊠ K) ⊠ L` that take `((m ⊠ n) ⊠ x) ⊠ l` to
`m ⊠ (n ⊠ (x ⊠ l))` in a coherent way are isomorphic, when the three products are universal for the
target.

* `TensorCat.IsQuadBracketingIso.nonempty_iso_of_universal`
-/

namespace TensorCat

open CategoryTheory MonoidalCategory BalancedFunctor

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

/-- Two families of isomorphisms that satisfy the same law have a quotient that commutes with the
morphisms in question. -/
theorem comp_inv_comm {V : Type*} [Category V] {a a' b b' c d t : V} {i : a ≅ c} {j : b ≅ d}
    {i' : a' ≅ c} {j' : b' ≅ d} {f : a ⟶ b} {f' : a' ⟶ b'} {u : d ⟶ t} [Mono u] {v : c ⟶ t}
    (h : f ≫ j.hom ≫ u = i.hom ≫ v) (h' : f' ≫ j'.hom ≫ u = i'.hom ≫ v) :
    f ≫ j.hom ≫ j'.inv = (i.hom ≫ i'.inv) ≫ f' := by
  rw [← cancel_mono (j'.hom ≫ u)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, h, h']

/-- Such families commute with a morphism that both carry to the same one. -/
theorem comp_inv_comm' {V : Type*} [Category V] {a a' b b' c d : V} {i : a ≅ c} {j : b ≅ d}
    {i' : a' ≅ c} {j' : b' ≅ d} {f : a ⟶ b} {f' : a' ⟶ b'} {v : c ⟶ d}
    (h : f ≫ j.hom = i.hom ≫ v) (h' : f' ≫ j'.hom = i'.hom ≫ v) :
    f ≫ j.hom ≫ j'.inv = (i.hom ≫ i'.inv) ≫ f' :=
  comp_inv_comm (u := 𝟙 d) (by rwa [Category.comp_id]) (by rwa [Category.comp_id])

variable {k : Type w} [Field k]
variable {A B C D E : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
  [MonoidalCategory B] [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D] [Category.{v} E] [MonoidalCategory E]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N]
variable {K : Type u} [Category.{v} K] [Preadditive K] [Linear k K]
  [MonoidalLeftAction C K] [MonoidalRightAction D K]
variable {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]
  [MonoidalLeftAction D L] [MonoidalRightAction E L]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction A P] [MonoidalRightAction C P]
variable {X : Type u} [Category.{v} X] [Preadditive X] [Linear k X]
  [MonoidalLeftAction A X] [MonoidalRightAction D X]
variable {W : Type u} [Category.{v} W] [Preadditive W] [Linear k W]
  [MonoidalLeftAction A W] [MonoidalRightAction E W] [BimoduleCategory A E W]
variable {R : Type u} [Category.{v} R] [Preadditive R] [Linear k R]
  [MonoidalLeftAction C R] [MonoidalRightAction E R]
variable {S : Type u} [Category.{v} S] [Preadditive S] [Linear k S]
  [MonoidalLeftAction B S] [MonoidalRightAction E S]
variable {Z : Type u} [Category.{v} Z] [Preadditive Z] [Linear k Z]
  [MonoidalLeftAction A Z] [MonoidalRightAction E Z] [BimoduleCategory A E Z]
variable {bP : BalancedFunctor k B M N P}
  [∀ n : N, Functor.LeftLinear (bP.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (bP.functor.obj m) C]
  {bX : BalancedFunctor k C P K X}
  [∀ x : K, Functor.LeftLinear (bX.functor.flip.obj x) A]
  [∀ p : P, Functor.RightLinear (bX.functor.obj p) D]
  {bW : BalancedFunctor k D X L W}
  [∀ l : L, Functor.LeftLinear (bW.functor.flip.obj l) A]
  [∀ ξ : X, Functor.RightLinear (bW.functor.obj ξ) E]
  {bR : BalancedFunctor k D K L R}
  [∀ l : L, Functor.LeftLinear (bR.functor.flip.obj l) C]
  [∀ x : K, Functor.RightLinear (bR.functor.obj x) E]
  {bS : BalancedFunctor k C N R S}
  [∀ r : R, Functor.LeftLinear (bS.functor.flip.obj r) B]
  [∀ n : N, Functor.RightLinear (bS.functor.obj n) E]
  {bZ : BalancedFunctor k B M S Z}
  [∀ s : S, Functor.LeftLinear (bZ.functor.flip.obj s) A]
  [∀ m : M, Functor.RightLinear (bZ.functor.obj m) E]
  {a a' : BimoduleFunctor k A E W Z}
  {e : ∀ (m : M) (n : N) (x : K) (l : L),
    a.toFunctor.obj
        ((bW.functor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)).obj l) ≅
      (bZ.functor.obj m).obj ((bS.functor.obj n).obj ((bR.functor.obj x).obj l))}
  {e' : ∀ (m : M) (n : N) (x : K) (l : L),
    a'.toFunctor.obj
        ((bW.functor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)).obj l) ≅
      (bZ.functor.obj m).obj ((bS.functor.obj n).obj ((bR.functor.obj x).obj l))}
  [(bP.postcompFunctor Z).Full] [(bP.postcompFunctor Z).Faithful] [(bX.postcompFunctor Z).Full]
  [(bX.postcompFunctor Z).Faithful] [(bW.postcompFunctor Z).Full] [(bW.postcompFunctor Z).Faithful]
  (hPr : ∀ γ : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C P).obj γ))
  (hXr : ∀ d : D, IsRightExactLinear k ((MonoidalRightAction.curriedAction D X).obj d))
  (hWl : ∀ α : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A W).obj α))
  (hWr : ∀ ε : E, IsRightExactLinear k ((MonoidalRightAction.curriedAction E W).obj ε))
  (hZl : ∀ α : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A Z).obj α))
  (hZr : ∀ ε : E, IsRightExactLinear k ((MonoidalRightAction.curriedAction E Z).obj ε))

include hPr hXr hWl hWr hZl hZr

/-- Two bimodule functors with re-bracketing isomorphisms are compared by a transformation. -/
theorem IsQuadBracketingIso.exists_hom_of_universal
    (he : IsQuadBracketingIso bP bX bW bR bS bZ a e)
    (he' : IsQuadBracketingIso bP bX bW bR bS bZ a' e') :
    ∃ η : a ⟶ a', ∀ (m : M) (n : N) (x : K) (l : L),
      η.1.app ((bW.functor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)).obj l) =
        (e m n x l).hom ≫ (e' m n x l).inv := by
  obtain ⟨enat, eB, eC, eD, el, er⟩ := he
  obtain ⟨enat', eB', eC', eD', el', er'⟩ := he'
  let H := a.toFunctor
  let H' := a'.toFunctor
  have hH (l : L) := (bW.isRightExactBilinear.2 l).comp a.isRightExactLinear
  have hH' (l : L) := (bW.isRightExactBilinear.2 l).comp a'.isRightExactLinear
  have ext₃ {F G : X ⥤ Z} (hF : IsRightExactLinear k F) (hG : IsRightExactLinear k G)
      {θ θ' : F ⟶ G} := natTrans_ext₃ (b := bP) (c := bX) hF hG (θ := θ) (θ' := θ')
  choose φ hφ using fun l : L => exists_natTrans₃ (b := bP) (c := bX) (hH l) (hH' l) hPr
    (fun m n x => (e m n x l).hom ≫ (e' m n x l).inv)
    (fun f n x => comp_inv_comm' (by simpa using enat f (𝟙 n) (𝟙 x) (𝟙 l))
      (by simpa using enat' f (𝟙 n) (𝟙 x) (𝟙 l)))
    (fun m _ _ g x => comp_inv_comm' (by simpa using enat (𝟙 m) g (𝟙 x) (𝟙 l))
      (by simpa using enat' (𝟙 m) g (𝟙 x) (𝟙 l)))
    (fun m n _ _ j => comp_inv_comm' (by simpa using enat (𝟙 m) (𝟙 n) j (𝟙 l))
      (by simpa using enat' (𝟙 m) (𝟙 n) j (𝟙 l)))
    (fun m β n x => comp_inv_comm (eB m β n x l) (eB' m β n x l))
    (fun m n γ x => comp_inv_comm (eC m n γ x l) (eC' m n γ x l))
  obtain ⟨ψ, hψ⟩ := exists_natTrans (b := bW) a.isRightExactLinear a'.isRightExactLinear
    (fun ξ l => (φ l).app ξ) (fun f l => (φ l).naturality f)
    (fun ξ l l' j => congrArg (fun t => t.app ξ) (ext₃
      (θ := Functor.whiskerRight (bW.functor.flip.map j) H ≫ φ l')
      (θ' := φ l ≫ Functor.whiskerRight (bW.functor.flip.map j) H') (hH l) (hH' l')
      fun m n x => (congrArg (_ ≫ ·) (hφ l' m n x)).trans
        ((comp_inv_comm' (by simpa using enat (𝟙 m) (𝟙 n) (𝟙 x) j)
          (by simpa using enat' (𝟙 m) (𝟙 n) (𝟙 x) j)).trans (congrArg (· ≫ _) (hφ l m n x).symm))))
    fun ξ d l => congrArg (fun t => t.app ξ) (ext₃
      (θ := Functor.whiskerRight (bW.balancingLeft d l) H ≫ φ (d ⊙ₗ l))
      (θ' := Functor.whiskerLeft ((MonoidalRightAction.curriedAction D X).obj d) (φ l) ≫
        Functor.whiskerRight (bW.balancingLeft d l) H') ((hXr d).comp (hH l)) (hH' (d ⊙ₗ l))
        fun m n x => law_of_isIso (φ l) (δᵣ (bX.functor.obj ((bP.functor.obj m).obj n)) x d) (by
          have h := comp_inv_comm' (eD m n x d l) (eD' m n x d l)
          rw [Functor.map_comp, Functor.map_comp, Category.assoc] at h
          exact (congrArg (_ ≫ _ ≫ ·) (hφ _ m n x)).trans
            (h.trans (congrArg (· ≫ _) (hφ l m n (x ⊙ᵣ d)).symm))))
  have hψ' (m : M) (n : N) (x : K) (l : L) :=
    (hψ ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) l).trans (hφ l m n x)
  have ext₄ {F G : W ⥤ Z} (hF : IsRightExactLinear k F) (hG : IsRightExactLinear k G)
      {θ θ' : F ⟶ G} := natTrans_ext₄ (b := bP) (c := bX) (d := bW) hF hG (θ := θ) (θ' := θ')
  refine ⟨⟨ψ, fun α w => congrArg (fun t => t.app w) (ext₄
      (θ := leftLineatorNatTrans H α ≫
        Functor.whiskerRight ψ ((MonoidalLeftAction.curriedAction A Z).obj α))
      (θ' := Functor.whiskerLeft ((MonoidalLeftAction.curriedAction A W).obj α) ψ ≫
        leftLineatorNatTrans H' α) ((hWl α).comp a.isRightExactLinear)
      (a'.isRightExactLinear.comp (hZl α)) fun m n x l => law_of_isIso ψ
        ((bW.functor.map ((bX.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x ≫
              δₗ (bX.functor.flip.obj x) α ((bP.functor.obj m).obj n))).app l ≫
            δₗ (bW.functor.flip.obj l) α ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)) ?_),
    fun w ε => congrArg (fun t => t.app w) (ext₄
      (θ := rightLineatorNatTrans H ε ≫
        Functor.whiskerRight ψ ((MonoidalRightAction.curriedAction E Z).obj ε))
      (θ' := Functor.whiskerLeft ((MonoidalRightAction.curriedAction E W).obj ε) ψ ≫
        rightLineatorNatTrans H' ε) ((hWr ε).comp a.isRightExactLinear)
      (a'.isRightExactLinear.comp (hZr ε)) fun m n x l => law_of_isIso ψ
        (δᵣ (bW.functor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)) l ε) ?_)⟩, hψ'⟩
  · refine Eq.trans ?_ ((comp_inv_comm' (i := e (α ⊙ₗ m) n x l) (i' := e' (α ⊙ₗ m) n x l)
      (j := ((MonoidalLeftAction.curriedAction A Z).obj α).mapIso (e m n x l))
      (j' := ((MonoidalLeftAction.curriedAction A Z).obj α).mapIso (e' m n x l))
      ((Category.assoc _ _ _).trans (el α m n x l))
      ((Category.assoc _ _ _).trans (el' α m n x l))).trans
        (congrArg (· ≫ _) (hψ' (α ⊙ₗ m) n x l).symm))
    exact (congrArg (fun t => _ ≫ _ ≫ t) ((congrArg
      ((MonoidalLeftAction.curriedAction A Z).obj α).map (hψ' m n x l)).trans
        (Functor.map_comp _ _ _))).trans (Category.assoc _ _ _).symm
  · refine Eq.trans ?_ ((comp_inv_comm' (i := e m n x (l ⊙ᵣ ε)) (i' := e' m n x (l ⊙ᵣ ε))
      (j := ((MonoidalRightAction.curriedAction E Z).obj ε).mapIso (e m n x l))
      (j' := ((MonoidalRightAction.curriedAction E Z).obj ε).mapIso (e' m n x l))
      ((Category.assoc _ _ _).trans (er m n x l ε))
      ((Category.assoc _ _ _).trans (er' m n x l ε))).trans
        (congrArg (· ≫ _) (hψ' m n x (l ⊙ᵣ ε)).symm))
    exact (congrArg (fun t => _ ≫ _ ≫ t) ((congrArg
      ((MonoidalRightAction.curriedAction E Z).obj ε).map (hψ' m n x l)).trans
        (Functor.map_comp _ _ _))).trans (Category.assoc _ _ _).symm

/-- Bimodule functors with re-bracketing isomorphisms to the same functors are isomorphic. -/
theorem IsQuadBracketingIso.nonempty_iso_of_universal
    (he : IsQuadBracketingIso bP bX bW bR bS bZ a e)
    (he' : IsQuadBracketingIso bP bX bW bR bS bZ a' e') : Nonempty (a ≅ a') := by
  obtain ⟨η, hη⟩ := he.exists_hom_of_universal hPr hXr hWl hWr hZl hZr he'
  obtain ⟨η', hη'⟩ := he'.exists_hom_of_universal hPr hXr hWl hWr hZl hZr he
  exact ⟨⟨η, η', BimoduleFunctor.hom_ext (natTrans_ext₄ (b := bP) (c := bX) (d := bW)
      a.isRightExactLinear a.isRightExactLinear fun m n x l => by simp [hη, hη']),
    BimoduleFunctor.hom_ext (natTrans_ext₄ (b := bP) (c := bX) (d := bW)
      a'.isRightExactLinear a'.isRightExactLinear fun m n x l => by simp [hη, hη'])⟩⟩

end TensorCat
