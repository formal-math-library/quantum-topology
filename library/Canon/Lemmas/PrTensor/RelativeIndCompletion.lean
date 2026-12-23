/-
Relative Deligne–Kelly products and arbitrary ind-completions.
-/
import Canon.Lemmas.SharedLemmasB.IndCompletions.RelativeProducts

/-!
# Relative products and arbitrary ind-completions

Let a monoidal category `C₀` act on `M₀` from the right and on `N₀` from the left, and let `C`, `M`,
`N` be ind-completions of them, with actions that extend the given ones.

* `restrictBalancedAlong`: the restriction of cocontinuous balanced functors `M × N → L` to balanced
  functors `M₀ × N₀ → L`.
* `faithful_restrictBalancedAlong`, `full_restrictBalancedAlong`: it is fully faithful.
* `isRelativeDeligneKellyProduct_of_isIndCompletion`: a cocontinuous balanced functor `M × N → Q`
  that extends a relative Deligne–Kelly product `M₀ × N₀ → Q₀` of finitely cocomplete categories is
  a relative product of presentable categories.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor TensorCat
open SharedLemmasB.IndCompletions HigherFusion.IsInvertibleBraidedCategory

open scoped MonoidalLeftAction MonoidalRightAction

noncomputable section

namespace PrTensorLemmas

variable {k : Type u} [Field k]
variable {C₀ : Type (u + 1)} [Category.{u} C₀] [MonoidalCategory C₀]
variable {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C]
variable {M₀ : Type (u + 1)} [Category.{u} M₀] [Preadditive M₀] [Linear k M₀]
  [MonoidalRightAction C₀ M₀]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
variable {N₀ : Type (u + 1)} [Category.{u} N₀] [Preadditive N₀] [Linear k N₀]
  [MonoidalLeftAction C₀ N₀]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
variable {I : C₀ ⥤ C} [I.Monoidal] {J : M₀ ⥤ M} {K : N₀ ⥤ N}

section Restriction

variable {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]

omit [Preadditive M₀] [Linear k M₀] [Preadditive N₀] [Linear k N₀] in
/-- A transformation commutes with the balancings of the restrictions of two functors if it commutes
with the balancings of the functors at the objects in question. -/
private theorem restrictData_comm {F G : BalancedFunctor k C M N L} (r : RightLinearOver I J)
    (l : LeftLinearOver I K) (η : F.functor ⟶ G.functor) (m : M₀) (c : C₀) (n : N₀) :
    ((F.restrictData r l).balancing m c n).hom ≫ (η.app (J.obj m)).app (K.obj (c ⊙ₗ n)) =
        (η.app (J.obj (m ⊙ᵣ c))).app (K.obj n) ≫ ((G.restrictData r l).balancing m c n).hom ↔
      (F.balancing (J.obj m) (I.obj c) (K.obj n)).hom ≫
          (η.app (J.obj m)).app (I.obj c ⊙ₗ K.obj n) =
        (η.app (J.obj m ⊙ᵣ I.obj c)).app (K.obj n) ≫
          (G.balancing (J.obj m) (I.obj c) (K.obj n)).hom := by
  have h₁ : (F.functor.obj (J.obj m)).map (l.iso c n).inv ≫
        (η.app (J.obj m)).app (K.obj (c ⊙ₗ n)) =
      (η.app (J.obj m)).app (I.obj c ⊙ₗ K.obj n) ≫ (G.functor.obj (J.obj m)).map (l.iso c n).inv :=
    (η.app (J.obj m)).naturality (l.iso c n).inv
  have h₂ : (F.functor.map (r.iso m c).hom).app (K.obj n) ≫
        (η.app (J.obj m ⊙ᵣ I.obj c)).app (K.obj n) =
      (η.app (J.obj (m ⊙ᵣ c))).app (K.obj n) ≫ (G.functor.map (r.iso m c).hom).app (K.obj n) :=
    congrArg (fun t => t.app (K.obj n)) (η.naturality (r.iso m c).hom)
  rw [BalancedFunctor.restrictData_balancing_hom, BalancedFunctor.restrictData_balancing_hom,
    ← cancel_epi ((F.functor.mapIso (r.iso m c)).app (K.obj n)).hom,
    ← cancel_mono ((G.functor.obj (J.obj m)).mapIso (l.iso c n).symm).hom]
  dsimp only [BalancedFunctor.restrictData_functor_obj_obj]
  simp only [Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom, Category.assoc, h₁, reassoc_of% h₂]

variable (L) in
/-- Restriction of cocontinuous balanced functors along functors that commute with the actions. -/
def restrictBalancedAlong (hJ : IsRightExactLinear k J) (hK : IsRightExactLinear k K)
    (r : RightLinearOver I J) (l : LeftLinearOver I K) :
    (cocontinuousBalanced k C M N L).FullSubcategory ⥤ BalancedFunctor k C₀ M₀ N₀ L where
  obj F :=
    { F.obj.restrictData r l with
      isRightExactBilinear := F.property.isRightExactBilinear.precomp hJ hK }
  map {F G} η :=
    { natTrans := Functor.whiskerLeft J (Functor.whiskerRight η.hom.natTrans
        ((Functor.whiskeringLeft N₀ N L).obj K))
      comm := fun m c n => (restrictData_comm r l η.hom.natTrans m c n).2
        (η.hom.comm (J.obj m) (I.obj c) (K.obj n)) }

/-- Restriction along ind-completions is faithful on cocontinuous balanced functors. -/
theorem faithful_restrictBalancedAlong [EssentiallySmall.{u} M₀] [EssentiallySmall.{u} N₀]
    (hJ : IsIndCompletion J) (hK : IsIndCompletion K) (hJ' : IsRightExactLinear k J)
    (hK' : IsRightExactLinear k K) (r : RightLinearOver I J) (l : LeftLinearOver I K) :
    (restrictBalancedAlong (C := C) L hJ' hK' r l).Faithful where
  map_injective {F G} γ γ' h := ObjectProperty.hom_ext _ (BalancedFunctor.Hom.ext (by
    have := fun m => (F.property.1 m).2.2
    have := fun n => (F.property.2 n).2.2
    exact (whiskerLeft₂_bijective hJ hK F.obj.functor G.obj.functor).1
      (congrArg (fun t => t.natTrans) h)))

/-- Restriction along ind-completions is full on cocontinuous balanced functors. -/
theorem full_restrictBalancedAlong [EssentiallySmall.{u} C₀] [EssentiallySmall.{u} M₀]
    [EssentiallySmall.{u} N₀]
    [∀ c : C, PreservesColimitsOfSize.{u, u} (MonoidalRightAction.actionRight M c)]
    [∀ m : M, PreservesColimitsOfSize.{u, u} (MonoidalRightAction.actionLeft C m)]
    (hI : IsIndCompletion I) (hJ : IsIndCompletion J) (hK : IsIndCompletion K)
    (hJ' : IsRightExactLinear k J) (hK' : IsRightExactLinear k K) (r : RightLinearOver I J)
    (l : LeftLinearOver I K) : (restrictBalancedAlong (C := C) L hJ' hK' r l).Full where
  map_surjective {F G} τ := by
    have h₁ := fun m => (F.property.1 m).2.2
    have h₂ := fun n => (F.property.2 n).2.2
    obtain ⟨δ, hδ⟩ := (whiskerLeft₂_bijective hJ hK F.obj.functor G.obj.functor).2 τ.natTrans
    have hδ' (m : M₀) (n : N₀) : (δ.app (J.obj m)).app (K.obj n) = (τ.natTrans.app m).app n :=
      congrArg (fun t => (t.app m).app n) hδ
    have key : F.obj.balancingNatTrans ≫
          (bifunctorComp₂₃Functor.map δ).app (MonoidalLeftAction.curriedAction C N) =
        (bifunctorComp₁₂Functor.obj (MonoidalRightAction.curriedAction C M).flip).map δ ≫
          G.obj.balancingNatTrans :=
      natTrans₃_ext hJ hI hK
        (fun c n => inferInstanceAs (PreservesColimitsOfSize.{u, u}
          (MonoidalRightAction.actionRight M c ⋙ F.obj.functor.flip.obj n)))
        (fun m n => inferInstanceAs (PreservesColimitsOfSize.{u, u}
          (MonoidalRightAction.actionLeft C m ⋙ F.obj.functor.flip.obj n)))
        (fun m c => h₁ (m ⊙ᵣ c)) fun m c n => (restrictData_comm r l δ m c n).1
          ((congrArg (_ ≫ ·) (hδ' m (c ⊙ₗ n))).trans
            ((τ.comm m c n).trans (congrArg (· ≫ _) (hδ' (m ⊙ᵣ c) n).symm)))
    exact ⟨ObjectProperty.homMk ⟨δ, fun m c n =>
      congrArg (fun t => ((t.app m).app c).app n) key⟩, BalancedFunctor.Hom.ext hδ⟩

end Restriction

variable {Q₀ : Type (u + 1)} [Category.{u} Q₀] [Preadditive Q₀] [Linear k Q₀]
variable {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q] {H : Q₀ ⥤ Q}

variable (L : Type (u + 1)) [Category.{u} L] [Preadditive L] [Linear k L] in
/-- Composition with a balanced functor becomes composition with the functor that it extends. -/
def postcompRestrictBalancedAlongIso (hJ : IsRightExactLinear k J) (hK : IsRightExactLinear k K)
    (hH : IsRightExactLinear k H) (r : RightLinearOver I J) (l : LeftLinearOver I K)
    {B : BalancedFunctor k C M N Q} (hB : IsCocontinuousBilinear k B.functor)
    {B₀ : BalancedFunctor k C₀ M₀ N₀ Q₀}
    (e : (restrictBalancedAlong Q hJ hK r l).obj ⟨B, hB⟩ ≅ B₀.postcomp H hH) :
    postcompBalanced k L B hB ⋙ restrictBalancedAlong L hJ hK r l ≅
      restrictCocontinuous L hH ⋙ B₀.postcompFunctor L :=
  NatIso.ofComponents
    (fun G => BalancedFunctor.isoMk (Functor.isoWhiskerRight (BalancedFunctor.functorIso e)
        ((Functor.whiskeringRight N₀ Q L).obj G.obj)) fun m c n => by
      have h := congrArg G.obj.map (e.hom.comm m c n)
      rw [G.obj.map_comp, G.obj.map_comp] at h
      exact (congrArg (· ≫ _) ((congrArg (_ ≫ ·) (G.obj.map_comp _ _).symm).trans
        (G.obj.map_comp _ _).symm)).trans h)
    fun {G G'} γ => by
      apply BalancedFunctor.Hom.ext
      ext m n
      exact (γ.hom.naturality ((e.hom.natTrans.app m).app n)).symm

/-- **Relative products and ind-completion.** Let the monoidal category `C₀` act on `M₀` from the
right and on `N₀` from the left, and let the ind-completions `I`, `J`, `K` commute with actions of
`C` on `M` and on `N`, the first of which is cocontinuous in each variable. A cocontinuous balanced
functor `B : M × N → Q` that extends a relative product `B₀ : M₀ × N₀ → Q₀` of finitely cocomplete
categories, along an ind-completion `H : Q₀ ⥤ Q`, is a relative product of presentable
categories. -/
theorem isRelativeDeligneKellyProduct_of_isIndCompletion [EssentiallySmall.{u} C₀]
    [EssentiallySmall.{u} M₀] [EssentiallySmall.{u} N₀] [HasFiniteColimits Q₀]
    [IsLocallyPresentable.{u} Q] (hI : IsIndCompletion I) (hJ : IsIndCompletion J)
    (hK : IsIndCompletion K) (hH : IsIndCompletion H) (hJ' : IsRightExactLinear k J)
    (hK' : IsRightExactLinear k K) (hH' : IsRightExactLinear k H) (r : RightLinearOver I J)
    (l : LeftLinearOver I K)
    [∀ c : C, PreservesColimitsOfSize.{u, u} (MonoidalRightAction.actionRight M c)]
    [∀ m : M, PreservesColimitsOfSize.{u, u} (MonoidalRightAction.actionLeft C m)]
    {B₀ : BalancedFunctor k C₀ M₀ N₀ Q₀} {B : BalancedFunctor k C M N Q}
    (hB : IsCocontinuousBilinear k B.functor)
    (e : ∀ m n, (B.functor.obj (J.obj m)).obj (K.obj n) ≅ H.obj ((B₀.functor.obj m).obj n))
    (e_naturality : ∀ {m m' : M₀} {n n' : N₀} (f : m ⟶ m') (g : n ⟶ n'),
      (B.functor.map (J.map f)).app (K.obj n) ≫ (B.functor.obj (J.obj m')).map (K.map g) ≫
          (e m' n').hom =
        (e m n).hom ≫ H.map ((B₀.functor.map f).app n ≫ (B₀.functor.obj m').map g))
    (e_balancing : ∀ m c n,
      (B.functor.map (r.iso m c).hom).app (K.obj n) ≫
          (B.balancing (J.obj m) (I.obj c) (K.obj n)).hom ≫
            (B.functor.obj (J.obj m)).map (l.iso c n).inv ≫ (e m (c ⊙ₗ n)).hom =
        (e (m ⊙ᵣ c) n).hom ≫ H.map (B₀.balancing m c n).hom)
    (h : TensorCat.IsRelativeDeligneKellyProduct k B₀) :
    PrTensor.IsRelativeDeligneKellyProduct k B where
  isLocallyPresentable := inferInstance
  isCocontinuousBilinear := hB
  isEquivalence L _ _ _ _ := by
    have h₁ (m : M₀) {n n' : N₀} (g : n ⟶ n') : (B.functor.obj (J.obj m)).map (K.map g) ≫
        (e m n').hom = (e m n).hom ≫ H.map ((B₀.functor.obj m).map g) := by
      simpa using e_naturality (𝟙 m) g
    have h₂ {m m' : M₀} (f : m ⟶ m') (n : N₀) : (B.functor.map (J.map f)).app (K.obj n) ≫
        (e m' n).hom = (e m n).hom ≫ H.map ((B₀.functor.map f).app n) := by
      simpa using e_naturality f (𝟙 n)
    let φ : (restrictBalancedAlong Q hJ' hK' r l).obj ⟨B, hB⟩ ≅ B₀.postcomp H hH' :=
      BalancedFunctor.isoMk (NatIso.ofComponents (fun m => NatIso.ofComponents (e m) (h₁ m))
          fun f => NatTrans.ext (funext (h₂ f))) fun m c n =>
          (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
            (e_balancing m c n))
    have := hasFiniteColimits_of_hasColimitsOfSize L
    have := h.isEquivalence L
    have := isEquivalence_restrictCocontinuous (L := L) hH hH'
    have := Functor.isEquivalence_of_iso
      (postcompRestrictBalancedAlongIso L hJ' hK' hH' r l hB φ).symm
    have := faithful_restrictBalancedAlong (L := L) hJ hK hJ' hK' r l
    have := full_restrictBalancedAlong (L := L) hI hJ hK hJ' hK' r l
    exact
      { faithful := Functor.Faithful.of_comp _ (restrictBalancedAlong L hJ' hK' r l)
        full := Functor.Full.of_comp_faithful _ (restrictBalancedAlong L hJ' hK' r l)
        essSurj := Functor.essSurj_of_comp_fully_faithful _
          (restrictBalancedAlong L hJ' hK' r l) }

end PrTensorLemmas
