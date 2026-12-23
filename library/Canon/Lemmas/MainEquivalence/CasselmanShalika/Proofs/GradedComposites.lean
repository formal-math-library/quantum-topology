import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.GradedPullbacks
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.TranslatedKernels
import Canon.Lemmas.MainEquivalence.CasselmanShalika.UniversalProducts

/-!
# Composites of maps with a degree

If a product of degrees is universal, then maps between crystals on the affine Grassmannian with
these degrees have composites, and composition is associative.  Maps divide by a universal one.

## Main results

* `SatakeTheory.isUniversalArrowTo_pullProduct`: pullbacks of universal products.
* `SatakeTheory.MainEquivalence.existsUnique_isComposite`: composites.
* `SatakeTheory.MainEquivalence.existsUnique_isComposite_of_isUniversalArrowTo`: division.
* `SatakeTheory.MainEquivalence.IsComposite.assoc`: associativity.
-/

noncomputable section

universe v₁ u₁ u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Opposite DerivedGeometry LanglandsSpectral
  HopfAlgebra SatakeTheory.OneLabel
open DerivedGeometry.ClassicalPrestack (deRhamMap pointsMap)
open DerivedGeometry.Prestack (qcohHo sheafPullback)

namespace SatakeTheory

section Strict

open InfinityCat InfinityCat.Operators SymmetricMonoidalInfinityCategory

variable {ℬ : Type u₁} [Category.{v₁} ℬ] {T : ℬ → SymmetricMonoidalInfinityCategory.{u}}
  {F : ∀ {X Y : ℬ}, (X ⟶ Y) → ((T Y).total ⟶ (T X).total)}
  {hF : ∀ {X Y : ℬ} (f : X ⟶ Y), IsSymmetricMonoidalFunctor (T Y) (T X) (F f)}
  (hF' : ∀ {X Y Z : ℬ} (f : X ⟶ Y) (g : Y ⟶ Z), F (f ≫ g) = F g ≫ F f)

/-- The pullback of a product is universal when that of the arrow is, for any two factors. -/
theorem PullbackComp.isUniversalArrowTo_pullProduct {X Y Y' Z Y₁ Y₂ : ℬ} {a : X ⟶ Y} {f₁ : Y ⟶ Y₁}
    {f₂ : Y ⟶ Y₂} {f : Y ⟶ Z} {b : X ⟶ Y'} {q : Y' ⟶ Z} {g₁ : X ⟶ Y₁} {g₂ : X ⟶ Y₂} {g : X ⟶ Z}
    (w₁ : a ≫ f₁ = g₁) (w₂ : a ≫ f₂ = g₂) (w : a ≫ f = g) (w' : b ≫ q = g)
    {A : Colours (isOperatorCategory_homotopyIndex (T Y₁))}
    {B : Colours (isOperatorCategory_homotopyIndex (T Y₂))}
    {C : Colours (isOperatorCategory_homotopyIndex (T Z))}
    {x : (colourMap (hF f₁)).obj A ⊗ (colourMap (hF f₂)).obj B ⟶ (colourMap (hF f)).obj C}
    {e : (colourMap (hF a)).obj ((colourMap (hF f)).obj C) ⟶
      (colourMap (hF b)).obj ((colourMap (hF q)).obj C)} (he : ∃ p, e = eqToHom p)
    (h : (colourMap (hF b)).IsUniversalArrowTo ((colourMap (hF a)).map x ≫ e)) :
    (colourMap (hF b)).IsUniversalArrowTo
      ((PullbackComp.ofStrict T F hF hF').pullMul w₁ w₂ w x ≫
        ((PullbackComp.ofStrict T F hF hF').iso w' C).inv) := by
  let κ := PullbackComp.ofStrict T F hF hF'
  obtain ⟨r, rfl⟩ := he
  obtain ⟨p, hp⟩ := exists_colourMapComp_app (hF f) (hF a) (hF g)
    ((hF' a f).symm.trans (congrArg F w)) C
  obtain ⟨p', hp'⟩ := exists_colourMapComp_app (hF q) (hF b) (hF g)
    ((hF' b q).symm.trans (congrArg F w')) C
  have hm : κ.pullMul w₁ w₂ w x ≫ (κ.iso w' C).inv = (((κ.iso w₁ A).inv ⊗ₘ (κ.iso w₂ B).inv) ≫
      μ (colourMap (hF a)) _ _) ≫ (colourMap (hF a)).map x ≫ eqToHom r := by
    rw [Iso.comp_inv_eq]
    refine Eq.trans ?_ (congrArg (_ ≫ ·) hp').symm
    simp only [pullMul, Category.assoc, eqToHom_trans]
    exact congrArg (fun m => _ ≫ _ ≫ _ ≫ m) hp
  exact (congrArg (colourMap (hF b)).IsUniversalArrowTo hm).mpr
    ((Functor.IsUniversalArrowTo.precomp_iff _ _).2 h)

end Strict

/-- **Universal products of sheaves** stay universal where universal arrows do. -/
theorem isUniversalArrowTo_pullProduct {k : Type u} [Field k] [CharZero k]
    {X Y Y' Z Y₁ Y₂ : Prestack k} {a : X ⟶ Y} {f₁ : Y ⟶ Y₁} {f₂ : Y ⟶ Y₂} {f : Y ⟶ Z}
    {b : X ⟶ Y'} {q : Y' ⟶ Z} {g₁ : X ⟶ Y₁} {g₂ : X ⟶ Y₂} {g : X ⟶ Z} (w₁ : a ≫ f₁ = g₁)
    (w₂ : a ≫ f₂ = g₂) (w : a ≫ f = g) (w' : b ≫ q = g)
    (h : ∀ {M : qcohHo.obj (op Y)} {N : qcohHo.obj (op Z)} (η : M ⟶ (sheafPullback f).obj N),
      (sheafPullback f).IsUniversalArrowTo η → Prestack.IsKeptUniversal (w.trans w'.symm) η)
    {A : sheafColours Y₁} {B : sheafColours Y₂} {C : sheafColours Z}
    {x : (colourPullback f₁).obj A ⊗ (colourPullback f₂).obj B ⟶ (colourPullback f).obj C}
    (hx : (colourPullback f).IsUniversalArrowTo x) :
    (colourPullback b).IsUniversalArrowTo ((PullbackComp.sheaves k).pullMul w₁ w₂ w x ≫
      ((PullbackComp.sheaves k).iso w' C).inv) := by
  obtain ⟨e, -, he⟩ := exists_colourPullback_square (w.trans w'.symm)
  exact PullbackComp.isUniversalArrowTo_pullProduct Prestack.pullback_comp w₁ w₂ w w' ⟨_, he C⟩
    (isUniversalArrowTo_colourPullback_push (w.trans w'.symm) h hx he)

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {n p : ℕ} (e : Option (Fin p) ≃ Fin n)
  {φ : Fin p → Fin n} (hφ : e ∘ some = φ)

include hH hφ in
/-- Universal arrows that forget a point stay universal in products. -/
theorem isUniversalArrowTo_whiskerRight_framedRestrict (i : Fin p)
    {S : sheafColours (framedChains k H n).deRham} {M : sheafColours (framedChains k H p).deRham}
    {u : S ⟶ (colourPullback (deRhamMap (framedRestrict k H φ))).obj M}
    (hu : (colourPullback (deRhamMap (framedRestrict k H φ))).IsUniversalArrowTo u)
    (B : sheafColours (framedChains k H p).deRham) :
    (colourPullback (deRhamMap (framedRestrict k H φ))).IsUniversalArrowTo
      (u ▷ (colourPullback _).obj B ≫ μ (colourPullback _) M B) := by
  have := quasicategory_dgAlgebra k
  have := hH.1
  have : Algebra.FiniteType k H := inferInstance
  exact isUniversalArrowTo_whiskerRight_colourPullback (isCoCartesianFamily_moduleFamilyProj k)
    (isUniversallyLeftAdjointable_framedRestrict hH e hφ i) hu B

variable {N N' N₁ N₂ N₃ N₁₂ N₂₃ : sheafColours (loopPrestack k H (Fin 2)).deRham}
  {A K K' K'' : sheafColours (framedChains k H 1).deRham}

include hH hφ in
/-- **A universal product of degrees** stays universal at three of several points. -/
theorem DegreeProduct.isUniversalArrowTo_pull {m : DegreeProduct N₁ N₂ N}
    (hm : (colourPullback (deRhamMap (bundlePair k H (0 : Fin 3) 2))).IsUniversalArrowTo m)
    {a b : Fin p} {q : (framedChains k H p).deRham ⟶ _} (hq : pairLoop k H a b = q)
    (w : deRhamMap (framedRestrict k H φ) ≫ q = pairLoop k H (φ a) (φ b)) :
    (colourPullback (deRhamMap (framedRestrict k H φ))).IsUniversalArrowTo
      (m.pull (φ a) (e none) (φ b) ≫ ((PullbackComp.sheaves k).iso w N).inv) := by
  subst hq
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have := hH.1
  have : Algebra.FiniteType k H := inferInstance
  have sq : IsPullback
      (pointsMap ((framedRestrict k H ![φ a, e none, φ b]).comp (pointsToLoops k H 3)))
      (pointsMap (framedRestrict k H φ)) (pointsMap (bundlePair k H 0 2))
      (pointsMap ((framedRestrict k H ![a, b]).comp (lastPair k H))) := by
    rw [lastPair_eq_pointsToLoops]
    exact (isPullback_pointsToLoops φ).paste_horiz (isPullback_restrict k H e hφ threePlaces
      threePlaces_comp_some (g := ![a, b]) (d := ![φ a, e none, φ b]) (funext fun i => by
        subst hφ
        rcases i with _ | i <;> [rfl; fin_cases i <;> rfl]))
  have w' : deRhamMap ((framedRestrict k H ![φ a, e none, φ b]).comp (pointsToLoops k H 3)) ≫
      deRhamMap (bundlePair k H 0 2) = deRhamMap (framedRestrict k H φ) ≫
        deRhamMap ((framedRestrict k H ![a, b]).comp (lastPair k H)) := by
    rw [deRhamMap_comp', deRhamMap_comp']
    exact (pairLoop_eq _ _ _).trans w.symm
  have h := ClassicalPrestack.isPullback_points_deRhamMap sq w'
  rw [deRhamMap_comp', deRhamMap_comp'] at h
  exact isUniversalArrowTo_pullProduct _ _ _ w (fun η hη =>
    ((isUniversallyLeftAdjointable_restrict hH threePlaces
      (congrArg LoopChain.restrict threePlaces_comp_some) 0).isLeftAdjointableAt_field
        (𝟙 _)).isKeptUniversal_of_isPullback (ClassicalPrestack.leftFibrations_points_deRhamMap _
          (leftFibrations_restrict k H threePlaces threePlaces_comp_some)) h _ hη) hm

include hH

/-- **Composites exist** if the product of the degrees is universal. -/
theorem existsUnique_isComposite {m : DegreeProduct N₁ N₂ N}
    (hm : (colourPullback (deRhamMap (bundlePair k H (0 : Fin 3) 2))).IsUniversalArrowTo m)
    (x : GradedMap N₂ A K) (y : GradedMap N₁ K K') : ∃! z, IsComposite m x y z :=
  ((PullbackComp.sheaves k).bijective_whiskerRight_comp_pullMul _ _ _
    (isUniversalArrowTo_whiskerRight_framedRestrict hH threePlaces threePlaces_comp_some 0)
      (DegreeProduct.isUniversalArrowTo_pull hH threePlaces threePlaces_comp_some hm
        pairLoop_zero_one rfl)).existsUnique _

/-- **Maps with a degree divide by a universal one.** -/
theorem existsUnique_isComposite_of_isUniversalArrowTo {u : GradedMap N₂ A K}
    (hu : (colourPullback (deRhamMap (framedRestrict k H ![(0 : Fin 2)]))).IsUniversalArrowTo u)
    (m : DegreeProduct N₁ N₂ N) (z : GradedMap N A K') :
    ∃! y : GradedMap N₁ K K', IsComposite m u y z := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have := hH.1
  have : Algebra.FiniteType k H := inferInstance
  have w₁ := deRhamMap_framedRestrict_fst (k := k) (H := H) (1 : Fin 3) 2
  have w₂ := deRhamMap_framedRestrict_snd (k := k) (H := H) (0 : Fin 3) 1
  have h : (colourPullback (deRhamMap (framedRestrict k H ![(0 : Fin 3), 1]))).IsUniversalArrowTo
      (u.pull 1 2 ≫ ((PullbackComp.sheaves k).iso w₂ K).inv) :=
    isUniversalArrowTo_pullProduct _ _ _ w₂ (fun η hη =>
      ((isUniversallyLeftAdjointable_framedRestrict hH _ (finSuccEquiv'_symm_comp_some 1)
        0).isLeftAdjointableAt_field (𝟙 _)).isKeptUniversal_of_isPullback
          (ClassicalPrestack.leftFibrations_points_deRhamMap _
            (leftFibrations_framedRestrict _ (finSuccEquiv'_symm_comp_some 1)))
          (ClassicalPrestack.isPullback_points_deRhamMap isPullback_framedRestrict
            (w₁.trans w₂.symm)) _ hη) hu
  have e : (finSuccEquiv' (2 : Fin 3)).symm ∘ some = ![0, 1] :=
    funext fun i => by fin_cases i <;> rfl
  obtain ⟨y, hy, hu⟩ := ((PullbackComp.sheaves k).bijective_whiskerLeft_comp_pullMul (A := N₁)
    (C := K') rfl w₂ (deRhamMap_framedRestrict_fst (k := k) (H := H) (0 : Fin 3) 1)
    (isUniversalArrowTo_whiskerLeft (isUniversallyLeftAdjointable_framedRestrict hH _ e 0))
      h).existsUnique ((α_ _ _ _).inv ≫ m.pull (0 : Fin 3) 1 2 ▷ _ ≫ z.pull 0 2)
  exact ⟨y, (Iso.inv_comp_eq _).1 hy.symm, fun y' h => hu y' ((Iso.inv_comp_eq _).2 h).symm⟩

/-- **Composition is associative** if the products of the degrees are. -/
theorem IsComposite.assoc {m₁ : DegreeProduct N₁ N₂ N₁₂} {m₂ : DegreeProduct N₁₂ N₃ N}
    {m₃ : DegreeProduct N₂ N₃ N₂₃} {m₄ : DegreeProduct N₁ N₂₃ N'} {θ : N ⟶ N'}
    (h₁ : (colourPullback (deRhamMap (bundlePair k H (0 : Fin 3) 2))).IsUniversalArrowTo m₁)
    (h₂ : (colourPullback (deRhamMap (bundlePair k H (0 : Fin 3) 2))).IsUniversalArrowTo m₂)
    (h : m₁.pull (0 : Fin 4) 1 2 ▷ _ ≫ m₂.pull (0 : Fin 4) 2 3 ≫ (colourPullback _).map θ =
      (α_ _ _ _).hom ≫ _ ◁ m₃.pull (1 : Fin 4) 2 3 ≫ m₄.pull (0 : Fin 4) 1 3)
    {x : GradedMap N₃ A K} {y : GradedMap N₂ K K'} {w : GradedMap N₁ K' K''}
    {yw : GradedMap N₁₂ K K''} {xy : GradedMap N₂₃ A K'} {s : GradedMap N A K''}
    {t : GradedMap N' A K''} (hyw : IsComposite m₁ y w yw) (hs : IsComposite m₂ x yw s)
    (hxy : IsComposite m₃ x y xy) (ht : IsComposite m₄ xy w t) : t.comap θ = s := by
  let κ := PullbackComp.sheaves k
  have e : (finSuccEquiv' (1 : Fin 4)).symm ∘ some = ![0, 2, 3] :=
    funext fun i => by fin_cases i <;> rfl
  have v := deRhamMap_framedRestrict_comp_pairLoop (k := k) (H := H) ![(0 : Fin 4), 2, 3]
  have v' := deRhamMap_framedRestrict_comp_point (k := k) (H := H) ![(0 : Fin 4), 2, 3]
  have hu := κ.bijective_whiskerRight_comp_pullTriple (v 0 1) (v 1 2) (v' 2) (v' 0)
    (isUniversalArrowTo_whiskerRight_framedRestrict hH _ e 0)
    (DegreeProduct.isUniversalArrowTo_pull hH (finSuccEquiv' (1 : Fin 4)).symm e h₁ rfl (v 0 1))
      (B := N₃) (D := A) (C := K'')
  refine (existsUnique_isComposite hH h₂ x yw).unique (hu.1 ?_) hs
  refine (congrArg (_ ≫ ·) ((κ.pullTriple_left _ _ _ (v 0 2) _ _ _).trans
    (congrArg₂ (fun a b => a ▷ _ ≫ b) (m₂.pullMul_pull ![(0 : Fin 4), 2, 3] 0 1 2)
      ((t.comap θ).pullMul_pull ![(0 : Fin 4), 2, 3] 0 2)))).trans (Eq.trans ?_ (congrArg (_ ≫ ·)
    ((κ.pullTriple_right _ _ _ (v' 1) _ _ _).trans
      (congrArg₂ (fun a b => (α_ _ _ _).hom ≫ _ ◁ a ≫ b) (x.pullMul_pull ![(0 : Fin 4), 2, 3] 1 2)
        (yw.pullMul_pull ![(0 : Fin 4), 2, 3] 0 1)))).symm)
  rw [GradedMap.pull_comap]
  exact comp_eq_of_assoc h (hyw.pull ![0, 1, 2]) (hxy.pull ![1, 2, 3]) (ht.pull ![0, 1, 3])

end MainEquivalence

end SatakeTheory

end
