import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.AssociatedOfComparisons
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.PairingClauses
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ComparisonUnique
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Convolution.GraphUniversal

/-!
# The associativity constraint of convolution is determined by the classes

A convolution pairing consists of universal classes `μ^* L (A ⊗ B) → L A ⊠ L B` for which the
associativity constraint carries those of `(A ⊗ B) ⊗ C` to those of `A ⊗ (B ⊗ C)` on the product of
three loop torsors.  For a connected reductive group it is the only map that does.

Two maps `f` and `g` that do so have the same composites with the classes of `A ⊗ (B ⊗ C)` on the
threefold product.  Composition with `L A ⊠ ψ`, for the universal classes `ψ` of `B ⊗ C`, is
injective on classes graded by codimension, by the bounds for the direct images of the windows.  So
the classes of `A ⊗ (B ⊗ C)` followed along `f` and `g` agree, and these are universal.

## Main results

* `SatakeTheory.injOn_gradedComp_externalProduct`: composition with the product of an object and a
  universal family is injective.
* `SatakeTheory.exists_gradedComp_eq_of_isAssociatedPairings`: the composites along two maps.
* `SatakeTheory.isAssociatedPairings_iff_eq_associator`: the associativity constraint is the only map
  along which the classes are associated.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DerivedGeometry DerivedCategory
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement LanglandsSatake
  SatakePackage.LanglandsSatake

namespace SatakeTheory

section Moved

variable {C D : Type*} [Category* C] [Abelian C] [HasExt.{u} C] [Category* D] [Abelian D]
  [HasExt.{u} D] (T : C ⥤ D) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  {A A' B : C} {Z Z' K L : D}

/-- A map in front of a moved family moves into it along a natural comparison. -/
theorem gradedPre_moved {f : Z ⟶ Z'} {γ : Z' ⟶ T.obj A'} {γ₀ : Z ⟶ T.obj A} {β : A ⟶ A'}
    (h : f ≫ γ = γ₀ ≫ T.map β) (w : ∀ n, Abelian.Ext A' B n) (a : T.obj B ⟶ K) :
    gradedPre (f ≫ γ) (gradedPost (gradedMap T w) a) =
      gradedPre γ₀ (gradedPost (gradedMap T (gradedPre β w)) a) := by
  rw [h, gradedMap_gradedPre, gradedPre_gradedPost, gradedPre_gradedPre]

/-- A map in front of a product with a moved family moves into it along a natural comparison. -/
theorem gradedPre_gradedComp_moved {f : Z ⟶ Z'} {γ : Z' ⟶ T.obj A'} {γ₀ : Z ⟶ T.obj A} {β : A ⟶ A'}
    (h : f ≫ γ = γ₀ ≫ T.map β) (w : ∀ n, Abelian.Ext A' B n) (a : T.obj B ⟶ K)
    (t : ∀ n, Abelian.Ext K L n) :
    gradedPre f (gradedComp (gradedPre γ (gradedPost (gradedMap T w) a)) t) =
      gradedComp (gradedPre γ₀ (gradedPost (gradedMap T (gradedPre β w)) a)) t := by
  rw [← gradedPre_moved T h, ← gradedPre_gradedComp, gradedPre_gradedPre]

/-- Moving a family along an equivalence, between isomorphisms, is injective. -/
theorem injective_moved [EnoughInjectives C] [T.IsEquivalence] (γ : Z ⟶ T.obj A) [IsIso γ]
    (a : T.obj B ⟶ K) [IsIso a] : Function.Injective fun w : ∀ n, Abelian.Ext A B n =>
      gradedPre γ (gradedPost (gradedMap T w) a) := fun w w' h => by
  have h₁ := congrArg (fun z => gradedPost (gradedPre (inv γ) z) (inv a)) h
  simp only [gradedPre_gradedPre, IsIso.inv_hom_id, gradedPre_id, gradedPost_gradedPost,
    IsIso.hom_inv_id, gradedPost_id] at h₁
  exact funext fun n =>
    (Functor.mapExt_bijective_of_preservesInjectiveObjects T A B n).1 (congrFun h₁ n)

end Moved

attribute [local instance] SheafOfModules.hasExt smooth_prod
  preservesFiniteLimits_transferPullback preservesFiniteColimits_transferPullback

section Comparisons

variable {k : Type u} [Field k] {X Y Z : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom]

/-- A smooth map is one of smooth spaces. -/
private theorem exists_smoothSpace_hom (g : X ⟶ Y) [Smooth g.left] :
    ∃ P U : SmoothSpace k, P.toOver = X ∧ U.toOver = Y ∧ ∃ μ : P ⟶ U, HEq μ.map g :=
  ⟨⟨X, inferInstance⟩, ⟨Y, inferInstance⟩, rfl, rfl, ⟨g, inferInstance⟩, HEq.rfl⟩

variable [CharZero k]

/-- The comparisons `(1 × g)^* (C ⊠ N) ⟶ C ⊠ g^* N` form a natural map, over smooth spaces. -/
private theorem exists_comparison_right_of_eq {P U Q : SmoothSpace k} (hP : P.toOver = X)
    (hU : U.toOver = Y) (hQ : Q.toOver = Z) (μ : P ⟶ U) (g : X ⟶ Y) (hg : HEq μ.map g)
    (C : SheafOfModules.{u} (differentialOperatorSheaf Z)) :
    ∃ Θ : (externalProduct Z Y).obj C ⋙ modulePullback (prod.map (𝟙 Z) g) ⟶
      modulePullback g ⋙ (externalProduct Z X).obj C,
      ∀ N, IsPairingPullback (a := 𝟙 Z) (b := g) (prod.map (𝟙 Z) g) (externalPairing Z Y C N)
        (externalPairing Z X C (transferPullback g N)) (fun _ => AddMonoidHom.id _)
        (fun _ => transferUnitOn g N le_rfl) (Θ.app N) := by
  subst hP hU hQ
  cases hg
  have e := smoothExternalSystem_tmap_map (𝟙 Q) μ
  rw [SmoothSpace.id_map] at e
  exact exists_comparison_of_eq_id_map μ.map e
    ((smoothExternalSystem k).thetaRight μ C) fun M => isPairingPullback_thetaRight μ C M

/-- The comparisons `(1 × g)^* (C ⊠ N) ⟶ C ⊠ g^* N` form a natural map. -/
theorem exists_comparison_right (g : X ⟶ Y) [Smooth g.left]
    (C : SheafOfModules.{u} (differentialOperatorSheaf Z)) :
    ∃ Θ : (externalProduct Z Y).obj C ⋙ modulePullback (prod.map (𝟙 Z) g) ⟶
      modulePullback g ⋙ (externalProduct Z X).obj C,
      ∀ N, IsPairingPullback (a := 𝟙 Z) (b := g) (prod.map (𝟙 Z) g) (externalPairing Z Y C N)
        (externalPairing Z X C (transferPullback g N)) (fun _ => AddMonoidHom.id _)
        (fun _ => transferUnitOn g N le_rfl) (Θ.app N) := by
  obtain ⟨P, U, hP, hU, μ, h⟩ := exists_smoothSpace_hom g
  obtain ⟨Q, hQ⟩ : ∃ Q : SmoothSpace k, Q.toOver = Z := ⟨⟨Z, inferInstance⟩, rfl⟩
  exact exists_comparison_right_of_eq hP hU hQ μ g h C

variable {f : X ⟶ Y} [Smooth f.left] {g : Y ⟶ Z} [Smooth g.left] {h : X ⟶ Z}

/-- The comparisons of composites take `1 ⊗ m` to `1 ⊗ (1 ⊗ m)`. -/
private theorem isPullbackComposition_compareIso (e : f ≫ g = h)
    (M : SheafOfModules.{u} (differentialOperatorSheaf Z)) :
    IsPullbackComposition e M
      ((SatakePackage.LanglandsSatake.transferPullbackCompareIso f g e).hom.app M) := by
  subst e
  exact SatakePackage.LanglandsSatake.isPullbackComposition_compMap (k := k)
    (Q := ⟨X, inferInstance⟩) (P := ⟨Y, inferInstance⟩) (W := ⟨Z, inferInstance⟩)
      ⟨f, inferInstance⟩ ⟨g, inferInstance⟩ rfl M

/-- The comparison of inverse images along a composite is natural. -/
theorem comp_isPullbackComposition {e : f ≫ g = h}
    {M M' : SheafOfModules.{u} (differentialOperatorSheaf Z)} (α : M ⟶ M')
    {γ : transferPullback h M ⟶ transferPullback f (transferPullback g M)}
    (hγ : IsPullbackComposition e M γ)
    {γ' : transferPullback h M' ⟶ transferPullback f (transferPullback g M')}
    (hγ' : IsPullbackComposition e M' γ') :
    (modulePullback h).map α ≫ γ' =
      γ ≫ (modulePullback f).map ((modulePullback g).map α) := by
  rw [IsPullbackComposition.eq hγ (isPullbackComposition_compareIso e M),
    IsPullbackComposition.eq hγ' (isPullbackComposition_compareIso e M')]
  exact (SatakePackage.LanglandsSatake.transferPullbackCompareIso f g e).hom.naturality α

/-- The map that takes `m ⊠ (n ⊠ l)` to `(m ⊠ n) ⊠ l` is the associator of external products. -/
private theorem eq_externalProductAssociator {L : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    {a : (modulePullback (prod.associator X Y Z).hom).obj
        (((externalProduct X (Y ⨯ Z)).obj L).obj (((externalProduct Y Z).obj M).obj N)) ⟶
      ((externalProduct (X ⨯ Y) Z).obj (((externalProduct X Y).obj L).obj M)).obj N}
    (ha : IsPairingAssociator (prod.associator X Y Z).hom (externalPairing X Y L M)
      (externalPairing (X ⨯ Y) Z (((externalProduct X Y).obj L).obj M) N) (externalPairing Y Z M N)
      (externalPairing X (Y ⨯ Z) L (((externalProduct Y Z).obj M).obj N)) a) :
    a = (externalProductAssociator X Y Z L M N).hom :=
  IsPairingAssociator.eq (by simp [prod.lift_fst]) (by simp [prod.lift_fst, prod.lift_snd_assoc])
    (by simp [prod.lift_snd, prod.lift_snd_assoc]) (isGeneratedBy_externalPairing X (Y ⨯ Z) L _)
    (isGeneratedBy_externalPairing Y Z M N) ha
    (isPairingAssociator_externalProductAssociator X Y Z L M N)

end Comparisons

section Classes

variable {k : Type u} [Field k] [CharZero k] {X Y Z D : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom] [Smooth D.hom] [IsAlgClosed k]
  [∀ T : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T))]

open SatakePackage.SatakeTheory in
/-- Following the product of an object with a universal family is injective on the families graded
by codimension. -/
theorem injOn_gradedComp_externalProduct
    (hX : smoothSeparated k X) (hY : smoothSeparated k Y) (hZ : smoothSeparated k Z)
    (g : X ⟶ Y) [Smooth g.left] [Smooth (prod.map (𝟙 Z) g).left] (f : Z ⨯ Y ⟶ D) [Smooth f.left]
    {C : SheafOfModules.{u} (differentialOperatorSheaf Z)} (hC : isQuasicoherentDModule Z C)
    {K : SheafOfModules.{u} (differentialOperatorSheaf X)} (hK : isQuasicoherentDModule X K)
    {V : SheafOfModules.{u} (differentialOperatorSheaf Y)} (δ δ' : ℕ)
    (hge : ((directImage g).obj ((singleFunctor _ 0).obj K)).IsGE (-(δ' : ℤ)))
    (hle : ∃ b : ℤ, ((directImage g).obj ((singleFunctor _ 0).obj K)).IsLE b)
    {ψ : ∀ n, Abelian.Ext ((modulePullback g).obj V) K n}
    (hψ : ψ ∈ codimensionClasses g δ' V K)
    (huniv : ∀ W, Set.BijOn (fun h : W ⟶ V => gradedPre ((modulePullback g).map h) ψ) Set.univ
      (codimensionClasses g δ' W K : Set _))
    (hq : ∀ q, ((directImage f).obj ((singleFunctor _ 0).obj ((homologyFunctor _ q).obj
      ((directImage (prod.map (𝟙 Z) g)).obj ((singleFunctor _ 0).obj
        (((externalProduct Z X).obj C).obj K)))))).IsGE (-(δ : ℤ)))
    {θ : (modulePullback (prod.map (𝟙 Z) g)).obj (((externalProduct Z Y).obj C).obj V) ⟶
      ((externalProduct Z X).obj C).obj ((modulePullback g).obj V)}
    (hθ : IsPairingPullback (prod.map (𝟙 Z) g) (externalPairing Z Y C V)
      (externalPairing Z X C (transferPullback g V))
      (fun O => restrictDSection C (le_of_eq rfl : (𝟙 Z : Z ⟶ Z).left ⁻¹ᵁ O ≤ O))
      (fun _ => transferUnitOn g V le_rfl) θ)
    (W : SheafOfModules.{u} (differentialOperatorSheaf D))
    {γ : (modulePullback (prod.map (𝟙 Z) g ≫ f)).obj W ⟶
      (modulePullback (prod.map (𝟙 Z) g)).obj ((modulePullback f).obj W)} [IsIso γ] :
    Set.InjOn (fun y : ∀ n, Abelian.Ext ((modulePullback f).obj W)
          (((externalProduct Z Y).obj C).obj V) n =>
        gradedComp (gradedPre γ (gradedPost
          (gradedMap (modulePullback (prod.map (𝟙 Z) g)) y) θ))
          (gradedMap ((externalProduct Z X).obj C) ψ))
      (codimensionClasses f δ W (((externalProduct Z Y).obj C).obj V) : Set _) := by
  have : ∀ T : Over (Spec (CommRingCat.of k)),
      (DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf T))).IsLeftAdjoint :=
    fun T => by
      have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf T)
      exact isLeftAdjoint_Qh_sheafOfModules _
  have := hX.2.1
  have := hX.2.2
  have := hY.2.1
  have := hZ.2.1
  have := compactSpace_of_smoothSeparated hX
  have := compactSpace_of_smoothSeparated (smoothSeparated_prod hZ hX)
  have := compactSpace_of_smoothSeparated (smoothSeparated_prod hZ hY)
  obtain ⟨b, hb⟩ := hle
  obtain ⟨Θ, hΘ⟩ := exists_comparison_right g C
  have hV : θ = Θ.app V :=
    IsPairingPullback.eq (by simp) (by simp) (isGeneratedBy_externalPairing Z Y C V) hθ
      fun W U V' m n h h' =>
      (hΘ V W U V' m n h h').trans (congrArg (fun z => restrictDSection
        (((externalProduct Z X).obj C).obj (transferPullback g V)) h'
          ((externalPairing Z X C (transferPullback g V)).app _ _ z (transferUnitOn g V le_rfl n)))
            (restrictDSection_self C _ m).symm)
  subst hV
  have hb := bijOn_gradedComp_codimensionClasses_of_square g (prod.map (𝟙 Z) g) f Θ δ δ' (bd := b)
    (K := K) (V := V) (fun r => ?_) (fun r h e => ?_) (fun r => ?_) hψ huniv hq W γ
  · intro y hy y' hy' h
    refine hb.injOn hy hy' ?_
    simp only [gradedPre_gradedComp, gradedPost_gradedComp] at h
    exact h
  · refine (externalProduct_obj_map_clopenProjection C K _
      (isClosed_relativeDimensionPart g r)).trans ?_
    exact congrArg (fun t : 𝟭 (SheafOfModules.{u} (differentialOperatorSheaf (Z ⨯ X))) ⟶ 𝟭 _ =>
      t.app _) (clopenProjection_congr (relativeDimensionPart_prod_map_id_left g r).symm _ _)
  · exact h ((relativeDimensionPart_prod_map_id_left g r).trans (by rw [e]; rfl))
  · exact isIso_app_congr (isIso_derivedMate_id_map g hC Θ hΘ
      (isQuasicoherentDModule_extendFromOpen_of_isClosed
        (isClosed_relativeDimensionPart g r.1) hK) _) rfl rfl HEq.rfl rfl

end Classes

section Associated

variable {k : Type u} [Field k] [CharZero k] {P Q R U V W : Over (Spec (CommRingCat.of k))}
  [Smooth P.hom] [Smooth Q.hom] [Smooth R.hom] [Smooth U.hom] [Smooth V.hom] [Smooth W.hom]
  {μPQ : P ⨯ Q ⟶ U} {μUR : U ⨯ R ⟶ W} {μQR : Q ⨯ R ⟶ V} {μPV : P ⨯ V ⟶ W}
  [Smooth μPV.left]
  {hμ : (prod.associator P Q R).hom ≫ prod.map (𝟙 P) μQR ≫ μPV = prod.map μPQ (𝟙 R) ≫ μUR}
  {MP : SheafOfModules.{u} (differentialOperatorSheaf P)}
  {MQ : SheafOfModules.{u} (differentialOperatorSheaf Q)}
  {MR : SheafOfModules.{u} (differentialOperatorSheaf R)}
  {MU : SheafOfModules.{u} (differentialOperatorSheaf U)}
  {MV : SheafOfModules.{u} (differentialOperatorSheaf V)}
  {MW MW' : SheafOfModules.{u} (differentialOperatorSheaf W)}
  {x : ∀ i, Abelian.Ext ((modulePullback μPQ).obj MU) (((externalProduct P Q).obj MP).obj MQ) i}
  {y : ∀ i, Abelian.Ext ((modulePullback μUR).obj MW) (((externalProduct U R).obj MU).obj MR) i}
  {x' : ∀ i, Abelian.Ext ((modulePullback μQR).obj MV) (((externalProduct Q R).obj MQ).obj MR) i}
  {y' : ∀ i, Abelian.Ext ((modulePullback μPV).obj MW')
    (((externalProduct P V).obj MP).obj MV) i} {α₁ α₂ : MW ⟶ MW'}

set_option maxHeartbeats 4000000 in
/-- Two maps along which the same classes are associated have equal composites with the classes of
the second bracketing. -/
theorem exists_gradedComp_eq_of_isAssociatedPairings [Smooth (prod.map μPQ (𝟙 R)).left]
    [Smooth (prod.map (𝟙 P) μQR).left]
    (h₁ : IsAssociatedPairings externalProduct (fun X Y => externalPairing X Y) μPQ μUR μQR μPV hμ
      x y x' y' α₁)
    (h₂ : IsAssociatedPairings externalProduct (fun X Y => externalPairing X Y) μPQ μUR μQR μPV hμ
      x y x' y' α₂) :
    ∃ (θ' : (modulePullback (prod.map (𝟙 P) μQR)).obj (((externalProduct P V).obj MP).obj MV) ⟶
        ((externalProduct P (Q ⨯ R)).obj MP).obj ((modulePullback μQR).obj MV))
      (γ' : (modulePullback (prod.map (𝟙 P) μQR ≫ μPV)).obj MW ⟶
        (modulePullback (prod.map (𝟙 P) μQR)).obj ((modulePullback μPV).obj MW)),
      IsPairingPullback (prod.map (𝟙 P) μQR) (externalPairing P V MP MV)
        (externalPairing P (Q ⨯ R) MP ((modulePullback μQR).obj MV))
        (fun O => restrictDSection MP (le_of_eq rfl : (𝟙 P : P ⟶ P).left ⁻¹ᵁ O ≤ O))
        (fun _ => transferUnitOn μQR MV le_rfl) θ' ∧ IsIso γ' ∧
      gradedComp (gradedPre γ' (gradedPost (gradedMap
          (modulePullback (prod.map (𝟙 P) μQR)) (gradedPre ((modulePullback μPV).map α₁) y')) θ'))
          (gradedMap ((externalProduct P (Q ⨯ R)).obj MP) x') =
        gradedComp (gradedPre γ' (gradedPost (gradedMap
          (modulePullback (prod.map (𝟙 P) μQR)) (gradedPre ((modulePullback μPV).map α₂) y')) θ'))
          (gradedMap ((externalProduct P (Q ⨯ R)).obj MP) x') := by
  have : Smooth (prod.associator P Q R).hom.left := inferInstance
  have : Smooth (prod.map (𝟙 P) μQR ≫ μPV).left :=
    inferInstanceAs (Smooth ((prod.map (𝟙 P) μQR).left ≫ μPV.left))
  obtain ⟨θ, θ', γ, γ₁, γT, a, hθ, hθ', hγ, hγ₁, hγT, ha, e₁⟩ :=
    exists_comparisons_of_isAssociatedPairings h₁
  obtain ⟨φ, φ', δ, δ₁, δT, b, hφ, hφ', hδ, hδ₁, hδT, hb, e₂⟩ :=
    exists_comparisons_of_isAssociatedPairings h₂
  obtain rfl := IsPairingPullback.eq (by simp) (by simp) (isGeneratedBy_externalPairing U R MU MR)
    hθ hφ
  obtain rfl := IsPairingPullback.eq (by simp) (by simp) (isGeneratedBy_externalPairing P V MP MV)
    hθ' hφ'
  obtain rfl := IsPullbackComposition.eq hγ hδ
  obtain rfl := IsPullbackComposition.eq hγ₁ hδ₁
  obtain rfl := IsPullbackComposition.eq hγT hδT
  obtain rfl := eq_externalProductAssociator ha
  obtain rfl := eq_externalProductAssociator hb
  have hγ' := isPullbackComposition_compareIso (rfl : prod.map (𝟙 P) μQR ≫ μPV = _) MW
  have hγT₀ := isPullbackComposition_compareIso hμ MW
  have e' := (gradedPre_moved (modulePullback (prod.associator P Q R).hom)
    (comp_isPullbackComposition α₁ hγT₀ hγT) _ _).symm.trans ((e₁.symm.trans e₂).trans
      (gradedPre_moved (modulePullback (prod.associator P Q R).hom)
        (comp_isPullbackComposition α₂ hγT₀ hγT) _ _))
  have := isEquivalence_modulePullback_of_isIso (prod.associator P Q R).hom
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf (P ⨯ (Q ⨯ R)))
  have e'' := injective_moved (modulePullback (prod.associator P Q R).hom) _ _ e'
  exact ⟨θ', _, hθ', inferInstance, (gradedPre_gradedComp_moved (modulePullback
    (prod.map (𝟙 P) μQR)) (comp_isPullbackComposition α₁ hγ' hγ₁) y' θ' _).symm.trans
      (e''.trans (gradedPre_gradedComp_moved (modulePullback (prod.map (𝟙 P) μQR))
        (comp_isPullbackComposition α₂ hγ' hγ₁) y' θ' _))⟩

variable [IsAlgClosed k] [∀ T : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T))]

/-- Two maps along which the same classes are associated carry the classes of the second bracketing
to the same classes, if those are graded by codimension and the inner ones universal. -/
theorem gradedPre_eq_of_isAssociatedPairings [Smooth μPQ.left] [Smooth μQR.left]
    (hP : smoothSeparated k P) (hQR : smoothSeparated k (Q ⨯ R)) (hV : smoothSeparated k V)
    (hMP : isQuasicoherentDModule P MP)
    (hMQR : isQuasicoherentDModule (Q ⨯ R) (((externalProduct Q R).obj MQ).obj MR)) (δ δ' : ℕ)
    (hge : ((directImage μQR).obj ((singleFunctor _ 0).obj
      (((externalProduct Q R).obj MQ).obj MR))).IsGE (-(δ' : ℤ)))
    (hle : ∃ b : ℤ, ((directImage μQR).obj ((singleFunctor _ 0).obj
      (((externalProduct Q R).obj MQ).obj MR))).IsLE b)
    (hx' : x' ∈ codimensionClasses μQR δ' MV (((externalProduct Q R).obj MQ).obj MR))
    (huniv : ∀ N, Set.BijOn (fun h : N ⟶ MV => gradedPre ((modulePullback μQR).map h) x') Set.univ
      (codimensionClasses μQR δ' N (((externalProduct Q R).obj MQ).obj MR) : Set _))
    (hq : ∀ q, ((directImage μPV).obj ((singleFunctor _ 0).obj ((homologyFunctor _ q).obj
      ((directImage (prod.map (𝟙 P) μQR)).obj ((singleFunctor _ 0).obj
        (((externalProduct P (Q ⨯ R)).obj MP).obj
          (((externalProduct Q R).obj MQ).obj MR))))))).IsGE (-(δ : ℤ)))
    (hy₁ : gradedPre ((modulePullback μPV).map α₁) y' ∈
      codimensionClasses μPV δ MW (((externalProduct P V).obj MP).obj MV))
    (hy₂ : gradedPre ((modulePullback μPV).map α₂) y' ∈
      codimensionClasses μPV δ MW (((externalProduct P V).obj MP).obj MV))
    (h₁ : IsAssociatedPairings externalProduct (fun X Y => externalPairing X Y) μPQ μUR μQR μPV hμ
      x y x' y' α₁)
    (h₂ : IsAssociatedPairings externalProduct (fun X Y => externalPairing X Y) μPQ μUR μQR μPV hμ
      x y x' y' α₂) :
    gradedPre ((modulePullback μPV).map α₁) y' = gradedPre ((modulePullback μPV).map α₂) y' := by
  have : Smooth (prod.map μPQ (𝟙 R)).left := MorphismProperty.of_isPullback (P := @Smooth)
    ((isPullback_prod_map_id_right _ _).map (Over.forget _)).flip ‹Smooth μPQ.left›
  have : Smooth (prod.map (𝟙 P) μQR).left := MorphismProperty.of_isPullback (P := @Smooth)
    ((isPullback_prod_map_id _ _).map (Over.forget _)).flip ‹Smooth μQR.left›
  obtain ⟨θ, γ, hθ, hγ, h⟩ := exists_gradedComp_eq_of_isAssociatedPairings h₁ h₂
  exact injOn_gradedComp_externalProduct hQR hV hP μQR μPV hMP hMQR δ δ' hge hle hx' huniv hq hθ MW
    (γ := γ) hy₁ hy₂ h

end Associated

section Windows

attribute [local instance] smooth_prod MatrixRealisation.smooth_latticeAmbient SheafOfModules.hasExt
  smooth_graphAmbient_prod smooth_graphComp

/-- Bounds of an object with a second spelling. -/
private theorem isGE_of_eq {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {A A' : DerivedCategory C} {n : ℤ} (h : A.IsGE n) (hA : A' = A) : A'.IsGE n := by
  subst hA
  exact h

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {ρ : MatrixRealisation k H}
  {P : HopfAlgebra.BorelTorus k H Λ} (hG : HopfAlgebra.IsReductive k H)

include hG in
/-- Classes universal for the modules of the Satake category are universal for all modules. -/
theorem bijOn_gradedPre_of_windowModules {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    {A T : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k))}
    {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
    (hA : windowModules ρ P b c A) (hB : windowModules ρ P a b B) (hT : windowModules ρ P a c T)
    {ψ : ∀ n, Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj ((graphLift ρ a c).obj T))
      (((externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)).obj
        ((graphLift ρ b c).obj A)).obj ((graphLift ρ a b).obj B)) n}
    (h : ∀ Y, windowModules ρ P a c Y → Set.BijOn (fun f : Y ⟶ T =>
        gradedPre ((modulePullback (graphComp ρ a b c)).map ((graphLift ρ a c).map f)) ψ) Set.univ
      (codimensionClasses (graphComp ρ a b c) (jetsDimension k H (2 * b)) ((graphLift ρ a c).obj Y)
        (((externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)).obj
          ((graphLift ρ b c).obj A)).obj ((graphLift ρ a b).obj B)) : Set _)) :
    ψ ∈ codimensionClasses (graphComp ρ a b c) (jetsDimension k H (2 * b))
        ((graphLift ρ a c).obj T) (((externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)).obj
          ((graphLift ρ b c).obj A)).obj ((graphLift ρ a b).obj B)) ∧
      ∀ W, Set.BijOn (fun h : W ⟶ (graphLift ρ a c).obj T =>
          gradedPre ((modulePullback (graphComp ρ a b c)).map h) ψ) Set.univ
        (codimensionClasses (graphComp ρ a b c) (jetsDimension k H (2 * b)) W
          (((externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)).obj
            ((graphLift ρ b c).obj A)).obj ((graphLift ρ a b).obj B)) : Set _) := by
  have hψ : ψ ∈ codimensionClasses (graphComp ρ a b c) (jetsDimension k H (2 * b))
        ((graphLift ρ a c).obj T) (((externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)).obj
          ((graphLift ρ b c).obj A)).obj ((graphLift ρ a b).obj B)) := by
    have e : gradedPre ((modulePullback (graphComp ρ a b c)).map ((graphLift ρ a c).map (𝟙 T))) ψ =
        ψ := (congrArg (gradedPre · ψ) ((congrArg _ ((graphLift ρ a c).map_id T)).trans
          ((modulePullback (graphComp ρ a b c)).map_id _))).trans (gradedPre_id ψ)
    exact e ▸ (h T hT).mapsTo (Set.mem_univ (𝟙 T))
  let _ := fun T : Over (Spec (CommRingCat.of k)) =>
    HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf T))
  refine ⟨hψ, fun W => ?_⟩
  exact bijOn_gradedPre_codimensionClasses_of_windows hG hab hbc ⟨A, hA⟩ ⟨B, hB⟩ ⟨T, hT⟩ (ψ := ψ) hψ
    (fun Z => (h Z.obj Z.property).comp (Set.bijOn_univ.2
      ((windowModules ρ P a c).fullyFaithfulι.homEquiv (X := Z) (Y := ⟨T, hT⟩)).bijective)) W

variable {a b c e : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient e k))}
    {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k))}
    {C : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}

include hG hab hbc hce in
/-- Two maps of windows along which the same classes are associated are equal. -/
theorem eq_of_isAssociatedPairings_windows
    (hA : windowModules ρ P c e A) (hB : windowModules ρ P b c B) (hC : windowModules ρ P a b C)
    {AB : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient e k))}
    {BC : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k))}
    (hBC : windowModules ρ P a c BC)
    {S T : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient e k))}
    {x : ∀ n, Abelian.Ext ((modulePullback (graphComp ρ b c e)).obj ((graphLift ρ b e).obj AB))
      (((externalProduct (graphAmbient ρ c e) (graphAmbient ρ b c)).obj
        ((graphLift ρ c e).obj A)).obj ((graphLift ρ b c).obj B)) n}
    {y : ∀ n, Abelian.Ext ((modulePullback (graphComp ρ a b e)).obj ((graphLift ρ a e).obj S))
      (((externalProduct (graphAmbient ρ b e) (graphAmbient ρ a b)).obj
        ((graphLift ρ b e).obj AB)).obj ((graphLift ρ a b).obj C)) n}
    {x' : ∀ n, Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj ((graphLift ρ a c).obj BC))
      (((externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)).obj
        ((graphLift ρ b c).obj B)).obj ((graphLift ρ a b).obj C)) n}
    {y' : ∀ n, Abelian.Ext ((modulePullback (graphComp ρ a c e)).obj ((graphLift ρ a e).obj T))
      (((externalProduct (graphAmbient ρ c e) (graphAmbient ρ a c)).obj
        ((graphLift ρ c e).obj A)).obj ((graphLift ρ a c).obj BC)) n}
    (hx' : ∀ Y, windowModules ρ P a c Y →
      Set.BijOn (fun f : Y ⟶ BC =>
        gradedPre ((modulePullback (graphComp ρ a b c)).map ((graphLift ρ a c).map f)) x') Set.univ
      (codimensionClasses (graphComp ρ a b c) (jetsDimension k H (2 * b)) ((graphLift ρ a c).obj Y)
        (((externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)).obj
          ((graphLift ρ b c).obj B)).obj ((graphLift ρ a b).obj C)) : Set _))
    (hy' : Set.BijOn (fun f : S ⟶ T =>
        gradedPre ((modulePullback (graphComp ρ a c e)).map ((graphLift ρ a e).map f)) y') Set.univ
      (codimensionClasses (graphComp ρ a c e) (jetsDimension k H (2 * c)) ((graphLift ρ a e).obj S)
        (((externalProduct (graphAmbient ρ c e) (graphAmbient ρ a c)).obj
          ((graphLift ρ c e).obj A)).obj ((graphLift ρ a c).obj BC)) : Set _))
    {f g : S ⟶ T}
    (h₁ : IsAssociatedPairings externalProduct (fun X Y => externalPairing X Y)
      (graphComp ρ b c e) (graphComp ρ a b e) (graphComp ρ a b c) (graphComp ρ a c e)
      (graphComp_assoc ρ a b c e).symm x y x' y' ((graphLift ρ a e).map f))
    (h₂ : IsAssociatedPairings externalProduct (fun X Y => externalPairing X Y)
      (graphComp ρ b c e) (graphComp ρ a b e) (graphComp ρ a b c) (graphComp ρ a c e)
      (graphComp_assoc ρ a b c e).symm x y x' y' ((graphLift ρ a e).map g)) : f = g := by
  let _ := fun T : Over (Spec (CommRingCat.of k)) =>
    HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf T))
  have : ∀ T : Over (Spec (CommRingCat.of k)),
      (DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf T))).IsLeftAdjoint :=
    fun T => by
      have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf T)
      exact isLeftAdjoint_Qh_sheafOfModules _
  have hqA := SatakePackage.ClassicalLanglands.IsHolonomicDModule.isQuasicoherent
    (isHolonomicDModule_graphLift (a := c) ρ hA.1.1)
  have hqBC := SatakePackage.ClassicalLanglands.IsHolonomicDModule.isQuasicoherent
    (isHolonomicDModule_liftProduct (a := a) ρ hB.1.1 hC.1.1)
  have hs := smoothSeparated_prod (smoothSeparated_graphAmbient ρ b c)
    (smoothSeparated_graphAmbient ρ a b)
  obtain ⟨hx, hu⟩ := bijOn_gradedPre_of_windowModules hG hab hbc hB hC hBC hx'
  refine hy'.injOn (Set.mem_univ _) (Set.mem_univ _) (gradedPre_eq_of_isAssociatedPairings
    (smoothSeparated_graphAmbient ρ c e) hs (smoothSeparated_graphAmbient ρ a c) hqA hqBC
    (jetsDimension k H (2 * c)) (jetsDimension k H (2 * b)) ?_
    (exists_isLE_directImage_liftProduct hB.1.1 hC.1.1) hx hu (fun q => ?_)
    (hy'.mapsTo (Set.mem_univ f)) (hy'.mapsTo (Set.mem_univ g)) h₁ h₂)
  · exact isGE_directImage_graphComp_windows hG hab hbc hB hC
  · exact isGE_of_eq (isGE_directImage_homology_windows_right hG hab hbc hce hA hB hC
      (SatakePackage.SatakeTheory.nonempty_homology_parts_id_map hs
        (smoothSeparated_graphAmbient ρ a c) (smoothSeparated_graphAmbient ρ c e)
        (graphComp ρ a b c) hqBC hqA) q)
      (congr rfl (congr rfl (congr rfl (congr rfl (congr rfl rfl)))))

end Windows

section Pinned

attribute [local instance] MatrixRealisation.smooth_latticeAmbient SheafOfModules.hasExt
  smooth_graphAmbient_prod

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {ρ : MatrixRealisation k H}
  {P : HopfAlgebra.BorelTorus k H Λ} [MonoidalCategory (ρ.SatakeCategory P)]
  {ψ : ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
    Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
      ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n}

/-- **The classes of convolution fix the associativity constraint**: its member is the only map of
the members of `(A ⊗ B) ⊗ C` and `A ⊗ (B ⊗ C)` along which the classes are associated. -/
theorem isAssociatedPairings_iff_eq_associator (hG : HopfAlgebra.IsReductive k H)
    (hψ : IsConvolutionPairing ρ P ψ) (A B C : ρ.SatakeCategory P)
    (αs : StableSystem.compatibleFamilies k ((A ⊗ B) ⊗ C).obj (A ⊗ (B ⊗ C)).obj)
    (hα : StableSystem.Hom.mk αs = (α_ A B C).hom.hom) :
    ∃ n₀, ∀ a b c e, a + n₀ ≤ b → b + n₀ ≤ c → c + n₀ ≤ e → ∀ f,
      IsAssociatedPairings externalProduct (fun U V => externalPairing U V)
          (graphComp ρ b c e) (graphComp ρ a b e) (graphComp ρ a b c) (graphComp ρ a c e)
          (graphComp_assoc ρ a b c e).symm (ψ A B b c e) (ψ (A ⊗ B) C a b e) (ψ B C a b c)
          (ψ A (B ⊗ C) a c e) ((graphLift ρ a e).map f) ↔ f = αs.1 e := by
  obtain ⟨n₁, h₁⟩ := hψ.2.2 A B C αs hα
  obtain ⟨n₂, h₂⟩ := IsUniversalPairing.exists_bijOn hψ.2.1 B C
  obtain ⟨n₃, h₃⟩ := IsUniversalPairing.exists_bijOn hψ.2.1 A (B ⊗ C)
  obtain ⟨n₄, hA, hB, hC, hBC, hABC⟩ := (fun p q r s t : ℕ =>
    (⟨p + q + r + s + t, by omega⟩ : ∃ n, p ≤ n ∧ q ≤ n ∧ r ≤ n ∧ s ≤ n ∧ t ≤ n))
      (satakeLevel ρ P A) (satakeLevel ρ P B) (satakeLevel ρ P C) (satakeLevel ρ P (B ⊗ C))
      (satakeLevel ρ P ((A ⊗ B) ⊗ C))
  refine ⟨n₁ + n₂ + n₃ + n₄, fun a b c e hab hbc hce f => ⟨fun hf => ?_, fun hf => ?_⟩⟩
  · have hw {a b : ℕ} (h : a + n₄ ≤ b) {X : ρ.SatakeCategory P} (hX : satakeLevel ρ P X ≤ n₄) :
        windowModules ρ P a b (StableSystem.obj X.obj b) :=
      windowModules_member (by omega) (hX.trans (by omega))
    have hS := (windowModules_iff (by omega)).1 (hw (show a + n₄ ≤ e by omega) hABC)
    exact eq_of_isAssociatedPairings_windows hG (by omega) (by omega) (by omega)
      (hw (by omega) hA) (hw (by omega) hB) (hw (by omega) hC) (hw (by omega) hBC)
      (fun Y hY =>
        have hY := (windowModules_iff (by omega)).1 hY
        h₂ a b c (by omega) (by omega) Y hY.1 hY.2)
      (h₃ a c e (by omega) (by omega) _ hS.1 hS.2) hf
      (h₁ a b c e (by omega) (by omega) (by omega))
  · exact hf ▸ h₁ a b c e (by omega) (by omega) (by omega)

end Pinned

end SatakeTheory
