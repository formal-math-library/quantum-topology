import Canon.Lemmas.LanglandsSatake.Convolution.AssociatedOfComparisons
import Canon.Lemmas.LanglandsSatake.ExternalProduct.AssociativityComparisons
import Canon.Lemmas.LanglandsSatake.Fibre.AssociatedEquation

/-!
# The comparison maps of external products

The comparisons of inverse images along composites, of external products with inverse images and of
the two bracketings of external products are described by their values on sections.  For D-modules
on smooth schemes over a field of characteristic zero each of them exists, is unique and is an
isomorphism, since the sections concerned generate.  So pairings are associated exactly when one
equation holds in which every comparison map is known.

## Main results

* `SatakeTheory.existsUnique_isPullbackComposition`: `h^*M ⟶ f^*g^*M` for `h = f ≫ g`.
* `SatakeTheory.existsUnique_isPairingPullback_left`: `(μ × 1)^*(M ⊠ N) ⟶ μ^*M ⊠ N`.
* `SatakeTheory.existsUnique_isPairingPullback_right`: `(1 × μ)^*(M ⊠ N) ⟶ M ⊠ μ^*N`.
* `SatakeTheory.existsUnique_isPairingAssociator`: `M ⊠ (N ⊠ L) ⟶ (M ⊠ N) ⊠ L`.
* `SatakeTheory.isAssociatedPairings_iff`, `SatakeTheory.isAssociatedPairings_gradedOf_iff`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite DerivedGeometry ClassicalLanglands
  LanglandsSatake

namespace SatakeTheory

attribute [local instance] sectionsAlgebra smooth_prod SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k]

section Composition

variable {X Y Z : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] [Smooth Z.hom] {f : X ⟶ Y}
  {g : Y ⟶ Z} {h : X ⟶ Z} (e : f ≫ g = h) (M : SheafOfModules.{u} (differentialOperatorSheaf Z))

/-- **Exactly one map takes each section `1 ⊗ m` to `1 ⊗ (1 ⊗ m)`**, the comparison of inverse
images along a composite. -/
theorem existsUnique_isPullbackComposition :
    ∃! γ : transferPullback h M ⟶ transferPullback f (transferPullback g M),
      IsPullbackComposition e M γ := by
  obtain ⟨γ, -, hγ⟩ := exists_isPullbackComposition e M
  exact ⟨γ, hγ, fun γ' hγ' => hγ'.eq hγ⟩

/-- The comparison of inverse images along a composite is an isomorphism. -/
theorem isIso_of_isPullbackComposition {γ : transferPullback h M ⟶
    transferPullback f (transferPullback g M)} (hγ : IsPullbackComposition e M γ) : IsIso γ := by
  obtain ⟨γ', i, hγ'⟩ := exists_isPullbackComposition e M
  exact hγ.eq hγ' ▸ i

end Composition

section Pairing

variable {X Y X' Y' : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom]
  [Smooth X'.hom] [Smooth Y'.hom] (M : SheafOfModules.{u} (differentialOperatorSheaf X))
  (N : SheafOfModules.{u} (differentialOperatorSheaf Y))

/-- The comparison of an external product with the inverse image of its first factor exists and is
an isomorphism. -/
theorem exists_isPairingPullback_left (a : X' ⟶ X) :
    ∃ θ : (modulePullback (prod.map a (𝟙 Y))).obj (((externalProduct X Y).obj M).obj N) ⟶
        ((externalProduct X' Y).obj (transferPullback a M)).obj N,
      IsIso θ ∧ IsPairingPullback (prod.map a (𝟙 Y)) (externalPairing X Y M N)
        (externalPairing X' Y (transferPullback a M) N) (fun _ => transferUnitOn a M le_rfl)
        (fun O => restrictDSection N (le_of_eq rfl : (𝟙 Y : Y ⟶ Y).left ⁻¹ᵁ O ≤ O)) θ := by
  obtain ⟨θ, hθ⟩ := exists_pairingPullbackIso a (𝟙 Y) M N
  refine ⟨_, ?_, hθ.comp_externalProduct_map (u' := fun _ => transferUnitOn a M le_rfl)
    (v' := fun O => restrictDSection N (le_of_eq rfl : (𝟙 Y : Y ⟶ Y).left ⁻¹ᵁ O ≤ O))
    (𝟙 _) ((transferPullbackIdIso Y).hom.app N) (fun _ _ => rfl)
    (fun O n => (transferPullbackIdIso_apply N O n).trans (restrictDSection_self N _ n).symm)⟩
  infer_instance

/-- The comparison of an external product with the inverse image of its second factor exists and is
an isomorphism. -/
theorem exists_isPairingPullback_right (b : Y' ⟶ Y) :
    ∃ θ : (modulePullback (prod.map (𝟙 X) b)).obj (((externalProduct X Y).obj M).obj N) ⟶
        ((externalProduct X Y').obj M).obj (transferPullback b N),
      IsIso θ ∧ IsPairingPullback (prod.map (𝟙 X) b) (externalPairing X Y M N)
        (externalPairing X Y' M (transferPullback b N))
        (fun O => restrictDSection M (le_of_eq rfl : (𝟙 X : X ⟶ X).left ⁻¹ᵁ O ≤ O))
        (fun _ => transferUnitOn b N le_rfl) θ := by
  obtain ⟨θ, hθ⟩ := exists_pairingPullbackIso (𝟙 X) b M N
  refine ⟨_, ?_, hθ.comp_externalProduct_map
    (u' := fun O => restrictDSection M (le_of_eq rfl : (𝟙 X : X ⟶ X).left ⁻¹ᵁ O ≤ O))
    (v' := fun _ => transferUnitOn b N le_rfl) ((transferPullbackIdIso X).hom.app M) (𝟙 _)
    (fun O m => (transferPullbackIdIso_apply M O m).trans (restrictDSection_self M _ m).symm)
    (fun _ _ => rfl)⟩
  infer_instance

/-- **Exactly one map `(a × 1)^*(M ⊠ N) ⟶ a^*M ⊠ N` takes `1 ⊗ (m ⊠ n)` to `(1 ⊗ m) ⊠ n`**, and it
is an isomorphism. -/
theorem existsUnique_isPairingPullback_left (a : X' ⟶ X) :
    ∃! θ : (modulePullback (prod.map a (𝟙 Y))).obj (((externalProduct X Y).obj M).obj N) ⟶
        ((externalProduct X' Y).obj (transferPullback a M)).obj N,
      IsPairingPullback (prod.map a (𝟙 Y)) (externalPairing X Y M N)
        (externalPairing X' Y (transferPullback a M) N) (fun _ => transferUnitOn a M le_rfl)
        (fun O => restrictDSection N (le_of_eq rfl : (𝟙 Y : Y ⟶ Y).left ⁻¹ᵁ O ≤ O)) θ := by
  obtain ⟨θ, -, hθ⟩ := exists_isPairingPullback_left M N a
  exact ⟨θ, hθ, fun θ' hθ' => IsPairingPullback.eq (by simp) (by simp)
    (isGeneratedBy_externalPairing X Y M N) hθ' hθ⟩

/-- **Exactly one map `(1 × b)^*(M ⊠ N) ⟶ M ⊠ b^*N` takes `1 ⊗ (m ⊠ n)` to `m ⊠ (1 ⊗ n)`.** -/
theorem existsUnique_isPairingPullback_right (b : Y' ⟶ Y) :
    ∃! θ : (modulePullback (prod.map (𝟙 X) b)).obj (((externalProduct X Y).obj M).obj N) ⟶
        ((externalProduct X Y').obj M).obj (transferPullback b N),
      IsPairingPullback (prod.map (𝟙 X) b) (externalPairing X Y M N)
        (externalPairing X Y' M (transferPullback b N))
        (fun O => restrictDSection M (le_of_eq rfl : (𝟙 X : X ⟶ X).left ⁻¹ᵁ O ≤ O))
        (fun _ => transferUnitOn b N le_rfl) θ := by
  obtain ⟨θ, -, hθ⟩ := exists_isPairingPullback_right M N b
  exact ⟨θ, hθ, fun θ' hθ' => IsPairingPullback.eq (by simp) (by simp)
    (isGeneratedBy_externalPairing X Y M N) hθ' hθ⟩

variable {M N}

/-- The comparison `(a × 1)^*(M ⊠ N) ⟶ a^*M ⊠ N` is an isomorphism. -/
theorem isIso_of_isPairingPullback_left {a : X' ⟶ X}
    {θ : (modulePullback (prod.map a (𝟙 Y))).obj (((externalProduct X Y).obj M).obj N) ⟶
      ((externalProduct X' Y).obj (transferPullback a M)).obj N}
    (hθ : IsPairingPullback (prod.map a (𝟙 Y)) (externalPairing X Y M N)
      (externalPairing X' Y (transferPullback a M) N) (fun _ => transferUnitOn a M le_rfl)
      (fun O => restrictDSection N (le_of_eq rfl : (𝟙 Y : Y ⟶ Y).left ⁻¹ᵁ O ≤ O)) θ) : IsIso θ := by
  obtain ⟨θ', i, hθ'⟩ := exists_isPairingPullback_left M N a
  exact (existsUnique_isPairingPullback_left M N a).unique hθ' hθ ▸ i

/-- The comparison `(1 × b)^*(M ⊠ N) ⟶ M ⊠ b^*N` is an isomorphism. -/
theorem isIso_of_isPairingPullback_right {b : Y' ⟶ Y}
    {θ : (modulePullback (prod.map (𝟙 X) b)).obj (((externalProduct X Y).obj M).obj N) ⟶
      ((externalProduct X Y').obj M).obj (transferPullback b N)}
    (hθ : IsPairingPullback (prod.map (𝟙 X) b) (externalPairing X Y M N)
      (externalPairing X Y' M (transferPullback b N))
      (fun O => restrictDSection M (le_of_eq rfl : (𝟙 X : X ⟶ X).left ⁻¹ᵁ O ≤ O))
      (fun _ => transferUnitOn b N le_rfl) θ) : IsIso θ := by
  obtain ⟨θ', i, hθ'⟩ := exists_isPairingPullback_right M N b
  exact (existsUnique_isPairingPullback_right M N b).unique hθ' hθ ▸ i

end Pairing

section Associator

variable {P Q R : Over (Spec (CommRingCat.of k))} [Smooth P.hom] [Smooth Q.hom] [Smooth R.hom]
  (M : SheafOfModules.{u} (differentialOperatorSheaf P))
  (N : SheafOfModules.{u} (differentialOperatorSheaf Q))
  (L : SheafOfModules.{u} (differentialOperatorSheaf R))

/-- **Exactly one map takes `m ⊠ (n ⊠ l)` to `(m ⊠ n) ⊠ l`**, the associator of external products
over that of the products of spaces. -/
theorem existsUnique_isPairingAssociator :
    ∃! a : (modulePullback (prod.associator P Q R).hom).obj
          (((externalProduct P (Q ⨯ R)).obj M).obj (((externalProduct Q R).obj N).obj L)) ⟶
        ((externalProduct (P ⨯ Q) R).obj (((externalProduct P Q).obj M).obj N)).obj L,
      IsPairingAssociator (prod.associator P Q R).hom (externalPairing P Q M N)
        (externalPairing (P ⨯ Q) R (((externalProduct P Q).obj M).obj N) L)
        (externalPairing Q R N L)
        (externalPairing P (Q ⨯ R) M (((externalProduct Q R).obj N).obj L)) a :=
  ⟨_, isPairingAssociator_externalProductAssociator P Q R M N L, fun _ h =>
    IsPairingAssociator.eq (by simp [prod.lift_fst]) (by simp [prod.lift_fst, prod.lift_snd_assoc])
      (by simp [prod.lift_snd, prod.lift_snd_assoc])
      (isGeneratedBy_externalPairing P (Q ⨯ R) M _) (isGeneratedBy_externalPairing Q R N L) h
      (isPairingAssociator_externalProductAssociator P Q R M N L)⟩

variable {M N L}

/-- The map that takes `m ⊠ (n ⊠ l)` to `(m ⊠ n) ⊠ l` is an isomorphism. -/
theorem isIso_of_isPairingAssociator {a : (modulePullback (prod.associator P Q R).hom).obj
      (((externalProduct P (Q ⨯ R)).obj M).obj (((externalProduct Q R).obj N).obj L)) ⟶
        ((externalProduct (P ⨯ Q) R).obj (((externalProduct P Q).obj M).obj N)).obj L}
    (ha : IsPairingAssociator (prod.associator P Q R).hom (externalPairing P Q M N)
      (externalPairing (P ⨯ Q) R (((externalProduct P Q).obj M).obj N) L)
      (externalPairing Q R N L)
      (externalPairing P (Q ⨯ R) M (((externalProduct Q R).obj N).obj L)) a) : IsIso a :=
  (existsUnique_isPairingAssociator M N L).unique
    (isPairingAssociator_externalProductAssociator P Q R M N L) ha ▸ inferInstance

end Associator

/-- An equation of moved products of families that consist of one map each is the equation of the
composites. -/
theorem gradedComp_gradedOf_moved_iff {C C' D D' E E' : Type*} [Category* C] [Abelian C]
    [HasExt.{u} C] [Category* C'] [Abelian C'] [HasExt.{u} C'] [Category* D] [Abelian D]
    [HasExt.{u} D] [Category* D'] [Abelian D'] [HasExt.{u} D'] [Category* E] [Abelian E]
    [HasExt.{u} E] [Category* E'] [Abelian E'] [HasExt.{u} E']
    (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (F : E ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (G' : C' ⥤ D') [G'.Additive] [PreservesFiniteLimits G'] [PreservesFiniteColimits G']
    (F' : E' ⥤ D') [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
    (T : D' ⥤ D) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    {A B : C} {A₁ B₁ : E} {A' B' : C'} {A₁' B₁' : E'} {Z : D} {Z' : D'}
    {y : A ⟶ B} {x : A₁ ⟶ B₁} {γ : Z ⟶ G.obj A} {θ : G.obj B ⟶ F.obj A₁}
    {y' : A' ⟶ B'} {x' : A₁' ⟶ B₁'} {γ' : Z' ⟶ G'.obj A'} {θ' : G'.obj B' ⟶ F'.obj A₁'}
    {δ : Z ⟶ T.obj Z'} {a : T.obj (F'.obj B₁') ⟶ F.obj B₁} :
    gradedComp (gradedPre γ (gradedPost (gradedMap G (gradedOf y)) θ)) (gradedMap F (gradedOf x)) =
        gradedPre δ (gradedPost (gradedMap T (gradedComp
          (gradedPre γ' (gradedPost (gradedMap G' (gradedOf y')) θ'))
            (gradedMap F' (gradedOf x')))) a) ↔
      γ ≫ G.map y ≫ θ ≫ F.map x = δ ≫ T.map (γ' ≫ G'.map y' ≫ θ' ≫ F'.map x') ≫ a := by
  refine ⟨eq_of_gradedComp_gradedOf_moved _ _ _ _ _, fun h => ?_⟩
  rw [gradedComp_gradedOf_moved, gradedComp_gradedOf_moved, gradedPre_gradedPost_gradedOf_moved, h]

section Associated

variable {P Q R U V W : Over (Spec (CommRingCat.of k))}
  [Smooth P.hom] [Smooth Q.hom] [Smooth R.hom] [Smooth U.hom] [Smooth V.hom] [Smooth W.hom]
  {μPQ : P ⨯ Q ⟶ U} {μUR : U ⨯ R ⟶ W} {μQR : Q ⨯ R ⟶ V} {μPV : P ⨯ V ⟶ W}
  {hμ : (prod.associator P Q R).hom ≫ prod.map (𝟙 P) μQR ≫ μPV =
    prod.map μPQ (𝟙 R) ≫ μUR}
  {MP : SheafOfModules.{u} (differentialOperatorSheaf P)}
  {MQ : SheafOfModules.{u} (differentialOperatorSheaf Q)}
  {MR : SheafOfModules.{u} (differentialOperatorSheaf R)}
  {MU : SheafOfModules.{u} (differentialOperatorSheaf U)}
  {MV : SheafOfModules.{u} (differentialOperatorSheaf V)}
  {MW MW' : SheafOfModules.{u} (differentialOperatorSheaf W)}
  [PreservesFiniteLimits (modulePullback (prod.map μPQ (𝟙 R)))]
  [PreservesFiniteColimits (modulePullback (prod.map μPQ (𝟙 R)))]
  [PreservesFiniteLimits (modulePullback (prod.map (𝟙 P) μQR))]
  [PreservesFiniteColimits (modulePullback (prod.map (𝟙 P) μQR))]
  [PreservesFiniteLimits (modulePullback (prod.associator P Q R).hom)]
  [PreservesFiniteColimits (modulePullback (prod.associator P Q R).hom)]
  {θ : (modulePullback (prod.map μPQ (𝟙 R))).obj (((externalProduct U R).obj MU).obj MR) ⟶
    ((externalProduct (P ⨯ Q) R).flip.obj MR).obj ((modulePullback μPQ).obj MU)}
  (hθ : IsPairingPullback (prod.map μPQ (𝟙 R)) (externalPairing U R MU MR)
    (externalPairing (P ⨯ Q) R ((modulePullback μPQ).obj MU) MR)
    (fun _ => transferUnitOn μPQ MU le_rfl)
    (fun O => restrictDSection MR (le_of_eq rfl : (𝟙 R : R ⟶ R).left ⁻¹ᵁ O ≤ O)) θ)
  {θ' : (modulePullback (prod.map (𝟙 P) μQR)).obj (((externalProduct P V).obj MP).obj MV) ⟶
    ((externalProduct P (Q ⨯ R)).obj MP).obj ((modulePullback μQR).obj MV)}
  (hθ' : IsPairingPullback (prod.map (𝟙 P) μQR) (externalPairing P V MP MV)
    (externalPairing P (Q ⨯ R) MP ((modulePullback μQR).obj MV))
    (fun O => restrictDSection MP (le_of_eq rfl : (𝟙 P : P ⟶ P).left ⁻¹ᵁ O ≤ O))
    (fun _ => transferUnitOn μQR MV le_rfl) θ')
  {γ : (modulePullback (prod.map μPQ (𝟙 R) ≫ μUR)).obj MW ⟶
    (modulePullback (prod.map μPQ (𝟙 R))).obj ((modulePullback μUR).obj MW)}
  (hγ : IsPullbackComposition (rfl : prod.map μPQ (𝟙 R) ≫ μUR = _) MW γ)
  {γ' : (modulePullback (prod.map (𝟙 P) μQR ≫ μPV)).obj MW' ⟶
    (modulePullback (prod.map (𝟙 P) μQR)).obj ((modulePullback μPV).obj MW')}
  (hγ' : IsPullbackComposition (rfl : prod.map (𝟙 P) μQR ≫ μPV = _) MW' γ')
  {γT : (modulePullback (prod.map μPQ (𝟙 R) ≫ μUR)).obj MW' ⟶
    (modulePullback (prod.associator P Q R).hom).obj
      ((modulePullback (prod.map (𝟙 P) μQR ≫ μPV)).obj MW')}
  (hγT : IsPullbackComposition hμ MW' γT)
  {a : (modulePullback (prod.associator P Q R).hom).obj
    (((externalProduct P (Q ⨯ R)).obj MP).obj (((externalProduct Q R).obj MQ).obj MR)) ⟶
    ((externalProduct (P ⨯ Q) R).flip.obj MR).obj (((externalProduct P Q).obj MP).obj MQ)}
  (ha : IsPairingAssociator (prod.associator P Q R).hom (externalPairing P Q MP MQ)
    (externalPairing (P ⨯ Q) R (((externalProduct P Q).obj MP).obj MQ) MR)
    (externalPairing Q R MQ MR)
    (externalPairing P (Q ⨯ R) MP (((externalProduct Q R).obj MQ).obj MR)) a)

include hθ hθ' hγ hγ' hγT ha

/-- **Pairings are associated exactly when the two composites agree**, formed with the comparison
maps, each of which is unique. -/
theorem isAssociatedPairings_iff
    {x : ∀ i, Abelian.Ext ((modulePullback μPQ).obj MU) (((externalProduct P Q).obj MP).obj MQ) i}
    {y : ∀ i, Abelian.Ext ((modulePullback μUR).obj MW) (((externalProduct U R).obj MU).obj MR) i}
    {x' : ∀ i, Abelian.Ext ((modulePullback μQR).obj MV) (((externalProduct Q R).obj MQ).obj MR) i}
    {y' : ∀ i, Abelian.Ext ((modulePullback μPV).obj MW')
      (((externalProduct P V).obj MP).obj MV) i} {α : MW ⟶ MW'} :
    IsAssociatedPairings externalProduct (fun X Y => externalPairing X Y) μPQ μUR μQR μPV hμ
        x y x' y' α ↔
      gradedComp (gradedPre γ (gradedPost (gradedMap (modulePullback (prod.map μPQ (𝟙 R))) y) θ))
          (gradedMap ((externalProduct (P ⨯ Q) R).flip.obj MR) x) =
        gradedPre ((modulePullback (prod.map μPQ (𝟙 R) ≫ μUR)).map α ≫ γT)
          (gradedPost (gradedMap (modulePullback (prod.associator P Q R).hom)
            (gradedComp (gradedPre γ' (gradedPost (gradedMap
              (modulePullback (prod.map (𝟙 P) μQR)) y') θ'))
                (gradedMap ((externalProduct P (Q ⨯ R)).obj MP) x'))) a) :=
  ⟨fun h => h.equation (isGeneratedBy_externalPairing U R MU MR)
    (isGeneratedBy_externalPairing P V MP MV) (isGeneratedBy_externalPairing Q R MQ MR)
    (isGeneratedBy_externalPairing P (Q ⨯ R) MP _) hθ hθ' hγ hγ' hγT ha,
    fun h => isAssociatedPairings_of_comparisons rfl rfl rfl hθ hθ' hγ hγ' hγT ha h⟩

/-- For families that consist of one map each, association is an equation between two maps of
D-modules on the threefold product. -/
theorem isAssociatedPairings_gradedOf_iff
    {x : (modulePullback μPQ).obj MU ⟶ ((externalProduct P Q).obj MP).obj MQ}
    {y : (modulePullback μUR).obj MW ⟶ ((externalProduct U R).obj MU).obj MR}
    {x' : (modulePullback μQR).obj MV ⟶ ((externalProduct Q R).obj MQ).obj MR}
    {y' : (modulePullback μPV).obj MW' ⟶ ((externalProduct P V).obj MP).obj MV} {α : MW ⟶ MW'} :
    IsAssociatedPairings externalProduct (fun X Y => externalPairing X Y) μPQ μUR μQR μPV hμ
        (gradedOf x) (gradedOf y) (gradedOf x') (gradedOf y') α ↔
      γ ≫ (modulePullback (prod.map μPQ (𝟙 R))).map y ≫ θ ≫
          ((externalProduct (P ⨯ Q) R).flip.obj MR).map x =
        ((modulePullback (prod.map μPQ (𝟙 R) ≫ μUR)).map α ≫ γT) ≫
          (modulePullback (prod.associator P Q R).hom).map (γ' ≫
            (modulePullback (prod.map (𝟙 P) μQR)).map y' ≫ θ' ≫
              ((externalProduct P (Q ⨯ R)).obj MP).map x') ≫ a := by
  exact (isAssociatedPairings_iff hθ hθ' hγ hγ' hγT ha).trans
    (gradedComp_gradedOf_moved_iff _ _ _ _ _)

end Associated

end SatakeTheory

end
