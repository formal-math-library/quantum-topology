import Canon.Lemmas.LanglandsSatake.Convolution.SupportedExchange
import Canon.Lemmas.LanglandsSatake.Exact.CostalkPoints
import Canon.Lemmas.LanglandsSatake.Fibre.PointwiseSupport
import Canon.Lemmas.LanglandsSatake.HolonomicOperations
import Mathlib.CategoryTheory.Monad.Adjunction

/-!
# Direct images of complexes on which a map is injective

Let `p : X ⟶ Y` have adjoint direct and extraordinary inverse images, as proper maps do, and let
two points of `X` off an open `V` agree if their images do. Then the direct image is an equivalence
between the complexes on `X` vanishing on `V` and those on `Y` vanishing on an open `W`, off which
are the images of the points off `V`. The inverse takes the part of the inverse image supported off
`V`.

## Main definitions

* `SatakeTheory.pullSupport`: the inverse functor.
* `SatakeTheory.supportedAdjunction`: the adjunction.

## Main results

* `SatakeTheory.nonempty_push_pull_support_iso`, `SatakeTheory.nonempty_pull_support_push_iso`: the two
  functors are inverse to each other.
-/

universe w u v

open CategoryTheory Limits Pretriangulated AlgebraicGeometry TopologicalSpace
  ClassicalLanglands.ProperComparison LanglandsSatake

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)]
  [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)] (O : Operations H)
  {X Y T : SmoothVariety k} (p : X ⟶ Y) {V : X.obj.left.Opens} {W : Y.obj.left.Opens}

variable (V) in
/-- The part of the inverse image supported off an open. -/
def pullSupport : H Y ⥤ H X :=
  O.pull p ⋙ supportFunctor O V

/-- The supported part of the inverse image vanishes on the open. -/
theorem vanishesOn_pullSupport (N : H Y) : O.vanishesOn X V ((pullSupport O p V).obj N) :=
  (isSupportPart_supportι O V ((O.pull p).obj N)).vanishesOn

/-- The supported part of the inverse image of an object that vanishes on an open vanishes on its
inverse image. -/
theorem vanishesOn_pullSupport_of_vanishesOn {N : H Y} (hN : O.vanishesOn Y W N) :
    O.vanishesOn X (toSchemeHom p ⁻¹ᵁ W) ((pullSupport O p V).obj N) :=
  vanishesOn_supportFunctor_obj O (O.vanishesOn_pull p hN)

variable (V) in
/-- The part supported off `V` of an object vanishing on `V` is the object. -/
def supportVanishingIso :
    (O.vanishesOn X V).ι ⋙ supportFunctor O V ≅ (O.vanishesOn X V).ι :=
  haveI (M : (O.vanishesOn X V).FullSubcategory) : IsIso ((supportι O V).app M.obj) :=
    (isSupportPart_supportι O V M.obj).isIso_of_vanishesOn M.property
  NatIso.ofComponents (fun M => asIso ((supportι O V).app M.obj))
    fun f => (supportι O V).naturality f.hom

/-- **Inverse images of direct images.** If `p` is injective off `V`, an object vanishing on `V`
is the part supported off `V` of the inverse image of its direct image. -/
theorem nonempty_push_pull_support_iso {p₂ p₁ : T ⟶ X} {γ : X ⟶ T}
    (h : IsPullback (toSchemeHom p₂) (toSchemeHom p₁) (toSchemeHom p) (toSchemeHom p))
    (h₁ : γ ≫ p₁ = 𝟙 X) (h₂ : γ ≫ p₂ = 𝟙 X) (adj : O.push γ ⊣ O.pull γ)
    (hcounit : ∀ M, O.vanishesOn T (toSchemeHom p₁ ⁻¹ᵁ V ⊔ toSchemeHom p₂ ⁻¹ᵁ V) M →
      IsIso (adj.counit.app M)) :
    Nonempty ((O.vanishesOn X V).ι ⋙ O.push p ⋙ pullSupport O p V ≅
      (O.vanishesOn X V).ι) := by
  obtain ⟨bc⟩ := O.baseChange p₂ p₁ p p h
  obtain ⟨e₁⟩ := O.pushComp γ p₁
  obtain ⟨e₂⟩ := O.pullComp γ p₂
  obtain ⟨i₁⟩ := O.push_id X
  obtain ⟨i₂⟩ := O.pull_id X
  rw [h₁] at e₁
  rw [h₂] at e₂
  let ι := (O.vanishesOn X V).ι
  let S := supportFunctor O V
  let S₁ := supportFunctor O (toSchemeHom p₁ ⁻¹ᵁ V)
  let F := ι ⋙ O.pull p₂ ⋙ S₁
  have hF : ∀ M, IsIso (adj.counit.app (F.obj M)) := fun M => hcounit _ <| vanishesOn_sup O
    (isSupportPart_supportι O _ _).vanishesOn
    (vanishesOn_supportFunctor_obj O (O.vanishesOn_pull p₂ M.property))
  let e₀ : F ⋙ O.pull γ ⋙ O.push γ ≅ F :=
    NatIso.ofComponents (fun M => asIso (adj.counit.app (F.obj M)))
      fun g => adj.counit.naturality (F.map g)
  have hγ : toSchemeHom γ ⁻¹ᵁ (toSchemeHom p₁ ⁻¹ᵁ V) = V :=
    congrArg (fun f : X ⟶ X => toSchemeHom f ⁻¹ᵁ V) h₁
  let e₃ : S₁ ⋙ O.pull γ ≅ O.pull γ ⋙ S :=
    supportPullIso O γ _ ≪≫ Functor.isoWhiskerLeft _ (eqToIso (congrArg (supportFunctor O) hγ))
  exact ⟨Functor.isoWhiskerLeft ι (Functor.isoWhiskerRight bc S) ≪≫
    Functor.isoWhiskerLeft (ι ⋙ O.pull p₂) (supportPushIso O p₁ V).symm ≪≫
    Functor.isoWhiskerRight e₀.symm (O.push p₁) ≪≫
    Functor.isoWhiskerLeft (F ⋙ O.pull γ) (e₁ ≪≫ i₁) ≪≫
    Functor.isoWhiskerLeft (ι ⋙ O.pull p₂) e₃ ≪≫
    Functor.isoWhiskerLeft ι (Functor.isoWhiskerRight (e₂ ≪≫ i₂) S) ≪≫ supportVanishingIso O V⟩

section Points

variable {x : point ⟶ X} (hx : pointImage x ∉ V)
include hx

/-- The inverse image of the supported part of an inverse image at a point off `V`. -/
theorem nonempty_pull_support_iso (N : H Y) :
    Nonempty ((O.pull x).obj ((pullSupport O p V).obj N) ≅ (O.pull (x ≫ p)).obj N) := by
  have := (isSupportPart_supportι O V ((O.pull p).obj N)).isIso_pull_point x hx
  let e := asIso ((O.pull x).map ((supportι O V).app ((O.pull p).obj N)))
  exact ⟨e ≪≫ (O.pullComp x p).some.app N⟩

/-- The inverse image of a direct image at the image of a point off `V`. -/
theorem nonempty_pull_push_iso
    (i : (O.vanishesOn X V).ι ⋙ O.push p ⋙ pullSupport O p V ≅ (O.vanishesOn X V).ι)
    {M : H X} (hM : O.vanishesOn X V M) :
    Nonempty ((O.pull (x ≫ p)).obj ((O.push p).obj M) ≅ (O.pull x).obj M) := by
  obtain ⟨e⟩ := nonempty_pull_support_iso O p hx ((O.push p).obj M)
  exact ⟨e.symm ≪≫ (O.pull x).mapIso (i.app ⟨M, hM⟩)⟩

end Points

section Adjunction

variable (hVW : toSchemeHom p ⁻¹ᵁ W ≤ V) (adj : O.push p ⊣ O.pull p)

/-- The direct image on the objects vanishing on `V`. -/
def supportedPush : (O.vanishesOn X V).FullSubcategory ⥤ (O.vanishesOn Y W).FullSubcategory :=
  (O.vanishesOn Y W).lift ((O.vanishesOn X V).ι ⋙ O.push p) fun M =>
    O.vanishesOn_push p (O.vanishesOn_mono hVW M.property)

variable (V W) in
/-- The part of the inverse image supported off `V`, on the objects vanishing on `W`. -/
def supportedPull : (O.vanishesOn Y W).FullSubcategory ⥤ (O.vanishesOn X V).FullSubcategory :=
  (O.vanishesOn X V).lift ((O.vanishesOn Y W).ι ⋙ pullSupport O p V) fun N =>
    vanishesOn_pullSupport O p N.obj

/-- **The adjunction** between the direct image and the supported part of the inverse image. -/
def supportedAdjunction : supportedPush O p hVW ⊣ supportedPull O p V W :=
  have hS (N : (O.vanishesOn Y W).FullSubcategory) :=
    isSupportPart_supportι O V ((O.pull p).obj N.obj)
  Adjunction.mkOfHomEquiv
    { homEquiv M N :=
        { toFun f := ObjectProperty.homMk
            ((hS N).lift M.property (adj.homEquiv M.obj N.obj f.hom))
          invFun g := ObjectProperty.homMk ((adj.homEquiv M.obj N.obj).symm
            (g.hom ≫ (supportι O V).app ((O.pull p).obj N.obj)))
          left_inv _ := ObjectProperty.hom_ext _ ((Equiv.symm_apply_eq _).2
            ((hS N).lift_comp M.property _))
          right_inv _ := ObjectProperty.hom_ext _ ((hS N).hom_ext M.property
            (((hS N).lift_comp M.property _).trans (Equiv.apply_symm_apply _ _))) }
      homEquiv_naturality_left_symm f _ := ObjectProperty.hom_ext _
        ((congrArg _ (Category.assoc _ _ _)).trans (adj.homEquiv_naturality_left_symm f.hom _))
      homEquiv_naturality_right {M N N'} f g := ObjectProperty.hom_ext _
        ((hS N').hom_ext M.property (((hS N').lift_comp M.property _).trans
          ((adj.homEquiv_naturality_right f.hom g.hom).trans
            ((congrArg (· ≫ (O.pull p).map g.hom) ((hS N).lift_comp M.property _).symm).trans
              ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
                ((supportι O V).naturality ((O.pull p).map g.hom)).symm).trans
                  (Category.assoc _ _ _).symm)))))) }

include hVW adj in
/-- **Direct images of inverse images.** If moreover each point off `W` is the image of one off `V`
and points detect zero, an object vanishing on `W` is the direct image of the part supported off `V`
of its inverse image. -/
theorem nonempty_pull_support_push_iso
    (i : (O.vanishesOn X V).ι ⋙ O.push p ⋙ pullSupport O p V ≅ (O.vanishesOn X V).ι)
    (det : ∀ C : H Y, (∀ y : point ⟶ Y, IsZero ((O.pull y).obj C)) → IsZero C)
    (hp : ∀ y : point ⟶ Y, pointImage y ∉ W → ∃ x : point ⟶ X, x ≫ p = y ∧ pointImage x ∉ V) :
    Nonempty ((O.vanishesOn Y W).ι ⋙ pullSupport O p V ⋙ O.push p ≅
      (O.vanishesOn Y W).ι) := by
  let A := supportedAdjunction O p hVW adj
  have hu : IsIso A.unit := A.isIso_unit_of_iso
    (((O.vanishesOn X V).fullyFaithfulι.whiskeringRight _).preimageIso i)
  have hc (N : (O.vanishesOn Y W).FullSubcategory) : IsIso (A.counit.app N).hom := by
    let ε := (A.counit.app N).hom
    obtain ⟨C, a, b, hT⟩ := distinguished_cocone_triangle ε
    refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 (det C fun y =>
      Triangle.isZero₃_of_isIso₁ _ ((O.pull y).map_distinguished _ hT) ?_)
    change IsIso ((O.pull y).map ε)
    by_cases hy : pointImage y ∈ W
    · exact ⟨0, (isZero_pull_of_vanishesOn O (ObjectProperty.FullSubcategory.property _) y
        hy).eq_of_src _ _, (isZero_pull_of_vanishesOn O N.property y hy).eq_of_src _ _⟩
    obtain ⟨x, rfl, hx⟩ := hp y hy
    refine (NatIso.isIso_map_iff (O.pullComp x p).some ε).1 ?_
    have hR : IsIso ((supportedPull O p V W).map (A.counit.app N)) := by
      have h : IsIso (A.unit.app ((supportedPull O p V W).obj N) ≫
          (supportedPull O p V W).map (A.counit.app N)) := by
        rw [A.right_triangle_components]
        exact IsIso.id _
      exact IsIso.of_isIso_comp_left (A.unit.app ((supportedPull O p V W).obj N)) _
    have hS : IsIso ((supportFunctor O V).map ((O.pull p).map ε)) :=
      inferInstanceAs (IsIso ((O.vanishesOn X V).ι.map
        ((supportedPull O p V W).map (A.counit.app N))))
    have h := congrArg (O.pull x).map ((supportι O V).naturality ((O.pull p).map ε))
    rw [Functor.map_comp, Functor.map_comp] at h
    have h₁ := (isSupportPart_supportι O V ((O.pull p).obj N.obj)).isIso_pull_point x hx
    have h₂ := (isSupportPart_supportι O V ((O.pull p).obj
      ((supportedPush O p hVW).obj ((supportedPull O p V W).obj N)).obj)).isIso_pull_point x hx
    have h₃ := h ▸ (inferInstance : IsIso ((O.pull x).map ((supportFunctor O V).map
      ((O.pull p).map ε)) ≫ (O.pull x).map ((supportι O V).app ((O.pull p).obj N.obj))))
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ h₂ h₃
  exact ⟨NatIso.ofComponents (fun N => @asIso _ _ _ _ (A.counit.app N).hom (hc N))
    fun f => congrArg (fun g => g.hom) (A.counit.naturality f)⟩

end Adjunction

section Bijective

variable (V W) in
/-- The map `p` is a bijection from the rational points off `V` to those off `W`. -/
structure IsBijectiveOff : Prop where
  /-- The images of the points off `V` are off `W`. -/
  le : toSchemeHom p ⁻¹ᵁ W ≤ V
  /-- Points off `V` with the same image are equal. -/
  injective (x x' : point ⟶ X) : pointImage x ∉ V → pointImage x' ∉ V → x ≫ p = x' ≫ p → x = x'
  /-- Points off `W` are images of points off `V`. -/
  surjective (y : point ⟶ Y) : pointImage y ∉ W → ∃ x : point ⟶ X, x ≫ p = y ∧ pointImage x ∉ V

variable {p} [IsAlgClosed k]

omit [∀ X, Category.{w} (H X)] [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)]
  [∀ X, Preadditive (H X)] [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive]
  [∀ X, Pretriangulated (H X)] in
/-- A map injective on the rational points off `V` is a bijection to those in their image. -/
theorem isBijectiveOff_of_image
    (hW : (W : Set Y.obj.left)ᶜ = toSchemeHom p '' (V : Set X.obj.left)ᶜ)
    (hinj : ∀ x x' : point ⟶ X, pointImage x ∉ V → pointImage x' ∉ V →
      toSchemeHom p (pointImage x) = toSchemeHom p (pointImage x') → x = x') :
    IsBijectiveOff p V W where
  le z hz := by_contra fun h => (hW.ge ⟨z, h, rfl⟩) hz
  injective x x' hx hx' h := hinj x x' hx hx' (congrArg pointImage h)
  surjective y hy := by
    obtain ⟨z, hz, hzy⟩ := hW.le hy
    have : JacobsonSpace X.obj.left := LocallyOfFiniteType.jacobsonSpace X.obj.hom
    have hc : IsClosed ({pointImage y} : Set Y.obj.left) := by
      have h := (toSchemeHom y).isClosedEmbedding.isClosed_range
      rwa [Set.range_unique] at h
    obtain ⟨z', ⟨hz', hzy'⟩, hzc⟩ := nonempty_inter_closedPoints
      (Z := (V : Set X.obj.left)ᶜ ∩ toSchemeHom p ⁻¹' {pointImage y}) ⟨z, hz, hzy⟩
      (V.isOpen.isClosed_compl.inter (hc.preimage (toSchemeHom p).continuous)).isLocallyClosed
    obtain ⟨x, rfl⟩ := exists_pointImage_eq z' hzc
    refine ⟨x, ObjectProperty.hom_ext _ (Over.OverMorphism.ext (ext_of_apply_closedPoint_eq
      Y.obj.hom (Over.w (x ≫ p).hom) (Over.w y.hom) ?_)), hz'⟩
    exact (congrArg (toSchemeHom (x ≫ p)) (Subsingleton.elim _ _)).trans
      (hzy'.trans (congrArg (toSchemeHom y) (Subsingleton.elim _ _)))

variable [Smooth (toSchemeHom p)] (hp : IsBijectiveOff p V W)

include hp

omit [∀ X, Category.{w} (H X)] [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)]
  [∀ X, Preadditive (H X)] [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive]
  [∀ X, Pretriangulated (H X)] in
/-- The diagonal covers the points of the fibre product over two points off `V`. -/
theorem IsBijectiveOff.mem_or_mem_range {γ : X ⟶ pullbackVariety p p}
    (h₁ : γ ≫ pullbackFst p p = 𝟙 X) (h₂ : γ ≫ pullbackSnd p p = 𝟙 X)
    (t : (pullbackVariety p p).obj.left) :
    t ∈ toSchemeHom (pullbackSnd p p) ⁻¹ᵁ V ⊔ toSchemeHom (pullbackFst p p) ⁻¹ᵁ V ∨
      t ∈ Set.range (toSchemeHom γ) := by
  by_contra! ht
  have := isClosedImmersion_of_comp_eq_id h₁
  let D := toSchemeHom (pullbackSnd p p) ⁻¹ᵁ V ⊔ toSchemeHom (pullbackFst p p) ⁻¹ᵁ V
  have : JacobsonSpace (pullbackVariety p p).obj.left :=
    LocallyOfFiniteType.jacobsonSpace (pullbackVariety p p).obj.hom
  obtain ⟨t', ⟨hD, hγ⟩, hc⟩ := nonempty_inter_closedPoints
    (Z := (D : Set (pullbackVariety p p).obj.left)ᶜ ∩ (Set.range (toSchemeHom γ))ᶜ) ⟨t, ht⟩
    (D.isOpen.isClosed_compl.isLocallyClosed.inter
      (toSchemeHom γ).isClosedEmbedding.isClosed_range.isOpen_compl.isLocallyClosed)
  obtain ⟨x, rfl⟩ := exists_pointImage_eq t' hc
  have hx := hp.injective (x ≫ pullbackFst p p) (x ≫ pullbackSnd p p) (fun h => hD (Or.inr h))
    (fun h => hD (Or.inl h)) (by rw [Category.assoc, Category.assoc, pullback_condition])
  have hγx : toSchemeHom x = toSchemeHom (x ≫ pullbackFst p p) ≫ toSchemeHom γ :=
    (isPullback_pullbackVariety p p).hom_ext
      (congrArg toSchemeHom (show x ≫ pullbackFst p p =
        ((x ≫ pullbackFst p p) ≫ γ) ≫ pullbackFst p p by
          rw [Category.assoc _ γ, h₁, Category.comp_id]))
      (congrArg toSchemeHom (show x ≫ pullbackSnd p p =
        ((x ≫ pullbackFst p p) ≫ γ) ≫ pullbackSnd p p by
          rw [Category.assoc _ γ, h₂, Category.comp_id, hx]))
  exact hγ ⟨_, (congrArg (fun f => f default) hγx).symm⟩

/-- **The equivalence.** If `p` is a bijection from the points off `V` to those off `W` and has
adjoint images, the direct image and the supported part of the inverse image are inverse to each
other on the objects vanishing on `V` and on `W`. -/
theorem IsBijectiveOff.nonempty_isos (adj : O.push p ⊣ O.pull p)
    (hclosed : ∀ {T : SmoothVariety k} (γ : X ⟶ T), IsClosedImmersion (toSchemeHom γ) →
      ∃ adj : O.push γ ⊣ O.pull γ, ∀ U : T.obj.left.Opens,
        (∀ t, t ∈ U ∨ t ∈ Set.range (toSchemeHom γ)) →
          ∀ M, O.vanishesOn T U M → IsIso (adj.counit.app M))
    (det : ∀ C : H Y, (∀ y : point ⟶ Y, IsZero ((O.pull y).obj C)) → IsZero C) :
    Nonempty ((O.vanishesOn X V).ι ⋙ O.push p ⋙ pullSupport O p V ≅
        (O.vanishesOn X V).ι) ∧
      Nonempty ((O.vanishesOn Y W).ι ⋙ pullSupport O p V ⋙ O.push p ≅
        (O.vanishesOn Y W).ι) := by
  obtain ⟨γ, h₁, h₂⟩ := exists_lift p p (𝟙 X) (𝟙 X) rfl
  obtain ⟨adjγ, hγ⟩ := hclosed γ (isClosedImmersion_of_comp_eq_id h₁)
  obtain ⟨i⟩ := nonempty_push_pull_support_iso O p (isPullback_pullbackVariety p p) h₂ h₁ adjγ
    (hγ _ (hp.mem_or_mem_range h₁ h₂))
  exact ⟨⟨i⟩, nonempty_pull_support_push_iso O p hp.le adj i det hp.surjective⟩

end Bijective

section Holonomic

open ClassicalLanglands DerivedGeometry

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) {X Y : SmoothVariety k} {p : X ⟶ Y}
  [Smooth (toSchemeHom p)] [IsProper (toSchemeHom p)] {V : X.obj.left.Opens}
  {W : Y.obj.left.Opens}

omit [Smooth (toSchemeHom p)] [IsProper (toSchemeHom p)] in
/-- The counit of a closed immersion is invertible at the objects vanishing off it. -/
theorem exists_closedAdj_isIso_counit {T : SmoothVariety k} (γ : X ⟶ T)
    (hγ : IsClosedImmersion (toSchemeHom γ)) :
    ∃ adj : P.holPush γ ⊣ P.holPull γ, ∀ U : T.obj.left.Opens,
      (∀ t, t ∈ U ∨ t ∈ Set.range (toSchemeHom γ)) →
        ∀ M, I.operations.vanishesOn T U M → IsIso (adj.counit.app M) := by
  obtain ⟨adj, hu⟩ := I.closedAdj γ hγ
  exact ⟨adj, isIso_counit_of_vanishesOn I γ adj⟩

/-- **The equivalence for holonomic complexes**, along a smooth proper map. -/
theorem IsBijectiveOff.nonempty_holonomic_isos (hp : IsBijectiveOff p V W) :
    Nonempty ((I.operations.vanishesOn X V).ι ⋙ I.operations.push p ⋙
        pullSupport I.operations p V ≅ (I.operations.vanishesOn X V).ι) ∧
      Nonempty ((I.operations.vanishesOn Y W).ι ⋙ pullSupport I.operations p V ⋙
        I.operations.push p ≅ (I.operations.vanishesOn Y W).ι) :=
  hp.nonempty_isos (H := fun X : SmoothVariety k => Hol.{w} X) I.operations
    ((I.operations.bangAdj p).ofNatIsoLeft (nonempty_holBang_iso_holPush P p).some)
    (exists_closedAdj_isIso_counit I)
    fun _ => isZero_of_isZero_pull P

end Holonomic

end SatakeTheory

end
