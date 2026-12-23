/-
The ribbon structure of the category of tilting modules in terms of the R-matrix and of the
ribbon element.
-/
import Canon.Lemmas.Tilting.Ribbon.RootStructure

/-!
# The ribbon structure of the tilting modules and the ribbon element

`Tilting.IsRibbonStructure C s c θ` asks that the isomorphisms `c X Y` be the braiding of the
R-matrix and that `θ` be the curl that they make with the pivotal structure of `K_{2ρ}`.  This
file shows that these data form a ribbon category, in which `θ` acts as the inverse of the
ribbon element.  The lemmas on a braided category apply to the structure formed by its braiding
and `θ`.

* `Tilting.IsRibbonStructure.exists_braidedCategory_isRibbon`: `c` is the braiding of a braided
  category in which `θ` is a ribbon structure: a twist compatible with duals;
* `Tilting.IsRibbonStructure.braiding_hom_val`: the braiding is, along every reduced word of the
  longest element, the action of the R-matrix followed by the exchange of the factors;
* `Tilting.IsRibbonStructure.eq_pivotalTwist`: the twist is the twist of the pivotal structure;
* `Tilting.isRibbon_pivotalTwist_of_braiding`: for a braiding that is the braiding of the
  R-matrix, the twist of the pivotal structure is a ribbon structure;
* `Tilting.IsRibbonStructure.isRibbon`: the twist of the ribbon structure is a ribbon structure
  of the braided category with duals;
* `Tilting.IsRibbonStructure.twist_hom_val`: it acts on every tilting module as the inverse of
  the ribbon element, `RestrictedUq.twist`;
* `Tilting.isRibbonStructure_iff_forall_isLongestWord`: a braiding and an automorphism of the
  identity functor are the ribbon structure exactly when they act as `RestrictedUq.braiding` and
  `RestrictedUq.twist` along every reduced word of the longest element.
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe v u

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type v} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  [Algebra ℚ k] (s : kˣ) [Fact C.IsFiniteType]
  [BraidedCategory (isTilting C (s ^ C.index)).FullSubcategory]
  {θ : 𝟭 (isTilting C (s ^ C.index)).FullSubcategory ≅
    𝟭 (isTilting C (s ^ C.index)).FullSubcategory}

variable {C s} in
/-- The braiding of two tilting modules in the ribbon structure is, along every reduced word of
the longest element, the action of the R-matrix followed by the exchange of the factors. -/
theorem IsRibbonStructure.braiding_hom_val (h : IsRibbonStructure C s (fun X Y => β_ X Y) θ)
    {w : List I} (hw : C.IsLongestWord w) (X Y : (isTilting C (s ^ C.index)).FullSubcategory) :
    (β_ X Y).hom.hom.1 = RestrictedUq.braiding C s X.obj.ρ Y.obj.ρ w :=
  h.hom_val hw X Y

variable {C s} in
/-- The twist of the ribbon structure of the tilting modules is the twist of the pivotal
structure of `K_{2ρ}` of the braided pivotal category of tilting modules. -/
theorem IsRibbonStructure.eq_pivotalTwist
    (h : IsRibbonStructure C s (fun X Y => β_ X Y) θ) :
    θ = TensorCat.pivotalTwist (isTilting C (s ^ C.index)).FullSubcategory
      pivotalIso pivotalIso_naturality := by
  ext X
  rw [h.2 X, TensorCat.pivotalTwist_hom_app_eq_rightPartialTrace]
  rfl

variable {C s} in
/-- The twist of the ribbon structure of the tilting modules acts on every tilting module as the
inverse of the ribbon element, along every reduced word of the longest element. -/
theorem IsRibbonStructure.twist_hom_val (h : IsRibbonStructure C s (fun X Y => β_ X Y) θ)
    {w : List I} (hw : C.IsLongestWord w) (X : (isTilting C (s ^ C.index)).FullSubcategory) :
    (θ.hom.app X).hom.1 = RestrictedUq.twist C s X.obj.ρ w := by
  rw [h.eq_pivotalTwist]
  exact RestrictedUq.pivotalTwist_hom_app_hom_val C s (isTilting C (s ^ C.index)) w
    (fun X => h.braiding_hom_val hw X X) X

/-- When the braiding of the category of tilting modules is the braiding of the R-matrix along
every reduced word of the longest element, the twist of the pivotal structure of `K_{2ρ}` is a
ribbon structure: it is a twist, and its component at the dual of a tilting module is the dual
of its component at the module. -/
theorem isRibbon_pivotalTwist_of_braiding
    (hβ : ∀ w : List I, C.IsLongestWord w →
      ∀ X Y : (isTilting C (s ^ C.index)).FullSubcategory,
        (β_ X Y).hom.hom.1 = RestrictedUq.braiding C s X.obj.ρ Y.obj.ρ w) :
    TensorCat.IsRibbon (TensorCat.pivotalTwist (isTilting C (s ^ C.index)).FullSubcategory
      pivotalIso pivotalIso_naturality) := by
  obtain ⟨w, hw⟩ := (Fact.out : C.IsFiniteType).exists_isLongestWord
  refine ⟨TensorCat.isTwist_pivotalTwist _, fun X => ?_⟩
  apply ObjectProperty.hom_ext
  apply Hopf.FDRep.hom_ext
  rw [RestrictedUq.pivotalTwist_hom_app_hom_val C s (isTilting C (s ^ C.index)) w
    (fun X => hβ w hw X X) Xᘁ]
  refine (Hopf.FDRep.rightAdjointMate_val _).trans ?_
  rw [RestrictedUq.pivotalTwist_hom_app_hom_val C s (isTilting C (s ^ C.index)) w
    (fun X => hβ w hw X X) X]
  exact (RestrictedUq.twist_dualRep C s X.property.1 hw).symm

/-- When the braiding of the category of tilting modules is the braiding of the R-matrix along
every reduced word of the longest element, the twist of the pivotal structure of `K_{2ρ}`
completes it to the ribbon structure. -/
theorem isRibbonStructure_pivotalTwist
    (hβ : ∀ w : List I, C.IsLongestWord w →
      ∀ X Y : (isTilting C (s ^ C.index)).FullSubcategory,
        (β_ X Y).hom.hom.1 = RestrictedUq.braiding C s X.obj.ρ Y.obj.ρ w) :
    IsRibbonStructure C s (fun X Y => β_ X Y)
      (TensorCat.pivotalTwist (isTilting C (s ^ C.index)).FullSubcategory
        pivotalIso pivotalIso_naturality) :=
  IsRibbonStructure.index_iff.2
    ⟨hβ, fun X => by rw [TensorCat.pivotalTwist_hom_app_eq_rightPartialTrace]; rfl⟩

variable {C s} in
/-- The ribbon structure of the tilting modules satisfies the axioms of a ribbon category: its
twist is a twist for its braiding and commutes with duality. -/
theorem IsRibbonStructure.isRibbon (h : IsRibbonStructure C s (fun X Y => β_ X Y) θ) :
    TensorCat.IsRibbon θ := by
  rw [h.eq_pivotalTwist]
  exact isRibbon_pivotalTwist_of_braiding C s fun _ hw => h.braiding_hom_val hw

/-- A braiding of the category of tilting modules and an automorphism `θ` of its identity
functor are the ribbon structure exactly when, along every reduced word of the longest element,
the braiding of two tilting modules is the action of the R-matrix followed by the exchange of
the factors and the component of `θ` at a tilting module is the action of the inverse of the
ribbon element: the axioms of a ribbon category follow. -/
theorem isRibbonStructure_iff_forall_isLongestWord :
    IsRibbonStructure C s (fun X Y => β_ X Y) θ ↔
      ∀ w : List I, C.IsLongestWord w →
        ∀ X Y : (isTilting C (s ^ C.index)).FullSubcategory,
          (∀ t : TensorProduct k X.obj.V Y.obj.V,
            (β_ X Y).hom.hom t = RestrictedUq.braiding C s X.obj.ρ Y.obj.ρ w t) ∧
          ∀ x : X.obj.V, (θ.hom.app X).hom x = RestrictedUq.twist C s X.obj.ρ w x := by
  constructor
  · intro h w hw X Y
    exact ⟨fun t => congrFun (congrArg DFunLike.coe (h.braiding_hom_val hw X Y)) t,
      fun x => congrFun (congrArg DFunLike.coe (h.twist_hom_val hw X)) x⟩
  · intro h
    have hβ : ∀ w : List I, C.IsLongestWord w →
        ∀ X Y : (isTilting C (s ^ C.index)).FullSubcategory,
          (β_ X Y).hom.hom.1 = RestrictedUq.braiding C s X.obj.ρ Y.obj.ρ w :=
      fun w hw X Y => LinearMap.ext fun t => (h w hw X Y).1 t
    have h0 := isRibbonStructure_pivotalTwist C s hβ
    obtain ⟨w, hw⟩ := (Fact.out : C.IsFiniteType).exists_isLongestWord
    have e : θ = TensorCat.pivotalTwist (isTilting C (s ^ C.index)).FullSubcategory
      pivotalIso pivotalIso_naturality := by
      ext X
      apply Hopf.FDRep.hom_ext
      refine LinearMap.ext fun x => ((h w hw X X).2 x).trans ?_
      exact (congrFun (congrArg DFunLike.coe (h0.twist_hom_val hw X)) x).symm
    rw [e]
    exact h0

omit [BraidedCategory (isTilting C (s ^ C.index)).FullSubcategory] in
variable {C s} in
/-- The data of the ribbon structure make the tilting modules a ribbon category: the
isomorphisms `c X Y` are the braiding of a braided category, so they are natural and satisfy the
hexagon laws, and `θ` is a twist for it that is compatible with duals. -/
theorem IsRibbonStructure.exists_braidedCategory_isRibbon
    {c : ∀ X Y : (isTilting C (s ^ C.index)).FullSubcategory, X ⊗ Y ≅ Y ⊗ X}
    (h : IsRibbonStructure C s c θ) :
    ∃ b : BraidedCategory (isTilting C (s ^ C.index)).FullSubcategory,
      (∀ X Y, @BraidedCategory.braiding _ _ _ b X Y = c X Y) ∧
        @TensorCat.IsRibbon _ _ _ b _ θ := by
  obtain ⟨w, hw⟩ := (Fact.out : C.IsFiniteType).exists_isLongestWord
  let b : BraidedCategory (isTilting C (s ^ C.index)).FullSubcategory :=
    RestrictedUq.braidedCategoryOfIsLongestWord C s (isTilting C (s ^ C.index))
      (fun _ hM => hM.1) hw
  have e : (fun X Y => @BraidedCategory.braiding _ _ _ b X Y) = c := by
    funext X Y
    exact Iso.ext (ObjectProperty.hom_ext _ (Hopf.FDRep.hom_ext (h.hom_val hw X Y).symm))
  subst e
  exact ⟨b, fun _ _ => rfl, @IsRibbonStructure.isRibbon _ _ _ C _ _ _ s _ b θ h⟩

end Tilting
