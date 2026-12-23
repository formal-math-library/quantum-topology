/-
The ribbon structure of the category of a quantum group, from the braiding and the twist of
the R-matrix.
-/
import Canon.Lemmas.Tilting.Ribbon.Braided
import Canon.Lemmas.Tilting.QuantumGroupFusion
import Canon.Lemmas.TensorCat.GaussSum
import Canon.Lemmas.TensorCat.QuotientRibbon
import Canon.Lemmas.TensorCat.QuotientRibbonTrace
import Canon.Lemmas.TensorCat.QuotientExactPairing
import Canon.TensorCat.QuotientBraided
import Canon.TensorCat.QuotientPivotal
import Canon.Tilting.QuantumGroupRibbon

/-!
# The ribbon category of a quantum group

For a Cartan datum of finite type the tilting modules are closed under tensor products and
duals, and the braiding and the twist of the R-matrix make them a ribbon category, whose
quotient by negligible morphisms is again one.  So a braiding and an automorphism `θ` of the
identity functor of the category of the quantum group are its ribbon structure
(`Tilting.quantumGroupCategory.IsRMatrixRibbon`) as soon as they are the classes of the
braidings and the twists of the R-matrix
(`Tilting.quantumGroupCategory.isRMatrixRibbon_of_forall`).
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe v u

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type v} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  [Algebra ℚ k] (s : kˣ)

/-- For a Cartan datum of finite type, a braiding and an automorphism `θ` of the identity
functor of the category of the quantum group that are the classes of the braidings and the
twists of the R-matrix are its ribbon structure. -/
theorem quantumGroupCategory.isRMatrixRibbon_of_forall
    [b : BraidedCategory (quantumGroupCategory C (s ^ C.index))]
    {θ : 𝟭 (quantumGroupCategory C (s ^ C.index)) ≅ 𝟭 (quantumGroupCategory C (s ^ C.index))}
    (hC : C.IsFiniteType)
    (h : ∀ w : List I, C.IsLongestWord w →
      ∀ X Y : (quantumGroupCategory.tilting C (s ^ C.index)).FullSubcategory,
        (∃ c : X ⊗ Y ⟶ Y ⊗ X, c.hom.1 = RestrictedUq.braiding C s X.obj.ρ Y.obj.ρ w ∧
          (β_ ((quantumGroupCategory.functor C (s ^ C.index)).obj X)
            ((quantumGroupCategory.functor C (s ^ C.index)).obj Y)).hom =
              (quantumGroupCategory.functor C (s ^ C.index)).map c) ∧
        ∃ t : X ⟶ X, t.hom.1 = RestrictedUq.twist C s X.obj.ρ w ∧
          θ.hom.app ((quantumGroupCategory.functor C (s ^ C.index)).obj X) =
            (quantumGroupCategory.functor C (s ^ C.index)).map t) :
    quantumGroupCategory.IsRMatrixRibbon C s θ := by
  obtain ⟨w, hw⟩ := hC.exists_isLongestWord
  refine ⟨w, hw, fun X Y => ?_⟩
  obtain ⟨⟨c, hc, ec⟩, t, ht, et⟩ := h w hw X Y
  refine ⟨ec.trans (congrArg (quantumGroupCategory.functor C (s ^ C.index)).map ?_),
    et.trans (congrArg (quantumGroupCategory.functor C (s ^ C.index)).map ?_)⟩
  · exact ObjectProperty.hom_ext _ (Hopf.FDRep.hom_ext hc)
  · exact ObjectProperty.hom_ext _ (Hopf.FDRep.hom_ext ht)

variable {C s} in
/-- Only a Cartan datum of finite type has a braiding and a twist of the R-matrix. -/
theorem quantumGroupCategory.IsRMatrixRibbon.isFiniteType
    [b : BraidedCategory (quantumGroupCategory C (s ^ C.index))]
    {θ : 𝟭 (quantumGroupCategory C (s ^ C.index)) ≅ 𝟭 (quantumGroupCategory C (s ^ C.index))}
    (hθ : quantumGroupCategory.IsRMatrixRibbon C s θ) : C.IsFiniteType :=
  let ⟨w, hw, _⟩ := hθ
  (C.exists_isLongestWord_iff).1 ⟨w, hw⟩

variable {C s} in
/-- The choice of the word is harmless: along every reduced word of the longest element the
braiding of the classes of two objects is the class of a homomorphism that acts as the R-matrix
followed by the exchange of the factors, and the component of `θ` is the class of one that acts
as the inverse of the ribbon element. -/
theorem quantumGroupCategory.IsRMatrixRibbon.forall_isLongestWord
    [b : BraidedCategory (quantumGroupCategory C (s ^ C.index))]
    {θ : 𝟭 (quantumGroupCategory C (s ^ C.index)) ≅ 𝟭 (quantumGroupCategory C (s ^ C.index))}
    (hθ : quantumGroupCategory.IsRMatrixRibbon C s θ) (w : List I) (hw : C.IsLongestWord w)
    (X Y : (quantumGroupCategory.tilting C (s ^ C.index)).FullSubcategory) :
    (∃ c : X ⊗ Y ⟶ Y ⊗ X, c.hom.1 = RestrictedUq.braiding C s X.obj.ρ Y.obj.ρ w ∧
      (β_ ((quantumGroupCategory.functor C (s ^ C.index)).obj X)
        ((quantumGroupCategory.functor C (s ^ C.index)).obj Y)).hom =
          (quantumGroupCategory.functor C (s ^ C.index)).map c) ∧
    ∃ t : X ⟶ X, t.hom.1 = RestrictedUq.twist C s X.obj.ρ w ∧
      θ.hom.app ((quantumGroupCategory.functor C (s ^ C.index)).obj X) =
        (quantumGroupCategory.functor C (s ^ C.index)).map t := by
  obtain ⟨w₀, hw₀, h⟩ := hθ
  have hX := quantumGroupCategory.isTypeOne_of_tilting C _ X.property
  have hY := quantumGroupCategory.isTypeOne_of_tilting C _ Y.property
  exact ⟨⟨_, RestrictedUq.braiding_eq_of_isLongestWord C s hX hY hw₀ hw, (h X Y).1⟩,
    _, RestrictedUq.twist_eq_of_isLongestWord C s hX hw₀ hw, (h X Y).2⟩

/-- The ribbon structure of the R-matrix satisfies the axioms of a ribbon category: the category
of the quantum group has duals, the classes of the dual representations, for which `θ` is a
ribbon structure of the braiding. -/
theorem quantumGroupCategory.IsRMatrixRibbon.exists_isRibbon
    [b : BraidedCategory (quantumGroupCategory C (s ^ C.index))]
    {θ : 𝟭 (quantumGroupCategory C (s ^ C.index)) ≅ 𝟭 (quantumGroupCategory C (s ^ C.index))}
    (hθ : quantumGroupCategory.IsRMatrixRibbon C s θ) :
    ∃ _ : RightRigidCategory (quantumGroupCategory C (s ^ C.index)), TensorCat.IsRibbon θ := by
  have hC := hθ.isFiniteType
  have h := hθ.forall_isLongestWord
  clear hθ
  have : Fact C.IsFiniteType := ⟨hC⟩
  have hT := quantumGroupCategory.tilting_eq_isTilting_of_isFiniteType C (s ^ C.index) hC
  have hd : ∀ M, quantumGroupCategory.tilting C (s ^ C.index) M →
      quantumGroupCategory.tilting C (s ^ C.index) Mᘁ := by
    rw [hT]
    exact fun _ h => isTilting_rightDual C (s ^ C.index) hC h
  have : Fact (∀ M, quantumGroupCategory.tilting C (s ^ C.index) M →
      quantumGroupCategory.tilting C (s ^ C.index) Mᘁ) := ⟨hd⟩
  obtain ⟨w, hw⟩ := hC.exists_isLongestWord
  have hP : ∀ M, quantumGroupCategory.tilting C (s ^ C.index) M → RestrictedUq.IsTypeOne M.ρ := by
    rw [hT]
    exact fun _ h => h.1
  let _ := RestrictedUq.braidedCategoryOfIsLongestWord C s
    (quantumGroupCategory.tilting C (s ^ C.index)) hP hw
  have hq := (RestrictedUq.isRibbon_pivotalTwist C s
    (quantumGroupCategory.tilting C (s ^ C.index)) hP hw).quotient
    (quantumGroupCategory.negligible C (s ^ C.index))
  have hθ : θ = TensorIdeal.Quotient.natIsoId (quantumGroupCategory.negligible C (s ^ C.index))
      (TensorCat.pivotalTwist _ pivotalIso pivotalIso_naturality) := by
    ext X
    obtain ⟨t, ht, e⟩ := (h w hw X.as X.as).2
    refine e.trans (congrArg (quantumGroupCategory.functor C (s ^ C.index)).map ?_)
    ext : 1
    apply Hopf.FDRep.hom_ext
    rw [ht]
    exact (RestrictedUq.pivotalTwist_hom_app_hom_val C s _ w (fun _ => rfl) X.as).symm
  have hb : TensorIdeal.Quotient.braidedCategory
      (quantumGroupCategory.negligible C (s ^ C.index)) = b :=
    BraidedCategory.eq_of_braiding_eq _ _ fun X Y => by
      obtain ⟨c, hc, e⟩ := (h w hw X.as Y.as).1
      apply Iso.ext
      refine (congrArg (quantumGroupCategory.functor C (s ^ C.index)).map ?_).trans e.symm
      ext : 1
      apply Hopf.FDRep.hom_ext
      exact hc.symm
  subst hb hθ
  exact ⟨(quantumGroupCategory.negligible C (s ^ C.index)).quotientRightRigid, hq⟩

end Tilting
