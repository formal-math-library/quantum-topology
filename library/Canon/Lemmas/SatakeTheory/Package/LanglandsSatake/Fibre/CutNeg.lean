import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.CutClass

/-!
# The cut at the opposite function

A function and its opposite are invertible on the same open, where their logarithmic derivatives
agree, so their cuts agree through an isomorphism of the targets. An involution of the parameters
that changes the sign of a coordinate compares cuts in this way.

## Main results

* `LanglandsSatake.logDerivative_neg`: `P (log (-g)) = P (log g)`.
* `LanglandsSatake.cutClass_comp_eq`: a map of sequences carries the cut to the cut.
* `LanglandsSatake.exists_cutTarget_iso_of_eq_neg`: the comparison of the cuts.
-/

noncomputable section

universe w v u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement SheafOfModules Abelian

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] sectionsAlgebra stalkFunctionModule sectionOperatorsRing

set_option backward.isDefEq.respectTransparency false

/-- The logarithmic derivative does not see the sign. -/
theorem logDerivative_neg {k A : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A] (g : Aˣ)
    (P : differentialOperators k A) : logDerivative (-g) P = logDerivative g P := by
  have h : (2 : k) • logDerivative (-1 : Aˣ) P = 0 := by
    rw [two_smul, ← logDerivative_mul, neg_one_mul, neg_neg, logDerivative_one_eq_zero]
  rw [← neg_one_mul g, logDerivative_mul, (smul_eq_zero_iff_right two_ne_zero).1 h, zero_add]

/-- A map of the sequences over the identity carries the cut to the cut. -/
theorem cutClass_comp_eq {M : Type u} [Category.{v} M] [Abelian M] [HasExt.{w} M]
    {P₁ P₂ C Q₁ Q₂ C' : M ⥤ M} {i : P₁ ⟶ P₂} {p : P₂ ⟶ 𝟭 M}
    {z : ∀ K, i.app K ≫ p.app K = 0} {i' : Q₁ ⟶ Q₂} {p' : Q₂ ⟶ 𝟭 M}
    {z' : ∀ K, i'.app K ≫ p'.app K = 0}
    (hP : ∀ K, (ShortComplex.mk (i.app K) (p.app K) (z K)).ShortExact) (π : P₁ ⟶ C)
    (hQ : ∀ K, (ShortComplex.mk (i'.app K) (p'.app K) (z' K)).ShortExact) (π' : Q₁ ⟶ C')
    (K : M) (t₁ : P₁.obj K ⟶ Q₁.obj K) (t₂ : P₂.obj K ⟶ Q₂.obj K) (t : C.obj K ⟶ C'.obj K)
    (hi : i.app K ≫ t₂ = t₁ ≫ i'.app K) (hp : t₂ ≫ p'.app K = p.app K)
    (hπ : π.app K ≫ t = t₁ ≫ π'.app K) :
    (cutClass hP π K).comp (Ext.mk₀ t) (add_zero 1) = cutClass hQ π' K := by
  have h := (ShortComplex.ShortExact.extClass_naturality (hP K) (hQ K)
    { τ₁ := t₁, τ₂ := t₂, τ₃ := 𝟙 _
      comm₁₂ := hi.symm, comm₂₃ := hp.trans (Category.comp_id _).symm }).trans (Ext.mk₀_id_comp _)
  rw [cutClass, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, hπ, ← Ext.mk₀_comp_mk₀,
    ← Ext.comp_assoc_of_third_deg_zero]
  exact congrArg (fun y => Ext.comp y (Ext.mk₀ (π'.app K)) (add_zero 1)) h

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- **The extensions from equal opens agree**, with their units and their sections: an isomorphism
after which a map reads as followed by the restriction. -/
theorem exists_extendFromOpen_iso {D D' : X.left.Opens} (h : D = D') :
    ∃ a : (extendFromOpen D (differentialOperatorSheaf X)).obj (structureModule X) ≅
        (extendFromOpen D' (differentialOperatorSheaf X)).obj (structureModule X),
      (extendFromOpenUnit D (differentialOperatorSheaf X)).app (structureModule X) ≫ a.hom =
          (extendFromOpenUnit D' (differentialOperatorSheaf X)).app (structureModule X) ∧
        ∀ {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (f : M ⟶
          (extendFromOpen D (differentialOperatorSheaf X)).obj (structureModule X))
          {W : X.left.Opens} (P : M.val.obj (op W)), (f ≫ a.hom).val.app (op W) P =
            restrictSections X (inf_le_inf_right W h.ge) (f.val.app (op W) P) := by
  subst h
  exact ⟨Iso.refl _, Category.comp_id _,
    fun f W P => (restrictSections_self X _ (f.val.app (op W) P)).symm⟩

variable [CharZero k] {s s' : Γ(X.left, ⊤)} (hs : s' = -s)

include hs

omit [CharZero k] in
/-- Opposite functions are invertible on the same open. -/
theorem basicOpen_eq_of_eq_neg : X.left.basicOpen s' = X.left.basicOpen s := by
  subst hs
  rw [← neg_one_mul s, Scheme.basicOpen_mul,
    Scheme.basicOpen_of_isUnit _ isUnit_one.neg, inf_eq_right]
  exact le_top

/-- **The extensions of `O` agree**, with their inclusions and quotients. -/
theorem exists_localExtension_iso_of_eq_neg :
    ∃ (a : localFunctions s' ≅ localFunctions s) (b : localExtension s' ⟶ localExtension s),
      localFunctionsUnit s' ≫ a.hom = localFunctionsUnit s ∧
      localExtensionInclusion s' ≫ b = a.hom ≫ localExtensionInclusion s ∧
      b ≫ localExtensionEvaluation s = localExtensionEvaluation s' := by
  have hD := basicOpen_eq_of_eq_neg hs
  obtain ⟨a, hau, haf⟩ : ∃ a : localFunctions s' ≅ localFunctions s,
      localFunctionsUnit s' ≫ a.hom = localFunctionsUnit s ∧
        ∀ {W : X.left.Opens} (P : (augmentationIdeal X).val.obj (op W)),
          (logLocal s' ≫ a.hom).val.app (op W) P =
            restrictSections X (inf_le_inf_right W hD.ge) ((logLocal s').val.app (op W) P) :=
    (exists_extendFromOpen_iso hD).elim fun a h => ⟨a, h.1, fun P => h.2 (logLocal s') P⟩
  have hlog : logLocal s' ≫ a.hom = logLocal s := by
    refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext
      (LinearMap.ext fun P => ?_))
    refine (haf P).trans ?_
    refine eq_of_restrict_affine (W := X.left.basicOpen s ⊓ W.unop) fun V hV => ?_
    refine (restrictSections_restrictSections X _ hV _).trans ?_
    refine (restrict_logLocal s' P V _).trans (Eq.trans ?_ (restrict_logLocal s P V hV).symm)
    rw [logValue, logValue, ← logDerivative_neg (cutUnit s _)]
    refine congrArg (fun g => logDerivative g _) (Units.ext ?_)
    subst hs
    exact map_neg _ s
  refine ⟨a, pushout.desc (a.hom ≫ localExtensionInclusion s)
    (pushout.inr (logLocal s) (augmentationInclusion X)) ?_, ?_, pushout.inl_desc .., ?_⟩
  · rw [← Category.assoc, hlog]
    exact pushout.condition
  · exact hau
  · refine pushout.hom_ext ?_ ?_
    · rw [pushout.inl_desc_assoc, Category.assoc]
      exact (congrArg (a.hom ≫ ·) (localSequence s).zero).trans
        (comp_zero.trans (localSequence s').zero.symm)
    · rw [pushout.inr_desc_assoc, localExtensionEvaluation, localExtensionEvaluation,
        pushout.inr_desc, pushout.inr_desc]

variable [Smooth X.hom] [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- **The cuts at opposite functions agree**, through an isomorphism of their targets. -/
theorem exists_cutTarget_iso_of_eq_neg :
    ∃ κ : cutTarget s' ≅ cutTarget s, ∀ K,
      (cut s' K).comp (Ext.mk₀ (κ.hom.app K)) (add_zero 1) = cut.{w} s K := by
  obtain ⟨a, b, hu, hi, hp⟩ := exists_localExtension_iso_of_eq_neg hs
  let c : localQuotient s' ≅ localQuotient s :=
    cokernel.mapIso _ _ (Iso.refl _) a (by rw [Iso.refl_hom, Category.id_comp]; exact hu)
  refine ⟨(tensorFunctor X).flip.mapIso c, fun K => ?_⟩
  refine cutClass_comp_eq (shortExact_localisationSequence s') (cutProjection s')
    (shortExact_localisationSequence s) (cutProjection s) K
    (((tensorFunctor X).obj K).map a.hom) (((tensorFunctor X).obj K).map b) _ ?_ ?_ ?_
  · change ((tensorFunctor X).obj K).map _ ≫ _ = _ ≫ ((tensorFunctor X).obj K).map _
    rw [← Functor.map_comp, hi, Functor.map_comp]
  · change _ ≫ ((tensorFunctor X).obj K).map _ ≫ _ = ((tensorFunctor X).obj K).map _ ≫ _
    rw [← Functor.map_comp_assoc, hp]
  · change ((tensorFunctor X).obj K).map _ ≫ ((tensorFunctor X).obj K).map _ =
      ((tensorFunctor X).obj K).map _ ≫ ((tensorFunctor X).obj K).map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ (cokernel.π_desc _ _ _)

end SatakePackage.LanglandsSatake

end
