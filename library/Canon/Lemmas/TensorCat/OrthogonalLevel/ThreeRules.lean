/-
A braided fusion category with the fusion rules of `SO(3)` at level three is its own reverse.
-/
import Canon.Lemmas.DeligneProduct.Simples
import Canon.Lemmas.FSymbol.OfSimples
import Canon.Lemmas.DeligneProduct.FirstVariable
import Canon.Lemmas.TensorCat.ModularDeligneProduct
import Canon.Lemmas.TensorCat.OrthogonalLevel.SelfReverse
import Canon.Lemmas.TensorCat.OrthogonalLevel.ThreeLabels
import Canon.Lemmas.TensorCat.WittGroup.Superization
import Canon.Lemmas.TensorCat.WittGroup.SuperVecEmbedding

/-!
# Categories with the fusion rules of `SO(3)` at level three

Let `D` have four simple objects `W 0 ≅ 𝟙, …, W 3` with the fusion rule `vectorRule` of `W 1`.
The products `W a ⊠ 𝟙` and `W a ⊠ ψ` in `D ⊠ sVec` are labelled by the completed label set of
`O(3)` at level three, with `W 1 ⊠ ψ` in the place of the one-box diagram, and `D` is the even
part.

* `TensorCat.OrthogonalLevel.finrank_hom_prod`: morphisms between the products;
* `TensorCat.OrthogonalLevel.exists_labelling_of_rules`: the labelling of the products;
* `TensorCat.OrthogonalLevel.isBraidedEquivalent_revBraided_of_rules`: `D` is braided equivalent
  to its reverse.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TubaWenzl CategoryTheory.Semisimple

universe u u₁

noncomputable section

namespace TensorCat.OrthogonalLevel

/-- The two simple super vector spaces: the unit and the odd line. -/
def line (e : Bool) : (SuperVec ℂ).1 :=
  if e then SuperVec.fermionLine ℂ else 𝟙_ (SuperVec ℂ).1

/-- The two lines are simple. -/
theorem simple_line (e : Bool) : Simple (line e) := by
  have := SuperVec.isFusion ℂ
  have h1 : Simple (𝟙_ (SuperVec ℂ).1) := IsFusion.simple_unit ℂ _
  cases e
  · exact h1
  · obtain ⟨t⟩ := SuperVec.nonempty_fermionLine_tensor_iso_unit ℂ
    exact simple_of_tensor_self_iso_unit ℂ t

/-- The two lines are not isomorphic. -/
theorem eq_of_nonempty_line_iso {e f : Bool} (h : Nonempty (line e ≅ line f)) : e = f := by
  have := SuperVec.isFusion ℂ
  have h1 : Simple (𝟙_ (SuperVec ℂ).1) := IsFusion.simple_unit ℂ _
  have key : ∀ i : 𝟙_ (SuperVec ℂ).1 ≅ SuperVec.fermionLine ℂ, False := fun i =>
    id_nonzero (𝟙_ (SuperVec ℂ).1) (by
      rw [← i.hom_inv_id, SuperVec.hom_unit_fermionLine_eq_zero ℂ i.hom, zero_comp])
  obtain ⟨i⟩ := h
  cases e <;> cases f
  · rfl
  · exact (key i).elim
  · exact (key i.symm).elim
  · rfl

/-- Tensoring with the odd line changes the sign. -/
theorem nonempty_line_tensor_iso (e : Bool) : Nonempty (line e ⊗ line true ≅ line (!e)) := by
  cases e
  · exact ⟨λ_ _⟩
  · exact SuperVec.nonempty_fermionLine_tensor_iso_unit ℂ

attribute [local instance] matCompletionLinear

variable {D : Type u} [Category.{0} D] [Preadditive D] [Linear ℂ D]

/-- The dimension of a space of morphisms between products is the product of the dimensions. -/
theorem finrank_hom_prod {P : Type*} [Category P] [Preadditive P] [Linear ℂ P]
    {T : D × (SuperVec ℂ).1 ⥤ P} (hT : IsDeligneProduct ℂ T) (X X' : D)
    (Y Y' : (SuperVec ℂ).1) :
    Module.finrank ℂ (T.obj (X, Y) ⟶ T.obj (X', Y')) =
      Module.finrank ℂ (X ⟶ X') * Module.finrank ℂ (Y ⟶ Y') := by
  obtain ⟨e, -⟩ := hT.exists_homEquiv X X' Y Y'
  rw [← e.finrank_eq, Module.finrank_tensorProduct]

variable [MonoidalCategory D] [BraidedCategory D] [IsFusion ℂ D]

omit [BraidedCategory D] in
/-- Every simple object of the product is one of the eight products. -/
theorem exists_iso_obj_of_simple {P : Type u₁} [Category.{0} P] [Preadditive P]
    [Linear ℂ P] [MonoidalCategory P] [BraidedCategory P] [IsFusion ℂ P]
    {T : D × (SuperVec ℂ).1 ⥤ P} [T.Monoidal]
    (hT : IsDeligneProduct ℂ T) (W : Fin 4 → D)
    (hsurj : ∀ Z : D, Simple Z → ∃ a, Nonempty (Z ≅ W a)) (Z : P) (hZ : Simple Z) :
    ∃ p : Fin 4 × Bool, Nonempty (Z ≅ T.obj (W p.1, line p.2)) := by
  have : IsFusion ℂ (SuperVec ℂ).1 := SuperVec.isFusion ℂ
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := D)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := D)
  let _ : RigidCategory D := IsMultitensor.rigidCategory ℂ D
  let _ : RigidCategory (SuperVec ℂ).1 := IsMultitensor.rigidCategory ℂ (SuperVec ℂ).1
  let _ : RigidCategory P := IsMultitensor.rigidCategory ℂ P
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := P)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := P)
  obtain ⟨X, Y, hX, hY, ⟨e⟩⟩ := (hT.simple_iff_exists_iso_obj Z).1 hZ
  obtain ⟨a, ⟨ea⟩⟩ := hsurj X hX
  have := hY
  rcases SuperVec.iso_unit_or_fermionLine_of_simple Y with h | h
  · exact ⟨(a, false), ⟨e ≪≫ T.mapIso (ea.prod h.some)⟩⟩
  · exact ⟨(a, true), ⟨e ≪≫ T.mapIso (ea.prod h.some)⟩⟩

omit [BraidedCategory D] in
/-- The eight products are labelled by the completed label set of `O(3)` at level three. -/
theorem exists_labelling_of_rules {P : Type u₁} [Category.{0} P] [Preadditive P]
    [Linear ℂ P] [MonoidalCategory P] [BraidedCategory P] [IsFusion ℂ P]
    (T : D × (SuperVec ℂ).1 ⥤ P) [T.Monoidal] (hT : IsDeligneProduct ℂ T)
    (W : Fin 4 → D) (hW : ∀ a, Simple (W a))
    (hinj : ∀ a b, Nonempty (W a ≅ W b) → a = b)
    (hsurj : ∀ Z : D, Simple Z → ∃ a, Nonempty (Z ≅ W a))
    (hunit : Nonempty (W 0 ≅ 𝟙_ D))
    (hrule : ∀ a c, Module.finrank ℂ (W c ⟶ W a ⊗ W 1) = if vectorRule a c then 1 else 0) :
    ∃ X : YoungDiagram → P, IsBoxRuleLabelling (completedLabels 3 3) X ∧
      ∀ p, X (threeLabel p) = T.obj (W p.1, line p.2) := by
  classical
  have : IsFusion ℂ (SuperVec ℂ).1 := SuperVec.isFusion ℂ
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := P)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := P)
  have := IsLocallyFinite.hasKernels ℂ P
  -- the simple objects of the product
  let S : Fin 4 × Bool → P := fun p => T.obj (W p.1, line p.2)
  have hS : ∀ p, Simple (S p) := fun p => hT.simple_obj (hW p.1) (simple_line p.2)
  have hfin : ∀ p q, Module.finrank ℂ (S p ⟶ S q) = if p = q then 1 else 0 := fun p q => by
    rw [finrank_hom_prod hT,
      FSymbol.finrank_hom_of_iso (k := ℂ) W hW hinj (Iso.refl (W q.1)) p.1,
      FSymbol.finrank_hom_of_iso (k := ℂ) line simple_line (fun _ _ => eq_of_nonempty_line_iso)
        (Iso.refl (line q.2)) p.2]
    simp only [Prod.ext_iff, ite_zero_mul_ite_zero, mul_one]
  have hSinj : ∀ p q, Nonempty (S p ≅ S q) → p = q := fun p q ⟨e⟩ => by
    by_contra hpq
    have h := (Linear.homCongr ℂ (Iso.refl (S p)) e).finrank_eq
    rw [hfin, hfin, if_pos rfl, if_neg hpq] at h
    exact one_ne_zero h
  have hSsurj : ∀ Z : P, Simple Z → ∃ p, Nonempty (Z ≅ S p) :=
    exists_iso_obj_of_simple hT W hsurj
  have horth : HomOrthogonal S := FSymbol.homOrthogonal_of_simple (k := ℂ) S hS hSinj
  -- the tensor product with the product of the vector and the odd line
  have hmul : ∀ p q, Module.finrank ℂ (S q ⟶ S p ⊗ S (1, true)) =
      if vectorRule p.1 q.1 ∧ q.2 = !p.2 then 1 else 0 := fun p q => by
    obtain ⟨t⟩ := nonempty_line_tensor_iso p.2
    rw [(Linear.homCongr ℂ (Iso.refl (S q))
      (Functor.Monoidal.μIso T (W p.1, line p.2) (W 1, line true) ≪≫
        T.mapIso ((Iso.refl (W p.1 ⊗ W 1)).prod t))).finrank_eq, finrank_hom_prod hT, hrule,
      FSymbol.finrank_hom_of_iso (k := ℂ) line simple_line (fun _ _ => eq_of_nonempty_line_iso)
        (Iso.refl (line (!p.2))) q.2]
    simp only [ite_zero_mul_ite_zero, mul_one]
  -- the labelling
  let g : YoungDiagram → Fin 4 × Bool := Function.invFun threeLabel
  have hg : ∀ p, g (threeLabel p) = p := Function.leftInverse_invFun threeLabel_injective
  let X : YoungDiagram → P := fun μ => S (g μ)
  have hmem : ∀ {μ}, μ ∈ completedLabels 3 3 → threeLabel (g μ) = μ := fun {μ} hμ => by
    rw [completedLabels_three_eq_range] at hμ
    obtain ⟨p, rfl⟩ := hμ
    rw [hg]
  have hin : ∀ p, threeLabel p ∈ completedLabels 3 3 := fun p =>
    completedLabels_three_eq_range ▸ Set.mem_range_self p
  have hX : IsBoxRuleLabelling (completedLabels 3 3) X := by
    refine ⟨threeLabel_unit ▸ hin _, threeLabel_oneBox ▸ hin _, ?_, fun μ _ => hS _, fun Z hZ => ?_,
      fun μ hμ => ?_⟩
    · obtain ⟨u⟩ := hunit
      refine ⟨Functor.Monoidal.εIso T ≪≫ T.mapIso (u.symm.prod (Iso.refl (line false))) ≪≫
        eqToIso ?_⟩
      rw [← threeLabel_unit]
      exact congrArg S (hg (0, false)).symm
    · obtain ⟨p, ⟨e⟩⟩ := hSsurj Z hZ
      refine ⟨threeLabel p, ⟨hin p, ⟨e ≪≫ eqToIso (congrArg S (hg p).symm)⟩⟩, ?_⟩
      rintro ν ⟨hν, ⟨e'⟩⟩
      rw [← hmem hν, hSinj (g ν) p ⟨e'.symm ≪≫ e⟩]
    · let R : Fin 4 × Bool → Prop := fun q => vectorRule (g μ).1 q.1 ∧ q.2 = !(g μ).2
      obtain ⟨d⟩ := FSymbol.nonempty_decomposition_of_simple (k := ℂ) S hSsurj
        (S (g μ) ⊗ S (1, true))
      obtain ⟨b, hpt, ⟨hbil⟩⟩ := d.exists_bicone_of_finrank (k := ℂ) horth
        (fun p f => have := hS p; FSymbol.exists_eq_smul_id_of_simple (S p) f)
        (fun p => have := hS p; id_nonzero _) R (fun q => hmul (g μ) q)
      have hR : ∀ q, R q ↔ Adjacent μ (threeLabel q) := fun q => by
        conv_rhs => rw [← hmem hμ]
        exact (adjacent_threeLabel_iff (g μ) q).symm
      let E : {ν // ν ∈ completedLabels 3 3 ∧ Adjacent μ ν} ≃ {q // R q} :=
        { toFun := fun ν => ⟨g ν.1, (hR _).2 ((hmem ν.2.1).symm ▸ ν.2.2)⟩
          invFun := fun q => ⟨threeLabel q.1, hin _, (hR _).1 q.2⟩
          left_inv := fun ν => Subtype.ext (hmem ν.2.1)
          right_inv := fun q => Subtype.ext (hg q.1) }
      let b' : Bicone fun ν : {ν // ν ∈ completedLabels 3 3 ∧ Adjacent μ ν} => X ν := b.whisker E
      have hb' : b'.IsBilimit := (b.whiskerIsBilimitIff E).symm hbil
      have : HasBiproduct fun ν : {ν // ν ∈ completedLabels 3 3 ∧ Adjacent μ ν} => X ν :=
        HasBiproduct.mk ⟨b', hb'⟩
      refine ⟨this, ⟨eqToIso ?_ ≪≫ biproduct.uniqueUpToIso _ hb'⟩⟩
      change S (g μ) ⊗ S (g (YoungDiagram.ofRowLens [1] _)) = b.pt
      rw [hpt, ← threeLabel_oneBox, hg]
  exact ⟨X, hX, fun p => congrArg S (hg p)⟩

/-- The statement for a given product `T : D × sVec ⥤ P`. -/
theorem isBraidedEquivalent_revBraided_of_product {P : Type u₁} [Category.{0} P] [Preadditive P]
    [Linear ℂ P] [MonoidalCategory P] [BraidedCategory P] [IsFusion ℂ P]
    (T : D × (SuperVec ℂ).1 ⥤ P) [T.Monoidal] (hT : IsDeligneProduct ℂ T) (hb : IsProdBraided T)
    (W : Fin 4 → D) (hW : ∀ a, Simple (W a))
    (hinj : ∀ a b, Nonempty (W a ≅ W b) → a = b)
    (hsurj : ∀ Z : D, Simple Z → ∃ a, Nonempty (Z ≅ W a))
    (hunit : Nonempty (W 0 ≅ 𝟙_ D))
    (hrule : ∀ a c, Module.finrank ℂ (W c ⟶ W a ⊗ W 1) = if vectorRule a c then 1 else 0) :
    IsBraidedEquivalent ℂ D (RevBraided D) := by
  classical
  have : IsFusion ℂ (SuperVec ℂ).1 := SuperVec.isFusion ℂ
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := D)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := D)
  let _ : RigidCategory D := IsMultitensor.rigidCategory ℂ D
  let _ : RigidCategory (SuperVec ℂ).1 := IsMultitensor.rigidCategory ℂ (SuperVec ℂ).1
  let _ : RigidCategory P := IsMultitensor.rigidCategory ℂ P
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := P)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := P)
  have := IsLocallyFinite.hasKernels ℂ P
  have := IsLocallyFinite.hasFiniteBiproducts ℂ D
  have : Fact (IsProdBraided T) := ⟨hb⟩
  have := hT.additive_fstFunctor
  have := hT.linear_fstFunctor
  -- the simple objects of the product
  let S : Fin 4 × Bool → P := fun p => T.obj (W p.1, line p.2)
  have hS : ∀ p, Simple (S p) := fun p => hT.simple_obj (hW p.1) (simple_line p.2)
  have hSsurj : ∀ Z : P, Simple Z → ∃ p, Nonempty (Z ≅ S p) :=
    exists_iso_obj_of_simple hT W hsurj
  obtain ⟨X, hX, hXp⟩ := exists_labelling_of_rules T hT W hW hinj hsurj hunit hrule
  have hin : ∀ p, threeLabel p ∈ completedLabels 3 3 := fun p =>
    completedLabels_three_eq_range ▸ Set.mem_range_self p
  -- the categorification and its parity
  let _ := IsLocallyFinite.toAbelian ℂ P
  have : IsSemisimple P := IsMultifusion.toIsSemisimple (k := ℂ) (C := P)
  let 𝒞 : BraidedCategorification ℂ (GrothendieckRing.simpleClasses P) :=
    { C := P, iso := ⟨RingEquiv.refl _, by simp⟩ }
  have : ∀ Y Z : P, FiniteDimensional ℂ (Y ⟶ Z) := IsLocallyFinite.finite_hom (k := ℂ)
  obtain ⟨γ, hγ⟩ := exists_parityGrading ℂ hX (isConnectedBelow_completedLabels le_rfl le_rfl)
  have hrev : IsBraidedEquivalent ℂ (γ.component 1).FullSubcategory
      (RevBraided (γ.component 1).FullSubcategory) :=
    isBraidedEquivalent_component_one_revBraided le_rfl (𝒞 := 𝒞) (X := X) hX γ hγ
  -- the even part is `D`
  have hdeg : ∀ p, γ.component (Multiplicative.ofAdd (if p.2 then 1 else 0 : ZMod 2)) (S p) :=
    fun p => by
      have h := hγ _ (hin p)
      rw [boxParity_threeLabel, hXp] at h
      exact h
  let Q := γ.component 1
  have hsum : ∀ Z : D, Q ((fstFunctor T).obj Z) := fun Z => by
    obtain ⟨d⟩ := FSymbol.nonempty_decomposition_of_simple (k := ℂ) W hsurj Z
    obtain ⟨b, hb₁, ⟨hb₂⟩⟩ := d.exists_bicone
    refine γ.of_iso ((fstFunctor T).mapIso (eqToIso hb₁)) (γ.biproduct_mem 1
      ((fstFunctor T).mapBicone b) (isBilimitOfPreserves (fstFunctor T) hb₂) fun j => ?_)
    exact hdeg (d.idx j, false)
  let F : D ⥤ Q.FullSubcategory := Q.lift (fstFunctor T) hsum
  let _ : F.Braided :=
    { SubcategoryLift.monoidal _ (fstFunctor T) hsum with
      braided := fun U V =>
        ObjectProperty.hom_ext _ (Functor.Braided.braided (F := fstFunctor T) U V) }
  have : F.Additive := SubcategoryLift.additive _ (fstFunctor T) _
  have : F.Linear ℂ := SubcategoryLift.linear _ (fstFunctor T) _
  have h1 : Simple (𝟙_ (SuperVec ℂ).1) := IsFusion.simple_unit ℂ _
  have : (fstFunctor T).Full := hT.full_prod'_const_comp (𝟭 D) (𝟙_ _) fun f =>
    IsLocallyFinite.exists_eq_smul_id_of_simple ℂ _ inferInstance f
  have : (fstFunctor T).Faithful := hT.faithful_prod'_const_comp (𝟭 D) (𝟙_ _) (id_nonzero _)
  have : F.Full := ⟨fun {U V} f => ⟨(fstFunctor T).preimage f.hom,
    ObjectProperty.hom_ext _ ((fstFunctor T).map_preimage f.hom)⟩⟩
  have : F.Faithful := ⟨fun {U V} f f' h =>
    (fstFunctor T).map_injective (congrArg (fun m => m.hom) h)⟩
  have hic : IsIdempotentComplete D := by
    obtain ⟨a, -⟩ := (inferInstance : IsFusion ℂ D).abelian
    infer_instance
  have : F.EssSurj := Functor.essSurj_of_sum_comp_eq_id F fun Y => by
    obtain ⟨d⟩ := FSymbol.nonempty_decomposition_of_simple (k := ℂ) S hSsurj Y.obj
    have heven : ∀ j, (d.idx j).2 = false := fun j => by
      by_contra hne
      rw [Bool.not_eq_false] at hne
      have hodd := hdeg (d.idx j)
      rw [hne, if_pos rfl] at hodd
      have h1 : Q (S (d.idx j)) := γ.of_retract (d.ι j) (d.π j) (d.ι_π j) Y.property
      have := hS (d.idx j)
      exact Simple.not_isZero (S (d.idx j)) (γ.isZero_of_mem_of_mem (by decide) hodd h1)
    have heq : ∀ j, (fstFunctor T).obj (W (d.idx j).1) = S (d.idx j) := fun j => by
      show T.obj (W (d.idx j).1, 𝟙_ _) = T.obj (W (d.idx j).1, line (d.idx j).2)
      rw [heven j]
      rfl
    refine ⟨Fin d.n, inferInstance, fun j => W (d.idx j).1,
      fun j => ObjectProperty.homMk (d.π j ≫ eqToHom (heq j).symm),
      fun j => ObjectProperty.homMk (eqToHom (heq j) ≫ d.ι j), ?_⟩
    apply Q.ι.map_injective
    rw [Q.ι.map_sum, Q.ι.map_id]
    refine (Finset.sum_congr rfl fun j _ => ?_).trans d.total
    simp
  have : F.IsEquivalence := { }
  have hF : IsBraidedEquivalent ℂ D Q.FullSubcategory :=
    ⟨F, inferInstance, IsTensorFunctor.of_isEquivalence F, inferInstance⟩
  have hF' : IsBraidedEquivalent ℂ (RevBraided D) (RevBraided Q.FullSubcategory) :=
    ⟨RevBraided.map F, inferInstance, IsTensorFunctor.of_isEquivalence _, inferInstance⟩
  exact (hF.trans hrev).trans hF'.symm

/-- **A braided fusion category with the fusion rules of `SO(3)` at level three is braided
equivalent to its reverse.** -/
theorem isBraidedEquivalent_revBraided_of_rules (W : Fin 4 → D) (hW : ∀ a, Simple (W a))
    (hinj : ∀ a b, Nonempty (W a ≅ W b) → a = b)
    (hsurj : ∀ Z : D, Simple Z → ∃ a, Nonempty (Z ≅ W a))
    (hunit : Nonempty (W 0 ≅ 𝟙_ D))
    (hrule : ∀ a c, Module.finrank ℂ (W c ⟶ W a ⊗ W 1) = if vectorRule a c then 1 else 0) :
    IsBraidedEquivalent ℂ D (RevBraided D) := by
  have : IsFusion ℂ (SuperVec ℂ).1 := SuperVec.isFusion ℂ
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := D)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := D)
  let _ : RigidCategory D := IsMultitensor.rigidCategory ℂ D
  let _ : RigidCategory (SuperVec ℂ).1 := IsMultitensor.rigidCategory ℂ (SuperVec ℂ).1
  have := IsLocallyFinite.hasFiniteBiproducts ℂ D
  have := IsLocallyFinite.hasFiniteBiproducts ℂ (SuperVec ℂ).1
  let _ : (DeligneProduct.box ℂ D (SuperVec ℂ).1).Monoidal :=
    DeligneProduct.boxMonoidal ℂ D (SuperVec ℂ).1
  have hT := DeligneProduct.isDeligneProduct_box ℂ D (SuperVec ℂ).1
  have : IsFusion ℂ (DeligneProduct ℂ D (SuperVec ℂ).1) := hT.isFusion
  exact isBraidedEquivalent_revBraided_of_product _ hT
    (DeligneProduct.isProdBraided_box ℂ D (SuperVec ℂ).1) W hW hinj hsurj hunit hrule

end TensorCat.OrthogonalLevel
