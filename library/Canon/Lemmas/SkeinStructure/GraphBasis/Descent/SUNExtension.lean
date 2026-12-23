/-
The purified completion of Blanchet's skein category under an extension of the field.
-/
import Canon.Lemmas.Homfly.SUNSkein.Descent
import Canon.Lemmas.SkeinStructure.GraphBasis.Descent.CouponNonzero
import Canon.Lemmas.SkeinStructure.GraphBasis.Descent.CouponSpan
import Canon.Lemmas.TensorCat.QuotientBraided

/-!
# Change of the field in the purified completion

The change of the field of the skein category with coupons extends to the idempotent completions
and respects the morphisms with vanishing trace pairing, since the images span over the larger
field.  So it gives a semilinear braided functor of the purified completions, in which the categories
`H^{N,K}` are full subcategories; it is faithful when the empty
word is not zero.

## Main definitions and results

* `SkeinStructure.GraphBasis.sunExtension`: the functor.
* `SkeinStructure.GraphBasis.span_range_sunExtension`: its images span.
* `SkeinStructure.GraphBasis.sunExtension_faithful`: faithfulness.
-/

open CategoryTheory MonoidalCategory Homfly Functor.LaxMonoidal Functor.OplaxMonoidal Idempotents

universe w w'

noncomputable section

namespace SkeinStructure.GraphBasis

variable {K₁ : Type w} [Field K₁] {K₂ : Type w'} [Field K₂] (φ : K₁ →+* K₂) {N : ℕ}
  (x s : K₁ˣ)

/-- The completed skein category with coupons of the images of the parameters. -/
abbrev ExtendedCompletion : LinearMonoidalCat.{w', w', w'} K₂ :=
  completedCouponSkein K₂ N (Units.map (φ : K₁ →* K₂) x) (Units.map (φ : K₁ →* K₂) s)

/-- The purified completion of the images of the parameters. -/
abbrev ExtendedSkein : LinearMonoidalCat.{w', w', w'} K₂ :=
  purifiedCouponSkein K₂ N (Units.map (φ : K₁ →* K₂) x) (Units.map (φ : K₁ →* K₂) s)

/-- The ideal divided out over the larger field. -/
abbrev extendedIdeal : TensorIdeal K₂ (ExtendedCompletion (N := N) φ x s) :=
  sunNegligibleIdeal K₂ N (Units.map (φ : K₁ →* K₂) x) (Units.map (φ : K₁ →* K₂) s)

/-- The change of the field on the idempotent completions. -/
def completedExtension : completedCouponSkein K₁ N x s ⥤ ExtendedCompletion (N := N) φ x s :=
  (functorExtension₂ _ _).obj (couponExtension φ x s)

/-- The change of the field on the completions is additive. -/
instance completedExtension_additive : (completedExtension (N := N) φ x s).Additive where
  map_add := Karoubi.hom_ext _ _ (couponExtension φ x s).map_add

/-- The change of the field on the completions is braided. -/
instance completedExtensionBraided : (completedExtension (N := N) φ x s).Braided :=
  Karoubi.functorExtensionBraided (couponExtension φ x s)

/-- The change of the field on the completions is semilinear. -/
theorem completedExtension_map_smul {P Q : completedCouponSkein K₁ N x s} (r : K₁) (f : P ⟶ Q) :
    (completedExtension φ x s).map (r • f) = φ r • (completedExtension φ x s).map f :=
  Karoubi.hom_ext _ _ (couponExtension_map_smul φ x s r f.f)

/-- The change of the field on the completions preserves the twists. -/
theorem preservesTwist_completedExtension :
    TensorCat.PreservesTwist (completedExtension (N := N) φ x s)
      (TensorCat.karoubiTwist (CouponSkeinCategory.twist x s))
      (TensorCat.karoubiTwist (extendedTwist φ x s)) := fun P =>
  Karoubi.hom_ext _ _ (((couponExtension φ x s).map_comp _ _).trans
    (congrArg (_ ≫ ·) (preservesTwist_couponExtension φ x s P.X)))

/-- Cutting a morphism between the images of two objects down by their idempotents. -/
def cutDown (P Q : completedCouponSkein K₁ N x s) :
    ((couponExtension φ x s).obj P.X ⟶ (couponExtension φ x s).obj Q.X) →ₗ[K₂]
      ((completedExtension φ x s).obj P ⟶ (completedExtension φ x s).obj Q) where
  toFun h :=
    ⟨(couponExtension φ x s).map P.p ≫ h ≫ (couponExtension φ x s).map Q.p, by
      have hP := ((couponExtension φ x s).map_comp P.p P.p).symm.trans
        (congrArg (couponExtension φ x s).map P.idem)
      have hQ := ((couponExtension φ x s).map_comp Q.p Q.p).symm.trans
        (congrArg (couponExtension φ x s).map Q.idem)
      change (couponExtension φ x s).map P.p ≫
          ((couponExtension φ x s).map P.p ≫ h ≫ (couponExtension φ x s).map Q.p) ≫
            (couponExtension φ x s).map Q.p = _
      rw [Category.assoc, Category.assoc, hQ, reassoc_of% hP]
      rfl⟩
  map_add' _ _ := Karoubi.hom_ext _ _ ((congrArg (_ ≫ ·) (Preadditive.add_comp _ _ _ _ _ _)).trans
    (Preadditive.comp_add _ _ _ _ _ _))
  map_smul' _ _ := Karoubi.hom_ext _ _ ((congrArg (_ ≫ ·) (Linear.smul_comp _ _ _ _ _ _)).trans
    (Linear.comp_smul _ _ _ _ _ _))

/-- Over the larger field the images in the completions span. -/
theorem span_range_completedExtension (P Q : completedCouponSkein K₁ N x s) :
    Submodule.span K₂ (Set.range fun f : P ⟶ Q => (completedExtension φ x s).map f) = ⊤ := by
  refine eq_top_iff.2 fun f hf => ?_
  clear hf
  have key : imageSpan φ x s P.X Q.X ≤ (Submodule.span K₂
      (Set.range fun f : P ⟶ Q => (completedExtension φ x s).map f)).comap (cutDown φ x s P Q) := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    refine Submodule.subset_span ⟨⟨P.p ≫ a ≫ Q.p, by
      simp only [Category.assoc]; erw [Q.idem, reassoc_of% P.idem]⟩, Karoubi.hom_ext _ _ ?_⟩
    exact ((couponExtension φ x s).map_comp _ _).trans
      (congrArg (_ ≫ ·) ((couponExtension φ x s).map_comp _ _))
  have hf : cutDown φ x s P Q f.f = f := Karoubi.hom_ext _ _ f.comm
  rw [← hf]
  exact key ((span_range_couponExtension φ x s P.X Q.X).symm ▸ Submodule.mem_top)

/-- The morphisms with vanishing trace pairing go to such morphisms. -/
theorem completedExtension_map_mem {P Q : completedCouponSkein K₁ N x s} (f : P ⟶ Q)
    (hf : f ∈ (sunNegligibleIdeal K₁ N x s).hom P Q) :
    (completedExtension φ x s).map f ∈ (extendedIdeal φ x s).hom _ _ := by
  rw [SUNSkeinCategory.mem_sunNegligibleIdeal_iff] at hf ⊢
  intro g
  have hg := (span_range_completedExtension φ x s Q P).symm ▸
    (Submodule.mem_top : g ∈ (⊤ : Submodule K₂ _))
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨g, rfl⟩ := hg
    rw [← Functor.map_comp, TensorCat.ribbonTrace_map (completedExtension φ x s)
      (preservesTwist_completedExtension φ x s), hf g, Functor.map_zero]
    simp
  | zero => rw [Limits.comp_zero, TensorCat.ribbonTrace_zero]
  | add a b _ _ ha hb => rw [Preadditive.comp_add, TensorCat.ribbonTrace_add, ha, hb, add_zero]
  | smul r a _ ha => rw [Linear.comp_smul, TensorCat.ribbonTrace_smul, ha, smul_zero]

/-- The change of the field, followed by the quotient. -/
abbrev completedExtensionClass :
    completedCouponSkein K₁ N x s ⥤ ExtendedSkein (N := N) φ x s :=
  completedExtension φ x s ⋙ (extendedIdeal φ x s).quotientFunctor

/-- The change of the field, followed by the quotient, is additive. -/
instance completedExtensionClass_additive : (completedExtensionClass (N := N) φ x s).Additive :=
  inferInstanceAs (completedExtension φ x s ⋙ (extendedIdeal φ x s).quotientFunctor).Additive

/-- The change of the field, followed by the quotient, is braided. -/
instance completedExtensionClassBraided : (completedExtensionClass (N := N) φ x s).Braided :=
  inferInstanceAs (completedExtension φ x s ⋙ (extendedIdeal φ x s).quotientFunctor).Braided

/-- The morphisms with vanishing trace pairing go to zero. -/
theorem completedExtensionClass_map_eq_zero {P Q : completedCouponSkein K₁ N x s} (f : P ⟶ Q)
    (hf : f ∈ (sunNegligibleIdeal K₁ N x s).hom P Q) :
    (completedExtensionClass φ x s).map f = 0 :=
  ((extendedIdeal φ x s).quotientFunctor_map_eq_zero_iff _).2
    (completedExtension_map_mem φ x s f hf)

/-- **The change of the field in the purified completion.** -/
def sunExtension : purifiedCouponSkein K₁ N x s ⥤ ExtendedSkein (N := N) φ x s :=
  (sunNegligibleIdeal K₁ N x s).lift (completedExtensionClass φ x s)
    (completedExtensionClass_map_eq_zero φ x s)

/-- The change of the field is additive. -/
instance sunExtension_additive : (sunExtension (N := N) φ x s).Additive :=
  (sunNegligibleIdeal K₁ N x s).lift_additive (completedExtensionClass φ x s)
    (completedExtensionClass_map_eq_zero φ x s)

/-- The change of the field is braided. -/
instance sunExtensionBraided : (sunExtension (N := N) φ x s).Braided :=
  (sunNegligibleIdeal K₁ N x s).liftBraided (completedExtensionClass φ x s)
    (completedExtensionClass_map_eq_zero φ x s)

/-- The change of the field is semilinear. -/
theorem sunExtension_map_smul {A B : purifiedCouponSkein K₁ N x s} (r : K₁) (f : A ⟶ B) :
    (sunExtension φ x s).map (r • f) = φ r • (sunExtension φ x s).map f := by
  obtain ⟨P⟩ := A
  obtain ⟨Q⟩ := B
  obtain ⟨f, rfl⟩ := (sunNegligibleIdeal K₁ N x s).quotientFunctor_map_surjective P Q f
  change (extendedIdeal φ x s).quotientFunctor.map ((completedExtension φ x s).map (r • f)) = _
  rw [completedExtension_map_smul, Functor.map_smul]
  rfl

/-- The change of the field preserves the twists. -/
theorem preservesTwist_sunExtension :
    TensorCat.PreservesTwist (sunExtension (N := N) φ x s) (SUNSkeinCategory.purifiedTwist x s)
      (SUNSkeinCategory.purifiedTwist (Units.map (φ : K₁ →* K₂) x)
        (Units.map (φ : K₁ →* K₂) s)) := by
  rintro ⟨P⟩
  exact congrArg (extendedIdeal φ x s).quotientFunctor.map
    (preservesTwist_completedExtension φ x s P)

/-- **Over the larger field the images span.** -/
theorem span_range_sunExtension (A B : purifiedCouponSkein K₁ N x s) :
    Submodule.span K₂ (Set.range fun f : A ⟶ B => (sunExtension φ x s).map f) = ⊤ := by
  obtain ⟨P⟩ := A
  obtain ⟨Q⟩ := B
  refine eq_top_iff.2 fun f hf => ?_
  clear hf
  obtain ⟨g, rfl⟩ := (extendedIdeal φ x s).quotientFunctor_map_surjective
    ((completedExtension φ x s).obj P) ((completedExtension φ x s).obj Q) f
  have hg := (span_range_completedExtension φ x s P Q).symm ▸
    (Submodule.mem_top : g ∈ (⊤ : Submodule K₂ _))
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨g, rfl⟩ := hg
    exact Submodule.subset_span ⟨(sunNegligibleIdeal K₁ N x s).quotientFunctor.map g, rfl⟩
  | zero => rw [Functor.map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [Functor.map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [Functor.map_smul]; exact Submodule.smul_mem _ r ha

/-- The change of the field sees the scalars of the empty word. -/
theorem completedExtension_map_unit_eq_zero (hN : 0 < N)
    (hne : 𝟙 (𝟙_ (CouponSkeinCategory K₁ N x s)) ≠ 0)
    (a : 𝟙_ (completedCouponSkein K₁ N x s) ⟶ 𝟙_ (completedCouponSkein K₁ N x s))
    (ha : (completedExtension φ x s).map a = 0) : a = 0 := by
  obtain ⟨c, hc⟩ := CouponSkeinCategory.exists_smul_id_unit x s hN a.f
  have h0 : (couponExtension φ x s).map a.f = 0 := congrArg Karoubi.Hom.f ha
  have h : φ c • 𝟙 ((couponExtension φ x s).obj (𝟙_ (CouponSkeinCategory K₁ N x s))) = 0 :=
    ((congrArg (φ c • ·) ((couponExtension φ x s).map_id _)).symm.trans
      (couponExtension_map_smul φ x s c _).symm).trans
      ((congrArg (couponExtension φ x s).map hc).symm.trans h0)
  rw [smul_eq_zero] at h
  rcases h with h | h
  · rw [(map_eq_zero φ).1 h, zero_smul] at hc
    exact Karoubi.hom_ext _ _ hc
  · let _ := φ.toAlgebra
    refine absurd ?_ (id_tensorUnit_ne_zero_of_hom (K₂ := K₂) x s hne)
    change 𝟙 (𝟙_ (ExtendedCouponSkein (N := N) φ x s)) = 0
    rw [← Functor.Monoidal.ε_η (couponExtension φ x s),
      ← Category.comp_id (ε (couponExtension φ x s))]
    erw [h]
    simp

/-- **The change of the field is faithful.** -/
theorem sunExtension_faithful (hN : 0 < N)
    (hne : 𝟙 (𝟙_ (CouponSkeinCategory K₁ N x s)) ≠ 0) :
    (sunExtension (N := N) φ x s).Faithful :=
  (sunNegligibleIdeal K₁ N x s).lift_faithful _ (completedExtensionClass_map_eq_zero φ x s)
    fun {P Q} f hf => by
      rw [SUNSkeinCategory.mem_sunNegligibleIdeal_iff]
      intro g
      have hf' := (SUNSkeinCategory.mem_sunNegligibleIdeal_iff _ _ _).1
        (((extendedIdeal φ x s).quotientFunctor_map_eq_zero_iff _).1 hf)
        ((completedExtension φ x s).map g)
      rw [← Functor.map_comp, TensorCat.ribbonTrace_map (completedExtension φ x s)
        (preservesTwist_completedExtension φ x s)] at hf'
      refine completedExtension_map_unit_eq_zero φ x s hN hne _ ?_
      rw [← cancel_epi (ε (completedExtension φ x s)),
        ← cancel_mono (η (completedExtension φ x s)), Category.assoc]
      exact hf'.trans (by simp)

end SkeinStructure.GraphBasis

end
