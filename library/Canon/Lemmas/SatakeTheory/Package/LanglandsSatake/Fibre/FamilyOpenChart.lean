import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SourceCharts

/-!
# The local form of a family over an open immersion

The local form of a family of twisted products, read along open immersions `j' : U' ⟶ T` and
`j'' : O' ⟶ O` in a cartesian square, for instance a change of the parameters to an open part.

## Main results

* `LanglandsSatake.isIso_openLift`: an open immersion is the open of its range.
* `LanglandsSatake.nonempty_pull_family_iso_of_openPart`: the local form.
-/

universe w u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison

noncomputable section

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

variable {k : Type u} [Field k]

/-- **An open immersion is the inclusion of its range**, up to an isomorphism. -/
theorem isIso_openLift {A X : SmoothVariety k} (f : A ⟶ X) [IsOpenImmersion (toSchemeHom f)]
    (U : X.obj.left.Opens) (h : Set.range (toSchemeHom f) = U) : IsIso (openLift f U h.le) := by
  have hr : Set.range (toSchemeHom f) = Set.range U.ι := h.trans U.range_ι.symm
  let e := IsOpenImmersion.isoOfRangeEq (toSchemeHom f) U.ι hr
  have he : toSchemeHom (openLift f U h.le) = e.hom :=
    (cancel_mono U.ι).1 (((IsOpenImmersion.lift_fac U.ι (toSchemeHom f) _)).trans
      (IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hr).symm)
  have : IsIso (((ObjectProperty.ι _) ⋙ Over.forget _).map (openLift f U h.le)) := by
    show IsIso (toSchemeHom (openLift f U h.le))
    rw [he]
    exact e.isIso_hom
  exact isIso_of_reflects_iso _ ((ObjectProperty.ι _) ⋙ Over.forget _)

variable [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k) (I : HolonomicInputs P)
  {X₀ X₁ Y O O' T U' S₀ S₀' T₁ V₁ : SmoothVariety k} (pr : X₁ ⟶ X₀) (e : X₁ ⟶ Y)
  [IsClosedImmersion (toSchemeHom e)] (q : O ⟶ Y) (D : O.obj.left.Opens) (π : O ⟶ T)
  (j' : U' ⟶ T) (j'' : O' ⟶ O) (π' : O' ⟶ U') [IsOpenImmersion (toSchemeHom j')]
  (hsq : IsPullback (toSchemeHom j'') (toSchemeHom π') (toSchemeHom π) (toSchemeHom j'))
  (γ : S₀ ⟶ O') [IsClosedImmersion (toSchemeHom γ)]
  (g : S₀ ⟶ X₁) (hg : γ ≫ j'' ≫ q = g ≫ e) (qS : S₀ ⟶ S₀') (r : S₀' ⟶ X₀)
  (hr : g ≫ pr = qS ≫ r) {X : Hol.{w} X₀} {A : Hol.{w} O}
  (a : A ⟶ (P.holPull q).obj ((P.holPush e).obj ((P.holPull pr).obj X)))
  (hA : I.operations.vanishesOn O D A)
  (ha : ∀ x : point (k := k) ⟶ O, pointImage x ∉ D → IsIso ((P.holPull x).map a))
  (hD : ∀ x : point (k := k) ⟶ S₀, pointImage (x ≫ γ ≫ j'') ∈ D →
    IsZero ((P.holPull (x ≫ qS ≫ r)).obj X))
  (τ : S₀ ≅ S₀) (p : S₀ ⟶ T₁) (p' : S₀' ⟶ V₁) (q₁ : T₁ ⟶ V₁)
  (hsq₁ : IsPullback (toSchemeHom qS) (toSchemeHom p) (toSchemeHom p') (toSchemeHom q₁))
  (ι : T₁ ⟶ U') (hπ : γ ≫ π' = τ.hom ≫ p ≫ ι)
  (hτ : Nonempty ((P.holPull (τ.inv ≫ qS ≫ r)).obj X ≅ (P.holPull (qS ≫ r)).obj X))
  (hcover : ∀ o, toSchemeHom j'' o ∈ D ∨ o ∈ Set.range (toSchemeHom γ))

include I hsq hg hr hA ha hD hsq₁ hπ hτ hcover in
/-- **The local form over an open immersion.** -/
theorem nonempty_pull_family_iso_of_openPart :
    Nonempty ((P.holPull j').obj ((P.holPush π).obj A) ≅
      (P.holPush ι).obj ((P.holPull q₁).obj ((P.holPush p').obj ((P.holPull r).obj X)))) := by
  let W : T.obj.left.Opens := (toSchemeHom j').opensRange
  have : IsOpenImmersion (toSchemeHom j'') :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hsq.flip ‹_›
  have hr'' : Set.range (toSchemeHom j'') = (toSchemeHom π ⁻¹ᵁ W : O.obj.left.Opens) :=
    range_eq_preimage_of_isPullback hsq
  let u := openLift j' W (Set.Subset.refl _)
  let u'' := openLift j'' (toSchemeHom π ⁻¹ᵁ W) hr''.le
  have := isIso_openLift j' W rfl
  have : IsIso u'' := isIso_openLift j'' _ hr''
  have : IsIso u := ‹IsIso (openLift j' W _)›
  have hu : ∀ {A B : SmoothVariety k} (φ : A ⟶ B) [IsIso φ], IsClosedImmersion (toSchemeHom φ) :=
    fun φ _ =>
      have : IsIso (toSchemeHom φ) :=
        inferInstanceAs (IsIso (((ObjectProperty.ι _) ⋙ Over.forget _).map φ))
      inferInstance
  have := hu u''
  have := hu u
  have hγ : IsClosedImmersion (toSchemeHom (γ ≫ u'')) :=
    IsClosedImmersion.comp (toSchemeHom γ) (toSchemeHom u'')
  have hmono : Mono (openInclusion T W) :=
    have : IsOpenImmersion (((ObjectProperty.ι _) ⋙ Over.forget _).map (openInclusion T W)) :=
      inferInstanceAs (IsOpenImmersion W.ι)
    ((ObjectProperty.ι _) ⋙ Over.forget _).mono_of_mono_map inferInstance
  have hπW : (γ ≫ u'') ≫ restrictHom π W _ le_rfl = τ.hom ≫ p ≫ ι ≫ u := by
    rw [← cancel_mono (openInclusion T W)]
    simp only [Category.assoc, restrictHom_comp, u'', openLift_comp_assoc]
    have hw : j'' ≫ π = π' ≫ j' := ObjectProperty.hom_ext _ (Over.OverMorphism.ext hsq.w)
    rw [hw, ← Category.assoc, hπ]
    simp only [Category.assoc]
    exact congrArg (fun f => τ.hom ≫ p ≫ ι ≫ f) (openLift_comp j' W (Set.Subset.refl _)).symm
  have hcover' : ∀ o, o ∈ toSchemeHom (openInclusion O (toSchemeHom π ⁻¹ᵁ W)) ⁻¹ᵁ D ∨
      o ∈ Set.range (toSchemeHom (γ ≫ u'')) := fun o => by
    obtain ⟨o', rfl⟩ : o ∈ Set.range (toSchemeHom u'') :=
      have : IsIso (toSchemeHom u'') :=
        inferInstanceAs (IsIso (((ObjectProperty.ι _) ⋙ Over.forget _).map u''))
      (Scheme.Hom.homeomorph (toSchemeHom u'')).surjective o
    have h : toSchemeHom (openInclusion O (toSchemeHom π ⁻¹ᵁ W)) (toSchemeHom u'' o') =
        toSchemeHom j'' o' :=
      congr(toSchemeHom $(openLift_comp j'' _ hr''.le) o')
    rcases hcover o' with ho | ⟨z, rfl⟩
    · exact Or.inl (h.symm ▸ ho :)
    · exact Or.inr ⟨z, rfl⟩
  obtain ⟨e₁⟩ := nonempty_restrict_family_iso P I pr e q D π W (γ ≫ u'') g
    (by simp only [Category.assoc, u'', openLift_comp_assoc]; exact hg) qS r hr a hA ha
    (fun x hx => hD x (by simpa only [Category.assoc, u'', openLift_comp] using hx))
    τ p p' q₁ hsq₁ (ι ≫ u) hπW hτ hcover'
  obtain ⟨c₁⟩ := I.operations.pullComp u (openInclusion T W)
  obtain ⟨c₂⟩ := I.nonempty_pushComp ι u
  obtain ⟨i⟩ := nonempty_pull_push_iso P I u
  exact ⟨(eqToIso (congrArg P.holPull (openLift_comp j' W (Set.Subset.refl _)).symm)).app _ ≪≫
    (c₁.app _).symm ≪≫ (P.holPull u).mapIso (e₁ ≪≫ (c₂.app _).symm) ≪≫ i.app _⟩

end SatakePackage.LanglandsSatake

end
