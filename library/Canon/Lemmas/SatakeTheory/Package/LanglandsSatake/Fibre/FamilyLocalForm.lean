import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.SupportedLocalForm
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.LocalForm

/-!
# The local form of a family of twisted products

Let `pr`, `e`, `q` and `π` be maps `X₀ ← X₁ → Y ← O → T` of smooth varieties, `e` a closed
immersion, and `A ⟶ q^! e_* pr^! X` the sections with support off an open `D`. Over an open `W` of
`T` let `γ : S₀ ⟶ π⁻¹W` be a closed immersion covering the support, on which `π` is the projection
`S₀ ⟶ T₁` after an automorphism `τ` followed by a closed immersion `ι : T₁ ⟶ W`, and let `S₀` be
`S₀' ×_{V₁} T₁` with `X` invariant under `τ`. Then over `W` the direct image `π_* A` is `ι_*` of
the inverse image from `V₁`: for a family over a base this makes it a product with the base.

## Main results

* `LanglandsSatake.nonempty_familyRestriction_iso`: the restriction of the sections to the chart.
* `LanglandsSatake.nonempty_restrict_family_iso`: the local form.
-/

universe w u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison

noncomputable section

namespace SatakePackage.LanglandsSatake

open SatakePackage

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k) (I : HolonomicInputs P)

include I in
omit [IsAlgClosed k] in
/-- Inverse image after direct image along a closed immersion is the identity. -/
theorem nonempty_pull_push_iso {X Y : SmoothVariety k} (g : X ⟶ Y)
    [IsClosedImmersion (toSchemeHom g)] : Nonempty (P.holPush g ⋙ P.holPull g ≅ 𝟭 _) := by
  obtain ⟨adj, _⟩ := I.closedAdj g ‹_›
  exact ⟨(asIso adj.unit).symm⟩

include I in
/-- Direct image along an isomorphism is inverse image along its inverse. -/
theorem nonempty_push_iso_pull_inv {X Y : SmoothVariety k} (τ : X ≅ Y) :
    Nonempty (P.holPush τ.hom ≅ P.holPull τ.inv) := by
  have : IsIso τ.inv.hom.left := inferInstanceAs
    (IsIso (((ObjectProperty.ι _) ⋙ Over.forget _).map τ.inv))
  have : IsClosedImmersion (toSchemeHom τ.inv) := inferInstanceAs (IsClosedImmersion τ.inv.hom.left)
  obtain ⟨e⟩ := nonempty_pull_push_iso P I τ.inv
  obtain ⟨c⟩ := I.nonempty_pushComp τ.hom τ.inv
  obtain ⟨i⟩ := I.operations.push_id X
  exact ⟨(Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ e.symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (c ≪≫ eqToIso (congrArg P.holPush τ.hom_inv_id) ≪≫ i) _ ≪≫
    Functor.leftUnitor _⟩

variable {X₀ X₁ Y O T S₀ S₀' T₁ V₁ : SmoothVariety k} (pr : X₁ ⟶ X₀) (e : X₁ ⟶ Y)
  [IsClosedImmersion (toSchemeHom e)] (q : O ⟶ Y) (D : O.obj.left.Opens) (π : O ⟶ T)
  (W : T.obj.left.Opens) (γ : S₀ ⟶ restrictOpen O (toSchemeHom π ⁻¹ᵁ W))
  [IsClosedImmersion (toSchemeHom γ)]
  (g : S₀ ⟶ X₁) (hg : γ ≫ openInclusion O (toSchemeHom π ⁻¹ᵁ W) ≫ q = g ≫ e)
  (qS : S₀ ⟶ S₀') (r : S₀' ⟶ X₀) (hr : g ≫ pr = qS ≫ r)
  {X : Hol.{w} X₀} {A : Hol.{w} O}
  (a : A ⟶ (P.holPull q).obj ((P.holPush e).obj ((P.holPull pr).obj X)))
  (hA : I.operations.vanishesOn O D A)
  (ha : ∀ x : point (k := k) ⟶ O, pointImage x ∉ D → IsIso ((P.holPull x).map a))
  (hD : ∀ x : point (k := k) ⟶ S₀,
    pointImage (x ≫ γ ≫ openInclusion O (toSchemeHom π ⁻¹ᵁ W)) ∈ D →
      IsZero ((P.holPull (x ≫ qS ≫ r)).obj X))

include I hg hr hA ha hD in
omit [IsClosedImmersion (toSchemeHom γ)] in
/-- **The sections on a chart.** Along the chart they are the inverse image of `X`. -/
theorem nonempty_familyRestriction_iso :
    Nonempty ((P.holPull γ).obj ((P.holPull (openInclusion O (toSchemeHom π ⁻¹ᵁ W))).obj A) ≅
      (P.holPull (qS ≫ r)).obj X) := by
  let j := openInclusion O (toSchemeHom π ⁻¹ᵁ W)
  let Op := I.operations
  let N := (P.holPull q).obj ((P.holPush e).obj ((P.holPull pr).obj X))
  obtain ⟨c₁⟩ := Op.pullComp γ j
  obtain ⟨c₂⟩ := Op.pullComp (γ ≫ j) q
  obtain ⟨c₃⟩ := Op.pullComp g e
  obtain ⟨c₄⟩ := Op.pullComp g pr
  obtain ⟨u⟩ := nonempty_pull_push_iso P I e
  have hq : (γ ≫ j) ≫ q = g ≫ e := (Category.assoc _ _ _).trans hg
  let iN : (P.holPull γ).obj ((P.holPull j).obj N) ≅ (P.holPull (qS ≫ r)).obj X :=
    c₁.app N ≪≫ c₂.app _ ≪≫ (eqToIso (congrArg P.holPull hq)).app _ ≪≫ (c₃.app _).symm ≪≫
      (P.holPull g).mapIso (u.app ((P.holPull pr).obj X)) ≪≫ c₄.app X ≪≫
        (eqToIso (congrArg P.holPull hr)).app X
  have : IsIso ((P.holPull γ).map ((P.holPull j).map a)) := by
    refine isIso_pull_map_of_points P I γ _ fun x => isIso_pull_map_point P I γ j x a ?_
    by_cases hx : pointImage ((x ≫ γ) ≫ j) ∈ D
    · refine Or.inr ⟨?_, ?_⟩
      · obtain ⟨x', hx'⟩ := exists_lift_openInclusion _ hx
        rw [← hx']
        exact ((Op.pull x').map_isZero hA).of_iso
          ((Op.pullComp x' (openInclusion O D)).some.app A).symm
      · have hz := hD x (by rwa [← Category.assoc])
        obtain ⟨d₁⟩ := Op.pullComp x γ
        obtain ⟨d₂⟩ := Op.pullComp (x ≫ γ) j
        obtain ⟨d₃⟩ := Op.pullComp x (qS ≫ r)
        exact hz.of_iso ((d₂.app N).symm ≪≫ (d₁.app _).symm ≪≫ (P.holPull x).mapIso iN ≪≫ d₃.app X)
    · exact Or.inl (ha _ hx)
  exact ⟨asIso ((P.holPull γ).map ((P.holPull j).map a)) ≪≫ iN⟩

variable (τ : S₀ ≅ S₀) (p : S₀ ⟶ T₁) (p' : S₀' ⟶ V₁) (q₁ : T₁ ⟶ V₁)
  (hsq : IsPullback (toSchemeHom qS) (toSchemeHom p) (toSchemeHom p') (toSchemeHom q₁))
  (ι : T₁ ⟶ restrictOpen T W) (hπ : γ ≫ restrictHom π W _ le_rfl = τ.hom ≫ p ≫ ι)
  (hτ : Nonempty ((P.holPull (τ.inv ≫ qS ≫ r)).obj X ≅ (P.holPull (qS ≫ r)).obj X))
  (hcover : ∀ o, o ∈ toSchemeHom (openInclusion O (toSchemeHom π ⁻¹ᵁ W)) ⁻¹ᵁ D ∨
    o ∈ Set.range (toSchemeHom γ))

include I hg hr hA ha hD hsq hπ hτ hcover in
/-- **The local form of a family of twisted products.** Over `W` the direct image of the sections
is the direct image by `ι` of an inverse image from `V₁`. -/
theorem nonempty_restrict_family_iso :
    Nonempty ((P.holPull (openInclusion T W)).obj ((P.holPush π).obj A) ≅
      (P.holPush ι).obj ((P.holPull q₁).obj ((P.holPush p').obj ((P.holPull r).obj X)))) := by
  obtain ⟨e₀⟩ := nonempty_restrict_push_iso I π W γ ι (τ.hom ≫ p) (by rw [hπ, Category.assoc])
    _ hcover (I.operations.vanishesOn_pull (openInclusion O (toSchemeHom π ⁻¹ᵁ W)) hA)
  obtain ⟨e₁⟩ := nonempty_familyRestriction_iso P I pr e q D π W γ g hg qS r hr a hA ha hD
  obtain ⟨c₁⟩ := I.nonempty_pushComp τ.hom p
  obtain ⟨e₂⟩ := nonempty_push_iso_pull_inv P I τ
  obtain ⟨c₂⟩ := I.operations.pullComp τ.inv (qS ≫ r)
  obtain ⟨c₃⟩ := I.operations.pullComp qS r
  obtain ⟨b⟩ := I.operations.baseChange qS p p' q₁ hsq
  obtain ⟨t⟩ := hτ
  exact ⟨e₀ ≪≫ (P.holPush ι).mapIso ((P.holPush (τ.hom ≫ p)).mapIso e₁ ≪≫ (c₁.app _).symm ≪≫
    (P.holPush p).mapIso (e₂.app _ ≪≫ c₂.app X ≪≫ t ≪≫ (c₃.app X).symm) ≪≫
      (b.app _).symm)⟩

end SatakePackage.LanglandsSatake

end
