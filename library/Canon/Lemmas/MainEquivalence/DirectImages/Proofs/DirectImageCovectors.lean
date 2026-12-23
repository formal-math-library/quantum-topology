import Canon.Lemmas.MainEquivalence.Covectors.Proofs.CrystalRules
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.CovectorSupport

/-!
# Covectors of direct images

A covector of the target of a map belongs to the direct image of a crystal if it belongs to the
target of a universal arrow from the crystal to an inverse image.  This does not depend on the
choice of the direct image, and is compatible with composites of maps and with triangles.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.Joint.IsDirectImageCovector`
* `SatakeTheory.CoarseFunctor.Joint.isDirectImageCovector_comp_iff`: composites of maps.
* `SatakeTheory.CoarseFunctor.Joint.IsDirectImageCovector.of_distTriang`: triangles.
-/

noncomputable section

universe u

open CategoryTheory Limits DerivedGeometry DerivedGeometry.ClassicalPrestack Pretriangulated
open DerivedGeometry.Prestack
  (isStableCategory_qcoh preservesSmallColimits_underlyingPullback_field)

namespace CategoryTheory.Functor.IsUniversalArrowTo

variable {B C D : Type*} [Category* B] [Category* C] [Category* D]

/-- **Composites of universal arrows** are compatible with maps. -/
theorem exists_comp {G : D ⥤ C} {R : C ⥤ B} {P : D ⥤ B} (hP : P = G ⋙ R) {X : B} {M : C} {N : D}
    {σ : X ⟶ R.obj M} (hσ : R.IsUniversalArrowTo σ) {η : M ⟶ G.obj N}
    (hη : G.IsUniversalArrowTo η) :
    ∃ τ : X ⟶ P.obj N, P.IsUniversalArrowTo τ ∧ ∀ (α : X ⟶ X) (γ : M ⟶ M) (β : N ⟶ N),
      α ≫ σ = σ ≫ R.map γ → γ ≫ η = η ≫ G.map β → α ≫ τ = τ ≫ P.map β := by
  subst hP
  refine ⟨σ ≫ R.map η, (comp_iff hσ η).2 hη, fun α γ β h₁ h₂ => ?_⟩
  rw [reassoc_of% h₁, Category.assoc, Functor.comp_map, ← R.map_comp, ← R.map_comp, h₂]

end CategoryTheory.Functor.IsUniversalArrowTo

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k] {F F' F'' : CommAlgCat.{u} k ⥤ Type u} (f : F ⟶ F')
  (f' : F' ⟶ F'')

/-- **Inverse images of crystals are triangulated.** -/
theorem exists_isTriangulated_inverse :
    ∃ _ : (inverse f).CommShift ℤ, (inverse f).IsTriangulated :=
  StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh (ofFunctor F').deRham)
    (hD := isStableCategory_qcoh (ofFunctor F).deRham)
    (preservesSmallColimits_underlyingPullback_field (deRhamMap (ofFunctorMap f)))

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {A : Type u} [CommRing A] [Algebra k A] {G G' : Crystals F} {N : Crystals F'}
  {K : CommAlgCat.{u} k} [IsDomain K] {χ : A →ₐ[k] K}

/-- The points over a covector along a composite. -/
theorem mem_characteristicPoints_comp_iff {α : A →ₐ[k] End G} {z : F''.obj K}
    {ζ : FunctorCovector z} {x : F.obj K} : x ∈ characteristicPoints (f ≫ f') α χ ζ ↔
      ∃ (y : F'.obj K) (hy : f'.app K y = z), x ∈ characteristicPoints f α χ (ζ.comap f' hy) :=
  ⟨fun ⟨h, hx⟩ => ⟨f.app _ x, h, rfl, hx⟩, fun ⟨_, hy, h, hx⟩ =>
    ⟨(congrArg (f'.app _) h).trans hy, hx⟩⟩

/-- A covector of the target of a map *belongs to the direct image* of a crystal on which an algebra
acts. -/
def IsDirectImageCovector (α : A →ₐ[k] End G) (χ : A →ₐ[k] K) {y : F'.obj K}
    (ξ : FunctorCovector y) : Prop :=
  ∃ (N : Crystals F') (η : G ⟶ (inverse f).obj N) (β : A →ₐ[k] End N),
    (inverse f).IsUniversalArrowTo η ∧ (∀ a, α a ≫ η = η ≫ (inverse f).map (β a)) ∧
      IsCharacteristic (X := ofFunctor F') (x := (⟨K, y⟩ : F'.Elements)) β χ ξ

variable {f f'} {α : A →ₐ[k] End G} {α' : A →ₐ[k] End G'} {β : A →ₐ[k] End N} {y : F'.obj K}
  {ξ : FunctorCovector y}

/-- **All direct images of a crystal have the same covectors.** -/
theorem isDirectImageCovector_iff {η : G ⟶ (inverse f).obj N}
    (hη : (inverse f).IsUniversalArrowTo η) (hβ : ∀ a, α a ≫ η = η ≫ (inverse f).map (β a)) :
    IsDirectImageCovector f α χ ξ ↔
      IsCharacteristic (X := ofFunctor F') (x := (⟨K, y⟩ : F'.Elements)) β χ ξ := by
  refine ⟨fun ⟨N', η', β', hη', hβ', h⟩ => ?_, fun h => ⟨N, η, β, hη, hβ, h⟩⟩
  obtain ⟨u, hu : η' ≫ (inverse f).map u = η⟩ := (hη' _).2 η
  obtain ⟨v, hv : η ≫ (inverse f).map v = η'⟩ := (hη _).2 η'
  refine (isCharacteristic_iff_of_iso ⟨u, v, (hη' _).1 ?_, (hη _).1 ?_⟩
    fun a => (hη' _).1 ?_).1 h
  · simp [reassoc_of% hu, hv]
  · simp [reassoc_of% hv, hu]
  · dsimp
    rw [Functor.map_comp, Functor.map_comp, reassoc_of% hu, ← hβ, ← reassoc_of% hβ', hu]

/-- **The direct image of zero has no covectors.** -/
theorem IsDirectImageCovector.not_isZero (h : IsDirectImageCovector f α χ ξ) : ¬ IsZero G := by
  obtain ⟨N, η, β, hη, -, h⟩ := h
  exact fun hG => h.not_isZero ((IsZero.iff_id_eq_zero N).2 ((hη N).1 (hG.eq_of_src _ _)))

/-- The direct images of isomorphic crystals have the same covectors. -/
theorem isDirectImageCovector_iff_of_iso (e : G ≅ G') (he : ∀ a, α a ≫ e.hom = e.hom ≫ α' a) :
    IsDirectImageCovector f α χ ξ ↔ IsDirectImageCovector f α' χ ξ := by
  have h {G G' : Crystals F} {α : A →ₐ[k] End G} {α' : A →ₐ[k] End G'} (e : G ≅ G')
      (he : ∀ a, α a ≫ e.hom = e.hom ≫ α' a) (h : IsDirectImageCovector f α' χ ξ) :
      IsDirectImageCovector f α χ ξ := by
    obtain ⟨N, η, β, hη, hβ, h⟩ := h
    exact ⟨N, e.hom ≫ η, β, (Functor.IsUniversalArrowTo.precomp_iff _ _).2 hη, fun a => by
      rw [reassoc_of% he, hβ, Category.assoc], h⟩
  exact ⟨h e.symm fun a => by rw [Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, he,
    e.inv_hom_id_assoc], h e he⟩

/-- **Direct images along a composite** are direct images of direct images. -/
theorem isDirectImageCovector_comp_iff {η : G ⟶ (inverse f).obj N}
    (hη : (inverse f).IsUniversalArrowTo η) (hβ : ∀ a, α a ≫ η = η ≫ (inverse f).map (β a))
    {z : F''.obj K} {ζ : FunctorCovector z} :
    IsDirectImageCovector (f ≫ f') α χ ζ ↔ IsDirectImageCovector f' β χ ζ := by
  refine ⟨fun ⟨M, τ, γ, hτ, hγ, h⟩ => ?_, fun ⟨M, ε, γ, hε, hγ, h⟩ => ?_⟩
  · obtain ⟨ε, hε, hε'⟩ := hη.exists_factor (inverse_comp f f') hτ
    exact ⟨M, ε, γ, hε, fun a => hε' _ _ _ (hβ a) (hγ a), h⟩
  · obtain ⟨τ, hτ, hτ'⟩ := hη.exists_comp (inverse_comp f f') hε
    exact ⟨M, τ, γ, hτ, fun a => hτ' _ _ _ (hβ a) (hγ a), h⟩

/-- **Isolated covectors of direct images** along maps that see them. -/
theorem isDirectImageCovector_iff_nonempty [IsNoetherianRing A] (hf : SeesIsolatedCovectors f)
    (h : ∃ (N : Crystals F') (η : G ⟶ (inverse f).obj N), (inverse f).IsUniversalArrowTo η)
    {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K] {χ : A →ₐ[k] CommAlgCat.of k K}
    {y : F'.obj (CommAlgCat.of k K)} {ξ : FunctorCovector y}
    (hfin : (characteristicPoints f α χ ξ).Finite) :
    IsDirectImageCovector f α χ ξ ↔ (characteristicPoints f α χ ξ).Nonempty := by
  obtain ⟨N, η, hη⟩ := h
  obtain ⟨β, hβ⟩ := hη.exists_algHom α
  rw [isDirectImageCovector_iff hη hβ]
  exact hf η α β hη hβ χ ξ hfin

/-- **Triangles**: a covector of the direct image of the middle term is one for an outer term. -/
theorem IsDirectImageCovector.of_distTriang [IsNoetherianRing A]
    (hf : ∀ G : Crystals F, ∃ (N : Crystals F') (η : G ⟶ (inverse f).obj N),
      (inverse f).IsUniversalArrowTo η)
    {T : Triangle (Crystals F)} (hT : T ∈ distTriang _)
    {α₁ : A →ₐ[k] End T.obj₁} {α₂ : A →ₐ[k] End T.obj₂} {α₃ : A →ₐ[k] End T.obj₃}
    (h₁ : ∀ a, α₁ a ≫ T.mor₁ = T.mor₁ ≫ α₂ a) (h₂ : ∀ a, α₂ a ≫ T.mor₂ = T.mor₂ ≫ α₃ a)
    (h : IsDirectImageCovector f α₂ χ ξ) :
    IsDirectImageCovector f α₁ χ ξ ∨ IsDirectImageCovector f α₃ χ ξ := by
  obtain ⟨_, _⟩ := exists_isTriangulated_inverse f
  have : (inverse f).IsRightAdjoint := Functor.IsUniversalArrowTo.isRightAdjoint hf
  let adj := Adjunction.ofIsRightAdjoint (inverse f)
  let := adj.leftAdjointCommShift ℤ
  have := adj.commShift_of_rightAdjoint ℤ
  have := adj.isTriangulated_leftAdjoint
  choose β hβ using fun (G : Crystals F) (α : A →ₐ[k] End G) =>
    (adj.isUniversalArrowTo_unit G).exists_algHom α
  have hc {G G' : Crystals F} {α : A →ₐ[k] End G} {α' : A →ₐ[k] End G'} {g : G ⟶ G'}
      (hg : ∀ a, α a ≫ g = g ≫ α' a) (a : A) :
      β G α a ≫ (inverse f).leftAdjoint.map g = (inverse f).leftAdjoint.map g ≫ β G' α' a := by
    refine (adj.isUniversalArrowTo_unit G _).1 ?_
    have := adj.unit.naturality g
    dsimp at this ⊢
    rw [Functor.map_comp, Functor.map_comp, ← reassoc_of% hβ, ← this, reassoc_of% hg, hβ,
      reassoc_of% this]
  rw [isDirectImageCovector_iff (adj.isUniversalArrowTo_unit _) (hβ _ _)] at h ⊢
  rw [isDirectImageCovector_iff (adj.isUniversalArrowTo_unit _) (hβ _ _)]
  exact h.of_distTriang ((inverse f).leftAdjoint.map_distinguished T hT) (hc h₁) (hc h₂)

end SatakeTheory.CoarseFunctor.Joint

end
