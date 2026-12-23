import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.PointSheaves

/-!
# Products of maps to the values of functors, with sheaves on the point as complexes

Let `G M` be the complex of maps from an object `u` to `M`, as a sheaf on the point, and likewise
for objects `u₁` and `u₂` of two other categories.  If the complexes of exterior products are tensor
products, all maps from `u` to the shifts of an exterior product are sums of products of maps from
`u₁` and `u₂`, in one way.

## Main definitions and results

* `MainEquivalence.IsMapsFrom`: complexes of maps from an object.
* `MainEquivalence.IsMapsFrom.exists_linearEquiv`: isomorphic complexes.
* `MainEquivalence.IsMapsFrom.nonempty_valueProducts`: the products.
-/

universe u

open CategoryTheory MonoidalCategory InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor

noncomputable section

namespace MainEquivalence

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours linearColours
  monoidalLinearColours

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

section Maps

variable {C : Type*} [Category* C] [Preadditive C] [Linear k C] [HasShift C ℤ]

/-- The sheaf `G M` on the point is **the complex of maps from `u` to `M`**. -/
def IsMapsFrom (u : C) (G : C ⥤ ColoursQCoh hm (point k)) : Prop :=
  ∃ (F : ColoursQCoh hm (point k) ⥤ C) (_ : F ⊣ G) (_ : G.CommShift ℤ),
    G.Additive ∧ G.Linear k ∧ Nonempty (F.obj (𝟙_ _) ≅ u)

/-- Isomorphic functors give complexes of maps from isomorphic objects. -/
theorem IsMapsFrom.of_iso {u u' : C} {G G' : C ⥤ ColoursQCoh hm (point k)} (h : IsMapsFrom u G)
    (e : u ≅ u') (i : G ≅ G') : IsMapsFrom u' G' := by
  obtain ⟨F, a, _, _, _, ⟨w⟩⟩ := h
  exact ⟨F, a.ofNatIsoRight i, .ofIso i ℤ, Functor.additive_of_iso i, Functor.linear_of_iso k i,
    ⟨w ≪≫ e⟩⟩

variable {C' Q : Type*} [Category* C'] [Preadditive C'] [Linear k C'] [HasShift C' ℤ] [Category* Q]

/-- Functors with isomorphic complexes of maps from two objects have the same maps from them. -/
theorem IsMapsFrom.exists_linearEquiv {u : C} {G : C ⥤ ColoursQCoh hm (point k)}
    (h : IsMapsFrom u G) {u' : C'} {G' : C' ⥤ ColoursQCoh hm (point k)} (h' : IsMapsFrom u' G')
    {e : Q ⥤ C} {e' : Q ⥤ C'} (J : e ⋙ G ≅ e' ⋙ G') :
    ∃ Θ : ∀ (N : Q) (m : ℤ), (u ⟶ (e.obj N)⟦m⟧) ≃ₗ[k] (u' ⟶ (e'.obj N)⟦m⟧),
      ∀ {N N' : Q} (f : N ⟶ N') (m : ℤ) (x : u ⟶ (e.obj N)⟦m⟧),
        Θ N' m (x ≫ (e.map f)⟦m⟧' ) = Θ N m x ≫ (e'.map f)⟦m⟧' := by
  obtain ⟨F, a, _, _, _, ⟨w⟩⟩ := h
  obtain ⟨F', a', _, _, _, ⟨w'⟩⟩ := h'
  have (n : ℤ) := linear_shiftColours (hm := hm) (point k) n
  let E (N : Q) (m : ℤ) := LinearEquiv.ofBijective _ (bijective_shiftedHom (k := k) a' w' m
    (e'.obj N))
  let t (N : Q) (m : ℤ) := Linear.rightComp k ((𝟙_ _)⟦-m⟧) (J.hom.app N) ∘ₗ
    shiftedHom k a w m (e.obj N)
  have ht (N : Q) (m : ℤ) : Function.Bijective (t N m) :=
    (J.app N).homToEquiv.bijective.comp (bijective_shiftedHom (k := k) a w m _)
  refine ⟨fun N m => (LinearEquiv.ofBijective _ (ht N m)).trans (E N m).symm,
    fun {N N'} f m x => (E N' m).injective ?_⟩
  have h₁ : E N' m ((E N m).symm (t N m x) ≫ (e'.map f)⟦m⟧' ) = t N m x ≫ G'.map (e'.map f) :=
    (shiftedHom_comp a' w' m _ _).trans (congrArg (· ≫ _) ((E N m).apply_symm_apply _))
  refine ((E N' m).apply_symm_apply _).trans (Eq.trans ?_ h₁.symm)
  change shiftedHom k a w m _ (x ≫ (e.map f)⟦m⟧' ) ≫ J.hom.app N' =
    (shiftedHom k a w m _ x ≫ J.hom.app N) ≫ _
  rw [shiftedHom_comp, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (J.hom.naturality f)

end Maps

variable {C₁ C₂ C Q₁ Q₂ Q : Type*} [Category* C₁] [Category* C₂] [Category* C] [Preadditive C₁]
  [Preadditive C₂] [Preadditive C] [Linear k C₁] [Linear k C₂] [Linear k C] [HasShift C₁ ℤ]
  [HasShift C₂ ℤ] [HasShift C ℤ] [Category* Q₁] [Category* Q₂] [Category* Q]
  {G₁ : C₁ ⥤ ColoursQCoh hm (point k)} {G₂ : C₂ ⥤ ColoursQCoh hm (point k)}
  {G : C ⥤ ColoursQCoh hm (point k)} {u₁ : C₁} {u₂ : C₂} {u : C}

/-- **Products of maps** from two objects, for functors whose complexes are tensor products. -/
theorem IsMapsFrom.nonempty_valueProducts (h₁ : IsMapsFrom u₁ G₁) (h₂ : IsMapsFrom u₂ G₂)
    (h : IsMapsFrom u G) {e₁ : Q₁ ⥤ C₁} {e₂ : Q₂ ⥤ C₂} {e : Q ⥤ C} {Z : Q₁ ⥤ Q₂ ⥤ Q}
    (J : (e₁ ⋙ G₁) ⋙ curriedTensor _ ⋙ (Functor.whiskeringLeft _ _ _).obj (e₂ ⋙ G₂) ≅
      Z ⋙ (Functor.whiskeringRight _ _ _).obj (e ⋙ G)) :
    Nonempty (ValueProducts k u₁ u₂ u e₁ e₂ e Z) := by
  obtain ⟨F₁, a₁, _, _, _, ⟨w₁⟩⟩ := h₁
  obtain ⟨F₂, a₂, _, _, _, ⟨w₂⟩⟩ := h₂
  obtain ⟨F, a, _, _, _, ⟨w⟩⟩ := h
  have (n : ℤ) := linear_shiftColours (hm := hm) (point k) n
  have (i : ℤ) := isEquivalence_tensorLeft_unitShift (hm := hm) (Y := point k) i
  have (I : Type u) (L : ColoursQCoh hm (point k)) := preservesCoproducts_tensorRight L I
  have hS := isScalarFamily_unitShifts (hm := hm)
  let σ (i j m : ℤ) (h : i + j = m) :=
    (nonempty_unitShift_iso_tensor (hm := hm) (Y := point k) h).some
  exact ⟨{
    mul := valueProduct a₁ a₂ a w₁ w₂ w J σ
    mul_comp := valueProduct_comp a₁ a₂ a w₁ w₂ w J σ
    mem_span := mem_span_valueProduct a₁ a₂ a w₁ w₂ w J σ hS
    exists_apply_mul := exists_apply_valueProduct a₁ a₂ a w₁ w₂ w J σ hS }⟩

end MainEquivalence

end
