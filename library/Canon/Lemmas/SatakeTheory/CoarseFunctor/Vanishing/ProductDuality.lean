import Canon.Lemmas.CategoryTheory.Monoidal.BaseChangePairingUniversal
import Canon.Lemmas.CategoryTheory.Monoidal.DualOfUniversalPairings
import Canon.Lemmas.CategoryTheory.Monoidal.ExchangeProjection
import Canon.Lemmas.CategoryTheory.Monoidal.ProjectionFormula
import Canon.Lemmas.CategoryTheory.UniversalArrowSquare

/-!
# Duality along a projection

Let `g : A ⥤ C` be pullback of sheaves from a point, with right adjoint `g'`, and let `E` represent
the maps from direct images to the unit.  Let `p` and `q` be the pullbacks to the product with
another space and let base change and the projection formula hold.  Then `x ↦ p x ⊗ q E` represents
the maps from direct images along the projection to `x`, at exterior products with dualisable
objects.  When it does so everywhere and `E` has a dual, the direct image of `M` is the value of a
left adjoint of `p` at the tensor product of `M` with this dual.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.4, 5.1.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.Vanishing.exteriorTrace`: the trace on direct images.
* `SatakeTheory.CoarseFunctor.Vanishing.bijective_exteriorTrace`: duality at exterior products.
* `SatakeTheory.CoarseFunctor.Vanishing.exists_isUniversalArrowTo_of_exteriorTrace`: left adjoints.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace SatakeTheory.CoarseFunctor.Vanishing

variable {A B C T : Type*} [Category* A] [Category* B] [Category* C] [Category* T]
  [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory T]
  {g : A ⥤ C} {g' : C ⥤ A} (adjg : g ⊣ g') {f : A ⥤ B} {p : B ⥤ T} {p' : T ⥤ B}
  (adjp : p ⊣ p') {q : C ⥤ T} [f.Monoidal] [p.Monoidal]
  (e : f ⋙ p ⟶ g ⋙ q) {E : C} (ε : g'.obj E ⟶ 𝟙_ A)

/-- Two projection maps in a row are the projection map at the tensor product. -/
theorem projectionMap_tensor (x y : B) (Y : T) :
    adjp.projectionMap (x ⊗ y) Y ≫ p'.map (δ p x y ▷ Y ≫ (α_ _ _ _).hom) =
      (α_ _ _ _).hom ≫ x ◁ adjp.projectionMap y Y ≫ adjp.projectionMap x (p.obj y ⊗ Y) := by
  have h (x : B) (Y : T) : p.map (adjp.projectionMap x Y) ≫ adjp.counit.app (p.obj x ⊗ Y) =
      δ p x (p'.obj Y) ≫ p.obj x ◁ adjp.counit.app Y :=
    (adjp.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
  apply (adjp.homEquiv _ _).symm.injective
  rw [adjp.homEquiv_naturality_right_symm, adjp.homEquiv_naturality_left_symm,
    adjp.homEquiv_naturality_left_symm]
  simp only [adjp.homEquiv_counit, h, Category.assoc]
  dsimp only [Functor.id_obj, Functor.comp_obj] at h ⊢
  rw [← δ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp, h,
    MonoidalCategory.whiskerLeft_comp, whisker_exchange_assoc, associator_naturality_right,
    Functor.OplaxMonoidal.associativity_assoc]

/-- The trace on the direct image of a pullback, by base change. -/
def exteriorTrace [IsIso (adjg.exchangeMap adjp e E)] (x : B)
    [IsIso (adjp.projectionMap x (q.obj E))] : p'.obj (p.obj x ⊗ q.obj E) ⟶ x :=
  inv (adjp.projectionMap x (q.obj E)) ≫
    x ◁ (inv (adjg.exchangeMap adjp e E) ≫ f.map ε ≫ η f) ≫ (ρ_ x).hom

/-- The trace is natural. -/
theorem exteriorTrace_naturality [IsIso (adjg.exchangeMap adjp e E)] {x x' : B} (φ : x ⟶ x')
    [IsIso (adjp.projectionMap x (q.obj E))] [IsIso (adjp.projectionMap x' (q.obj E))] :
    p'.map (p.map φ ▷ q.obj E) ≫ exteriorTrace adjg adjp e ε x' =
      exteriorTrace adjg adjp e ε x ≫ φ := by
  rw [← cancel_epi (adjp.projectionMap x (q.obj E)),
    ← reassoc_of% adjp.projectionMap_naturality_left φ (q.obj E), exteriorTrace, exteriorTrace]
  simp only [IsIso.hom_inv_id_assoc, Category.assoc, ← rightUnitor_naturality]
  rw [whisker_exchange_assoc]

/-- If the trace is bijective, the direct image is the value of a left adjoint. -/
theorem exists_isUniversalArrowTo_of_exteriorTrace [IsIso (adjg.exchangeMap adjp e E)]
    [∀ x, IsIso (adjp.projectionMap x (q.obj E))] {M Q : T} [ExactPairing Q (q.obj E)]
    (h : ∀ x, Function.Bijective fun h : M ⟶ p.obj x ⊗ q.obj E =>
      p'.map h ≫ exteriorTrace adjg adjp e ε x) :
    ∃ η : M ⊗ Q ⟶ p.obj (p'.obj M), p.IsUniversalArrowTo η := by
  let t (x : B) : (M ⊗ Q ⟶ p.obj x) ≃ (p'.obj M ⟶ x) :=
    (tensorRightHomEquiv M Q (q.obj E) (p.obj x)).trans (Equiv.ofBijective _ (h x))
  refine ⟨(t _).symm (𝟙 _), fun x => ?_⟩
  refine (congrArg Function.Bijective (funext fun φ => ?_)).mp (t x).symm.bijective
  refine (t x).symm_apply_eq.2 ?_
  have h₁ : t _ ((t _).symm (𝟙 (p'.obj M))) = 𝟙 _ := Equiv.apply_symm_apply _ _
  simp only [t, Equiv.trans_apply, Equiv.ofBijective_apply] at h₁ ⊢
  rw [tensorRightHomEquiv_naturality, Functor.map_comp, Category.assoc, exteriorTrace_naturality,
    reassoc_of% h₁]

variable [MonoidalCategory C] [g.Monoidal]

/-- A universal pairing at the point. -/
theorem isTransposeUniversal_trace {n : C} [∀ Z, IsIso (adjg.projectionMap Z n)]
    (hε : ∀ c : C, Function.Bijective fun h : c ⟶ E => g'.map h ≫ ε) {r : A}
    {ε₀ : g.obj r ⊗ n ⟶ E} (h₀ : ∀ V, Function.Bijective fun z : V ⟶ r => g.map z ▷ n ≫ ε₀) :
    IsTransposeUniversal (adjg.projectionMap r n ≫ g'.map ε₀ ≫ ε) := fun Z => by
  refine (congrArg Function.Bijective (funext fun z => ?_)).mp
    (((asIso (adjg.projectionMap Z n)).symm.homFromEquiv.bijective.comp (hε _)).comp (h₀ Z))
  simp [← reassoc_of% adjg.projectionMap_naturality_left z n]

/-- **Duality along a projection** at exterior products. -/
theorem bijective_exteriorTrace [q.Monoidal] [NatTrans.IsMonoidal e]
    (hε : ∀ c : C, Function.Bijective fun h : c ⟶ E => g'.map h ≫ ε)
    [∀ c, IsIso (adjg.exchangeMap adjp e c)] {n n' : C} [ExactPairing n n']
    [∀ Z, IsIso (adjg.projectionMap Z n)] [∀ x c, IsIso (adjp.projectionMap x (q.obj c))]
    {d : A} [ExactPairing (g'.obj n) d] (V x : B) :
    Function.Bijective fun h : p.obj V ⊗ q.obj n ⟶ p.obj x ⊗ q.obj E =>
      p'.map h ≫ exteriorTrace adjg adjp e ε x := by
  obtain ⟨ε₀, h₀⟩ := adjg.exists_universal_pairing (n := n) (n' := n') E
  let r := g'.obj (E ⊗ n')
  let ev := adjg.projectionMap r n ≫ g'.map ε₀ ≫ ε
  have hu : IsTransposeUniversal ev := isTransposeUniversal_trace adjg ε hε h₀
  obtain ⟨P, hP⟩ := exists_exactPairing_of_pairingAt ev fun W =>
    hu.pairingAt_of_exactPairing (d := d) W
  let _ := Functor.Monoidal.mapExactPairing f (g'.obj n) r
  have hx := isTransposeUniversal_pairingAt (f.obj (g'.obj n)) (f.obj r) x V
  have hev : ε_ (f.obj (g'.obj n)) (f.obj r) = μ f r (g'.obj n) ≫ f.map ev ≫ η f := by
    rw [← hP]
    rfl
  refine (Function.Bijective.of_comp_iff _ (Adjunction.bijective_pairing_baseChange adjg adjp e
    (n' := n') (x := x) ε₀ h₀ V)).1 ?_
  let i := whiskerLeftIso V (asIso (adjg.exchangeMap adjp e n)) ≪≫
    asIso (adjp.projectionMap V (q.obj n))
  refine (Function.Bijective.of_comp_iff' i.homFromEquiv.symm.bijective _).1 ?_
  refine (congrArg Function.Bijective (funext fun z => ?_)).mp hx
  let κ : p.obj (f.obj r) ⊗ q.obj n ⟶ q.obj E :=
    e.app r ▷ q.obj n ≫ μ q (g.obj r) n ≫ q.map ε₀
  have key : f.obj r ◁ adjg.exchangeMap adjp e n ≫ adjp.projectionMap (f.obj r) (q.obj n) ≫
      p'.map κ = μ f r (g'.obj n) ≫ f.map (adjg.projectionMap r n ≫ g'.map ε₀) ≫
        adjg.exchangeMap adjp e E := by
    have h := (cancel_epi (μ f r (g'.obj n))).2 (adjg.map_projectionMap_exchangeMap adjp e r n)
    rw [Functor.Monoidal.μ_δ_assoc] at h
    have hn := adjg.exchangeMap_naturality adjp e ε₀
    simp only [κ, Functor.map_comp, Category.assoc] at h hn ⊢
    rw [hn, ← reassoc_of% h, ← p'.map_comp_assoc, Functor.Monoidal.δ_μ, p'.map_id,
      Category.id_comp]
  rw [hev]
  change z ▷ f.obj (g'.obj n) ≫ (α_ _ _ _).hom ≫ x ◁ (μ f r (g'.obj n) ≫ f.map ev ≫ η f) ≫
    (ρ_ x).hom = (V ◁ adjg.exchangeMap adjp e n ≫ adjp.projectionMap V (q.obj n)) ≫
      p'.map (p.map z ▷ q.obj n ≫ δ p x (f.obj r) ▷ q.obj n ≫ (α_ _ _ _).hom ≫ p.obj x ◁ κ) ≫
        inv (adjp.projectionMap x (q.obj E)) ≫
          x ◁ (inv (adjg.exchangeMap adjp e E) ≫ f.map ε ≫ η f) ≫ (ρ_ x).hom
  have ha := projectionMap_tensor adjp x (f.obj r) (q.obj n)
  simp only [Functor.map_comp, Category.assoc] at ha ⊢
  rw [← reassoc_of% adjp.projectionMap_naturality_left z (q.obj n), whisker_exchange_assoc,
    reassoc_of% ha, ← reassoc_of% adjp.projectionMap_naturality_right x κ, IsIso.hom_inv_id_assoc,
    associator_naturality_right_assoc]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc]
  rw [reassoc_of% key, IsIso.hom_inv_id_assoc]
  simp [ev]

end SatakeTheory.CoarseFunctor.Vanishing
