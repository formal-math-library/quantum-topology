import Canon.Lemmas.MainEquivalence.Deformations.Proofs.ComparedTraces
import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.HomotopicRestrictions

/-!
# Families on which traces of a section vanish

A section `s` of an associated sheaf on local systems under `σ` has traces on every family whose
point is `σ`, after natural maps with coefficients. They vanish on a family if they do on one that
corresponds to it.

## Main definitions and results

* `SatakeTheory.MainEquivalence.TracesVanish`, `SatakeTheory.MainEquivalence.TracesVanishOn`
* `SatakeTheory.MainEquivalence.tracesVanish_of_isEquivalence`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite SSet
  AlgebraicGeometry DerivedGeometry InfinityCat DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.Tori SatakeTheory.CoarseFunctor HopfAlgebra
  _root_.MainEquivalence

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] preadditiveColours

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k)) {X : Over (Spec (CommRingCat.of k))}
  {H : Type u} [CommRing H] [HopfAlgebra k H]
  {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
  {G : (TrivialTorsors.sections k H : SSet.{u + 1}) ⟶ (QCohTensor BG : SSet.{u + 1})}
  (hG : IsRealisation η G) {S O O₀ : Prestack k} {σ : S ⟶ localSystems X BG}
  {A : FDComod.{u, u} k H}
  (s : 𝟙_ _ ⟶ (pullbackColourMap hm (prod.map σ (𝟙 _) ≫ universalMap X BG)).obj
    (hG.sheaves.obj A)) {ι : O₀ ⟶ O} {f : O ⟶ localSystems X BG} {u : O₀ ⟶ S}

omit [CharZero k] [Quasicategory (DGAlgebra k)] in
/-- The families of local systems of a commutative square. -/
theorem prodMap_universalMap_eq (hu : u ≫ σ = ι ≫ f) :
    prod.map u (𝟙 _) ≫ prod.map σ (𝟙 _) ≫ universalMap X BG =
      prod.map ι (𝟙 _) ≫ prod.map f (𝟙 _) ≫ universalMap X BG :=
  (familyOfMap_comp u σ).symm.trans ((congrArg familyOfMap hu).trans (familyOfMap_comp ι f))

/-- **The traces of a section vanish** after a natural map with coefficients. -/
def TracesVanish (hu : u ≫ σ = ι ≫ f) {L : ColoursQCoh hm (prod O₀ (schemeDeRham X))}
    (κ : pullbackColourMap hm (prod.map ι (𝟙 (schemeDeRham X))) ⟶
      pullbackColourMap hm (prod.map ι (𝟙 _)) ⋙ tensorRight L) : Prop :=
  ∀ {V : FDComod.{u, u} k H} (t : A ⊗ V ⟶ V) (Y : ColoursQCoh hm (prod O₀ (schemeDeRham X)))
    [ExactPairing ((hG.sheaves ⋙ pullbackColourMap hm (prod.map f (𝟙 _) ≫ universalMap X BG) ⋙
      pullbackColourMap hm (prod.map ι (𝟙 _))).obj V) Y],
    coefficientTrace Y (sectionMap (W := hG.sheaves ⋙ pullbackColourMap hm
      (prod.map f (𝟙 _) ≫ universalMap X BG) ⋙ pullbackColourMap hm
        (prod.map ι (𝟙 (schemeDeRham X))))
      (restrictVector (colourPullbacks hm) (prodMap_universalMap_eq hu) s ≫
        ((colourPullbacks hm).comp rfl).inv.app _) t ≫ κ.app _) = 0

/-- **Traces of a section vanish on a family** if they do on a corresponding one. -/
theorem tracesVanish_of_isEquivalence (hσ : leftFibrations (Hom.points σ)) (hu : u ≫ σ = ι ≫ f)
    {O' E : Prestack k} {ι' : E ⟶ O'} {g : O' ⟶ localSystems X BG} {v : E ⟶ S}
    (hv : v ≫ σ = ι' ≫ g) {r : O' ⟶ O} (hr : InfinityCat.IsEquivalence (Hom.points r))
    (hg : r ≫ f = g) {q : E ⟶ O₀} (hq : InfinityCat.IsEquivalence (Hom.points q))
    (hqr : q ≫ ι = ι' ≫ r) {w : E.points _⦋0⦌} (hw₀ : IsStronglyInitial w)
    (j : Edge ((Hom.points (q ≫ u)).app _ w) ((Hom.points v).app _ w))
    {y : (localSystems X BG).points _⦋0⦌}
    (hj : (Hom.points σ).app _ j.edge = (localSystems X BG).points.σ 0 y)
    (h : ∀ {L : ColoursQCoh hm (prod E (schemeDeRham X))}
      (κ : pullbackColourMap hm (prod.map ι' (𝟙 (schemeDeRham X))) ⟶
        pullbackColourMap hm (prod.map ι' (𝟙 _)) ⋙ tensorRight L), TracesVanish hm hG s hv κ)
    {L : ColoursQCoh hm (prod O₀ (schemeDeRham X))}
    (κ : pullbackColourMap hm (prod.map ι (𝟙 (schemeDeRham X))) ⟶
      pullbackColourMap hm (prod.map ι (𝟙 _)) ⋙ tensorRight L) : TracesVanish hm hG s hu κ := by
  intro V t Y hY
  have hp {A B C : Prestack k} (i : A ⟶ B) (j : B ⟶ C) :
      prod.map i (𝟙 (schemeDeRham X)) ≫ prod.map j (𝟙 _) = prod.map (i ≫ j) (𝟙 _) :=
    (prod.map_map _ _ _ _).trans (congrArg _ (Category.comp_id _))
  have : ((colourPullbacks hm).map (prod.map r (𝟙 (schemeDeRham X)))).IsEquivalence :=
    isEquivalence_pullbackColourMap hm _ (isEquivalence_prodMap hr _)
  have : ((colourPullbacks hm).map (prod.map q (𝟙 (schemeDeRham X)))).IsEquivalence :=
    isEquivalence_pullbackColourMap hm _ (isEquivalence_prodMap hq _)
  have : ((colourPullbacks hm).map (prod.map q (𝟙 (schemeDeRham X)))).PreservesZeroMorphisms :=
    preservesZeroMorphisms_pullbackColourMap hm _
  have hw : prod.map q (𝟙 (schemeDeRham X)) ≫ prod.map ι (𝟙 _) ≫ prod.map f (𝟙 _) ≫
      universalMap X BG = prod.map ι' (𝟙 _) ≫ prod.map g (𝟙 _) ≫ universalMap X BG := by
    have e : q ≫ ι ≫ f = ι' ≫ g := by rw [← Category.assoc, hqr, Category.assoc, hg]
    exact (congrArg (prod.map q (𝟙 _) ≫ ·) (familyOfMap_comp ι f).symm).trans
      ((familyOfMap_comp q (ι ≫ f)).symm.trans ((congrArg familyOfMap e).trans
        (familyOfMap_comp ι' g)))
  let _ : ExactPairing ((hG.sheaves ⋙ (colourPullbacks hm).map (prod.map f (𝟙 _) ≫
    universalMap X BG) ⋙ (colourPullbacks hm).map (prod.map ι (𝟙 _))).obj V) Y := hY
  refine coefficientTrace_eq_zero_of_square (colourPullbacks hm) (q := prod.map r (𝟙 _))
    (q₀ := prod.map q (𝟙 _)) ?_ ?_ (prodMap_universalMap_eq hu) (prodMap_universalMap_eq hv) hw
    ?_ t (fun κ' Y' hY' => ?_) κ Y
  · exact (hp ι' r).trans ((congrArg (prod.map · _) hqr.symm).trans (hp q ι).symm)
  · exact (familyOfMap_comp r f).symm.trans (congrArg familyOfMap hg)
  · have e : (q ≫ u) ≫ σ = v ≫ σ := by
      rw [Category.assoc, hu, ← Category.assoc, hqr, Category.assoc, hg, hv]
    have e' : prod.map (q ≫ u) (𝟙 (schemeDeRham X)) ≫ prod.map σ (𝟙 _) ≫ universalMap X BG =
        prod.map ι' (𝟙 _) ≫ prod.map g (𝟙 _) ≫ universalMap X BG :=
      prodMap_universalMap_eq (e.trans hv)
    exact (restrictVector_restrictVector (colourPullbacks hm) (hp q u) (prodMap_universalMap_eq hu)
      hw e' s).trans (restrictVector_eq_of_edge hm hσ e hw₀ j hj e' (prodMap_universalMap_eq hv) s)
  · let _ : ExactPairing ((hG.sheaves ⋙ pullbackColourMap hm (prod.map g (𝟙 _) ≫
      universalMap X BG) ⋙ pullbackColourMap hm (prod.map ι' (𝟙 _))).obj V) Y' := hY'
    exact h κ' t Y'

section

variable {σ : (localSystems X BG).points _⦋0⦌}
  (s : 𝟙_ _ ⟶ (pullbackColourMap hm (prod.map (pointSlice.toBase _ σ) (𝟙 _) ≫
    universalMap X BG)).obj (hG.sheaves.obj A))

/-- **The traces of a section vanish on a family** `f` over `O`, after all natural maps with
coefficients on its point `z`. -/
def TracesVanishOn {O : Prestack k} (f : O ⟶ localSystems X BG) (z : O.points _⦋0⦌) : Prop :=
  ∀ {u : pointSlice O z ⟶ pointSlice (localSystems X BG) σ}
    (hu : u ≫ pointSlice.toBase _ σ = pointSlice.toBase _ z ≫ f)
    (_ : (Hom.points u).app (op ⦋0⦌) (pointSlice.identityPoint _ z) = pointSlice.identityPoint _ σ)
    {L : ColoursQCoh hm (prod (pointSlice O z) (schemeDeRham X))}
    (κ : pullbackColourMap hm (prod.map (pointSlice.toBase _ z) (𝟙 (schemeDeRham X))) ⟶
      pullbackColourMap hm (prod.map (pointSlice.toBase _ z) (𝟙 (schemeDeRham X))) ⋙
        tensorRight L), TracesVanish hm hG s hu κ

end

end SatakeTheory.MainEquivalence
