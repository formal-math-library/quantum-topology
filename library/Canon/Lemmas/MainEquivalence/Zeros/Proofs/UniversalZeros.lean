import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ChartSlice
import Canon.Lemmas.MainEquivalence.Quotients.Proofs.ColourQuotient
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.TupleSheaves

/-!
# Sheaves on the stack of lines at the zeros of a section

Let symmetric sheaves on tuples of points have universal invariant arrows to a sheaf on the stack of
lines.  Let a section of a line over a chart have ordered zeros over a finite cover `T` of a scheme
`S`, and let the symmetric sheaf at these zeros have a universal invariant arrow to a crystal on
`S`.  Then the sheaf on the chart receives a universal arrow from this crystal.

## Main definitions and results

* `MainEquivalence.restrictToLine`: the restriction of crystals to a line.
* `MainEquivalence.exists_isUniversalArrowTo_chart`: the universal arrow.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open HopfAlgebra ClassicalLanglands LanglandsTheory LanglandsTheory.BunPicard LanglandsStatement
open LanglandsSpectral SatakeTheory SatakeTheory.MainEquivalence DerivedGeometry
open DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (schemeDeRham isStableCategory_qcoh sheafPullback underlyingPullback)
open DerivedGeometry.ReductionPoint (schemePointsPrestack)
open SatakeTheory.CoarseFunctor (chartToScheme isEquivalence_sheafPullback_chartToScheme
  areNaturallyEquivalent_chartToScheme)
open SatakeTheory.CoarseFunctor.Joint (chartRestriction)

namespace SatakeTheory.MainEquivalence

section Arrows

variable {B D : Type*} [Category* B] [Category* D] {f : B ⥤ D} {c : D} {G : Type*} [Group G]
  {a : ArrowAction f c G} {P : B} {e : c ⟶ f.obj P}

/-- Invariant arrows come from one universal invariant arrow. -/
theorem IsUniversalInvariant.existsUnique (he : IsUniversalInvariant (fun _ : Unit => a) fun _ => e)
    {N : B} {φ : c ⟶ f.obj N} (hφ : a.IsInvariant φ) : ∃! ψ : P ⟶ N, e ≫ f.map ψ = φ :=
  let ⟨ψ, hψ, h⟩ := he.2 (fun _ => φ) fun _ => hφ
  ⟨ψ, hψ (), fun ψ' hψ' => h ψ' fun _ => hψ'⟩

/-- Universal invariant arrows to isomorphic objects. -/
theorem IsUniversalInvariant.comp_iso (he : IsUniversalInvariant (fun _ : Unit => a) fun _ => e)
    {P' : B} (κ : P ≅ P') :
    IsUniversalInvariant (fun _ : Unit => a) fun _ => e ≫ f.map κ.hom := by
  refine ⟨fun _ σ => (a.act_comp σ e κ.hom).trans (congrArg (· ≫ _) (he.1 () σ)), fun R x hx => ?_⟩
  obtain ⟨φ, hφ, hu⟩ := he.2 x hx
  exact ⟨κ.inv ≫ φ, fun _ => by simpa using hφ (), fun ψ hψ =>
    (κ.eq_inv_comp).2 (hu _ fun _ => by simpa using hψ ())⟩

end Arrows

end SatakeTheory.MainEquivalence

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- The restriction of a crystal to the chart of a point comes from the scheme of the point. -/
theorem nonempty_chartToScheme_iso (V : ClassicalPrestack k) (b : V.obj)
    (F : StableHomotopy (isStableCategory_qcoh V.deRham)) :
    Nonempty ((colourPullback (deRhamMap (elementsProj V (coyoneda.obj (op b))))).obj
        ((toSheafColours _).obj F) ≅ (toSheafColours _).obj
          ((sheafPullback (deRhamMap (chartToScheme V b))).obj ((chartRestriction b).obj F))) := by
  have := fun Y : Prestack k => (isStableCategory_qcoh Y).quasicategory
  obtain ⟨α⟩ := (areNaturallyEquivalent_chartToScheme V b).nonempty_iso_hoFunctor
  let e : (sheafPullback (deRhamMap (chartToScheme V b))).obj ((chartRestriction b).obj F) ≅
      (sheafPullback (deRhamMap (elementsProj V (coyoneda.obj (op b))))).obj F :=
    eqToIso (Functor.congr_obj (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp
      (SatakeTheory.CoarseFunctor.Frame.pointRestriction V b)
      (underlyingPullback (deRhamMap (chartToScheme V b))))) F).symm ≪≫ α.app F
  exact ⟨(toSheafColours _).mapIso e.symm⟩

/-- Three squares of functors. -/
theorem comp_squares {L E E' T T' S S' : Type*} [Category* L] [Category* E] [Category* E']
    [Category* T] [Category* T'] [Category* S] [Category* S'] {θ : E ⥤ E'} {τ : T ⥤ T'}
    {σ : S ⥤ S'} {z : E ⥤ T} {z' : E' ⥤ T'} {q : S ⥤ T} {q' : S' ⥤ T'} {C : L ⥤ E} {R : L ⥤ S}
    (h₁ : z ⋙ τ = θ ⋙ z') (h₂ : q ⋙ τ = σ ⋙ q') (h₃ : C ⋙ z = R ⋙ q) :
    (C ⋙ θ) ⋙ z' = R ⋙ σ ⋙ q' := by
  rw [Functor.assoc, ← h₁, ← h₂, ← Functor.assoc, h₃, Functor.assoc]

/-- The restriction of an arrow along a square, with an isomorphism. -/
theorem squareArrow_comp_iso {B C D E : Type*} [Category* B] [Category* C] [Category* D]
    [Category* E] {f : B ⥤ D} {a : D ⥤ E} {p : B ⥤ C} {g : C ⥤ E} (w : f ⋙ a = p ⋙ g) {c : D}
    {R : B} (x : c ⟶ f.obj R) {N : C} (β : p.obj R ≅ N) {Z : E} (h : g.obj N = Z) :
    squareArrow w x ≫ g.map β.hom ≫ eqToHom h =
      a.map x ≫ (eqToIso (Functor.congr_obj w R) ≪≫ g.mapIso β ≪≫ eqToIso h).hom := by
  simp [squareArrow]

variable {X : Over (Spec (CommRingCat.of k))} [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]

/-- The restriction of crystals on the stack of lines to a line. -/
def restrictToLine (ℓ : BunPoint X (lineUnits k)) :
    StableHomotopy (isStableCategory_qcoh (bunStack X (lineUnits k)).deRham) ⥤
      SchemeCrystals ((algSpec (.of k)).obj (op ℓ.algebra)) :=
  chartRestriction (X := bunStack X (lineUnits k)) ℓ

variable {I : Type*} {ι : I → Type u} [∀ j, Fintype (ι j)] {j : I} {ℓ : BunPoint X (lineUnits k)}
  {T S : Over (Spec (CommRingCat.of k))} {y : ι j → (T ⟶ X)}
  {κ : (schemePointsPrestack T).toBasedCategory ⥤ᵇ
    (sliceTotal (divisorMap X (ι j)) ℓ).toBasedCategory} {p : T ⟶ S}
  {q : S ⟶ (algSpec (.of k)).obj (op ℓ.algebra)}
  (hκq : κ.comp (chartMap (divisorMap X (ι j)) ℓ) =
    ofFunctorMap ((Scheme.schemePoints _).map (p ≫ q)))

include hκq

/-- The points, seen in the scheme of the line. -/
theorem sheafPullback_zerosChart :
    sheafPullback (deRhamMap (chartToScheme (bunStack X (lineUnits k)) ℓ)) ⋙
        sheafPullback (zerosChart κ) =
      schemeInverse q ⋙ sheafPullback ((schemeDeRham k).map p) := by
  have h : zerosChart κ ≫ deRhamMap (chartToScheme (bunStack X (lineUnits k)) ℓ) =
      (schemeDeRham k).map p ≫ (schemeDeRham k).map q :=
    (deRhamMap_comp' _ _).symm.trans
      ((congrArg deRhamMap hκq).trans ((schemeDeRham k).map_comp _ _))
  exact (Prestack.sheafPullback_comp _ _).symm.trans ((congrArg sheafPullback h).trans
    (Prestack.sheafPullback_comp _ _))

/-- The same in the monoidal categories of sheaves. -/
theorem colourPullback_chart :
    (sheafPullback (deRhamMap (chartToScheme (bunStack X (lineUnits k)) ℓ)) ⋙ toSheafColours _) ⋙
        colourPullback (zerosChart κ) =
      schemeInverse q ⋙ toSheafColours ((schemeDeRham k).obj S) ⋙
        colourPullback ((schemeDeRham k).map p) :=
  comp_squares (sheafPullback_comp_toSheafColours (zerosChart κ))
    (sheafPullback_comp_toSheafColours ((schemeDeRham k).map p)) (sheafPullback_zerosChart hκq)

/-- **A sheaf on the stack of lines, generated by symmetric sheaves on tuples of points, receives a
universal arrow over a chart with a section**: from the crystal of the invariants of the symmetric
sheaf at the ordered zeros of the section. -/
theorem exists_isUniversalArrowTo_chart {M : ∀ j, TupleSheaf X (ι j)}
    {Q : sheafColours (bunStack X (lineUnits k)).deRham}
    {t : ∀ j, (M j).obj ⟶ (colourPullback (divisorOfTuple X (ι j))).obj Q}
    (ht : IsUniversalInvariant (fun j => (M j).onArrows fun σ =>
      colourPullback_of_comp (tuplesDiagonal_divisorOfTuple σ)) t)
    {Q' : StableHomotopy (isStableCategory_qcoh (bunStack X (lineUnits k)).deRham)}
    (β : (toSheafColours _).obj Q' ≅ Q)
    [Algebra.Smooth k ℓ.algebra] (hℓ : (bunStack X (lineUnits k)).HasInfinitesimalLifting ℓ)
    (hj : ∀ j', Fintype.card (ι j') = Fintype.card (ι j) → j' = j)
    (hd : HasFibreDegree (S := (algSpec (.of k)).obj (op ℓ.algebra))
      (ℓ.torsor.associatedBundle (FDComod.character k (1 : ℤ))) (Fintype.card (ι j)))
    (hκ : κ.comp (elementsProj _ _) = schemeTuple y)
    (hf : (sheafPullback (deRhamMap κ)).Full ∧ (sheafPullback (deRhamMap κ)).Faithful)
    {a : Equiv.Perm (ι j) → (T ⟶ T)} (ha : ∀ v w, a v ≫ a w = a (v * w)) (hap : ∀ w, a w ≫ p = p)
    (hay : ∀ w i, a w ≫ y i = y (w i))
    (haκ : ∀ w, (schemeDeRham k).map (a w) ≫ zerosChart κ = zerosChart κ) :
    ∃ β' : (colourPullback (tupleMap y)).obj ((colourPullback (divisorOfTuple X (ι j))).obj Q) ≅
        (toSheafColours _ ⋙ colourPullback ((schemeDeRham k).map p)).obj
          ((schemeInverse q).obj ((restrictToLine ℓ).obj Q')),
      ∀ {K : SchemeCrystals S} {e : ((M j).restrict ha hay).obj ⟶ (toSheafColours _ ⋙
          colourPullback ((schemeDeRham k).map p)).obj K},
        IsUniversalInvariant (fun _ : Unit => quotientArrows hap ((M j).restrict ha hay))
            (fun _ => e) →
          ∃ u : K ⟶ (schemeInverse q).obj ((restrictToLine ℓ).obj Q'),
            (schemeInverse q).IsUniversalArrowTo u ∧
            e ≫ (toSheafColours _ ⋙ colourPullback ((schemeDeRham k).map p)).map u =
              (colourPullback (tupleMap y)).map (t j) ≫ β'.hom := by
  have h₁ := isUniversalInvariant_zeros hκ ht hℓ hj hd hf ha hay haκ
  let V := bunStack X (lineUnits k)
  have := isEquivalence_sheafPullback_chartToScheme V ℓ
  have := isEquivalence_toSheafColours (elementsPrestack V (coyoneda.obj (op ℓ))).deRham
  let C := sheafPullback (deRhamMap (chartToScheme V ℓ))
  let Θ : SchemeCrystals ((algSpec (.of k)).obj (op ℓ.algebra)) ⥤ _ := C ⋙ toSheafColours _
  have : Θ.IsEquivalence := Functor.isEquivalence_trans C _
  let π := toSheafColours _ ⋙ colourPullback ((schemeDeRham k).map p)
  have w' : Θ ⋙ colourPullback (zerosChart κ) = schemeInverse q ⋙ π := colourPullback_chart hκq
  obtain ⟨γ⟩ := nonempty_chartToScheme_iso V ℓ Q'
  let β₀ : (colourPullback (deRhamMap (elementsProj V (coyoneda.obj (op ℓ))))).obj Q ≅
      Θ.obj ((restrictToLine ℓ).obj Q') := (colourPullback _).mapIso β.symm ≪≫ γ
  refine ⟨eqToIso (Functor.congr_obj (colourPullback_zerosChart hκ) Q) ≪≫
    (colourPullback (zerosChart κ)).mapIso β₀ ≪≫ eqToIso (Functor.congr_obj w' _),
    fun {K e} he => ?_⟩
  obtain ⟨u, hu, hu'⟩ := h₁.exists_isUniversalArrowTo w' ((M j).restrict ha hay)
    (fun w => colourPullback_of_comp (haκ w)) _ (he.1 ()) he.existsUnique β₀
  exact ⟨u, hu, hu'.trans (squareArrow_comp_iso _ _ β₀ _)⟩

end MainEquivalence
