import Canon.Lemmas.SatakeTheory.CasselmanShalika.LoopRestriction
import Canon.Lemmas.SatakeTheory.PinningPart2.FibreInstance.PairInvariance

/-!
# Translated pairs of lattices

The jets of an arc move the lattices of loops to those of their products with the arc.  The twisted
products of modules of the Satake category are invariant under jets.  So their inverse images along
a family of pairs of lattices do not change when an arc moves the pairs.

## Main results

* `SatakeTheory.exists_jet_graphImage`: the jets of an arc.
* `SatakeTheory.nonempty_holPull_twistedProduct_iso_of_arc`: the inverse images.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry ClassicalLanglands HopfAlgebra
  ClassicalLanglands.ProperComparison LanglandsSatake LanglandsStatement Opposite
open SatakeTheory.OneLabel

namespace SatakeTheory

attribute [local instance] MatrixRealisation.smooth_latticeAmbient smooth_prod smooth_prodVariety
  quasiCompact_prodVariety

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  {N : ℕ} {R : CommAlgCat.{u} k}

/-- Images of points under graphs. -/
theorem comp_graphImage {Z Z' : Over (Spec (CommRingCat.of k))} {a b : ℕ} (f : Z' ⟶ Z)
    (x : Z ⟶ graphAmbient ρ a b) (v : Z ⟶ ρ.latticeAmbient a k) :
    f ≫ graphImage x v = graphImage (f ≫ x) (f ≫ v) := by
  rw [graphImage, prod.comp_lift_assoc, graphImage]

variable (ρ) in
/-- Translations of pairs by graphs. -/
theorem lift_pairTranslation (b : ℕ) {K : Type u} [CommRing K] [Algebra k K]
    (C : ∀ j, Matrix (ρ.Slots j b) (ρ.Slots j b) K) (hC : ∀ j, ∃ D, C j * D = 1)
    {Z : Over (Spec (CommRingCat.of k))} (x y : Z ⟶ ρ.latticeAmbient b k) (z : Z ⟶ baseOver k K) :
    prod.lift (prod.lift x y) z ≫ pairTranslation ρ b C hC =
      prod.lift (graphImage (z ≫ translationGraph ρ C hC) x)
        (graphImage (z ≫ translationGraph ρ C hC) y) := by
  simp only [graphImage, prod.comp_lift, prod.comp_lift_assoc, prod.lift_snd_assoc,
    prod.lift_fst_assoc, prod.lift_fst, prod.lift_snd]

variable (ρ N) in
/-- The jets of an arc move the lattices of loops. -/
theorem exists_jet_graphImage (c : ArcGroup k H R) :
    ∃ z : (algSpec (.of k)).obj (op R) ⟶ affineJetScheme k H (2 * N),
      ∀ {g : LoopGroup k H R} (hg : HasLevel ρ N g)
        (hg' : HasLevel ρ N (ArcGroup.toLoopGroup k H R c * g)),
        graphImage (z ≫ jetGraph ρ N) (loopPointOver hg) = loopPointOver hg' := by
  obtain ⟨φ, hφ, -⟩ := existsUnique_map_comp_universalJet
    ((TruncatedDisc.ofSeries.restrictScalars k : _ →ₐ[k] TruncatedDisc R (2 * N)).comp c.val.ofConv)
  refine ⟨(algSpec (.of k)).map (CommAlgCat.ofHom φ).op, fun {g} hg hg' => ?_⟩
  have h := discJetPoints_act_loopPointOver (DiscChange.id R) c hg 1
  refine (congrArg (graphImage · _) (map_jetGraph hφ)).trans
    ((graphImage_discJetGraph _ _).trans (Eq.trans ?_ (h.trans ?_)))
  · exact congrArg _ (((congrArg (· ≫ loopPointOver hg)
      ((algSpec (.of k)).map_id (op R))).trans (Category.id_comp _)).symm)
  · congr 1
    rw [map_one, mul_one]
    rfl

/-- The lattices of loops over another algebra. -/
theorem map_comp_loopPointOver {S : CommAlgCat.{u} k} (φ : R ⟶ S) {g : LoopGroup k H R}
    (hg : HasLevel ρ N g) {g' : LoopGroup k H S} (hg' : HasLevel ρ N g')
    (e : pointsMap k H (LaurentSeries.mapCoeffAlgHom φ.hom) g = g') :
    (algSpec (.of k)).map φ.op ≫ loopPointOver hg = loopPointOver hg' := by
  subst e
  exact Over.OverMorphism.ext (map_windowPoint hg φ.hom)

variable {X : Type u} [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  (hH : IsReductive k H)
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {Q : HolonomicPreservation.{w} k} {a : ℕ}
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k))}
  {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}

include hH P in
/-- **Arcs do not change the inverse images of twisted products.** -/
theorem nonempty_holPull_twistedProduct_iso_of_arc (hA : ρ.IsSatakeModule P (a + N) A)
    (hB : ρ.IsSatakeModule P a B)
    (hE : IsHolonomicDModule (((twistedProduct ρ a (a + N)).obj A).obj B))
    {g h : LoopGroup k H R} (c : ArcGroup k H R) (hg : HasLevel ρ (a + N) g)
    (hh : HasLevel ρ (a + N) h) (hg' : HasLevel ρ (a + N) (ArcGroup.toLoopGroup k H R c * g))
    (hh' : HasLevel ρ (a + N) (ArcGroup.toLoopGroup k H R c * h))
    {T : SmoothVariety k} (p : T.obj ⟶ (algSpec (.of k)).obj (op R))
    {x y : T ⟶ ambientPair ρ (a + N) (a + N)}
    (hx : x.hom = p ≫ prod.lift (loopPointOver hg) (loopPointOver hh))
    (hy : y.hom = p ≫ prod.lift (loopPointOver hg') (loopPointOver hh')) :
    Nonempty ((Q.holPull y).obj (moduleComplex (ambientPair ρ (a + N) (a + N)) hE) ≅
      (Q.holPull x).obj (moduleComplex (ambientPair ρ (a + N) (a + N)) hE)) := by
  have : Algebra.Smooth k H := hH.1
  have : IsDomain H := isDomain_of_connectedSpace k H
  have := JetAlgebra.smooth k H (2 * (a + N))
  obtain ⟨z, hz⟩ := exists_jet_graphImage ρ (a + N) c
  obtain ⟨d, hd⟩ := exists_smoothOfRelativeDimension_jets (k := k) (H := H) (2 * (a + N))
  obtain ⟨hp, ha⟩ := smoothOfRelativeDimension_pairTranslation ρ
    (fun j => ρ.jetMatrix j (a + N)) (fun j => ρ.jetMatrix_rightInverse j (a + N)) hd
  let J : SmoothVariety k := ⟨_, smoothSeparated_prod (latticePairs ρ (a + N)).property
    (smoothSeparated_baseOver (k := k) (JetAlgebra k H (2 * (a + N))))⟩
  let act : J ⟶ ambientPair ρ (a + N) (a + N) := ObjectProperty.homMk (pairTranslation ρ (a + N)
    (fun j => ρ.jetMatrix j (a + N)) (fun j => ρ.jetMatrix_rightInverse j (a + N)))
  let proj : J ⟶ ambientPair ρ (a + N) (a + N) := ObjectProperty.homMk prod.fst
  have : SmoothOfRelativeDimension d (toSchemeHom act) := ha
  have : SmoothOfRelativeDimension d (toSchemeHom proj) := hp
  obtain ⟨q⟩ := nonempty_holPull_iso_of_isInvariantAlong Q act proj d hE
    (isInvariantAlong_pairTranslation_twistedProduct ρ hH P hA hB)
  let w : T ⟶ J := ObjectProperty.homMk (prod.lift x.hom (p ≫ z))
  obtain ⟨g₁⟩ := Q.nonempty_holPullComp w act
  obtain ⟨g₂⟩ := Q.nonempty_holPullComp w proj
  have h₁ : w ≫ act = y := ObjectProperty.hom_ext _ (by
    rw [hy, ← hz hg hg', ← hz hh hh', prod.comp_lift, comp_graphImage, comp_graphImage]
    refine Eq.trans ?_ (lift_pairTranslation ρ (a + N) _ _ _ _ (p ≫ z))
    exact congrArg (fun f => prod.lift f (p ≫ z) ≫ pairTranslation ρ (a + N) _ _)
      (hx.trans (prod.comp_lift _ _ _)))
  have h₂ : w ≫ proj = x := ObjectProperty.hom_ext _ (prod.lift_fst _ _)
  rw [h₁] at g₁
  rw [h₂] at g₂
  exact ⟨g₁.symm.app _ ≪≫ (Q.holPull w).mapIso q ≪≫ g₂.app _⟩

end SatakeTheory

end
