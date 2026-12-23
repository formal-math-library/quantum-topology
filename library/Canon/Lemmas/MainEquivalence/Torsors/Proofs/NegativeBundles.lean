import Canon.Lemmas.MainEquivalence.Eigenobjects.Proofs.Summands
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.LoopFamilies
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.OrbitRoots
import Canon.Lemmas.MainEquivalence.OpenCell.BasedRootData
import Canon.Lemmas.MainEquivalence.TStructure.ExactSums
import Canon.Lemmas.MainEquivalence.Torsors.MovedForms
import Canon.Lemmas.MainEquivalence.Torsors.PointPairs
import Canon.Lemmas.MainEquivalence.Torsors.Proofs.CrystalPairs
import Canon.Lemmas.MainEquivalence.Torsors.Proofs.MovedAtlases
import Canon.Lemmas.MainEquivalence.Torsors.Proofs.PairCovectors
import Canon.Lemmas.MainEquivalence.Torsors.SplitFrames
import Canon.Lemmas.MainEquivalence.Vacuum.Proofs.FrameKoszul
import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.CohomologyCoefficients
import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.ExactValues

/-!
# Very negative bundles

An eigenobject with the covectors of a split pair has coefficients at each more negative bundle, in
the top degree if the pair has least degree. So it has the covectors of all split pairs whose
divisor is sufficiently negative at one point of the curve and the same at the other ones.

## Main results

* `SatakeTheory.MainEquivalence.not_isZero_coefficient_movePoint`: the coefficients at a frame moved
  at a point.
* `SatakeTheory.MainEquivalence.exists_forall_mem_splitPairs`: the split pairs.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicSet Simplicial DerivedGeometry Limits Module
  DerivedGeometry.ClassicalPrestack ClassicalLanglands LanglandsStatement LanglandsTheory
  HopfAlgebra CurveField KaehlerDifferential Opposite SSet LanglandsSpectral Triangulated
  SatakeTheory.CoarseFunctor SatakeTheory.Tori TensorProduct
open CategoryTheory.MonoidalCategory CartesianMonoidalCategory
open ClassicalLanglands.Picard (TwoChartCover)
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.Prestack (QCoh isStableCategory_qcoh SheafClasses sheafClass pullbackClass)
open Multiplicative (ofAdd)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hG : HopfAlgebra.IsReductive k H) {P : HopfAlgebra.Pinning k H Λ}
  (hGd : HopfAlgebra.IsReductive k Hd) {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  (hdual : P.IsDual Pd) (hη : IsClassifyingStack k Hd η)
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  {ι : Type u} [Fintype ι] {D : CellDatum k H ι Λ (Λ →+ ℤ)} [D.P.IsReduced] {b : D.P.Base}
  {F : RootDecomposition P.torus D.P} (hF : D.root = F.rootCurve) (hD : D.torus = P.torus)
  (hev : ∀ x l, D.P.toLinearMap x l = l x) (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
  (hb : P.HasBasedRootDatum D.P b)
  {N : StableHomotopy (isStableCategory_halfTwisted L)} {K : Type u} [Field K] [Algebra k K]
  {α : K →ₐ[k] End ((ofHalfTwisted L).obj N)}

/-- Isomorphisms of shifts after a functor that commutes with shifts. -/
def isoOfShift {D E : Type*} [Category* D] [Category* E] [HasShift D ℤ] [HasShift E ℤ] (G : D ⥤ E)
    [G.CommShift ℤ] {A A' : E} {B B' : D} {d d' : ℤ} (i : A ≅ G.obj B) (i' : A' ≅ G.obj B')
    (e : B⟦d⟧ ≅ B'⟦d'⟧) : A⟦d⟧ ≅ A'⟦d'⟧ :=
  (shiftFunctor E d).mapIso i ≪≫ (G.commShiftIso d).symm.app B ≪≫ G.mapIso e ≪≫
    (G.commShiftIso d').app B' ≪≫ (shiftFunctor E d').mapIso i'.symm

include hG hGd hdual hη hS hF hD hev hlpos hb in
/-- **The coefficients of an eigenobject at a frame moved at a point.** -/
theorem not_isZero_coefficient_movePoint (hN : IsEigenobject η S α)
    {y : testScheme (CommAlgCat.of k k) ⟶ X}
    {t : X.left.presheaf.stalk (ratPointImage (PointFibre.ratPoint y))} {C : TwoChartCover X.hom}
    {γ : Multiplicative Λ →* C.toTwoChartCurve.A} {l : ι → Dual k C.toTwoChartCurve.A}
    {τ : C.toTwoChartCurve.Aˣ} (ht : IsUniformizerAt (PointFibre.ratPoint y) t)
    (hτ : IsChartCoordinate C t τ)
    (hl : ∀ j, (TorusFrame.ofPoint P.toBorelTorus C γ).coboundaries (D.P.root j) ≤
      LinearMap.ker (l j)) (hl₁ : ∀ j, l j ≠ 0 ↔ j ∈ b.support)
    (hlx : ∀ i : b.support, l i (γ (ofAdd (D.P.root i)) * (τ⁻¹ : C.toTwoChartCurve.Aˣ)) = 1)
    {c : (TorusFrame.ofPoint P.toBorelTorus C γ).RootCocycles D}
    (A : (TorusFrame.ofPoint P.toBorelTorus C γ).GluedAtlas D c.index c.value L) {j m : ℤ}
    (h : ¬ IsZero ((DerivedCategory.homologyFunctor _ m).obj
      ((A.coefficient l).obj (((halfTwistedTStructure hG L).truncGELE j j).obj N)))) {κ : Λ →+ ℤ}
    (hκ : ∀ i : b.support, 0 ≤ κ (D.P.root i))
    {c' : (TorusFrame.ofPoint P.toBorelTorus C (movePoint γ τ κ)).RootCocycles D}
    (A' : (TorusFrame.ofPoint P.toBorelTorus C (movePoint γ τ κ)).GluedAtlas D c'.index c'.value
      L) :
    ¬ IsZero ((DerivedCategory.homologyFunctor _ (m + ((Nat.card (D.OrbitIndex b b.height κ) : ℤ) -
      Nat.card (D.OrbitIndex b b.height 0)))).obj
        ((A'.coefficient l).obj (((halfTwistedTStructure hG L).truncGELE j j).obj N))) := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨χ, hχ, hS', hG', a, ha, hN'⟩ := hN
  obtain ⟨E, _, r, ψ, hE⟩ := exists_stages (L := L) hG hD hev hlpos hb ht hτ hl hl₁ hlx
  let G := Joint.exponentialTwist (k := k) ψ ⋙ Joint.directImage (Algebra.ofId k E.algebra)
  -- the representation
  have hκ' : P.IsDominant κ := (BorelTorus.isDominant_iff hev
    (hb.isReduced_and_positiveRoots_eq hG).2).2 fun i hi => by
      simpa [RootPairing.root', hev] using hκ ⟨i, hi⟩
  obtain ⟨V, _, cV, O, hV, hO, hOκ⟩ := exists_isOppositeWeight hG hGd hdual hη hS hev hb y κ
  let O' : RepresentationSheaf X η := ⟨O, V, cV, hV, hO⟩
  obtain ⟨O₁, ⟨v₁⟩⟩ := exists_satakeAt_iso_id hG (hS := hS) hη ha fun _ => y
  obtain ⟨c₀, _, c₁, _, ⟨e⟩⟩ := exists_orbitCoefficient_iso hG hGd hdual hη hS ha (x := fun _ => y)
    _ D b F hD hF hev hlpos hb O' hκ' hOκ r
  obtain ⟨Q, _, c₂, _, hΦ, hVΦ, hΦ₀⟩ :=
    exists_orbitRoot_isTExact hG (x := fun _ => y) _ hGd hdual hη (hS := hS) ha F hF hev hD hlpos hb
      O₁ O' c₀
  obtain ⟨ρ⟩ := hN'.nonempty_retract hG hGd hη (hS := hS) ha (fun _ => y) hV hO
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_halfTwisted L) (hD := isStableCategory_halfTwisted L)
    (preservesSmallColimits_actionAtPoint (fun _ => y) O hG ha)
  -- the atlases
  have h₀ := hE 0 (fun _ => le_rfl) c₀ inferInstance
  rw [movePoint_zero] at h₀
  obtain ⟨n₀, i₀, f₀, A₀, hA₀, ⟨e₀⟩⟩ := h₀
  obtain ⟨n₁, i₁, f₁, A₁, hA₁, ⟨e₁⟩⟩ := hE κ hκ c₁ inferInstance
  have hl' (j) (hj : l j ≠ 0) : D.P.root j ∈ P.toBorelTorus.simpleRoots :=
    hb.image_support ▸ Set.mem_image_of_mem _ ((hl₁ j).1 hj)
  obtain ⟨u₀⟩ := TorusFrame.GluedAtlas.nonempty_coefficient_iso hG hD hl hl'
    ⟨c.root_mem, c.span_sup_coboundaries⟩ hA₀ A A₀
  obtain ⟨u₁⟩ := TorusFrame.GluedAtlas.nonempty_coefficient_iso hG hD
    (TorusFrame.coboundaries_movePoint_le_ker ht hτ hl hl₁ hκ) hl' hA₁
    ⟨c'.root_mem, c'.span_sup_coboundaries⟩ A₁ A'
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj A.rootPoint) :=
    TorusFrame.GluedAtlas.smooth_rootPoint A
  have h₂ (T) (hT : IsZero ((c₂.coefficient (D.orbitCharacter b b.height 0 Q.algebra)).obj T)) :
      IsZero ((A.coefficient l).obj T) :=
    (G.map_isZero (hΦ₀ T hT)).of_iso ((u₀ ≪≫ e₀).app T)
  have h₃ (T) : Nonempty
      (((A.coefficient l).obj ((hoActionAtPoint a (fun _ => y) O).obj T))⟦(Nat.card
        (D.OrbitIndex b b.height 0) : ℤ)⟧ ≅
      ((A'.coefficient l).obj T)⟦(Nat.card (D.OrbitIndex b b.height κ) : ℤ)⟧) :=
    ⟨isoOfShift G ((u₀ ≪≫ e₀).app _) ((u₁.symm ≪≫ e₁).app T) (e.app T)⟩
  have h₄ := hΦ.of_iso (Functor.isoWhiskerRight v₁ _)
  exact RegluedRoot.not_isZero_homology_of_iso (w := A.rootPoint) h₄ hVΦ (Iso.refl _) h₂ h₃ ρ h

include hG hGd hdual hη hS hF hD hev hlpos hb in
/-- **Very negative bundles.** An eigenobject with a split pair of least degree has all split pairs
whose divisor is more negative at one point of the curve. -/
theorem exists_forall_mem_splitPairs (hN : IsEigenobject η S α)
    (hnil : ∀ (E : BunPoint X (hopfGroup k H)) (_ : IsField E.algebra)
      (ξ : Covector (X := bunStack X (hopfGroup k H)) E), IsCovectorOf α ξ →
      ∀ (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
        (t : X.left.presheaf.stalk (ratPointImage x)) (ht : IsUniformizerAt x t),
        IsNilpotentAt ht ξ) {p : RootPair X D b} (hp : p ∈ splitPairs D b α)
    (hmin : ∀ q ∈ splitPairs D b α, p.degree (-b.twoRho) ≤ q.degree (-b.twoRho)) :
    ∃ x, ∃ c : ℕ, ∀ l : Λ →+ ℤ, (∀ i : b.support, c ≤ l (-D.P.root i)) →
      ∀ q : RootPair X D b, q.divisor = p.divisor + .single x l → q ∈ splitPairs D b α := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have hp' {T} {ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k k, T⟩ : BunPoint X _)}
      (h : IsSplitCovector p ξ) : IsCovectorOf α ξ :=
    have ⟨_, _, h', hN'⟩ := hp
    hN'.of_isSplitCovector hG h' h
  obtain ⟨x, hx⟩ := exists_zeros_eq_zero p
  obtain ⟨y, rfl⟩ : ∃ y, PointFibre.ratPoint y = x :=
    let ⟨y, h⟩ := exists_ratPoint_eq x
    ⟨y ⟨0⟩, h⟩
  obtain ⟨C, γ, l, t, ht, τ, h₁, hτ, hl, hl₁, hlx⟩ := exists_isPair_ofPoint P.toBorelTorus hx
  replace hl₁ (j) : l j ≠ 0 ↔ j ∈ b.support :=
    (hl₁ j).trans ⟨b.mem_support_of_height_eq_one, b.height_one_of_mem_support⟩
  obtain ⟨m, hm⟩ := exists_forall_number_eq hG hev hb ht hτ γ
  obtain ⟨c⟩ := (TorusFrame.ofPoint P.toBorelTorus C γ).nonempty_rootCocycles D
  obtain ⟨A⟩ := TorusFrame.nonempty_gluedAtlas hG hD c.root_mem c.value L
  obtain ⟨j, hj⟩ :=
    c.exists_not_isZero_coefficient_truncGELE hG hD hev hb hnil hp' hmin h₁ hl hl₁ A
  rw [add_sub_assoc, c.number_sub_eq_excess hG hb] at hj
  refine ⟨FunctionField.place (PointFibre.ratPoint y), m, fun ν hν q hq => ?_⟩
  have hκ (i : b.support) : m ≤ (-ν) (D.P.root i) := by simpa using hν i
  have hκ₀ (i : b.support) : 0 ≤ (-ν) (D.P.root i) := (Int.natCast_nonneg m).trans (hκ i)
  obtain ⟨c'⟩ := (TorusFrame.ofPoint P.toBorelTorus C (movePoint γ τ (-ν))).nonempty_rootCocycles D
  obtain ⟨A'⟩ := TorusFrame.nonempty_gluedAtlas hG hD c'.root_mem c'.value L
  have h := not_isZero_coefficient_movePoint hG hGd hdual hη hS hF hD hev hlpos hb hN ht hτ hl hl₁
    hlx A hj hκ₀ A'
  rw [add_assoc, ← hm _ hκ c'] at h
  have h' := TorusFrame.IsPair.movePoint h₁ ht hτ (κ := -ν) (q := p.addSingle (FunctionField.place
    (PointFibre.ratPoint y)) ν fun i => by simpa [hx] using (Int.natCast_nonneg m).trans (hν i))
    (by simp [CurveField.SplitPair.addSingle]) rfl
  exact h'.mem_splitPairs hG hD hb c' A'
    (TorusFrame.coboundaries_movePoint_le_ker ht hτ hl hl₁ hκ₀) hl₁ h hq

end SatakeTheory.MainEquivalence

end
