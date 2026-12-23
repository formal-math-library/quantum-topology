import Canon.Lemmas.MainEquivalence.Covectors.Proofs.ModifyingFrames
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.AgreeingCovectors
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ChangedCovectors
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.OrbitCovectors
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.PointedCharts
import Canon.Lemmas.MainEquivalence.Hecke.SectionFrames

/-!
# Covectors of a value of a Hecke functor on a versal chart, at a fixed point

Let the value of a Hecke functor at a fixed point of the curve be given, on a versal chart of the
stack of bundles, by the crystal of an orbit.  If a translation is the only loop in the closure of
its orbit that changes a bundle with a covector into one with a covector of a half-twisted crystal,
then the covector gives one of the value.

## Main result

* `SatakeTheory.MainEquivalence.exists_isSchemeCovector_of_isVersal`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack
  DerivedGeometry.Prestack LanglandsStatement ClassicalLanglands LanglandsTheory LanglandsSpectral
  MonoidalCategory CartesianMonoidalCategory SatakeTheory.CoarseFunctor SatakeTheory.OpenWindow
  SatakeTheory.OneLabel HopfAlgebra Opposite

namespace SatakeTheory.MainEquivalence

section Constant

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {H : Type u} [CommRing H]
  [HopfAlgebra k H] {P E : BunPoint X (hopfGroup k H)} (n : P ⟶ E) {p : testScheme (.of k k) ⟶ X}

/-- Maps of bundles keep constant points. -/
theorem testHom_comp_pointUnder_ofId (f : CommAlgCat.of k k ⟶ P.algebra) :
    testHom n.map ≫ pointUnder p (Under.mk f) = toUnit _ ≫ PointFibre.ratPoint p := by
  have e : f ≫ n.map = CommAlgCat.ofHom (Algebra.ofId k E.algebra) :=
    CommAlgCat.hom_ext (Subsingleton.elim _ _)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p) ((testHom_comp f n.map).symm.trans
    (congrArg testHom e))).trans ((PointFibre.testHom_ofId_comp E.algebra p).trans
      (Over.OverMorphism.ext rfl)))

/-- Tangent vectors do not move constant points. -/
theorem apply_curveValue_pointUnder_ofId {V : X.left.Opens} (hp : ⊤ ≤ p.left ⁻¹ᵁ V)
    {f : CommAlgCat.of k k ⟶ P.algebra} (hx : ⊤ ≤ (pointUnder p (Under.mk f)).left ⁻¹ᵁ V)
    (D : tangentVectors n.map.hom) (s : Γ(X.left, V)) :
    D.1 (curveValue (pointUnder p (Under.mk f)) hx s) = 0 := by
  have h₁ : D.1 1 = 0 := by simpa using D.2 1 1
  have h₂ : curveValue (pointUnder p (Under.mk f)) hx s = (curveValue p hp s : k) • 1 :=
    (map_curveValue (φ := f) rfl hp hx s).symm.trans
      ((f.hom.commutes _).trans (Algebra.algebraMap_eq_smul_one _))
  rw [h₂, map_smul, h₁, smul_zero]

end Constant

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (hG : HopfAlgebra.IsReductive k H) {B : BorelTorus k H Λ}
  {ι : Type u} [Finite ι] {D : CellDatum k H ι Λ (Λ →+ ℤ)} {b : D.P.Base}
  (hD : D.torus = B.torus) (hev : ∀ x l, D.P.toLinearMap x l = l x)
  (hb : B.HasBasedRootDatum D.P b) {l : Λ →+ ℤ} (hl : b.IsDominantCoweight l)
  {ρ : MatrixRealisation k H} {N m : ℕ} {L : StackLine (bunStack X (hopfGroup k H))}
  {Q : SquareRootPoint L} [Algebra.Smooth k Q.point.algebra] {p : testScheme (.of k k) ⟶ X}
  {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s}
  {hp : ⊤ ≤ p.left ⁻¹ᵁ V} {f : CommAlgCat.of k k ⟶ Q.point.algebra}
  {σ : PointSection Q.point (pointUnder p (Under.mk f))}
  {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A]
  {F : StableHomotopy (isStableCategory_halfTwisted L)} {α : A →ₐ[k] End ((ofHalfTwisted L).obj F)}
  {M : SchemeCrystals (testScheme Q.point.algebra)} {β : A →ₐ[k] End M}
  {E : SchemeCrystals (ρ.latticeAmbient N k ⊗ testScheme Q.point.algebra)} {γ : A →ₐ[k] End E}
  {J : SchemeCrystals (ρ.latticeAmbient N k)}
  {η : E ⟶ (schemeInverse (snd (ρ.latticeAmbient N k) (testScheme Q.point.algebra))).obj M}
  {t : X.left.presheaf.stalk (ratPointImage (PointFibre.ratPoint p))}
  {ht : IsUniformizerAt (PointFibre.ratPoint p) t}
  {hy : ratPointImage (PointFibre.ratPoint p) ∈ V} (hst : X.left.presheaf.germ V _ hy s = t)
  {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K] {χ : A →ₐ[k] K}
  {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k K)))}
  (n : Q.point ⟶ (⟨.of k K, T⟩ : BunPoint X (hopfGroup k H))) (r : DiscFrame ht ⟨.of k K, T⟩)
  {ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k K, T⟩ : BunPoint X (hopfGroup k H))}

include hG hD hev hb hl hst in
/-- Let a translation be the only loop in the closure of its orbit that changes a bundle with a
covector into one with a covector of a crystal. Then the covector gives one of the value of a Hecke
functor on a versal chart. -/
theorem exists_isSchemeCovector_of_isVersal (hσ : σ.IsVersal hp hV hs m) (hm : 2 * N ≤ m)
    (hη : (schemeInverse (snd (ρ.latticeAmbient N k)
      (testScheme Q.point.algebra))).IsUniversalArrowTo η)
    (hγ : ∀ r, (γ r : E ⟶ E) ≫ η = η ≫ (schemeInverse (snd (ρ.latticeAmbient N k)
      (testScheme Q.point.algebra))).map (β r : M ⟶ M))
    (hE : vanishesOff _ (loopClosed (testScheme Q.point.algebra) ρ N) E)
    (hJ : IsOrbitCrystal B (-l) J)
    (hval : HasLoopValues σ hV hs (fun _ _ => hp trivial) J γ α)
    (hN : OneLabel.HasLevel ρ N (D.power l : LoopGroup k H K))
    (h : D.power l ∈ modifyingLoopsFor (E := ⟨.of k K, T⟩) α χ r ξ)
    (h' : ∀ g ∈ modifyingLoopsFor (E := ⟨.of k K, T⟩) α χ r ξ, g ∈ D.boundedLoops b l →
      (D.power l)⁻¹ * g ∈ (ArcGroup.toLoopGroup k H K).range) :
    ∃ θ : FunctorCovector (F := (Scheme.schemePoints (.of k)).obj (testScheme Q.point.algebra))
      (testHom n.map), (∀ D, θ.toFun (toPoint n.map) D = ξ.toFun n D) ∧
        IsSchemeCovector β χ θ := by
  have : Algebra.Smooth k H := hG.1
  obtain ⟨_, hpos⟩ := hb.isReduced_and_positiveRoots_eq hG
  have hdom : B.IsDominant l := (BorelTorus.isDominant_iff hev hpos).2 hl
  have hx : ⊤ ≤ (pointUnder p (Under.mk f)).left ⁻¹ᵁ V := fun _ _ => hp trivial
  have hn := testHom_comp_pointUnder_ofId (p := p) n f
  obtain ⟨r', hr'⟩ := exists_discFrame hV hs ht hx σ hst n hn
  obtain ⟨c, hc, -⟩ := exists_arc_modifyingLoopsFor (α := α) (χ := χ) hG r r' ξ
  let g₀ : LoopGroup k H K := (ArcGroup.toLoopGroup k H K c)⁻¹ * D.power l
  have hg₀ : OneLabel.HasLevel ρ N g₀ := by
    have h := hN.mul_loops_mul (DiscChange.id (.of k K)) c⁻¹ 1
    rwa [map_one, mul_one, map_inv] at h
  obtain ⟨θ, hθ⟩ := exists_schemeCovector n.map (ξ.toFun n)
  have hθ₀ (c : K) (D : tangentVectors n.map.hom) (a : K) (h : ξ.toFun n D = a) :
      θ.toFun (toPoint n.map) D =
        a - D.1 (curveValue (pointUnder p (Under.mk f)) hx s) * c := by
    rw [apply_curveValue_pointUnder_ofId n hp hx D s, zero_mul, sub_zero, ← h]
    exact hθ D
  refine ⟨θ, hθ, isSchemeCovector_of_modification σ hV hs hx hG hdom (r := r') (ξ := ξ)
    (Q₀ := fun _ => True) hg₀ hη hγ hE hJ hval (hσ.staysVersal hm) ?_ ((hc _).2 ?_) ?_ ?_ ?_⟩
  · rintro _ ⟨q, rfl⟩
    obtain rfl : q = IsLocalRing.closedPoint K := Subsingleton.elim (α := PrimeSpectrum K) _ _
    refine (windowPoint_mem_schubertCell_iff hG hdom hg₀).2 ⟨c⁻¹, 1, ?_⟩
    rw [map_one, mul_one, map_inv, ← power_eq_loopTranslation_of_cell hD hev]
  · rwa [mul_inv_cancel_left]
  · exact fun ρ' σ' _ g hg hr hc e he g₁ hg₁ c hc' G Φ hΦ => exists_hom_agrees_of_cell hG hdom hr'
      hst hn (hθ₀ _) ρ' σ' hg hr hc e he hg₁ c hc' G Φ hΦ
  · intro Q B ρ' σ' hsm g hgN hg e he g₁ hg₁ G
    obtain ⟨u, hu, h⟩ := exists_hom_isMoved hσ hm hr' hst hn hsm hgN hg he hg₁ G (hθ₀ 0)
    exact ⟨u, hu, fun Φ hΦ => ⟨(h Φ hΦ).1, trivial⟩⟩
  · intro g hg hg' hr _
    have h₆ := h' _ ((hc g).1 hg) ?_
    · rwa [mul_inv_rev, inv_inv, mul_assoc]
    · obtain ⟨ν, a, a', h₁, h₂, rfl⟩ := mem_boundedLoops_of_range_subset hG hD hev hb hl hg' hr
      exact ⟨ν, c * a, a', h₁, h₂, by rw [map_mul, mul_assoc, mul_assoc, mul_assoc]⟩

end SatakeTheory.MainEquivalence

end
