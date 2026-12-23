import Canon.Lemmas.MainEquivalence.Hecke.Proofs.BundleChains
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ChangedValues
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ColourLevel
import Canon.Lemmas.MainEquivalence.Isogeny.FieldLabels

/-!
# The crystal of a value of an irreducible representation

Over the affine scheme of a bundle with a square root, a point of the curve and a section on the
disc there, the value of an irreducible representation at a half-twisted crystal is the direct image
of a crystal on pairs of a lattice and a point of the scheme.  At a root over a bundle that a loop
makes of the given one, this crystal is the value of the half-twisted crystal, multiplied with a
crystal that comes from the ring over which the loop is defined.

See more: Sections 2 and 4 of the paper of Mirković and Vilonen on the geometric Satake
equivalence.

## Main definitions and results

* `SatakeTheory.MainEquivalence.HasConstantKernels`: crystals whose kernels come from the ring of the
  loop.
* `SatakeTheory.MainEquivalence.exists_valueCrystal`: the crystal of a value.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Simplicial
open ClassicalLanglands LanglandsStatement LanglandsStatement.ModuleOperation LanglandsSpectral
open InfinityCat DerivedGeometry SSet LanglandsTheory LanglandsTheory.Hecke
open LanglandsStatement.HeckeActionOperad DerivedGeometry.Prestack
open LanglandsTheory.RanTuples (Labels)
open AlgebraicGeometry.SchemeTorsor (MapOver)
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.Tori SatakeTheory.CoarseFunctor
open SatakeTheory.OpenWindow SatakeTheory.OneLabel
open SatakeTheory.CoarseFunctor.Joint (chartRestriction)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H]

/-- Changes by loops along isomorphic bundles. -/
theorem isChangedBy_of_iso {R : CommAlgCat.{u} k}
    {T T' : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme R)} (θ : MapOver (𝟙 _) T T')
    {x : testScheme R ⟶ X} {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V)
    (hs : IsCoordinate X.hom s) (hx : ⊤ ≤ x.left ⁻¹ᵁ V) {σ : PointSection ⟨R, T⟩ x}
    {σ' : PointSection ⟨R, T'⟩ x} (h : σ.hom ≫ θ.hom = σ'.hom) {Q : BunPoint X (hopfGroup k H)}
    {φ : R ⟶ Q.algebra} {g : LoopGroup k H Q.algebra}
    (hc : IsChangedBy (P := ⟨R, T⟩) hV hs hx σ φ g) :
    IsChangedBy (P := ⟨R, T'⟩) hV hs hx σ' φ g := by
  obtain ⟨M, hφ, hM, hg⟩ := hc
  obtain ⟨θ', hθ⟩ : ∃ θ' : MapOver (𝟙 _) T' T, θ.hom ≫ θ'.hom = 𝟙 _ := by
    have e : inv (𝟙 (X ⊗ testScheme R)) = 𝟙 _ := IsIso.inv_id
    have h' : ∃ θ' : MapOver (inv (𝟙 _)) T' T, θ.hom ≫ θ'.hom = 𝟙 _ :=
      ⟨invOver θ, hom_comp_invOver θ⟩
    rwa [e] at h'
  refine isChangedBy_of_modification θ' hV hs hx ?_ (fun _ => rfl) φ M hφ hM hg
  rw [← h, Category.assoc, hθ, Category.comp_id]

variable [CharZero k] {L : StackLine (bunStack X (hopfGroup k H))}

/-- A crystal `E` on pairs of a lattice and a point of a chart **has constant kernels** for `F`: at
a square root `w` over `R[τ]` of the bundle changed by a loop that comes from `R`, it is the value
of `F` at `w`, multiplied with a crystal on `Spec R`. -/
def HasConstantKernels {ρ : MatrixRealisation k H} {N : ℕ} {P : SquareRootPoint L}
    {x : testScheme P.point.algebra ⟶ X} (σ : PointSection P.point x) {V : X.left.Opens}
    {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s) (hx : ⊤ ≤ x.left ⁻¹ᵁ V)
    (E : SchemeCrystals (ρ.latticeAmbient N k ⊗ testScheme P.point.algebra))
    (F : StableHomotopy (isStableCategory_halfTwisted L)) : Prop :=
  ∀ {R : CommAlgCat.{u} k} [Algebra.Smooth k R] {τ : Type u} [Finite τ] (w : SquareRootPoint L)
    (i : CommAlgCat.of k (MvPolynomial τ R) ≅ w.point.algebra) {f : R ⟶ w.point.algebra}
    (_ : CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (MvPolynomial τ R)) ≫ i.hom = f)
    (ψ : P.point.algebra ⟶ w.point.algebra) {y : testScheme R ⟶ X}
    (_ : testHom ψ ≫ x = testHom f ≫ y) {g : LoopGroup k H R} (hg : OneLabel.HasLevel ρ N g)
    (_ : IsChangedBy hV hs hx σ ψ ((loopGroupPresheaf k H).map f g)),
    ∃ K : sheafColours ((Prestack.schemeDeRham k).obj (testScheme R)), Nonempty
      ((toSheafColours _).obj ((schemeInverse
          (lift (testHom f ≫ loopPointOver hg) (testHom ψ))).obj E) ≅
        (colourPullback ((Prestack.schemeDeRham k).map (testHom f))).obj K ⊗
          (toSheafColours _).obj ((chartRestriction (X := squareRootGerbe L) w).obj
            ((ofHalfTwisted L).obj F)))

variable [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {P : HopfAlgebra.Pinning k H Λ} {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}

/-- **The crystal of a value of an irreducible representation** at a half-twisted crystal. -/
theorem exists_valueCrystal (hH : HopfAlgebra.IsReductive k H) (hGd : HopfAlgebra.IsReductive k Hd)
    (hdual : P.IsDual Pd) (hη : IsClassifyingStack k Hd η)
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S) (hb : IsColourValue hS.1 hG b)
    {V₀ : FDComod.{u, u} k Hd} (hV₀ : Simple V₀) {c : SheafClasses BG}
    (hc : IsRepresentationClass η (degreeZero V₀) c)
    {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O = pullbackClass (Tori.entryValue X BG ⟨0⟩) c) :
    ∃ (ρ : MatrixRealisation k H) (N : ℕ), ∀ (F : StableHomotopy (isStableCategory_halfTwisted L))
      (P : SquareRootPoint L) (x : testScheme P.point.algebra ⟶ X)
      {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)
      (hx : ⊤ ≤ x.left ⁻¹ᵁ V) (σ : PointSection P.point x),
      ∃ (E : SchemeCrystals (ρ.latticeAmbient N k ⊗ testScheme P.point.algebra))
        (ε : E ⟶ (schemeInverse (snd _ _)).obj
          ((chartRestriction (rootWithPoint P x)).obj ((valuesAlong b O).obj F))),
        vanishesOff _ (loopClosed (testScheme P.point.algebra) ρ N) E ∧
          (schemeInverse (snd _ _)).IsUniversalArrowTo ε ∧ HasConstantKernels σ hV hs hx E F := by
  obtain ⟨θ⟩ := _root_.MainEquivalence.nonempty_canonicalSquareRoot X
  obtain ⟨𝒜⟩ := nonempty_halfFormAtlas θ
  obtain ⟨ρ, hρ⟩ := exists_colourLevel (L := L) hH 𝒜 hGd hdual hη hS
  obtain ⟨N, hN⟩ := hρ hV₀
  refine ⟨ρ, N, fun F Q x V s hV hs hx σ => ?_⟩
  obtain ⟨v₀, hv₀, h₀⟩ := exists_colourSection
    ((fibreMap S hS.1.choose _).app _ ((fromSpreadSheaves X BG 0).app _ O))
  obtain ⟨a, ha, -⟩ :=
    (isStep_colourAction.{u} (id : Fin (0 + 1) → Fin (0 + 1))).exists_actingInputs
  obtain ⟨β, hβ⟩ := exists_valuesAction hH hb O (Algebra.ofId k (End ((ofHalfTwisted L).obj F)))
  revert hx
  refine bundleChain_induction (a := a) (motive := fun Q x σ => ∀ hx : ⊤ ≤ x.left ⁻¹ᵁ V,
      ∃ (E : SchemeCrystals (ρ.latticeAmbient N k ⊗ testScheme Q.point.algebra))
        (ε : E ⟶ (schemeInverse (snd _ _)).obj
          ((chartRestriction (rootWithPoint Q x)).obj ((valuesAlong b O).obj F))),
        vanishesOff _ (loopClosed (testScheme Q.point.algebra) ρ N) E ∧
          (schemeInverse (snd _ _)).IsUniversalArrowTo ε ∧ HasConstantKernels σ hV hs hx E F)
    ?_ Q x σ
  intro v B M hM sq hsq x σ θ σ' hσ hy hr hx
  have : Nonempty (StepLabel (endNode (colourAction.{u + 1} 0 id) a)
      ((forgetCurveRoots L _).obj v)) := ⟨⟨⟨_, mem_punctured_endNode ha⟩⟩⟩
  obtain ⟨E, γ, ε, h₁, h₂, -, h₃⟩ := exists_colourCrystal hH hb O hv₀ h₀ _ β hβ ha hy σ'
    hV hs hx P.toBorelTorus (ρ := ρ) (N := N) fun c n g hc' hn =>
      hN N le_rfl hc hO hv₀ h₀ ha hy _ hV hs hx c n hc' hn
  obtain ⟨r⟩ := hr
  let r' := r.app ((valuesAlong b O).obj F)
  refine ⟨E, ε ≫ (schemeInverse (snd _ _)).map r'.hom, h₁,
    (Functor.IsUniversalArrowTo.postcomp_iff r'.hom ε).2 h₂, ?_⟩
  intro R _ τ _ w i f hf ψ y hψ g hg hc'
  refine exists_value_of_isChangedBy hG ha hy σ' hV hs hx (hoObj (Tori.colourSheaf hG hv₀ 1))
    (fun c n g hg h => ?_) w i hf ψ hψ hg (isChangedBy_of_iso θ hV hs hx hσ hc')
  obtain ⟨j, -⟩ := h₃ c n hg h
  exact ⟨j⟩

end SatakeTheory.MainEquivalence

end
