import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.PowerParts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.ReductiveWeights
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.RepresentationBundles
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.TensorSummands

/-!
# Sheaves over the Ran space with the crystals of one faithful representation

Let `X` be a smooth proper connected curve and `B` the classifying stack of a connected reductive
group with a faithful representation `V₀`.  The irreducible representations are direct summands of
the powers of `V₀`.  So a sheaf on `B` spread over the Ran space is that of a module over the local
systems as soon as both have the same crystals of maps from `V₀`, at every number of points.

## Main results

* `SatakeTheory.CoarseFunctor.nonempty_iso_of_faithfulCrystals`

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite SSet
  AlgebraicGeometry DerivedGeometry InfinityCat InfinityFoundations LanglandsStatement
  LanglandsSpectral DerivedGeometry.Prestack SatakeTheory.Tori
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [iH : ∀ T : Prestack k, HasShift (qcohHo.obj (op T)) ℤ]
  [iP : ∀ T : Prestack k, Preadditive (qcohHo.obj (op T))]
  [iZ : ∀ T : Prestack k, HasZeroObject (qcohHo.obj (op T))]
  [iA : ∀ (T : Prestack k) (n : ℤ), (shiftFunctor (qcohHo.obj (op T)) n).Additive]
  [iT : ∀ T : Prestack k, Pretriangulated (qcohHo.obj (op T))]
  (hψ : ∀ T : Prestack k,
    letI : HasShift (hoFunctor.obj (QCoh T : SSet.{u + 1})) ℤ := iH T
    ∃ ψ : SuspensionIso (QCoh T : SSet.{u + 1})
      (shiftFunctor (hoFunctor.obj (QCoh T : SSet.{u + 1})) (1 : ℤ)),
      ∀ K : Triangle (qcohHo.obj (op T)),
        K ∈ (distTriang (qcohHo.obj (op T))) ↔ IsCofiberTriangle ψ K)
  [∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).CommShift ℤ]
  [∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).IsTriangulated]
  [∀ T : Prestack k, HasCoproducts.{u} (qcohHo.obj (op T))]
  [∀ {S T : Prestack k} (φ : S ⟶ T) (I : Type u),
    PreservesColimitsOfShape (Discrete I) (sheafPullback φ)]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
  [ConnectedSpace X.left] {B : Prestack k} {H : Type u} [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {η : classifyingPoints k H ⟶ B.obj}
  (hH : HopfAlgebra.IsReductive k H) (hη : IsClassifyingStack k H η)
  (hL : IsPerfectArtinStack (localSystems X B)) {V₀ : FDComod.{u, u} k H} [Nontrivial V₀]
  (hV₀ : Algebra.adjoin k (FDComod.coeffSpan V₀ : Set H) = ⊤) {c₀ : SheafClasses B}
  (hc₀ : IsRepresentationClass η (degreeZero V₀) c₀) {S : Prestack k}
  {w : (dgPoints S : SSet.{u + 1}) _⦋0⦌} (hw : IsStronglyInitial w) {N : qcohHo.obj (op S)}
  (hN : ∀ a, ∀ n : ℤ, n ≠ 0 → ((valueTuple S N.as.as w).obj a).toDGModule.HomologyVanishes n)
  {x : point k ⟶ tuplesDeRham X (Labels.{u} 0)} {B₀ : Prestack k}
  {β : B₀ ⟶ spreadPrestack X B (Labels.{u} 0)} {π : B₀ ⟶ point k}
  (hβ : IsPullback β.hom.left π.hom.left (spreadProj X B (Labels.{u} 0)).hom.left x.hom.left)

include hψ hH hη hL hV₀ hc₀ hw hN hβ

/-- **Sheaves over the Ran space with the crystals of a pushforward of a module** for one faithful
representation of a connected reductive group are isomorphic. -/
theorem nonempty_iso_of_faithfulCrystals {f : S ⟶ localSystems X B}
    {M : qcohHo.obj (op (localSystems X B))} (u : (sheafPullback f).obj M ⟶ N)
    (hu : ∀ Z, Function.Bijective fun g : Z ⟶ M => (sheafPullback f).map g ≫ u)
    {K G : qcohHo.obj (op (ranSpread X B))}
    (v : ∀ b, (sheafPullback (restrictToTuple X B (Labels.{u} b))).obj
      ((sheafPullback (spreadRange X B (Labels.{u} b))).obj K) ⟶
        (sheafPullback (forgetTuple X B (Labels.{u} b))).obj M)
    (hv : ∀ b Z, Function.Bijective
      fun g : Z ⟶ _ => (sheafPullback (restrictToTuple X B (Labels.{u} b))).map g ≫ v b)
    {T : Prestack k} {s : T ⟶ B₀} {Q : qcohHo.obj (op T)}
    (q : (sheafPullback s).obj
      ((sheafPullback (β ≫ spreadRange X B (Labels.{u} 0))).obj K) ⟶ Q)
    (hq : ∀ Z, Function.Bijective fun g : Z ⟶ _ => (sheafPullback s).map g ≫ q)
    (q' : (sheafPullback s).obj
      ((sheafPullback (β ≫ spreadRange X B (Labels.{u} 0))).obj G) ⟶ Q)
    (h : ∀ b : ℕ, HaveCommonPart (spreadFunctor X fun _ : Labels.{u} b => c₀)
      ((sheafPullback (spreadRange X B (Labels.{u} b))).obj K)
      ((sheafPullback (spreadRange X B (Labels.{u} b))).obj G)
      (sheafPullback (β ≫ spreadDiagonal X B fun _ : Labels.{u} b => default) ⋙ sheafPullback s)
      (Arrow.mk q) (Arrow.mk q')) : Nonempty (K ≅ G) := by
  have : Algebra.Smooth k H := hH.1
  obtain ⟨L, V, y, l₀, hV, h₀, -, hc⟩ := exists_hasWeights_of_simples hH hη
  refine nonempty_iso_of_constantCrystals hψ hw hN hη (isPerfectArtinStack_of_isClassifyingStack hη)
    hL hc (fun l => mem_bundleClasses_of_isRepresentationClass hη (hV l).2) h₀
      (mem_bundleClasses_of_isRepresentationClass hη hc₀) (fun l => ?_) hβ u hu v hv q hq q' h
  have := (hV l).1
  obtain ⟨n, hn, hy⟩ := exists_retract_pow hη hH.isActSemisimple V₀ hV₀ hc₀ (V l) (hV l).2
  obtain ⟨z, hz⟩ := (c₀ ^ n).exists_rep
  exact ⟨n, hn, _, z, rfl, hz, hy z hz⟩

end SatakeTheory.CoarseFunctor

end
