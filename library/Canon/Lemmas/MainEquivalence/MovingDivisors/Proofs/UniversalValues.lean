import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.KernelFamilies
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.LocalisedOrbits
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.PolynomialLoops
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ProductValues

/-!
# Values of products of kernels at universal loops

Let the second bundle of a pair over an affine space come from the first one by given loops and
universal loops of `N`. The values of a kernel at such a pair are products of kernels. If one of
the given loops leaves its orbit over each extension of the parameters, there is an extension over
which one of them is nowhere in its orbit.

## Main results

* `SatakeTheory.MainEquivalence.HasProductValues.exists_avoiding`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands
open DerivedGeometry LanglandsSpectral HopfAlgebra LanglandsTheory SatakeTheory.OneLabel
open LanglandsStatement LanglandsSatake MainEquivalence
open DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (SheafClasses)
open ClassicalLanglands (pushforwardDModule)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H) [Algebra.Smooth k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {ι : Type u} [Finite ι]
  {D : CellDatum k H ι Λ (Λ →+ ℤ)} [D.P.IsReduced] {b : D.P.Base} {P : Pinning k H Λ}
  (R : RootDecomposition P.toBorelTorus.torus D.P) (hD : D.torus = P.torus)
  (hb : P.HasBasedRootDatum D.P b) (hroot : D.root = R.rootCurve)
  (hev : ∀ x l, D.P.toLinearMap x l = l x) (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
  {S : CommAlgCat.{u} k} {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))}
  {s : SectionOfLine ℓ} {L : StackLine (bunStack X (hopfGroup k H))}
  {ρ : MatrixRealisation k H}
  {hP : ∀ N M, ρ.IsSatakeModule P.toBorelTorus N M → ρ.IsSatakeModule P.toBorelTorus (N + 1)
    ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  {C : LatticeCrystals ρ (P := ρ.IsSatakeModule P.toBorelTorus)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}
  {V : ℕ → ρ.SatakeCategory P.toBorelTorus}
  {K : sheafColours (rootedPairsOff L s.partToBase s.partToCurve).deRham}
  (hK : HasProductValues C D s V K)

include hG R hD hb hroot hev hlpos hK in
/-- **Values at universal loops**, over an extension of the parameters over which one of the given
loops is nowhere in its orbit. -/
theorem HasProductValues.exists_avoiding {Q : (squareRootGerbe (lineOver L S)).obj}
    [Algebra.Smooth k Q.point.fst.algebra] [IsDomain Q.point.fst.algebra]
    {w : (rootedPairsOff L s.partToBase s.partToCurve).obj} {μ : Q ⟶ w.fst}
    {J : Type u} [Fintype J] {n : J → ℕ} (hn : ∀ j, 0 < n j) {c : J → ℕ}
    {G : J → FramedPoint Q.point.fst} (hG' : AreApart (fun j => (G j).point))
    (hz : (s.pullback (X ◁ (algSpec (.of k)).map (rootStructure Q).op)).HasZeros
        (fun i : Σ j, Fin (n j) => (G i.1).point))
    {h : J → LoopGroup k H Q.point.fst.algebra} {d : ℕ}
    (e : CommAlgCat.of k (MvPolynomial (Σ j, D.OrbitIndex b (c j • b.height) (0 : Λ →+ ℤ))
      (MvPolynomial (Fin d) Q.point.fst.algebra)) ≅ w.fst.point.fst.algebra)
    (he : CommAlgCat.ofHom (IsScalarTower.toAlgHom k Q.point.fst.algebra _) ≫ e.hom =
      μ.point.fst.map)
    (hμ : PartialBundle.HasLoops (secondArrow s μ) G (fun j =>
        ((DiscChange.ofUnit (μ.point.fst.map ≫ w.iso.hom.map) 1).loops H (h j))⁻¹ *
          (DiscChange.ofUnit (CommAlgCat.ofHom ((MvPolynomial.rename (R := MvPolynomial (Fin d)
            Q.point.fst.algebra) (Sigma.mk j)).restrictScalars k) ≫ e.hom ≫ w.iso.hom.map)
              1).loops H (D.orbitLoop b (c j • b.height) 0 _)))
    {κ : J → Λ →+ ℤ} (hκ : ∀ {B : CommAlgCat.{u} k} (f : Q.point.fst.algebra ⟶ B), Nontrivial B →
      _root_.IsReduced B → ∃ j, ∀ z, IsEmpty ((orbitPoint D b (c j • b.height) (κ j)).obj z ⟶
        (⟨B, fun _ => (DiscChange.ofUnit f 1).loops H (h j)⟩ : FramedChain k H 1))) :
    ∃ (B : CommAlgCat.{u} k) (f : Q.point.fst.algebra ⟶ B)
      (N : sheafColours (ofFunctor (coyoneda.obj (op B))).deRham) (j : J),
      Algebra.Smooth k B ∧ IsDomain B ∧ Function.Injective f.hom ∧
        (⟨B, fun _ => (DiscChange.ofUnit f 1).loops H (h j)⟩ : FramedChain k H 1) ∈
          Kashiwara.avoiding (framedChains k H 1)
            {Q | ∃ z, Nonempty ((orbitPoint D b (c j • b.height) (κ j)).obj z ⟶ Q)} ∧
        ∀ {w' : (rootedPairsOff L s.partToBase s.partToCurve).obj} (m' : w ⟶ w')
          (r : B ⟶ w'.fst.point.fst.algebra), μ.point.fst.map ≫ m'.fst.point.fst.map = f ≫ r →
            ∃ Y, (toSkeleton Y : SheafClasses _) =
              toSkeleton ((colourPullback (deRhamMap (ofFunctorMap (coyoneda.map r.op)))).obj N) *
              ∏ j, kernelValue C (V (n j)) (μ.point.fst.map ≫ m'.fst.point.fst.map) (h j)
                (CommAlgCat.ofHom ((MvPolynomial.rename (R := MvPolynomial (Fin d)
                  Q.point.fst.algebra) (Sigma.mk j)).restrictScalars k) ≫ e.hom ≫
                    m'.fst.point.fst.map) (D.orbitLoop b (c j • b.height) 0 _) ∧
              Nonempty (Retract ((colourPullback (deRhamMap (pointsTo w'))).obj K) Y) := by
  obtain ⟨σ, e₁, u, hσ, he₁, hu⟩ := exists_orbitLoop_of_iso hG R hD hb hlpos e
  obtain ⟨R₁, q₁, N, hR₁, hR₁', hq₁, hN⟩ := hK μ e₁ ‹_› ‹_› hσ (he₁.trans he) hG' hn hz
    (fun j => (hu j).1) (g := h) ((congrArg (PartialBundle.HasLoops (secondArrow s μ) G)
      (funext fun j => congrArg (_ * ·) ((hu j).2 w.iso.hom.map))).mpr hμ)
  obtain ⟨B, f, hB, hB', hf, hoo⟩ := exists_mem_orbit_or_avoiding hG R hroot hev hD hlpos
    (fun j _ _ _ h => ((congrArg (c j • ·) (b.height_add h)).trans (smul_add _ _ _)).ge)
    κ (fun j => (DiscChange.ofUnit q₁ 1).loops H (h j))
  obtain ⟨j, hj⟩ := hκ (q₁ ≫ f) inferInstance inferInstance
  refine ⟨B, q₁ ≫ f, (colourPullback (deRhamMap (ofFunctorMap (coyoneda.map f.op)))).obj N, j, hB,
    hB', hf.comp hq₁, ?_, fun m' r hr => ?_⟩
  · have h' := hoo j
    rw [← DiscChange.loops_comp, ← DiscChange.ofUnit_comp_one] at h'
    exact h'.resolve_left fun ⟨z, ⟨t⟩⟩ => (hj z).false t
  · obtain ⟨Y, hY, hr'⟩ := hN m' (f ≫ r) (hr.trans (Category.assoc _ _ _))
    refine ⟨Y, hY.trans (congrArg₂ (· * ·) (toSkeleton_colourPullback_comp f r N)
      (Finset.prod_congr rfl fun j _ => ?_)), hr'⟩
    rw [kernelValue, kernelValue, (hu j).2]

end SatakeTheory.MainEquivalence

end
