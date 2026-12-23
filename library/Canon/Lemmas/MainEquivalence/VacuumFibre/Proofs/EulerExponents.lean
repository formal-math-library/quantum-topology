import Canon.Lemmas.MainEquivalence.Comparison.Proofs.CentralParts
import Canon.Lemmas.MainEquivalence.TypeA.CentralCocharacters
import Canon.Lemmas.MainEquivalence.VacuumFibre.Proofs.CrystalExponents
import Canon.Lemmas.MainEquivalence.VacuumFibre.Proofs.GerbeRotation

/-!
# Exponents of the Euler fields on the atlas of the vacuum

On the bundles of `SL (m + 1)` with a fixed torus part the simple coroots rotate the coordinates of
an atlas. Their roots of order `m + 1` end at the centre, so crystals on which the centre acts by a
faithful character have exponents along the Euler fields that are not integers.

## Main results

* `SatakeTheory.MainEquivalence.exists_exponents`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor HopfAlgebra LanglandsStatement ClassicalLanglands DerivedGeometry
  LaurentPolynomial
open _root_.MainEquivalence (IsTypeA)
open SatakeTheory.CoarseFunctor.Joint (chartComplex)
open SatakeTheory.CoarseFunctor.Spencer (relativeOperator)
open scoped MonObj

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {F : SchemeTorsor P.toBorelTorus.torusGroup X} (w : TorusFrame F)
  {L : StackLine (bunStack X (hopfGroup k H))} (hG : IsReductive k H)
  (hZ : IsCentralPoint (centreMap P)) (hL : IsDetLine L) {θ : X.left.Modules}
  (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
  (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
  {κ Y : Type u} [AddCommGroup Y] {D : CellDatum k H κ Λ Y} (hD : D.torus = P.torus)
  {a : BunUnipotentPoint P.toBorelTorus X F} {n : ℕ} {j : Fin n → κ}
  (hj : ∀ q, D.P.root (j q) ∈ P.positiveRoots) {f : Fin n → w.curve.A}
  {x : Fin n → a.borel.algebra} (hx : Function.Bijective (MvPolynomial.aeval (R := k) x))
  (ha : w.IsGluedBy a (w.gluing D j f x)) {M : ModuleCat.{u} k} [Module.Invertible k M]
  (i : StackLine.Iso ((StackLine.constant (bunUnipotentStack P.toBorelTorus X F) M).tensor
    (StackLine.constant (bunUnipotentStack P.toBorelTorus X F) M))
      (L.pullback (bunUnipotentToBunGroup P.toBorelTorus X F)))

include hG hD hj hx ha hθ hθω

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
  HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **The exponents of the Euler fields on crystals of a faithful character** of the centre of
`SL (m + 1)` are not integers. -/
theorem exists_exponents {m : ℕ} {α : Fin m → Λ} (hα : IsTypeA P α)
    (hP : AddSubgroup.closure P.positiveCoroots = ⊤)
    {χ : (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ centre P) →* kˣ} (hχ : Function.Injective χ)
    {c : Fin m → Fin n → ℤ} (hc : ∀ q, D.P.root (j q) = ∑ i, c i q • α i)
    [Algebra.Smooth k ((squareRootGerbe L).p.obj
      ((rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i).obj a))]
    {E : Fin m → Derivation k a.borel.algebra a.borel.algebra}
    (hE : ∀ i q, E i (x q) = c i q • x q) :
    ∃ β : Fin m → k, (∀ i (n : ℤ), β i ≠ n) ∧
      ∀ N, (∀ z, (crystalAction _ (gerbeAction hZ
        (fun z => bunCentre_mem_lineStabiliser hZ z hL) (z, 1))).app N = (χ z : k) • 𝟙 N) → ∀ q,
          integralExponents (relativeOperator k k _ (E q) + mulOperator (algebraMap k _ (-β q)))
            ((chartComplex (X := squareRootGerbe L)
              ((rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i).obj a)).obj N) := by
  choose l ζ z p hl hz hζ hχz hp using exists_centralRotation hG hα hP hχ
  refine ⟨fun q => p q / ((m + 1 : ℕ) : k), fun q n h => hp q ⟨n, ?_⟩, fun N hN q => ?_⟩
  · have h' := (div_eq_iff (Nat.cast_ne_zero.2 m.succ_ne_zero)).1 h
    exact_mod_cast h'.trans (mul_comm _ _)
  · obtain ⟨b, m', s, e, hm, hs, h⟩ :=
      exists_rootSection_rotation w hG hZ hL hθ hθω hD hj hx ha (l q) i
    obtain ⟨t, ht, hT, hst⟩ := h _ _ (hz q)
    have hs' (r) : ((squareRootGerbe L).p.map s).hom (x r) =
        e (.single (((m + 1 : ℕ) : ℤ) * c q r) (x r)) := by
      rw [hs, hc, map_sum]
      simp [hl, mul_comm]
    exact integralExponents_of_rotation (X := squareRootGerbe L)
      (a := (rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i).obj a) (x := x) hx hm hs'
      (hζ q) ht hT hst (hE q) ((hN (z q)).trans (congrArg (fun u : kˣ => (u : k) • 𝟙 N) (hχz q)))

end SatakeTheory.MainEquivalence
