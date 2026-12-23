import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.TwistedDirectImage
import Canon.Lemmas.MainEquivalence.Irregular.OrbitBundle
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.WhittakerIntegral

/-!
# Whittaker integrals by steps

Let `μ` be positive on the simple roots.  The orbit of `t ^ μ` under the arcs in `N` is a bundle
over `N`, and the character comes from `N`.  So the Whittaker integral over this orbit is an
integral over `N`, against the exponential of the character, of integrals over the orbits under the
arcs that are `1` at `t = 0`.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_whittakerIntegral_iso`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry HopfAlgebra
open LaurentSeries (mapCoeffAlgHom)
open SatakeTheory.CoarseFunctor
open SatakeTheory.CoarseFunctor.Joint (directImage exponentialTwist)

/-- The orbit of `1`. -/
theorem HopfAlgebra.CellDatum.orbitPoint_zero {k H : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] {ι : Type u} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (D : CellDatum k H ι X Y) (b : D.P.Base) (m : ι → ℤ) (S : Type u) [CommRing S] [Algebra k S] :
    D.orbitPoint b m 0 S = D.orbitLoop b m 0 S := by
  rw [orbitPoint, ofAdd_zero, map_one]
  exact (congrArg _ (map_one _)).trans (mul_one _)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {R : Type u} [CommRing R] [Algebra k R] {C : Type*} [Category* C] (M : LoopValues k H R C)
  {S : Type u} [CommRing S] [Algebra k S] [Algebra.Smooth k S]

/-- Twisted integrals do not change if the loops change by an isomorphism of the algebras of
parameters and by arcs. -/
theorem LoopValues.nonempty_iso_of_eq_mul_arc {A B : Type u} [CommRing A] [Algebra k A]
    [Algebra.Smooth k A] [CommRing B] [Algebra k B] [Algebra.Smooth k B] (i : A ≃ₐ[k] B)
    {φ : R →ₐ[k] A} {φ' : R →ₐ[k] B} (hφ : i.toAlgHom.comp φ = φ') {g : LoopGroup k H A}
    {g' : LoopGroup k H B} {c : ArcGroup k H B}
    (hg : pointsMap k H (mapCoeffAlgHom i.toAlgHom) g = g' * ArcGroup.toLoopGroup k H B c) {ψ : A}
    {ψ' : B} (hψ : i ψ = ψ') {f : S →ₐ[k] A} {f' : S →ₐ[k] B} (hf : i.toAlgHom.comp f = f') :
    Nonempty (M.obj φ g ⋙ exponentialTwist (k := k) ψ ⋙ directImage f ≅
      M.obj φ' g' ⋙ exponentialTwist (k := k) ψ' ⋙ directImage f') := by
  subst hφ hψ hf
  obtain ⟨e₁⟩ := M.nonempty_iso_of_algEquiv φ g ψ f i
  obtain ⟨e₂⟩ := M.arc (i.toAlgHom.comp φ) g' c
  rw [hg] at e₁
  exact ⟨e₁ ≪≫ Functor.isoWhiskerRight e₂ _⟩

variable [IsAlgClosed k] [Algebra.Smooth k H]

/-- **The Whittaker integral by steps**: first over the arcs in `N` that are `1` at `t = 0`, then
over `N`. -/
theorem nonempty_whittakerIntegral_iso {ι Λ : Type u} [Finite ι] [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {D : CellDatum k H ι Λ (Λ →+ ℤ)} [D.P.IsReduced]
    {b : D.P.Base} {B : BorelTorus k H Λ} {F₀ : RootDecomposition B.torus D.P}
    (hF : D.root = F₀.rootCurve) (hD : D.torus = B.torus) (hev : ∀ x l, D.P.toLinearMap x l = l x)
    (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i) {μ : Λ →+ ℤ} (hμ : ∀ i ∈ b.support, 0 < D.P.root' i μ)
    (φ : R →ₐ[k] S) (g : LoopGroup k H S) :
    Nonempty (M.whittakerIntegral D b (fun i => D.P.root' i μ) 0 φ
        (g * constantLoop k H (.of k S) (D.tpow (.ofAdd μ))) ≅
      M.orbitIntegral D b (fun _ => -1) μ
          ((IsScalarTower.toAlgHom k S (MvPolynomial {i // b.IsPos i} S)).comp φ)
          (pointsMap k H (mapCoeffAlgHom (IsScalarTower.toAlgHom k S _)) g *
            D.rootProduct b fun i => HahnSeries.C (MvPolynomial.X i)) ⋙
        exponentialTwist (k := k)
          (∑ i : b.support, MvPolynomial.X ⟨i, b.isPos_of_mem_support i.2⟩) ⋙
        directImage (IsScalarTower.toAlgHom k S _)) := by
  obtain ⟨σ, hσ, c, hc⟩ := exists_orbitPoint_algEquiv D F₀ hF hev hD b hlpos S hμ
  let m (i : ι) : ℤ := D.P.root' i μ
  let S' := MvPolynomial {i // b.IsPos i} S
  let A := MvPolynomial (D.OrbitIndex b m 0) S
  let B := MvPolynomial (D.OrbitIndex b (fun _ => -1) μ) S'
  let f : S →ₐ[k] A := IsScalarTower.toAlgHom k S A
  let p : S →ₐ[k] S' := IsScalarTower.toAlgHom k S S'
  let q : S' →ₐ[k] B := IsScalarTower.toAlgHom k S' B
  let i : A ≃ₐ[k] B := σ.restrictScalars k
  have hi : i.toAlgHom.comp f = q.comp p := AlgHom.ext σ.commutes
  have h₁ : pointsMap k H (mapCoeffAlgHom i.toAlgHom) (pointsMap k H (mapCoeffAlgHom f) g) =
      pointsMap k H (mapCoeffAlgHom q) (pointsMap k H (mapCoeffAlgHom p) g) := by
    rw [pointsMap_pointsMap, pointsMap_pointsMap, ← LaurentSeries.mapCoeffAlgHom_comp,
      ← LaurentSeries.mapCoeffAlgHom_comp, hi]
  have h₂ : pointsMap k H (mapCoeffAlgHom f) (constantLoop k H (.of k S) (D.tpow (.ofAdd μ))) =
      constantLoop k H (.of k A) (D.tpow (.ofAdd μ)) :=
    map_constantLoop k H (CommAlgCat.ofHom f) _
  have h₃ (x y z w : LoopGroup k H B) : x * w = x * y * z * ((y * z)⁻¹ * w) := by group
  obtain ⟨e⟩ := M.nonempty_iso_of_eq_mul_arc i (φ := f.comp φ) (φ' := q.comp (p.comp φ))
    (congrArg (AlgHom.comp · φ) hi) (g := pointsMap k H (mapCoeffAlgHom f)
      (g * constantLoop k H (.of k S) (D.tpow (.ofAdd μ))) * D.orbitPoint b m 0 S)
    (g' := pointsMap k H (mapCoeffAlgHom q) (pointsMap k H (mapCoeffAlgHom p) g *
      D.rootProduct b fun i => HahnSeries.C (MvPolynomial.X i)) * D.orbitPoint b _ μ S') (c := c)
    (by
      rw [map_mul (pointsMap k H (mapCoeffAlgHom f)), h₂, D.orbitPoint_zero, mul_assoc, map_mul, h₁,
        map_mul (pointsMap k H (mapCoeffAlgHom q)), hc]
      exact h₃ _ _ _ _) hσ hi
  obtain ⟨e'⟩ := Joint.nonempty_exponentialTwist_directImage (k := k) q
    (∑ i : b.support, MvPolynomial.X ⟨i, b.isPos_of_mem_support i.2⟩)
  exact ⟨e ≪≫ Functor.isoWhiskerLeft (M.obj _ _ ⋙ exponentialTwist (k := k) _)
      (Joint.directImageComp p q) ≪≫
    Functor.isoWhiskerLeft (M.obj _ _) (Functor.isoWhiskerRight e' (directImage p))⟩

end SatakeTheory.MainEquivalence

end
