import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.OrbitCrystals
import Canon.Lemmas.MainEquivalence.LocallyClosed.LocalisedPoints

/-!
# Loops in an orbit or nowhere in it

Orbits of `N` in the affine Grassmannian are locally closed. So after a localisation of the
parameters a family of loops lies in a given orbit or is nowhere in it.

## Main results

* `SatakeTheory.MainEquivalence.exists_mem_orbit_or_avoiding`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry HopfAlgebra LanglandsTheory SatakeTheory.OneLabel
  LanglandsStatement LanglandsSatake LanglandsSpectral AlgebraicGeometry
open LanglandsTheory.Kashiwara (avoiding)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (hH : IsReductive k H) {P : BorelTorus k H X} {ι : Type u} [Finite ι]
  {D : CellDatum k H ι X (X →+ ℤ)} [D.P.IsReduced] (R : RootDecomposition P.torus D.P)
  (hroot : D.root = R.rootCurve) (hev : ∀ x l, D.P.toLinearMap x l = l x)
  (htor : D.torus = P.torus) {b : D.P.Base} (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)

include hH hroot hev htor hlpos in
/-- Over a localisation of the parameters each of finitely many loops lies in a given orbit or is
nowhere in it. -/
theorem exists_mem_orbit_or_avoiding {J : Type u} [Fintype J] {m : J → ι → ℤ}
    (hm : ∀ j i i' l, D.P.root l = D.P.root i + D.P.root i' → m j i + m j i' ≤ m j l)
    (κ : J → X →+ ℤ) {A : CommAlgCat.{u} k} [Algebra.Smooth k A] [IsDomain A]
    (h : J → LoopGroup k H A) :
    ∃ (B : CommAlgCat.{u} k) (f : A ⟶ B), Algebra.Smooth k B ∧ IsDomain B ∧
      Function.Injective f.hom ∧ ∀ j,
        let Q : FramedChain k H 1 := ⟨B, fun _ => (DiscChange.ofUnit f 1).loops H (h j)⟩
        (∃ z, Nonempty ((orbitPoint D b (m j) (κ j)).obj z ⟶ Q)) ∨
          Q ∈ avoiding (framedChains k H 1)
            {Q | ∃ z, Nonempty ((orbitPoint D b (m j) (κ j)).obj z ⟶ Q)} := by
  have key (j : J) : ∃ r : A, r ≠ 0 ∧ ∀ {B : CommAlgCat.{u} k} (f : A ⟶ B), IsUnit (f.hom r) →
      _root_.IsReduced B →
        let Q : FramedChain k H 1 := ⟨B, fun _ => (DiscChange.ofUnit f 1).loops H (h j)⟩
        (∃ z, Nonempty ((orbitPoint D b (m j) (κ j)).obj z ⟶ Q)) ∨
          Q ∈ avoiding (framedChains k H 1)
            {Q | ∃ z, Nonempty ((orbitPoint D b (m j) (κ j)).obj z ⟶ Q)} := by
    obtain ⟨S, O, S', O', hS, hS', -, hT⟩ :=
      exists_cutOut_orbitPoint hH R hroot hev htor hlpos (hm j) (κ j)
    have : IsDomain ((framedChains k H 1).p.obj (⟨A, fun _ => h j⟩ : FramedChain k H 1)) :=
      ‹IsDomain A›
    obtain ⟨r, hr, hr'⟩ := exists_ne_zero_and_mem_or_avoiding hS hS'
      (T := {Q | ∃ z, Nonempty ((orbitPoint D b (m j) (κ j)).obj z ⟶ Q)})
      (fun f ⟨z, ⟨g⟩⟩ => ⟨z, ⟨g ≫ f⟩⟩) hT (⟨A, fun _ => h j⟩ : FramedChain k H 1)
    exact ⟨r, hr, fun f hf hB =>
      hr' (FramedChain.toPush (⟨A, fun _ => h j⟩ : FramedChain k H 1) f) hf hB⟩
  choose r hr₀ hr using key
  let s : A := ∏ j, r j
  have hs : s ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hr₀ j
  have hd : IsDomain (Localization.Away s) := Localization.Away.isDomain hs
  have : Algebra.Smooth A (Localization.Away s) := .of_isLocalization_Away s
  refine ⟨.of k (Localization.Away s), CommAlgCat.ofHom (IsScalarTower.toAlgHom k A _),
    .comp k A _, hd, IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hs),
    fun j => hr j _ ?_ inferInstance⟩
  exact isUnit_of_dvd_unit ((algebraMap A _).map_dvd (Finset.dvd_prod_of_mem r (Finset.mem_univ j)))
    (IsLocalization.Away.algebraMap_isUnit s)

end SatakeTheory.MainEquivalence

end
