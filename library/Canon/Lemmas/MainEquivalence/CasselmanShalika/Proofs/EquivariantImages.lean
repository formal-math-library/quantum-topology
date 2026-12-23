import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.WhittakerEquivariance
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.TranslatedImages

/-!
# The `!` images of the exponentials on the orbits are equivariant

The root points of the group of loops move an orbit within itself and add to its character.  So the
`!` image on the affine Grassmannian of the exponential of the character is equivariant against the
character of the group.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_iso_of_functionMap`: sheaves of functions on an affine scheme
  times the line.
* `SatakeTheory.MainEquivalence.isEquivariantCrystal_of_isUniversalArrowTo`: equivariance.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry HopfAlgebra LanglandsStatement
  MonoidalCategory LanglandsSpectral LanglandsTheory SatakeTheory.OneLabel
open DerivedGeometry.ClassicalPrestack (affineLine deRhamMap prodLift)
open scoped Polynomial

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- Inverse images of sheaves on the line along functions on an affine scheme, after a map from the
product of the scheme with the line. -/
theorem nonempty_iso_of_functionMap {A : Type u} [CommRing A] [Algebra k A] (f : A →ₐ[k] A[X])
    {a : A} {e E : sheafColours (affineLine k).deRham}
    (t : (colourPullback (deRhamMap (functionMap (A := .of k A[X]) (f a)))).obj e ≅
      (colourPullback (deRhamMap (functionMap (A := .of k A[X]) (Polynomial.C a)))).obj e ⊗
        (colourPullback (deRhamMap (functionMap (A := .of k A[X]) Polynomial.X))).obj E) :
    Nonempty ((colourPullback (deRhamMap ((timesLine A).comp (spectrumMap f)))).obj
        ((colourPullback (deRhamMap (functionMap (A := .of k A) a))).obj e) ≅
      (colourPullback (deRhamMap (prodFst _ (affineLine k)))).obj
          ((colourPullback (deRhamMap (functionMap (A := .of k A) a))).obj e) ⊗
        (colourPullback (deRhamMap (prodSnd _ (affineLine k)))).obj E) := by
  obtain ⟨α₁⟩ := nonempty_timesLine_fst (k := k) (A := A)
  obtain ⟨α₂⟩ := nonempty_timesLine_snd (k := k) (A := A)
  obtain ⟨a₁⟩ := nonempty_colourPullback_iso α₁
  obtain ⟨a₂⟩ := nonempty_colourPullback_iso α₂
  have hA (g : A →ₐ[k] A[X]) : (colourPullback (deRhamMap ((timesLine A).comp
      (spectrumMap g)))).obj ((colourPullback (deRhamMap (functionMap (A := .of k A) a))).obj e) =
        (colourPullback (deRhamMap (timesLine A))).obj ((colourPullback (deRhamMap
          (functionMap (A := .of k A[X]) (g a)))).obj e) := by
    rw [← spectrumMap_comp_functionMap, colourPullback_deRhamMap_comp_obj,
      colourPullback_deRhamMap_comp_obj]
  have i₁ := (colourPullback (deRhamMap (timesLine A))).mapIso t ≪≫
    (Functor.Monoidal.μIso (colourPullback (deRhamMap (timesLine A))) _ _).symm
  have i₂ := eqToIso (hA _).symm ≪≫ (a₁.app _).symm
  have i₃ := eqToIso (colourPullback_deRhamMap_comp_obj _ _ E).symm ≪≫ (a₂.app E).symm
  exact ⟨eqToIso (hA f) ≪≫ i₁ ≪≫ (i₂ ⊗ᵢ i₃)⟩

variable [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H] (hH : IsReductive k H)
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  {ι : Type u} [Finite ι] {D : CellDatum k H ι X (X →+ ℤ)} [D.P.IsReduced]
  (R : RootDecomposition P.torus D.P) (hroot : D.root = R.rootCurve)
  (hev : ∀ x l, D.P.toLinearMap x l = l x) (htor : D.torus = P.torus) {b : D.P.Base}
  (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i) {e : sheafColours (affineLine k).deRham}
  (he : IsCharacterSheaf e) {ν : X →+ ℤ} {W : sheafColours (framedChains k H 1).deRham}
  {η : (colourPullback (deRhamMap (functionMap (D.orbitCharacter b b.height ν k)))).obj e ⟶
    (colourPullback (deRhamMap (orbitPoint D b b.height ν))).obj W}
  (hη : (colourPullback (deRhamMap (orbitPoint D b b.height ν))).IsUniversalArrowTo η)

include hH hroot hev htor hlpos he hη in
/-- **The `!` image of the exponential on the orbit of a dominant coweight** is equivariant. -/
theorem isEquivariantCrystal_of_isUniversalArrowTo (hν : b.IsDominantCoweight ν) :
    IsEquivariantCrystal D b b.height e W := by
  intro i n hin'
  have : Algebra.Smooth k H := hH.1
  obtain ⟨ρ, -⟩ := exists_isSelfDual (k := k) (H := H)
  have hν' (j) (hj : j ∈ b.support) : 0 < b.height j + D.P.root' j ν := by
    have := hν j hj
    rw [b.height_one_of_mem_support hj]
    omega
  have hin : D.IsPosAffine b i (n + b.height i) := hin'.imp id fun h => ⟨h.1.symm, h.2⟩
  obtain ⟨f, ⟨α⟩, hf⟩ := exists_orbitPoint_translate R hroot hev htor hlpos ρ two_pos
    b.toLinearMap_root_sum_posCoroot hν' hin
  let A := MvPolynomial (D.OrbitIndex b b.height ν) k
  let c := orbitPoint D b b.height ν
  obtain ⟨α₁⟩ := nonempty_timesLine_fst (k := k) (A := A)
  obtain ⟨α₂⟩ := nonempty_timesLine_snd (k := k) (A := A)
  let β : (timesMap c (affineLine k)).comp ((swapFactors _ _).comp ((rootLine D i n).translate 1)) ⟶
      ((timesLine A).comp (spectrumMap f)).comp c :=
    BasedCategory.whiskerRight (ModuleFibre.prodLiftMap α₂ (BasedCategory.whiskerRight α₁ c))
      ((rootLine D i n).translate 1) ≫ BasedCategory.whiskerLeft (timesLine A) α
  let E : sheafColours (affineLine k).deRham :=
    open Classical in if i ∈ b.support ∧ 0 = n + b.height i then e else 𝟙_ _
  obtain ⟨t⟩ : Nonempty ((colourPullback (deRhamMap (functionMap (A := .of k A[X])
      (f (D.orbitCharacter b b.height ν k))))).obj e ≅
        (colourPullback (deRhamMap (functionMap (A := .of k A[X])
          (Polynomial.C (D.orbitCharacter b b.height ν k))))).obj e ⊗
            (colourPullback (deRhamMap (functionMap (A := .of k A[X]) Polynomial.X))).obj E) := by
    rw [hf]
    by_cases h : i ∈ b.support ∧ n = -b.height i
    · rw [if_pos h, show E = e from if_pos ⟨h.1, by omega⟩]
      exact he.add (A := .of k A[X]) _ _
    · rw [if_neg h, add_zero, show E = 𝟙_ _ from if_neg fun h' => h ⟨h'.1, by omega⟩]
      exact ⟨(tensorUnitIso _ _).symm⟩
  obtain ⟨j⟩ := nonempty_iso_of_functionMap f t
  let S : Set ((framedChains k H 1).prod (affineLine k)).obj :=
    {Q | ∃ z, Nonempty (c.obj z ⟶ Q.fst)}
  let s := prodLift ((swapFactors (framedChains k H 1) (affineLine k)).comp
    ((rootLine D i n).translate 1)) (prodSnd (framedChains k H 1) (affineLine k))
  have hs : {Q | s.obj Q ∈ S} ⊆ S := fun Q hQ =>
    snd_mem_reachedBy_of_translate R hroot hev htor hlpos ρ two_pos
      b.toLinearMap_root_sum_posCoroot hν' hin (Q := (swapFactors _ _).obj Q) hQ
  exact nonempty_iso_of_translate ((rootLine D i n).isPullback_translate 1)
    (isEquivalenceOnto_orbitPoint hH R hroot hev htor hlpos ν (affineLine k))
    (fun M hM => (hM.pullback (S := S) s fun f ⟨z, ⟨g⟩⟩ => ⟨z, ⟨g ≫ f.fst⟩⟩).mono hs) β hη j

end SatakeTheory.MainEquivalence

end
