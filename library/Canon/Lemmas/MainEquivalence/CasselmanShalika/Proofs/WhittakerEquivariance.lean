import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.OrbitCrystals
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.OrbitTranslations
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.ReachedSupport
import Canon.Lemmas.SatakeTheory.DerivedFoundations.ClassicalFibration
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.ChainSupport

/-!
# The exponential of the character on an orbit is equivariant

The exponential of the character on an orbit of a group of loops, extended by zero, is equivariant
against the character of the group: the root points keep the orbit and its complement, and they add
to the character.

## Main results

* `SatakeTheory.MainEquivalence.IsWhittakerCrystal.nonempty_translate_iso`: equivariance on the orbit.
* `SatakeTheory.MainEquivalence.IsWhittakerCrystal.isEquivariantCrystal_of_isDominantCoweight`,
  `SatakeTheory.MainEquivalence.IsWhittakerCrystal.isEquivariantCrystal`: equivariance.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry HopfAlgebra LanglandsStatement
  MonoidalCategory LanglandsSpectral LanglandsTheory SatakeTheory.OneLabel
open DerivedGeometry.ClassicalPrestack (affineLine deRhamMap fiberProductFst fiberProductSnd
  prodLift)
open scoped Polynomial

noncomputable section

/-- An equivalence onto a full subcategory reflects isomorphisms between objects. -/
theorem SatakeTheory.OneLabel.IsEquivalenceOnto.nonempty_iso {C D : Type*} [Category* C]
    [Category* D] {F : C ⥤ D} {Z : ObjectProperty C} {L : ObjectProperty D}
    (h : IsEquivalenceOnto F Z L) {a b : C} (ha : Z a) (hb : Z b) (i : F.obj a ≅ F.obj b) :
    Nonempty (a ≅ b) := by
  obtain ⟨f, hf⟩ := (h.bijective ha hb).2 i.hom
  obtain ⟨g, hg⟩ := (h.bijective hb ha).2 i.inv
  exact ⟨⟨f, g, (h.bijective ha ha).1 (by simp [hf, hg]), (h.bijective hb hb).1 (by simp [hf, hg])⟩⟩

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X} {ι : Type u} [Finite ι] {D : CellDatum k H ι X (X →+ ℤ)} [D.P.IsReduced]
  (F : RootDecomposition P.torus D.P) (hroot : D.root = F.rootCurve)
  (hev : ∀ x l, D.P.toLinearMap x l = l x) (htor : D.torus = P.torus) {b : D.P.Base}
  (hpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i) {ν : X →+ ℤ} {e : sheafColours (affineLine k).deRham}
  (he : IsCharacterSheaf e) {W : sheafColours (framedChains k H 1).deRham}

include hroot hev htor hpos he

/-- **The exponential of the character on its orbit is equivariant.** -/
theorem IsWhittakerCrystal.nonempty_translate_iso [Algebra.Smooth k H] (ρ : MatrixRealisation k H)
    {m : ι → ℤ} {q : ℤ} (hq : 0 < q) {w : X →+ ℤ} (hw : ∀ i, D.P.root' i w = q * m i)
    (hν : ∀ j ∈ b.support, 0 < m j + D.P.root' j ν) (hW : IsWhittakerCrystal D b m e ν W) {i : ι}
    {n : ℤ} (hin : D.IsPosAffine b i (n + m i)) :
    Nonempty ((colourPullback (deRhamMap (prodLift
          (functionMap (A := .of k (MvPolynomial (D.OrbitIndex b m ν) k)[X]) Polynomial.X)
          ((spectrumMap Polynomial.CAlgHom).comp (orbitPoint D b m ν))))).obj
        ((colourPullback (deRhamMap ((rootLine D i n).translate 1))).obj W) ≅
      (colourPullback (deRhamMap (prodLift
          (functionMap (A := .of k (MvPolynomial (D.OrbitIndex b m ν) k)[X]) Polynomial.X)
          ((spectrumMap Polynomial.CAlgHom).comp (orbitPoint D b m ν))))).obj
      ((colourPullback (deRhamMap (fiberProductFst _ _))).obj
          (open Classical in if i ∈ b.support ∧ 0 = n + m i then e else 𝟙_ _) ⊗
        (colourPullback (deRhamMap (fiberProductSnd _ _))).obj W)) := by
  obtain ⟨f, ⟨α⟩, hf⟩ := exists_orbitPoint_translate F hroot hev htor hpos ρ hq hw hν hin
  obtain ⟨t⟩ := hW.nonempty_iso
  obtain ⟨p⟩ := nonempty_colourPullback_iso α
  have key {S : Type u} [CommRing S] [Algebra k S]
      (g : MvPolynomial (D.OrbitIndex b m ν) k →ₐ[k] S) :
      Nonempty ((colourPullback (deRhamMap ((spectrumMap g).comp (orbitPoint D b m ν)))).obj W ≅
        (colourPullback (deRhamMap (functionMap (A := .of k S)
          (g (D.orbitCharacter b m ν k))))).obj e) := by
    rw [← spectrumMap_comp_functionMap, colourPullback_deRhamMap_comp_obj,
      colourPullback_deRhamMap_comp_obj]
    exact ⟨(colourPullback (deRhamMap (spectrumMap g))).mapIso t⟩
  obtain ⟨t₁⟩ := key f
  obtain ⟨t₂⟩ := key (Polynomial.CAlgHom (R := k) (A := MvPolynomial (D.OrbitIndex b m ν) k))
  let V := prodLift
    (functionMap (A := .of k (MvPolynomial (D.OrbitIndex b m ν) k)[X]) Polynomial.X)
      ((spectrumMap Polynomial.CAlgHom).comp (orbitPoint D b m ν))
  have i₁ := eqToIso (colourPullback_deRhamMap_comp_obj V _ W).symm ≪≫ p.app W ≪≫ t₁
  rw [hf] at i₁
  let E : sheafColours (affineLine k).deRham :=
    open Classical in if i ∈ b.support ∧ 0 = n + m i then e else 𝟙_ _
  have i₂ : (colourPullback (deRhamMap V)).obj
      ((colourPullback (deRhamMap (fiberProductFst _ _))).obj E ⊗
        (colourPullback (deRhamMap (fiberProductSnd _ _))).obj W) ≅
      (colourPullback (deRhamMap (functionMap
          (A := .of k (MvPolynomial (D.OrbitIndex b m ν) k)[X]) Polynomial.X))).obj E ⊗
        (colourPullback (deRhamMap (functionMap
          (A := .of k (MvPolynomial (D.OrbitIndex b m ν) k)[X])
          (Polynomial.C (D.orbitCharacter b m ν k))))).obj e :=
    (Functor.Monoidal.μIso (colourPullback (deRhamMap V)) _ _).symm ≪≫
      (eqToIso (colourPullback_deRhamMap_comp_obj V _ E).symm ⊗ᵢ
        (eqToIso (colourPullback_deRhamMap_comp_obj V _ W).symm ≪≫ t₂))
  by_cases h : i ∈ b.support ∧ n = -m i
  · rw [if_pos h] at i₁
    obtain ⟨a⟩ := he.add (A := .of k (MvPolynomial (D.OrbitIndex b m ν) k)[X])
      (Polynomial.C (D.orbitCharacter b m ν k)) Polynomial.X
    have hE : E = e := if_pos ⟨h.1, by omega⟩
    exact ⟨i₁ ≪≫ a ≪≫ β_ _ _ ≪≫ (eqToIso (by rw [hE]) ⊗ᵢ Iso.refl _) ≪≫ i₂.symm⟩
  · rw [if_neg h, add_zero] at i₁
    have hE : E = 𝟙_ _ := if_neg fun h' => h ⟨h'.1, by omega⟩
    exact ⟨i₁ ≪≫ (λ_ _).symm ≪≫ ((Functor.Monoidal.εIso (colourPullback (deRhamMap (functionMap
      (A := .of k (MvPolynomial (D.OrbitIndex b m ν) k)[X]) Polynomial.X))) ≪≫
        eqToIso (by rw [hE])) ⊗ᵢ Iso.refl _) ≪≫ i₂.symm⟩

/-- **The exponential of the character on the orbit of a dominant coweight is equivariant.** -/
theorem IsWhittakerCrystal.isEquivariantCrystal_of_isDominantCoweight (hH : IsReductive k H)
    (hν : b.IsDominantCoweight ν) (hW : IsWhittakerCrystal D b b.height e ν W) :
    IsEquivariantCrystal D b b.height e W := by
  intro i n hin'
  have : Algebra.Smooth k H := hH.1
  obtain ⟨ρ, -⟩ := exists_isSelfDual (k := k) (H := H)
  have hν' (j) (hj : j ∈ b.support) : 0 < b.height j + D.P.root' j ν := by
    have := hν j hj
    rw [b.height_one_of_mem_support hj]
    omega
  have hin : D.IsPosAffine b i (n + b.height i) := hin'.imp id fun h => ⟨h.1.symm, h.2⟩
  obtain ⟨t⟩ := hW.nonempty_translate_iso F hroot hev htor hpos he ρ two_pos
    b.toLinearMap_root_sum_posCoroot hν' hin
  let σ := prodLift (prodSnd (framedChains k H 1) (affineLine k))
    (prodFst (framedChains k H 1) (affineLine k))
  let σ' := prodLift (prodSnd (affineLine k) (framedChains k H 1))
    (prodFst (affineLine k) (framedChains k H 1))
  have hσ : σ'.comp σ = BasedFunctor.id _ :=
    (DerivedFoundations.existsUnique_prodLift (prodFst (affineLine k) (framedChains k H 1))
      (prodSnd (affineLine k) (framedChains k H 1))).unique ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  have hback (M : sheafColours ((affineLine k).prod (framedChains k H 1)).deRham) :
      (colourPullback (deRhamMap σ')).obj ((colourPullback (deRhamMap σ)).obj M) = M := by
    rw [← colourPullback_deRhamMap_comp_obj, hσ]
    exact colourPullback_id_obj M
  set L := (colourPullback (deRhamMap ((rootLine D i n).translate 1))).obj W
  set R := (colourPullback (deRhamMap (fiberProductFst (affineLine k).toFinal
      (framedChains k H 1).toFinal))).obj
          (open Classical in if i ∈ b.support ∧ 0 = n + b.height i then e else 𝟙_ _) ⊗
        (colourPullback (deRhamMap (fiberProductSnd _ _))).obj W
  let S : Set (framedChains k H 1).obj :=
    {P | ∃ z, Nonempty ((orbitPoint D b b.height ν).obj z ⟶ P)}
  have hS {a b : (framedChains k H 1).obj} (f : a ⟶ b) (ha : a ∈ S) : b ∈ S :=
    ha.imp fun _ ⟨h⟩ => ⟨h ≫ f⟩
  let S' : Set ((affineLine k).prod (framedChains k H 1)).obj := {P | P.snd ∈ S}
  have hS' {a b : ((affineLine k).prod (framedChains k H 1)).obj} (f : a ⟶ b) (ha : a ∈ S') :
      b ∈ S' := hS f.snd ha
  have hL : OneLabel.zeroColours (Kashiwara.avoiding _ S') L :=
    (hW.zeroColours.pullback _ hS).mono fun Q hQ =>
      snd_mem_reachedBy_of_translate F hroot hev htor hpos ρ two_pos
        b.toLinearMap_root_sum_posCoroot hν' hin hQ
  have hR : OneLabel.zeroColours (Kashiwara.avoiding _ S') R :=
    zeroColours_tensor_right mem_avoiding_of_hom (hW.zeroColours.pullback
      (fiberProductSnd (affineLine k).toFinal (framedChains k H 1).toFinal) hS) _
  obtain ⟨r⟩ := nonempty_timesLine_iso (orbitPoint D b b.height ν)
  let T := timesMap (orbitPoint D b b.height ν) (affineLine k)
  have r₁ (M : sheafColours ((affineLine k).prod (framedChains k H 1)).deRham) :
      (colourPullback (deRhamMap T)).obj ((colourPullback (deRhamMap σ)).obj M) ≅
        (colourPullback (deRhamMap (timesLine _))).obj ((colourPullback (deRhamMap (prodLift
          (functionMap (A := .of k (MvPolynomial (D.OrbitIndex b b.height ν) k)[X]) Polynomial.X)
            ((spectrumMap Polynomial.CAlgHom).comp (orbitPoint D b b.height ν))))).obj M) :=
    eqToIso (colourPullback_deRhamMap_comp_obj T σ M).symm ≪≫ r.app M ≪≫
      eqToIso (colourPullback_deRhamMap_comp_obj (timesLine _) _ M)
  have hext := isEquivalenceOnto_orbitPoint hH F hroot hev htor hpos ν (affineLine k)
  obtain ⟨s⟩ := hext.nonempty_iso (a := (colourPullback (deRhamMap σ)).obj L)
    (b := (colourPullback (deRhamMap σ)).obj R) (hL.pullback σ hS') (hR.pullback σ hS')
      (r₁ L ≪≫ (colourPullback (deRhamMap (timesLine _))).mapIso t ≪≫ (r₁ R).symm)
  exact ⟨eqToIso (hback L).symm ≪≫ (colourPullback (deRhamMap σ')).mapIso s ≪≫ eqToIso (hback R)⟩

/-- **The exponential of the character on the orbit of `1` is equivariant.** -/
theorem IsWhittakerCrystal.isEquivariantCrystal (hH : IsReductive k H)
    (hW : IsWhittakerCrystal D b b.height e 0 W) : IsEquivariantCrystal D b b.height e W :=
  hW.isEquivariantCrystal_of_isDominantCoweight F hroot hev htor hpos he hH fun j _ =>
    (map_zero (D.P.root' j)).ge

end SatakeTheory.MainEquivalence
