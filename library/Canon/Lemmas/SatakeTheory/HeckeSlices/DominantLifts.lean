import Canon.Lemmas.LanglandsTheory.UnitLocus.Extension
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Varieties
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.DualNumbers
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Locus
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph

/-!
# Tangent vectors along dominant maps

In characteristic zero a dominant map of varieties is smooth near general points, so the tangent
vectors there lift.

## Main results

* `SatakeTheory.HeckeSlices.exists_smooth_away`: generic smoothness.
* `SatakeTheory.HeckeSlices.exists_point_lifts`: the lifts.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement
open LanglandsStatement.PuncturedDiscData SatakeTheory.CoarseFunctor

namespace SatakeTheory.HeckeSlices

/-- **Generic smoothness**: a map of finite type between domains is smooth near the generic point
if it is injective and the characteristic is zero. -/
theorem exists_smooth_away {A B : Type u} [CommRing A] [IsDomain A] [CharZero A]
    [IsNoetherianRing A] [CommRing B] [IsDomain B] [Algebra A B] [Algebra.FiniteType A B]
    [FaithfulSMul A B] : ∃ b : B, b ≠ 0 ∧ Algebra.Smooth A (Localization.Away b) := by
  have := Algebra.FinitePresentation.of_finiteType.1 (inferInstance : Algebra.FiniteType A B)
  have hbot : (⊥ : PrimeSpectrum B) ∈ Algebra.smoothLocus A B := by
    have hle : (⊥ : PrimeSpectrum B).asIdeal.primeCompl = nonZeroDivisors B := by
      ext x
      simp [Ideal.primeCompl, mem_nonZeroDivisors_iff_ne_zero]
    let L := Localization.AtPrime (⊥ : PrimeSpectrum B).asIdeal
    have : IsLocalization (nonZeroDivisors B) L := hle ▸ Localization.isLocalization
    let _ : Field L := IsFractionRing.toField B (K := L)
    let K := FractionRing A
    have : FaithfulSMul A L := FaithfulSMul.trans A B L
    let _ : Algebra K L := FractionRing.liftAlgebra A L
    have : Algebra.EssFiniteType B L :=
      Algebra.EssFiniteType.of_isLocalization L (nonZeroDivisors B)
    have : Algebra.EssFiniteType A L := Algebra.EssFiniteType.comp A B L
    have : Algebra.EssFiniteType K L := Algebra.EssFiniteType.of_comp A K L
    have : CharZero K := inferInstance
    have : Algebra.FormallySmooth A K := .of_isLocalization (nonZeroDivisors A)
    have : Algebra.FormallySmooth K L := .of_perfectField
    exact Algebra.FormallySmooth.comp A K L
  obtain ⟨_, ⟨b, rfl⟩, hb, hs⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      hbot Algebra.isOpen_smoothLocus
  exact ⟨b, fun h => hb (by simp [h]), Algebra.basicOpen_subset_smoothLocus_iff_smooth.1 hs⟩

variable {k : Type u}

section Maps

variable [CommRing k]

/-- Maps of spectra of algebras are those of algebras. -/
theorem exists_testHom_eq {A B : CommAlgCat.{u} k} (g : testScheme B ⟶ testScheme A) :
    ∃ γ : A ⟶ B, testHom γ = g :=
  ⟨(algSpec.fullyFaithful.preimage g).unop, algSpec.fullyFaithful.map_preimage g⟩

theorem testHom_injective {A B : CommAlgCat.{u} k} {f g : A ⟶ B} (h : testHom f = testHom g) :
    f = g :=
  congrArg Quiver.Hom.unop ((algSpec.fullyFaithful (R := CommRingCat.of k)).map_injective h :)

/-- A map with values in the image of an open immersion of an affine scheme is one of algebras. -/
theorem exists_testHom_comp_eq {X : Over (Spec (.of k))} {A B : CommAlgCat.{u} k}
    (u : testScheme A ⟶ X) [IsOpenImmersion u.left] (g : testScheme B ⟶ X)
    (h : Set.range g.left ⊆ Set.range u.left) : ∃ γ : A ⟶ B, testHom γ ≫ u = g := by
  obtain ⟨γ, hγ⟩ := exists_testHom_eq (A := A) (B := B)
    (Over.homMk (IsOpenImmersion.lift u.left g.left h)
      ((congrArg (_ ≫ ·) (Over.w u).symm).trans ((IsOpenImmersion.lift_fac_assoc _ _ _ _).trans
        (Over.w g))))
  exact ⟨γ, hγ ▸ Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)⟩

/-- Points of a smooth algebra lift along nilpotent thickenings. -/
theorem exists_lift_of_formallySmooth {A B E K : CommAlgCat.{u} k} {γ : A ⟶ B}
    (hγ : γ.hom.toRingHom.FormallySmooth) {π : E ⟶ K} (hπ : Function.Surjective π.hom)
    (hπ' : ∀ x y, π.hom x = 0 → π.hom y = 0 → x * y = 0) {υ : A ⟶ E} {φ : B ⟶ K}
    (h : γ ≫ φ = υ ≫ π) : ∃ ψ : B ⟶ E, γ ≫ ψ = υ ∧ ψ ≫ π = φ := by
  have hker : IsNilpotent (RingHom.ker (π.hom : E →+* K)) :=
    ⟨2, le_bot_iff.1 ((pow_two (RingHom.ker (π.hom : E →+* K))).trans_le
      (Ideal.mul_le.2 fun x hx y hy => hπ' x y hx hy))⟩
  let _ : Algebra A B := γ.hom.toRingHom.toAlgebra
  let _ : Algebra A E := υ.hom.toRingHom.toAlgebra
  let _ : Algebra A K := (υ ≫ π).hom.toRingHom.toAlgebra
  have : Algebra.FormallySmooth A B := hγ
  have : IsScalarTower k A B := .of_algebraMap_eq fun r => (γ.hom.commutes r).symm
  have : IsScalarTower k A E := .of_algebraMap_eq fun r => (υ.hom.commutes r).symm
  have : IsScalarTower k A K := .of_algebraMap_eq fun r => ((υ ≫ π).hom.commutes r).symm
  let f : B →ₐ[A] K := { φ.hom.toRingHom with
    commutes' := fun a => DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom h) a }
  let g : E →ₐ[A] K := { π.hom.toRingHom with commutes' := fun a => rfl }
  let l := Algebra.FormallySmooth.liftOfSurjective f g hπ hker
  exact ⟨CommAlgCat.ofHom (l.restrictScalars k), CommAlgCat.hom_ext (AlgHom.ext l.commutes),
    CommAlgCat.hom_ext (AlgHom.ext (Algebra.FormallySmooth.liftOfSurjective_apply f g hπ hker))⟩

/-- An affine open set is the image of an open immersion of a spectrum. -/
theorem exists_range_eq {X : Over (Spec (.of k))} {W : X.left.Opens} (hW : IsAffineOpen W) :
    ∃ (A : CommAlgCat.{u} k) (u : testScheme A ⟶ X), IsOpenImmersion u.left ∧
      Set.range u.left = W := by
  have : IsAffine (Over.mk (W.ι ≫ X.hom)).left := hW
  obtain ⟨A, ⟨e⟩⟩ := LanglandsTheory.UnitLocus.exists_iso_testScheme (Over.mk (W.ι ≫ X.hom))
  have : IsIso e.inv.left := inferInstanceAs (IsIso ((Over.forget _).map e.inv))
  have h : Function.Surjective e.inv.left := e.inv.left.surjective
  refine ⟨A, e.inv ≫ Over.homMk W.ι, ?_, (h.range_comp W.ι).trans W.range_ι⟩
  exact inferInstanceAs (IsOpenImmersion (e.inv.left ≫ W.ι))

/-- Points of the dual numbers are those of the constants. -/
theorem surjective_testHom_dualπ (K : CommAlgCat.{u} k) :
    Function.Surjective (testHom (dualπ K)).left := by
  refine (PrimeSpectrum.isHomeomorph_comap (dualπ K).hom.toRingHom
    (fun x => ⟨1, one_pos, .inl x, (pow_one x).symm⟩) fun x hx => ⟨2, ?_⟩).surjective
  have hx : x.fst = 0 := hx
  exact (pow_two x).trans (TrivSqZeroExt.ext (by simp [hx]) (by simp [hx]))

end Maps

section Smooth

variable [Field k] [CharZero k] {X : Over (Spec (.of k))} [IsIntegral X.left]
  [LocallyOfFiniteType X.hom] {B : CommAlgCat.{u} k} [IsDomain B] [Algebra.FiniteType k B]
  {f : testScheme B ⟶ X} (hf : DenseRange f.left) {O : X.left.Opens}

include hf

/-- **A dominant map is smooth on some charts**, over every open set. -/
theorem exists_smooth_charts (hO : (O : Set X.left).Nonempty) :
    ∃ (A C : CommAlgCat.{u} k) (u : testScheme A ⟶ X) (γ : A ⟶ C) (q : B ⟶ C),
      IsOpenImmersion u.left ∧ Set.range u.left ⊆ O ∧ testHom q ≫ f = testHom γ ≫ u ∧
        γ.hom.toRingHom.FormallySmooth ∧ Nontrivial C ∧ Algebra.FiniteType k C := by
  obtain ⟨x, hx⟩ := hO
  obtain ⟨W, hW, hxW, hWO⟩ := exists_isAffineOpen_mem_and_subset hx
  obtain ⟨A, u, hu', hu⟩ := exists_range_eq hW
  obtain ⟨z, hz⟩ := hf.exists_mem_open W.isOpen ⟨x, hxW⟩
  obtain ⟨_, ⟨b, rfl⟩, hzb, hb⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := B)).exists_subset_of_mem_open
      hz (W.isOpen.preimage f.left.continuous)
  let B₁ : CommAlgCat.{u} k := .of k (Localization.Away b)
  let q : B ⟶ B₁ := CommAlgCat.ofHom (IsScalarTower.toAlgHom k B (Localization.Away b))
  have hq : Set.range (testHom q).left = (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum B)) :=
    PrimeSpectrum.localization_away_comap_range (Localization.Away b) b
  obtain ⟨γ, hγ⟩ := exists_testHom_comp_eq u (testHom q ≫ f) (by
    rw [hu]
    rintro _ ⟨p, rfl⟩
    exact hb (hq.le ⟨p, rfl⟩))
  have : IsDomain B₁ := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors fun h => hzb (h ▸ z.asIdeal.zero_mem))
  have := IsLocalization.Away.finitePresentation (S := B₁) b
  have : Algebra.FiniteType k B₁ := .trans (S := B) inferInstance inferInstance
  have : Nonempty (testScheme A).left := ⟨(hu.ge hxW).choose⟩
  have : IsDomain A :=
    (affine_isIntegral_iff (.of A)).1 (isIntegral_of_isOpenImmersion (X := (testScheme A).left)
      u.left)
  have : Algebra.FiniteType k A := by
    have : LocallyOfFiniteType (testScheme A).hom := by
      rw [← Over.w u]
      infer_instance
    exact RingHom.finiteType_algebraMap.1
      ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 this)
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap k A).injective
  let _ : Algebra A B₁ := γ.hom.toRingHom.toAlgebra
  have : IsScalarTower k A B₁ := .of_algebraMap_eq fun r => (γ.hom.commutes r).symm
  have : Algebra.FiniteType A B₁ := .of_restrictScalars_finiteType k A B₁
  have : FaithfulSMul A B₁ := by
    refine (faithfulSMul_iff_algebraMap_injective A B₁).2
      ((injective_iff_map_eq_zero _).2 fun a ha => by_contra fun h0 => ?_)
    have ho := u.left.isOpenEmbedding.isOpenMap _ (PrimeSpectrum.basicOpen a).isOpen
    have : PreirreducibleSpace (testScheme B).left :=
      inferInstanceAs (PreirreducibleSpace (PrimeSpectrum B))
    obtain ⟨_, ⟨v, hv, hw⟩, hw'⟩ := nonempty_preirreducible_inter
      (ho.preimage f.left.continuous) (PrimeSpectrum.basicOpen b).isOpen
      (hf.exists_mem_open ho ⟨_, (⊥ : PrimeSpectrum A), h0, rfl⟩) ⟨z, hzb⟩
    obtain ⟨p, rfl⟩ := hq.ge hw'
    have h : (testHom γ).left p = v := u.left.isOpenEmbedding.injective
      ((congrArg (fun g => g.left p) hγ).trans hw.symm)
    refine hv (h ▸ ?_)
    exact (congrArg (· ∈ p.asIdeal) ha).mpr p.asIdeal.zero_mem
  obtain ⟨c, hc, hs⟩ := exists_smooth_away (A := A) (B := B₁)
  let C : CommAlgCat.{u} k := .of k (Localization.Away c)
  let r : B₁ ⟶ C := CommAlgCat.ofHom (IsScalarTower.toAlgHom k B₁ (Localization.Away c))
  have := IsLocalization.Away.finitePresentation (S := C) c
  have : IsDomain C := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors hc)
  refine ⟨A, C, u, γ ≫ r, q ≫ r, hu', hu.le.trans hWO, ?_,
    RingHom.formallySmooth_algebraMap.2 hs.formallySmooth, inferInstance,
    .trans (S := B₁) inferInstance inferInstance⟩
  rw [testHom_comp, testHom_comp, Category.assoc, Category.assoc, hγ]

/-- **Tangent vectors at general points lift** along a dominant map. -/
theorem exists_point_lifts [IsAlgClosed k] (hO : (O : Set X.left).Nonempty) :
    ∃ j : B ⟶ .of k k, Set.range (testHom j ≫ f).left ⊆ O ∧
      ∀ (K : CommAlgCat.{u} k) (y : testScheme (dual K) ⟶ X),
        testHom (dualπ K) ≫ y = testHom (CommAlgCat.ofHom (Algebra.ofId k K)) ≫ testHom j ≫ f →
        ∃ ψ : B ⟶ dual K, ψ ≫ dualπ K = j ≫ CommAlgCat.ofHom (Algebra.ofId k K) ∧
          testHom ψ ≫ f = y := by
  obtain ⟨A, C, u, γ, q, hu, huO, h, hγ, _, _⟩ := exists_smooth_charts hf hO
  obtain ⟨δ⟩ := DerivedGeometry.exists_algHom_of_isAlgClosed (k := k) (R := C)
  have hj : testHom (q ≫ CommAlgCat.ofHom δ) ≫ f = testHom (γ ≫ CommAlgCat.ofHom δ) ≫ u := by
    rw [testHom_comp, testHom_comp, Category.assoc, Category.assoc, h]
  refine ⟨q ≫ CommAlgCat.ofHom δ, ?_, fun K y hy => ?_⟩
  · rw [hj]
    exact (Set.range_comp_subset_range (testHom (γ ≫ CommAlgCat.ofHom δ)).left u.left).trans huO
  replace hy := hy.trans (congrArg (_ ≫ ·) hj)
  obtain ⟨υ, rfl⟩ := exists_testHom_comp_eq u y (by
    rintro _ ⟨p, rfl⟩
    obtain ⟨p', rfl⟩ := surjective_testHom_dualπ K p
    exact ⟨_, (congrArg (fun g => g.left p') hy).symm⟩)
  have : Mono u := Over.mono_of_mono_left u
  rw [← Category.assoc, ← Category.assoc, ← testHom_comp, ← testHom_comp, cancel_mono] at hy
  obtain ⟨ψ, h₁, h₂⟩ := exists_lift_of_formallySmooth hγ (π := dualπ K)
    (fun x => ⟨TrivSqZeroExt.inl x, rfl⟩) (fun x y hx hy => by
      have hx : x.fst = 0 := hx
      have hy : y.fst = 0 := hy
      exact TrivSqZeroExt.ext (by simp [hx]) (by simp [hx, hy]))
    ((Category.assoc _ _ _).symm.trans (testHom_injective hy).symm)
  refine ⟨q ≫ ψ, ?_, ?_⟩
  · rw [Category.assoc, h₂, Category.assoc]
  · rw [testHom_comp, Category.assoc, h, ← Category.assoc, ← testHom_comp, h₁]

end Smooth

end SatakeTheory.HeckeSlices

end
